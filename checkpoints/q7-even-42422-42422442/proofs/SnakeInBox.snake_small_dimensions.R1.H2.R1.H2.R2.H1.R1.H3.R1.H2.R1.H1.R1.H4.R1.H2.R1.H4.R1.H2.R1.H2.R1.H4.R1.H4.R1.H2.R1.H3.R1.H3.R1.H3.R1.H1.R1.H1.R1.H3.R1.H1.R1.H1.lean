import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31968 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408207) (lf 90119) (lf 90119)) (node (lf 1053937981860438178) (lf 95669054717996) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 100344827885064449117683724) (lf 104463134605326) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104396091597)) (node (node (lf 10403045515) (lf 9663963152) (lf 10403045515) (lf 10403045515)) (node (lf 64325524299827) (lf 109959216431156) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990867) (lf 8560136017098110894116) (lf 1990867) (lf 1990867)) (lf 1153054011597586640)) (node (node (lf 5704425491) (lf 783705503892357136) (lf 5704425491) (lf 5704425491)) (node (lf 4094074925) (lf 1135020364117508174) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 129755123646526) (lf 2056413) (lf 2056413)) (lf 141304224768245)) (node (node (lf 2080579601) (lf 819741997224329246) (lf 2080579601) (lf 2080579601)) (node (lf 125908377215173) (lf 846751500762972168) (lf 125908377215173) (lf 125908377215173)) (lf 7449927719) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856010252) (lf 7822320301741961707564) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100948774286038799349235726) (lf 93468420816916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826572574799)) (node (node (lf 81605370723237347941498886) (lf 13087522846) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11437512784544503578646) (lf 112162400469046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729171) (lf 114360350015526) (lf 729171) (lf 729171)) (lf 64328208916533)) (node (node (lf 3691175955) (lf 7379409281792660979736) (lf 3691175955) (lf 3691175955)) (node (lf 69823350956087) (lf 1728524) (lf 69823350956087) (lf 69823350956087)) (node (lf 1024093) (lf 17181802604) (lf 1024093) (lf 1024093)) (lf 9445872513900345131228)) (node (node (lf 88255274378863047984037892) (lf 9297978755151535980574) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 8560136001704948105224) (lf 13893165191) (lf 13893165191)) (lf 66528037642281) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585067) (lf 100067235512366) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092016033906830) (lf 9002857866071852417044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203773452495)) (node (node (lf 113811198828687) (lf 1597492) (lf 113811198828687) (lf 113811198828687)) (node (lf 12282306713) (lf 16912449594) (lf 12282306713) (lf 12282306713)) (node (lf 1777815) (lf 107763548586026) (lf 1777815) (lf 1777815)) (lf 17114783987)) (node (node (lf 10268893333) (lf 109961363914776) (lf 10268893333) (lf 10268893333)) (node (lf 140200686117047) (lf 140751649669156) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876163) (lf 1153049059901898802) (lf 1876163) (lf 1876163)) (lf 141304358953151)) (node (node (lf 100617059360903) (lf 10604183582) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 882798990016725004) (lf 114912455614601) (lf 114912455614601)) (lf 7449976939) (lf 3424567))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664260774) (lf 139649654702126) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858284177) (lf 1153014974101405732) (lf 114912858284177) (lf 114912858284177)) (lf 1657386792662171728)) (node (node (lf 5435957257) (lf 16107044899) (lf 5435957257) (lf 5435957257)) (node (lf 94905178115550791936065562) (lf 131954818023496) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973286937) (lf 104465550524466) (lf 5973286937) (lf 5973286937)) (lf 8255332411)) (node (node (lf 4093812749) (lf 6715371534432717832222) (lf 4093812749) (lf 4093812749)) (node (lf 17248559295) (lf 1062965522482430002) (lf 17248559295) (lf 17248559295)) (node (lf 7852564549) (lf 1153049060707205182) (lf 7852564549) (lf 7852564549)) (lf 1157564759124345024)) (node (node (lf 128104447402121) (lf 9371765736944066543656) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214667) (lf 855787287454646284) (lf 5302214667) (lf 5302214667)) (lf 1941613) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 954857684640104492) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 8781451897892126474254) (lf 114912724082885) (lf 114912724082885)) (lf 139104127590573)) (node (node (lf 13624500363) (lf 756694357796782104) (lf 13624500363) (lf 13624500363)) (node (lf 33538661720085) (lf 16107044916) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 7674701308757696561188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846332147)) (node (node (lf 3556941829) (lf 9664151568) (lf 3556941829) (lf 3556941829)) (node (lf 139101174472877) (lf 138552693194836) (lf 139101174472877) (lf 139101174472877)) (node (lf 1728715) (lf 129755526299716) (lf 1728715) (lf 1728715)) (lf 139105067245757)) (node (node (lf 1335331) (lf 927828389891833886) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 91268592222216) (lf 125908377182341) (lf 125908377182341)) (lf 15638257831) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 112161729380396) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967755) (lf 103364025614356) (lf 131405666967755) (lf 131405666967755)) (lf 110621361578709332567834670)) (node (node (lf 87420906365063) (lf 94568939159596) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282388647) (lf 12214796342) (lf 12282388647) (lf 12282388647)) (node (lf 729111) (lf 17181229094) (lf 729111) (lf 729111)) (lf 1135041812513980628)) (node (node (lf 10671562903) (lf 7822176175558769311768) (lf 10671562903) (lf 10671562903)) (node (lf 34638576148527) (lf 17181597708) (lf 34638576148527) (lf 34638576148527)) (node (lf 138553297895628) (lf 7010609522600271380530) (lf 138553297895628) (lf 138553297895628)) (lf 9335178535360133824700)) (node (node (lf 1026915284316102818) (lf 10603675678) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874309) (lf 9932275724) (lf 57729796874309) (lf 57729796874309)) (lf 132506789404873) (lf 3375405))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 95665565155374) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523155985) (lf 8781505944386189901844) (lf 44535523155985) (lf 44535523155985)) (lf 9372026984762366017742)) (node (node (lf 7600842271574581174410) (lf 13087719478) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12215189656) (lf 113262583201856) (lf 12215189656) (lf 12215189656)) (node (lf 1827015) (lf 17181261866) (lf 1827015) (lf 1827015)) (lf 16577781943)) (node (node (lf 14563877001) (lf 113259898847256) (lf 14563877001) (lf 14563877001)) (node (lf 105015642808479) (lf 140751649685542) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892547) (lf 8707718990081450033212) (lf 1892547) (lf 1892547)) (lf 140204578824383)) (node (node (lf 8486285992611741450374) (lf 94569274638376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595131529) (lf 12616957964) (lf 128106595131529) (lf 128106595131529)) (lf 8255266859) (lf 3391803))) (node (node (node (lf 110510650499205) (lf 3473789) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466419) (lf 12214255668) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 114360215797796) (lf 132505178579089) (lf 132505178579089)) (lf 141303419363565)) (node (node (lf 114358941237384) (lf 983075) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362575931) (lf 113263388508236) (lf 4362575931) (lf 4362575931)) (node (lf 14564270233) (lf 130853829984306) (lf 14564270233) (lf 14564270233)) (lf 16980599019)) (node (node (lf 86441664369572064459407374) (lf 756691606870229022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 1098994320172548156) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1153049061109858372) (lf 16443580645) (lf 16443580645)) (lf 3293443)) (node (node (lf 15637749897) (lf 105564391079976) (lf 15637749897) (lf 15637749897)) (node (lf 15772278987) (lf 140750105313292) (lf 15772278987) (lf 15772278987)) (lf 68726792233005) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 33538124898317) (lf 100067101294636) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062963875027697860) (lf 8781713106670514438158) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9298240007368016167084)) (node (node (lf 5167521805) (lf 10201096216) (lf 5167521805) (lf 5167521805)) (node (lf 11363464594523139899412) (lf 131949449314356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311307415701) (lf 1153049058962374692) (lf 119311307415701) (lf 119311307415701)) (lf 9224480056519836713138)) (node (node (lf 117108257235077) (lf 116557896908816) (lf 117108257235077) (lf 117108257235077)) (node (lf 16912982188) (lf 139654083887216) (lf 16912982188) (lf 16912982188)) (node (lf 1663131) (lf 130855843250256) (lf 1663131) (lf 1663131)) (lf 141304224719037)) (node (node (lf 1351843) (lf 1144001175226843166) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 114358336749576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 129754989961386) (lf 138550008840236) (lf 129754989961386) (lf 129754989961386)) (node (lf 131405532717255) (lf 17181081620) (lf 131405532717255) (lf 131405532717255)) (lf 140203907735783)) (node (node (lf 113810124972175) (lf 11544059948) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292311) (lf 1144019866924613690) (lf 12819292311) (lf 12819292311)) (node (lf 974919) (lf 7010609516003201613862) (lf 974919) (lf 974919)) (lf 1135041812513980628)) (node (node (lf 12282159251) (lf 95667712540696) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705583) (lf 1098959680724164628) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 9002857882564526833714) (lf 1827023) (lf 1827023)) (lf 14093884496544902398014)) (node (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 846766893925957644) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789388457) (lf 3457327))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 105015105904783) (lf 109962840309806) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418185) (lf 1153049057888632852) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762097385646)) (node (node (lf 9346855575561) (lf 13087801408) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638710399019) (lf 131954281152576) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 7010609518202224869418) (lf 1630359) (lf 1630359)) (lf 1693419988264583256)) (node (node (lf 483355) (lf 9371900836136794882072) (lf 483355) (lf 483355)) (node (lf 864796144030826654) (lf 14161526846) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925283) (lf 7674728343549600366652) (lf 1925283) (lf 1925283)) (lf 9445881521099197104318)) (node (node (lf 22542605918217) (lf 95668786282536) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 15570108428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726091) (lf 3522875))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 63225878470707) (lf 475188) (lf 63225878470707) (lf 63225878470707)) (node (lf 1080978823360118928) (lf 134151425392676) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 141303419363537)) (node (node (lf 82814444134824463330082835) (lf 16912769148) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 68723570860085) (lf 138552156323916) (lf 68723570860085) (lf 68723570860085)) (node (lf 680011) (lf 107764756545596) (lf 680011) (lf 680011)) (lf 2072701)) (node (node (lf 999886538786652302) (lf 9371720695450234617886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 1099000917376532542) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1153055660864077932) (lf 15906676933) (lf 15906676933)) (lf 3178761)) (node (node (lf 32438747488267) (lf 113260972589096) (lf 32438747488267) (lf 32438747488267)) (node (lf 1679437) (lf 140751447654412) (lf 1679437) (lf 1679437)) (lf 110016824868412175078228012) (lf 3490121)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 11543199788) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 6936714443421567451156) (lf 1695823) (lf 1695823)) (lf 9298240007367613317292)) (node (node (lf 81000834017446539126980612) (lf 878307491057238046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 1144014369366425654) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 7010528451209908797478) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867061)) (node (node (lf 116558232961156) (lf 139647641436176) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244511) (lf 1135039055815180400) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 134155988795496) (lf 8389369941) (lf 8389369941)) (lf 139104664527069)) (node (node (lf 1351717) (lf 7600878300367170224158) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 17180983304) (lf 13893181639) (lf 13893181639)) (lf 66528037642343) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 34637770743847) (lf 95661404356654) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297862) (lf 1153019371074240532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203907735727)) (node (node (lf 113811198697611) (lf 13087653934) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015642841239) (lf 13825065018) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777875) (lf 8560226090190170095654) (lf 1777875) (lf 1777875)) (lf 8523817079)) (node (node (lf 6715326495144419672198) (lf 819738703118647320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216672799) (lf 14161313828) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 8781505960878864318514) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358985975)) (node (node (lf 88859811084653856798556166) (lf 112160789856286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 846767993437601804) (lf 114912455614661) (lf 114912455614661)) (lf 1080992019110461608) (lf 3506485))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131404458746023) (lf 116559910174766) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858317001) (lf 93469494558756) (lf 114912858317001) (lf 114912858317001)) (lf 62129856946257)) (node (node (lf 44531361898505) (lf 14227767331) (lf 44531361898505) (lf 44531361898505)) (node (lf 94902964506261946789871642) (lf 1135012667536113728) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385289) (lf 8707718980185845383210) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 86871821664394) (lf 139648178307096) (lf 86871821664394) (lf 86871821664394)) (node (lf 1144019320927797406) (lf 15839518828) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876069) (lf 1153052359107919932) (lf 1876069) (lf 1876069)) (lf 141304359002305)) (node (node (lf 1333122667058069512) (lf 1080956277062271016) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 8560262142083443769480) (lf 2097164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943787) (lf 3440961))) (node (node (node (lf 7379454317793297612932) (lf 3506559) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1089971177395601554) (lf 105561169854516) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942163) (lf 1153019372147982372) (lf 942163) (lf 942163)) (lf 1153054011731837160)) (node (node (lf 12013723795) (lf 83572547584016) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 131955220676686) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 130854501072956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675216444)) (node (node (lf 8191210140077751713934) (lf 7084333437505344225310) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 140753326932051) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369543845) (lf 3391763)) (node (node (lf 129204361732267) (lf 138549740404776) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928820162573) (lf 140753461166092) (lf 59928820162573) (lf 59928820162573)) (lf 139104127639725) (lf 3457357))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 94561892728876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 114358739402766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091565)) (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 13690830900) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 8707709969688055742500) (lf 1728659) (lf 1728659)) (lf 7852679219)) (node (node (lf 3556974613) (lf 95667175669776) (lf 3556974613) (lf 3556974613)) (node (lf 68723570810925) (lf 9372081009808703979598) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810587) (lf 130854635290686) (lf 1810587) (lf 1810587)) (lf 141304224768237)) (node (node (lf 204817) (lf 86865311334430) (lf 204817) (lf 204817)) (node (lf 117111478853765) (lf 140746615259144) (lf 117111478853765) (lf 117111478853765)) (lf 16040927463) (lf 3391773))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 109962706092076) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 6567806583544469602324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826572574767)) (node (node (lf 87420906365067) (lf 864783498371137576) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437512780695877238806) (lf 113261912113206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778329) (lf 127554489745446) (lf 778329) (lf 778329)) (lf 112434676543674628493180980)) (node (node (lf 3691241495) (lf 7822131139562495524888) (lf 3691241495) (lf 3691241495)) (node (lf 35738356146207) (lf 1826828) (lf 35738356146207) (lf 35738356146207)) (node (lf 14832804045) (lf 134156391448686) (lf 14832804045) (lf 14832804045)) (lf 9445872513900345131196)) (node (node (lf 95119098552453) (lf 9371765731446508404766) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503777927) (lf 1153025967338799112) (lf 15503777927) (lf 15503777927)) (lf 62129453998121) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810447) (lf 819750797746552878) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 1153024868632461332) (lf 1712209) (lf 1712209)) (lf 140203773452463)) (node (node (lf 6420178585566483398790) (lf 12214255651) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953395353) (lf 17046683706) (lf 12953395353) (lf 12953395353)) (node (lf 1728711) (lf 127554758180906) (lf 1728711) (lf 1728711)) (lf 16577880247)) (node (node (lf 10268893321) (lf 112160387203096) (lf 10268893321) (lf 10268893321)) (node (lf 106115691307167) (lf 140752454975524) (lf 106115691307167) (lf 106115691307167)) (node (lf 1876131) (lf 1153051258925187122) (lf 1876131) (lf 1876131)) (lf 141304358887615)) (node (node (lf 127005875364007) (lf 138549069316126) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 1062942977795899404) (lf 128107132035269) (lf 128107132035269)) (lf 7315742795) (lf 3506487))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071952929991475342) (lf 1135002771931463726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178595473) (lf 97867541135396) (lf 132505178595473) (lf 132505178595473)) (lf 1657386792662138960)) (node (node (lf 114908697059465) (lf 16107462768) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 13422755912) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 114361155321906) (lf 8120901657) (lf 8120901657)) (lf 8255266875)) (node (node (lf 10478164998019837231116) (lf 756691602709479454) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 17248559293) (lf 140751649783858) (lf 17248559293) (lf 17248559293)) (node (lf 7852564517) (lf 1153052359242137662) (lf 7852564517) (lf 7852564517)) (lf 141304291885248)) (node (node (lf 11342749833) (lf 900812289283145768) (lf 11342749833) (lf 11342749833)) (node (lf 13893214411) (lf 882808885621522444) (lf 13893214411) (lf 13893214411)) (lf 68727060930637) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 11543150636) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323589) (lf 8781496933888400261134) (lf 130306155323589) (lf 130306155323589)) (lf 130307497500845)) (node (node (lf 909820593553129611) (lf 89620398637080) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 64325524299813) (lf 983092) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 1153025969217847332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662515)) (node (node (lf 5704425477) (lf 105562780467216) (lf 5704425477) (lf 5704425477)) (node (lf 12886450348) (lf 139652204838996) (lf 12886450348) (lf 12886450348)) (node (lf 2056403) (lf 17181474884) (lf 2056403) (lf 2056403)) (lf 139105067180221)) (node (node (lf 303139) (lf 10603626526) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 93467615510536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577847527) (lf 3522845))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 103365704237220) (lf 116559775957036) (lf 103365704237220) (lf 103365704237220)) (node (lf 131405666967751) (lf 104463537258516) (lf 131405666967751) (lf 131405666967751)) (lf 140203907735787)) (node (node (lf 96216999387271) (lf 819749701120606252) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282388631) (lf 138550679928886) (lf 12282388631) (lf 12282388631)) (node (lf 680007) (lf 6936777503711955402790) (lf 680007) (lf 680007)) (lf 138554908754148)) (node (node (lf 10268893319) (lf 92369177608216) (lf 10268893319) (lf 10268893319)) (node (lf 34638576148511) (lf 950349691261059092) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 7674692309255023198258) (lf 778319) (lf 778319)) (lf 9445872510601273245884)) (node (node (lf 8412490009117514285188) (lf 86869472133150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 140747420631052) (lf 44535120437257) (lf 44535120437257)) (lf 132506789404841) (lf 3457325))) (node (node (node (lf 11208417415) (lf 3359091) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 1144009971319914542) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434569) (lf 9002866873271107174420) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762366017710)) (node (node (lf 7600842271574581174406) (lf 1335354) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105565331456152) (lf 116561118134336) (lf 105565331456152) (lf 105565331456152)) (node (lf 2023647) (lf 6936777505910978658346) (lf 2023647) (lf 2023647)) (lf 1144050111280365750)) (node (node (lf 972861642219094152) (lf 116558433779736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551833775) (lf 14161362986) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892515) (lf 8781505966376422457404) (lf 1892515) (lf 1892515)) (lf 140204310388927)) (node (node (lf 8486322021408760414342) (lf 774711502937882664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 12751192076) (lf 128107668971721) (lf 128107668971721)) (lf 7181262891) (lf 3440955))) (node (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (node (lf 32439284441139) (lf 1080963973643681844) (lf 32439284441139) (lf 32439284441139)) (node (lf 132505178546321) (lf 127554355527716) (lf 132505178546321) (lf 132505178546321)) (lf 132507192107217)) (node (node (lf 13959831694) (lf 1335416) (lf 13959831694) (lf 13959831694)) (node (lf 68723839311931) (lf 116561923440716) (lf 68723839311931) (lf 68723839311931)) (node (lf 761931) (lf 134152364916786) (lf 761931) (lf 761931)) (lf 17114816755)) (node (node (lf 105014032031895) (lf 9371702681051725103134) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 140752455172156) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1153055658985029712) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 1044928033423917192) (lf 8855301938875533361192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197963) (lf 882809985133166604) (lf 13893197963) (lf 13893197963)) (lf 110016824881924623630630956) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 59927477723179) (lf 9371765739143089799212) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472298815690) (lf 1153052356020912142) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8855504637150434525356)) (node (node (lf 42334217707533) (lf 13087473688) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950764785684) (lf 864791188308705334) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704738771093) (lf 1153052357497307172) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 83572884127876) (lf 131951059927056) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 16912449656) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 17181573200) (lf 2056347) (lf 2056347)) (lf 141304224653533)) (node (node (lf 1368227) (lf 819741997492781086) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 127552476479496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674276) (lf 139649520484396) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 113813078204559) (lf 6936777493816350752788) (lf 113813078204559) (lf 113813078204559)) (lf 132507192058063)) (node (node (lf 113811198713999) (lf 13087637548) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577454263) (lf 13422362682) (lf 16577454263) (lf 16577454263)) (node (lf 581655) (lf 8560136018197622521894) (lf 581655) (lf 581655)) (lf 138554908639444)) (node (node (lf 10671546503) (lf 10200973336) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 1098994317488193556) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 1153024870645727282) (lf 2089183) (lf 2089183)) (lf 14093884496544365527102)) (node (node (lf 30239724216359) (lf 864777997927317534) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 1062939679260966924) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 128108474212521) (lf 3375413))) (node (node (node (lf 40134925950983) (lf 3408249) (lf 40134925950983) (lf 40134925950983)) (node (lf 131404458746027) (lf 112161863598126) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388905489) (lf 1153052356423565332) (lf 44535388905489) (lf 44535388905489)) (lf 9372022478413690945710)) (node (node (lf 1140973581) (lf 13423370312) (lf 1140973581) (lf 1140973581)) (node (lf 33539064487979) (lf 12885884992) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 8707709972986590625834) (lf 2023575) (lf 2023575)) (lf 13872496543863466164312)) (node (node (lf 3959676955) (lf 131951596797976) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287656622) (lf 14966833214) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990851) (lf 8560172059089269456956) (lf 1990851) (lf 1990851)) (lf 9445881518900173848766)) (node (node (lf 57727112241189) (lf 9371729708147047514152) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 15838576652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726059) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 133602945163411) (lf 8053538868) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080978823360086160) (lf 17181212708) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 132507057856721)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 139651667968076) (lf 4094124077) (lf 4094124077)) (node (lf 1007699) (lf 114361826410556) (lf 1007699) (lf 1007699)) (lf 68727329366077)) (node (node (lf 999903581552459926) (lf 783713200071098398) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 140751649882174) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1153055660998295662) (lf 15906676901) (lf 15906676901)) (lf 3293449)) (node (node (lf 90068884478223274941366282) (lf 116559507521576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 140753058463756) (lf 59928551710733) (lf 59928551710733)) (lf 110016824881924623227781164) (lf 3375437)))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 94566053527596) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806795) (lf 8560027921910960783380) (lf 61028331806795) (lf 61028331806795)) (lf 1957999)) (node (node (lf 1171471) (lf 10603487262) (lf 1171471) (lf 1171471)) (node (lf 34638307680279) (lf 105565330604086) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406036) (lf 1153014974235623462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306044981)) (node (node (lf 116558434312324) (lf 6198817661073102192664) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823350956091) (lf 14966390792) (lf 69823350956091) (lf 69823350956091)) (node (lf 761941) (lf 17181769832) (lf 761941) (lf 761941)) (lf 139104664527037)) (node (node (lf 29140078370853) (lf 100066161770526) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 1153019370268934152) (lf 15503794375) (lf 15503794375)) (lf 66527500755017) (lf 3211559))) (node (node (node (lf 882795696851320965) (lf 3285391) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 25841409253391) (lf 11677368366) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191291231262545068174) (lf 7010609506107596963860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507191861423)) (node (node (lf 96217938911367) (lf 426019) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 14227767354) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 97867943788586) (lf 1827033) (lf 1827033)) (lf 8121147495)) (node (node (lf 1253401) (lf 954846689523875864) (lf 1253401) (lf 1253401)) (node (lf 69823216607263) (lf 14966620196) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892581) (lf 1153025970157371442) (lf 1892581) (lf 1892581)) (lf 141304358985967)) (node (node (lf 100617059377319) (lf 113260301500446) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 140748628738060) (lf 128106595147973) (lf 128106595147973)) (lf 1049465172316979368) (lf 3522869))) (node (node (node (lf 84122371432583) (lf 3506553) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384938639) (lf 131953073193006) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595533) (lf 6567806592340562624548) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913489)) (node (node (lf 1140957193) (lf 14228414548) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550665770) (lf 112163608428616) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901717) (lf 1153025969620500522) (lf 8120901717) (lf 8120901717)) (lf 8523849851)) (node (node (lf 172045) (lf 9298239960631389061144) (lf 172045) (lf 172045)) (node (lf 1581121) (lf 2097363) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1153055657642852412) (lf 7315726437) (lf 7315726437)) (lf 141304358904001)) (node (node (lf 11342766245) (lf 92367030222888) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443753096) (lf 846774590507466764) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846250155) (lf 3473729))) (node (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 133052920774802) (lf 1135012667535654964) (lf 133052920774802) (lf 133052920774802)) (node (lf 679955) (lf 7010609514903689986084) (lf 679955) (lf 679955)) (lf 1085498367919587536)) (node (node (lf 12013756563) (lf 86871082516496) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 13825409102) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827037) (lf 134153036005436) (lf 1827037) (lf 1827037)) (lf 14020088513050138345532)) (node (node (lf 253977) (lf 95668115193886) (lf 253977) (lf 253977)) (node (lf 97926681115943859833552900) (lf 140753461166163) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9003074085041038983332) (lf 3424537)) (node (node (lf 129204227498123) (lf 139649252048936) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551661581) (lf 140753863868428) (lf 59928551661581) (lf 59928551661581)) (lf 130307900154029) (lf 3490125))))) (node (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 900814488306352172) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939107644646129676) (lf 17181032462) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507057627309)) (node (node (lf 13624270987) (lf 9664225296) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 13825065012) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 9002857874867945439268) (lf 1744981) (lf 1744981)) (lf 111830139851395719213236274)) (node (node (lf 5704458261) (lf 9664102416) (lf 5704458261) (lf 5704458261)) (node (lf 8389107765) (lf 131955623329876) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 134153170223166) (lf 1827019) (lf 1827019)) (lf 141304224768189)) (node (node (lf 532505) (lf 864777994169122846) (lf 532505) (lf 532505)) (node (lf 125908377247941) (lf 78074452492296) (lf 125908377247941) (lf 125908377247941)) (lf 16577798375) (lf 3440925))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 8855337969871575646252) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 9002776801278559600660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856700463)) (node (node (lf 96216999387275) (lf 11275624488) (lf 96216999387275) (lf 96216999387275)) (node (lf 11437512784544503480342) (lf 116560447045686) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 729159) (lf 129753513033766) (lf 729159) (lf 729159)) (lf 139104664576213)) (node (node (lf 3691175943) (lf 86871619387416) (lf 3691175943) (lf 3691175943)) (node (lf 69823350956079) (lf 116010422517772) (lf 69823350956079) (lf 69823350956079)) (node (lf 16980353237) (lf 17181818990) (lf 16980353237) (lf 16980353237)) (lf 9445872513900345000124)) (node (node (lf 125905692565637) (lf 864777994169171998) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 8560226073697495678984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500509225) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 864786790262194222) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 7674701299961603538964) (lf 44535523156041) (lf 44535523156041)) (lf 131407143362735)) (node (node (lf 7600770206283894702214) (lf 12215148598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12886393000) (lf 109964048269376) (lf 12886393000) (lf 12886393000)) (node (lf 2023635) (lf 129753781469226) (lf 2023635) (lf 2023635)) (lf 17114783975)) (node (node (lf 10268876937) (lf 8855355973274968883224) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117039) (lf 14966636582) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925351) (lf 1153055656971763762) (lf 1925351) (lf 1925351)) (lf 140204578889967)) (node (node (lf 6715398561535624495238) (lf 139648580960286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455598217) (lf 1098971775351734284) (lf 114912455598217) (lf 114912455598217)) (lf 7315742763) (lf 3522871))) (node (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176664260750) (lf 9372080992216517935150) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178579145) (lf 103365099356196) (lf 132505178579145) (lf 132505178579145)) (lf 1657386792527921232)) (node (node (lf 9731948680) (lf 16107044931) (lf 9731948680) (lf 9731948680)) (node (lf 35738222026805) (lf 138551887888456) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564368585) (lf 127555295051826) (lf 14564368585) (lf 14564368585)) (lf 17114833147)) (node (node (lf 1302559) (lf 7084306415907579953182) (lf 1302559) (lf 1302559)) (node (lf 140750441922748) (lf 140752455090226) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 1153055657777070142) (lf 6778560549) (lf 6778560549)) (lf 141304291786944)) (node (node (lf 15637749925) (lf 11274764328) (lf 15637749925) (lf 15637749925)) (node (lf 15772262603) (lf 1044938474622779404) (lf 15772262603) (lf 15772262603)) (lf 68727060930605) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 94566053478444) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1153024868229808142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127393965)) (node (node (lf 5167489035) (lf 10200834072) (lf 5167489035) (lf 5167489035)) (node (lf 64325524299797) (lf 16912449588) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 8560226089090658467876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880243)) (node (node (lf 5704687637) (lf 112159850332176) (lf 5704687637) (lf 5704687637)) (node (lf 16913006781) (lf 16107110512) (lf 16913006781) (lf 16913006781)) (node (lf 1728667) (lf 127557308317776) (lf 1728667) (lf 1728667)) (lf 141304224719085)) (node (node (lf 319523) (lf 1080950779504132126) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 103363220307976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911047) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674276) (lf 131952938975276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912858267791) (lf 129752305074196) (lf 114912858267791) (lf 114912858267791)) (lf 132507192090831)) (node (node (lf 113809185431687) (lf 94568939208748) (lf 113809185431687) (lf 113809185431687)) (node (lf 16577388723) (lf 139650191573046) (lf 16577388723) (lf 16577388723)) (node (lf 974931) (lf 7010564480006927826982) (lf 974931) (lf 974931)) (lf 138554908754132)) (node (node (lf 12282175639) (lf 7527046284777389129752) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705591) (lf 950367283447365652) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040479) (lf 8707709977384637136946) (lf 1040479) (lf 1040479)) (lf 2089087)) (node (node (lf 1026913085091496068) (lf 1144001175226892318) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 765702099425329164) (lf 57729259970569) (lf 57729259970569)) (lf 128108608430249) (lf 3506477))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 105564793733166) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523123217) (lf 1153025968144105492) (lf 44535523123217) (lf 44535523123217)) (lf 8855513644349823500462)) (node (node (lf 7600842271574514024582) (lf 1597498) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12886278296) (lf 954868682172563520) (lf 12886278296) (lf 12886278296)) (node (lf 1826967) (lf 8707664936990316838954) (lf 1826967) (lf 1826967)) (lf 13872496543863466164312)) (node (node (lf 1269787) (lf 8855392002071987912728) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 14161510460) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 9002866895261339729980) (lf 1990891) (lf 1990891)) (lf 9445881521099734106334)) (node (node (lf 8486322024707295297670) (lf 6715398561528040243240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 13153894412) (lf 128107132035209) (lf 128107132035209)) (lf 16040960235) (lf 3473723))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 63225610018867) (lf 1144014369366392884) (lf 63225610018867) (lf 63225610018867)) (node (lf 1080978823360118984) (lf 129753378816036) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141303419363561)) (node (node (lf 114358941237384) (lf 983107) (lf 114358941237384) (lf 114358941237384)) (node (lf 33539064504365) (lf 131955086458956) (lf 33539064504365) (lf 33539064504365)) (node (lf 1007709) (lf 17181327410) (lf 1007709) (lf 1007709)) (lf 17114816747)) (node (node (lf 105014032031887) (lf 774706001218994206) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 1062953972912513086) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1153052362060709992) (lf 15638241445) (lf 15638241445)) (lf 3514795)) (node (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 1098982770468175884) (lf 15772246155) (lf 15772246155)) (lf 110016382146554406048989228) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 900814488306401324) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464516) (lf 90169885884436) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9298240007368015970476)) (node (node (lf 5167489029) (lf 756694358199435294) (lf 5167489029) (lf 5167489029)) (node (lf 11363716799950764670996) (lf 12214288438) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 134704470204565) (lf 1153055656032239652) (lf 134704470204565) (lf 134704470204565)) (lf 66528306159669)) (node (node (lf 954846693886673028) (lf 9664659472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 17046683768) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956932425629850) (lf 129757942218856) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224653501)) (node (node (lf 1400995) (lf 7084369466302363254814) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 129751499767816) (lf 1630279) (lf 1630279)) (lf 9076870068535266164902) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 129754989961380) (lf 1080958476622889004) (lf 129754989961380) (lf 129754989961380)) (node (lf 131405532717199) (lf 7010564470111323176980) (lf 131405532717199) (lf 131405532717199)) (lf 132507192058031)) (node (node (lf 96217938911371) (lf 1135014320024813612) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282290327) (lf 1080973869248479290) (lf 12282290327) (lf 12282290327)) (node (lf 974871) (lf 1153024869840420902) (lf 974871) (lf 974871)) (lf 2023543)) (node (node (lf 12282224791) (lf 7822239225953552613400) (lf 12282224791) (lf 12282224791)) (node (lf 34638307647519) (lf 1098959680724262932) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 7674701316454277955634) (lf 1826975) (lf 1826975)) (lf 14093884494345342271550)) (node (node (lf 30239724199943) (lf 9371810767442782191646) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527523827993837576) (lf 140748494503948) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 132506789159081) (lf 3391797))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971407) (lf 113261375242286) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418129) (lf 1153055654958497812) (lf 62127843418129) (lf 62127843418129)) (lf 1974385)) (node (node (lf 44531361898509) (lf 13691805772) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638576115755) (lf 138551351017536) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 9002857878166480322602) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1693419988264484952)) (node (node (lf 10671579283) (lf 10201530392) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287656606) (lf 15570985064) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990819) (lf 8560226102284798001212) (lf 1990819) (lf 1990819)) (lf 9408965512754617893054)) (node (node (lf 57727112241161) (lf 900812289283096616) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 15972810764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846282987) (lf 3375425))) (node (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100067571941522) (lf 954868679756480564) (lf 100067571941522) (lf 100067571941522)) (node (lf 1080978823225868432) (lf 6936777502612443775012) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 141303419347153)) (node (node (lf 10403094675) (lf 17046986878) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860077) (lf 1135019264605880396) (lf 68723570860077) (lf 68723570860077)) (node (lf 1007691) (lf 127555966140476) (lf 1007691) (lf 1007691)) (lf 14020088513050675347548)) (node (node (lf 999903581552459918) (lf 6715398556030482104350) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55531042054213) (lf 1098994320709419076) (lf 55531042054213) (lf 55531042054213)) (lf 16443547845) (lf 3326221)) (node (node (lf 90068884532266470469812234) (lf 131952670539816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162629) (lf 1099008059235991564) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091627) (lf 3391821)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 1144008871808286764) (lf 59927477723149) (lf 59927477723149)) (node (lf 43435743043599) (lf 9002749779680795328532) (lf 43435743043599) (lf 43435743043599)) (lf 62129856929871)) (node (node (lf 43433863553039) (lf 10940039198) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437260579116744491030) (lf 9371810780636921724982) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9002984002601856041108) (lf 103365233573926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528305913909)) (node (node (lf 1237015) (lf 6715326495137909162008) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 140751649439752) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369933) (lf 130857722298476) (lf 8389369933) (lf 8389369933)) (lf 139104664395965)) (node (node (lf 29139809902597) (lf 8855256897381701435422) (lf 29139809902597) (lf 29139809902597)) (node (lf 13490512007) (lf 7231970428395444469768) (lf 13490512007) (lf 13490512007)) (lf 66528037642341) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 819750793585803310) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297806) (lf 8560136008302017871892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773485263)) (node (node (lf 113810124955783) (lf 1335348) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953510057) (lf 16107044922) (lf 12953510057) (lf 12953510057)) (node (lf 1777863) (lf 103365502009386) (lf 1777863) (lf 1777863)) (lf 8121147447)) (node (node (lf 1677893641) (lf 10201022488) (lf 1677893641) (lf 1677893641)) (node (lf 106115691372719) (lf 950357388916310052) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925349) (lf 1153029268692303922) (lf 1925349) (lf 1925349)) (lf 141304358985919)) (node (node (lf 96218610196615) (lf 116558836432926) (lf 96218610196615) (lf 96218610196615)) (node (lf 110514274869385) (lf 11408850956) (lf 110514274869385) (lf 110514274869385)) (lf 1080992019110232232) (lf 3359031))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458745999) (lf 11677925422) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858316945) (lf 6936741473815424745508) (lf 114912858316945) (lf 114912858316945)) (lf 62129722695761)) (node (node (lf 44531361882121) (lf 14227767363) (lf 44531361882121) (lf 44531361882121)) (node (lf 94905178124558541550665754) (lf 113263120072776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 8560226092389193351210) (lf 5973385241) (lf 5973385241)) (lf 8389615675)) (node (node (lf 499733) (lf 6420223629252828135454) (lf 499733) (lf 499733)) (node (lf 175926223028284) (lf 2097375) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 8707746012778725933118) (lf 7047258181) (lf 7047258181)) (lf 141304224686273)) (node (node (lf 92919941079177) (lf 819747495050919976) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 1062947375842476044) (lf 1663051) (lf 1663051)) (lf 15772246187) (lf 3522881))) (node (node (node (lf 5033271307) (lf 1597475) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834789) (lf 13422362676) (lf 33538661834789) (lf 33538661834789)) (node (lf 1745107) (lf 7231970443788607258660) (lf 1745107) (lf 1745107)) (lf 1153054011731837136)) (node (node (lf 7748434236364146507923) (lf 92368640737296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 138552290541646) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 17181409340) (lf 1810643) (lf 1810643)) (lf 114852565098911132447113276)) (node (node (lf 253969) (lf 783713204634501150) (lf 253969) (lf 253969)) (node (lf 117111747322053) (lf 140753461993582) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 3490073)) (node (node (lf 129204361715851) (lf 6715398563727063498796) (lf 129204361715851) (lf 129204361715851)) (node (lf 100344827939109294114947140) (lf 90169483231246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104396091621) (lf 3539277))))) (node (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 918828887084269612) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100344827939109294114897932) (lf 6936777490517815869454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104127590605)) (node (node (lf 11476885643) (lf 13087408144) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 14227767348) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1153024869706203172) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 14228062292) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 17181425726) (lf 2056415) (lf 2056415)) (lf 139105067245805)) (node (node (lf 532497) (lf 918821190502875166) (lf 532497) (lf 532497)) (node (lf 117111747289221) (lf 90169080578056) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 3473693))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884139) (lf 900814491527741484) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644899552838074382) (lf 97866467393556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826438094895)) (node (node (lf 113809185431691) (lf 13087604776) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819292339) (lf 131953610063926) (lf 12819292339) (lf 12819292339)) (node (lf 974937) (lf 134151559610406) (lf 974937) (lf 974937)) (lf 139104664461525)) (node (node (lf 10268893331) (lf 756688303771942936) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 134154579509260) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353229) (lf 17181868148) (lf 16980353229) (lf 16980353229)) (lf 9445872513899808129212)) (node (node (lf 774711505958748292) (lf 954849988058759198) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 9529573388) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585039) (lf 11677417518) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843434573) (lf 8560145015501272629268) (lf 62127843434573) (lf 62127843434573)) (lf 140203773255855)) (node (node (lf 7600842263877932630150) (lf 12214362166) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12886392984) (lf 112163071557696) (lf 12886392984) (lf 12886392984)) (node (lf 1728663) (lf 134151828045866) (lf 1728663) (lf 1728663)) (lf 17114783927)) (node (node (lf 14563877013) (lf 9298077831044803428376) (lf 14563877013) (lf 14563877013)) (node (lf 140200686117023) (lf 140748629106726) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990887) (lf 8560145037491505184828) (lf 1990887) (lf 1990887)) (lf 140204578889919)) (node (node (lf 8486322024707362447522) (lf 9298239963929923944478) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668906181) (lf 11945787404) (lf 128107668906181) (lf 128107668906181)) (lf 7449960491) (lf 3359035))) (node (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664227982) (lf 100059450884148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724066449) (lf 104464611000356) (lf 114912724066449) (lf 114912724066449)) (lf 132507192107241)) (node (node (lf 114358941237384) (lf 16107724912) (lf 114358941237384) (lf 114358941237384)) (node (lf 35738222026797) (lf 139651399532616) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564368537) (lf 129754318340146) (lf 14564368537) (lf 14564368537)) (lf 16980599027)) (node (node (lf 4228112399) (lf 92369580261406) (lf 4228112399) (lf 4228112399)) (node (lf 1597507) (lf 1062952873400885308) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 8560226106682844512324) (lf 15906709733) (lf 15906709733)) (lf 141304157569216)) (node (node (lf 128104447385737) (lf 1144006672785031208) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 1062952873400696844) (lf 13758980235) (lf 13758980235)) (lf 62129722466349) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 1144008871808237612) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280989769924) (lf 8560226076996030562318) (lf 990906280989769924) (lf 990906280989769924)) (lf 9298240007368016167116)) (node (node (lf 3020038157) (lf 10939990040) (lf 3020038157) (lf 3020038157)) (node (lf 64324987297813) (lf 17046683700) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 1153035864822644772) (lf 134704738771141) (lf 134704738771141)) (lf 16846315699)) (node (node (lf 117108257235091) (lf 113259361976336) (lf 117108257235091) (lf 117108257235091)) (node (lf 138551351550124) (lf 138554572243056) (lf 138551351550124) (lf 138551351550124)) (node (lf 2056395) (lf 129756331606096) (lf 2056395) (lf 2056395)) (lf 141304224719069)) (node (node (lf 352291) (lf 86869472083998) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 104462731952136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911015) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 129753983303844) (lf 11543707692) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405666967695) (lf 134150351650836) (lf 131405666967695) (lf 131405666967695)) (lf 132507192090799)) (node (node (lf 96217938927759) (lf 107213926907948) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292327) (lf 12885426234) (lf 12819292327) (lf 12819292327)) (node (lf 679959) (lf 1153019372282200102) (lf 679959) (lf 679959)) (lf 134706416615636)) (node (node (lf 10671546515) (lf 94568200896536) (lf 10671546515) (lf 10671546515)) (node (lf 34638576082975) (lf 1062965520469164052) (lf 34638576082975) (lf 34638576082975)) (node (lf 778271) (lf 8781496953679609561138) (lf 778271) (lf 778271)) (lf 14093884496544902529118)) (node (node (lf 1026915284114751620) (lf 7822284265248361283614) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 11006148620) (lf 57729796874249) (lf 57729796874249)) (lf 132506789388489) (lf 3359023))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 9371810776238875213870) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 8781695095570539806740) (lf 62127843434513) (lf 62127843434513)) (lf 9372026984762365821102)) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 34638710399027) (lf 9298113881832055013440) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 9002812842170206535722) (lf 2023623) (lf 2023623)) (lf 1693419988264583272)) (node (node (lf 253979) (lf 954846691940007960) (lf 253979) (lf 253979)) (node (lf 140200551768223) (lf 14966816828) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925315) (lf 1153025970828460092) (lf 1925315) (lf 1925315)) (lf 9445881521099733975230)) (node (node (lf 1384489) (lf 783718698031890472) (lf 1384489) (lf 1384489)) (node (lf 128107668906121) (lf 13959299084) (lf 128107668906121) (lf 128107668906121)) (lf 16846266603) (lf 3506491))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 63225878454323) (lf 105557411708980) (lf 63225878454323) (lf 63225878454323)) (node (lf 941365585509941392) (lf 130852890460196) (lf 941365585509941392) (lf 941365585509941392)) (lf 132507192074449)) (node (node (lf 13959831688) (lf 1597560) (lf 13959831688) (lf 13959831688)) (node (lf 4094124085) (lf 13691191372) (lf 4094124085) (lf 4094124085)) (node (lf 761883) (lf 104466221613116) (lf 761883) (lf 761883)) (lf 1144052860663513322)) (node (node (lf 105014031999119) (lf 94568603549726) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 1098994320306765886) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1153055660595642472) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 32438747504683) (lf 112161460944936) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 140750642249740) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110016824881924623630434348) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 927836086473277484) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472298815684) (lf 6567779561946705330196) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 9298226494919463764140)) (node (node (lf 5167751181) (lf 89620801290270) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 100063611666486) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 93469628776486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867093)) (node (node (lf 116558434312338) (lf 138548129792016) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356244527) (lf 139654889193596) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820749) (lf 130857453863016) (lf 6241820749) (lf 6241820749)) (lf 141304224522429)) (node (node (lf 1466531) (lf 7527091324072197799966) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 130851011411976) (lf 5302198343) (lf 5302198343)) (lf 1908841) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 819750793317351470) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 9002812830075578630164) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735759)) (node (node (lf 113810124955787) (lf 11678277678) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577388711) (lf 13690830906) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038938879508502) (lf 1153025969352065062) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121147507)) (node (node (lf 12282159239) (lf 100065759117336) (lf 12282159239) (lf 12282159239)) (node (lf 69823216672815) (lf 140751649538068) (lf 69823216672815) (lf 69823216672815)) (node (lf 876645) (lf 8707718984583891894322) (lf 876645) (lf 876645)) (lf 115457101795695841518534718)) (node (node (lf 56628540203047) (lf 109961766567966) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527527676485877768) (lf 11140382732) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1080992019110461640) (lf 3424565))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105872015) (lf 9298086850338686091310) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843385361) (lf 91270471270436) (lf 62127843385361) (lf 62127843385361)) (lf 62129856946281)) (node (node (lf 1140973577) (lf 13826023502) (lf 1140973577) (lf 1140973577)) (node (lf 67623924949035) (lf 139650862661696) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 1153024870108856362) (lf 1777753) (lf 1777753)) (lf 1693419988130267224)) (node (node (lf 10671579275) (lf 138548666662936) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287591070) (lf 15571083368) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 8929278100447367282850) (lf 1153049060572987452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304359002353)) (node (node (lf 57727112224777) (lf 11274715176) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 16375513100) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943819) (lf 3408193))) (node (node (node (lf 7379454313395251101828) (lf 3473791) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 133053122240674) (lf 12885426228) (lf 133053122240674) (lf 133053122240674)) (node (lf 696403) (lf 9002812838871671652388) (lf 696403) (lf 696403)) (lf 141303419314385)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 116562057658446) (lf 8389107771) (lf 8389107771)) (node (lf 1007643) (lf 129754989428796) (lf 1007643) (lf 1007643)) (lf 14020088513050675347516)) (node (node (lf 999903581552427150) (lf 783713200473751582) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 1099008065611399276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547813) (lf 3293455)) (node (node (lf 96218878664843) (lf 11275272232) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535388872717) (lf 140753326931980) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639757) (lf 3440973)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856059404) (lf 105564659515436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929465414) (lf 1153011674492731412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856897103)) (node (node (lf 43433863667727) (lf 10603749406) (lf 43433863667727) (lf 43433863667727)) (node (lf 11437512784544503578662) (lf 109963377180726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 104464745218086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329169461)) (node (node (lf 3691192343) (lf 711652307900809240) (lf 3691192343) (lf 3691192343)) (node (lf 35738356211743) (lf 116008409006092) (lf 35738356211743) (lf 35738356211743)) (node (lf 761933) (lf 134156257230956) (lf 761933) (lf 761933)) (lf 139104127525053)) (node (node (lf 55528894308389) (lf 819742001653530654) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503843527) (lf 7674692286165279014920) (lf 15503843527) (lf 15503843527)) (lf 66528037642313) (lf 3457321))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (node (lf 34637770743823) (lf 7084369475098456277038) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125265038) (lf 8781496937186935144468) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203773485231)) (node (node (lf 113811198697607) (lf 548916) (lf 113811198697607) (lf 113811198697607)) (node (lf 12953510041) (lf 983098) (lf 12953510041) (lf 12953510041)) (node (lf 2023641) (lf 104465013653546) (lf 2023641) (lf 2023641)) (lf 8523800631)) (node (node (lf 10330573011789929414664) (lf 105563317338136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691372703) (lf 1098994318561935396) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 1153035865762168882) (lf 1990885) (lf 1990885)) (lf 141304358953199)) (node (node (lf 100616656707719) (lf 131951999451166) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035271) (lf 846770192460890124) (lf 128107132035271) (lf 128107132035271)) (lf 1080992018976014504) (lf 3408183))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 855780147877691534) (lf 138550143057966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178595529) (lf 8707628904894762926116) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510992464)) (node (node (lf 5435957261) (lf 14228676692) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 116561655005256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 103366038880306) (lf 8120901705) (lf 8120901705)) (lf 8523833403)) (node (node (lf 499725) (lf 756691602306826270) (lf 499725) (lf 499725)) (node (lf 12953575613) (lf 950367285460631602) (lf 12953575613) (lf 12953575613)) (node (lf 7315693637) (lf 9002947961154144174142) (lf 7315693637) (lf 7315693637)) (lf 141304291885296)) (node (node (lf 15637749927) (lf 100066832859176) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1098976173398310924) (lf 5302231115) (lf 5302231115)) (lf 9224444023324234301610) (lf 3547567))) (node (node (node (lf 2885804043) (lf 1335363) (lf 2885804043) (lf 2885804043)) (node (lf 33538661834773) (lf 1080973869248479284) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728707) (lf 7674692301558441803812) (lf 1728707) (lf 1728707)) (lf 1153054011731804368)) (node (node (lf 1220629) (lf 94567664025616) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 139651802185806) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 127556100358206) (lf 1810635) (lf 1810635)) (lf 14020088509751603462204)) (node (node (lf 532511) (lf 9371729702649489375262) (lf 532511) (lf 532511)) (node (lf 112713432342661) (lf 9126903816) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535) (lf 3522841)) (node (node (lf 783720904639398026) (lf 783720897055146028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344237589254090412032012) (lf 103363622961166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057823917) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p31968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38d632f841f0bc238d2765c5330c6e1d343a884cf0d8e0d440598e529c7b14d41cc84611c793b2635e86d49bfb14d41a68dfc9d8f0c2c70b4ec58a6a18dc058874d099e394a6cec53501823672245c4770915125e24b8e370702184a512c5a10b4a2892761c397076d3b063328ebf90aa1ffe42b88428ed31ffc43888510da9000e00188270ed1126e23e852509353af6037846b01d93aee0a5812d058939161cc8e449d7301bc0774eb789a2052a753c6d50c423a9c42c48139052204a75ac8710ffd3ac675886629c37065470d4eb3866e1ec2758ce19107d3aa62998ea89d5f12a425382a49d5b11dc26d810d0d3a146c2464e3788fa38da3ccc47d0f313aae2d284df00aa0e5c22683b69d531d5c31c87509d4f198c422c84710893a9629386010e413a8e28a87211ca218041f74ea18a4e1c8274fc5a10da93a761c084969d37061449748078a4e1c9a3e0c52d0f861f044148857100e21d421184f50e6d1ec60d982a48497092c43b88470f613a2636888639d12218a74cce110fad3a5e271852108ee041434b848d1d2b39e43684e7d88ee041473e4e938b3e0eda748c3e30a293a3e08780209d1b18e43b34e8b8d4a155a744c86510a53a1e3c4882910d53a1636e86991d070bc437c4e818d8e396e29987591cb539fe23b8e7d8d2e123273dc09b01c9387e28184fb1c3d39e66d688529cef019402d80209ceb1ae47044e73854239c616e8e6f8f7e39b643287c89cd711dc1b984888f7b21c43de4e698c7e398a41dc83b0f79399e70c88509ccb0e5c40bc871102e12da731c6c10d8a155a24dc4e709351f763ef87dc9cc321dc402c8471009397e3008e5d88d2104a72dc6e50e9d360635e8d809cb309ac6c94e5789be167c36a4e558dce1c92729c463087d39462fa86e90e4106a62b681a89c9f14d419f8e4d008205da726c535067e388442e81550041392e1458c789c930a84723c8570f811dee42b877a9c0338044374e458c6e10e2721c533068e1d3c28981729c831bb437585569c7f120437586909c7b02c421d4e3b88fa148c24d4e3988fa126a71bc37d092d38d61ee84149c6711f424b4e3181ee09d2717c533069e18e43a94e2d82660e7426a4e2b8c7e190c2ab4e27852e0cac7134e298dba0bac37c4e2784ee0bc4712c26b1a51388e31586310aad388629a833f1c3f04d40b94e1d82ae028c0b847c58fbe1f1270dc5d304053866438886e9c2f149c30087269c2b070c15d4e13865234ea708c86510c5383e4338e0b0919203e40786f910ae219a706c26b0525203640688650fd5382e42b880e9c1314b436d8dff0e62381e4318e0590ca21ca701c5830e991e5641487948f0721943c14e0190e21f526ffc6db0df121760ab8172834300b40d047998a460df424c477180b21e6442e87708b27164c2c884d49bfb1b1c3a7484f8326164c4274ded83260b1415b84d50b2637b213dc54d0aa203ec13d477d90521df26fdc575092a1aca6fcc5690b7137de1ad830a9beb1c6c2b786169be7021c28a4df18aea1aaa6f7c5c7048601fc0f94ded809a07226f5c35b058937a62b386130a8a16e26f3c39b07b137962c285568afb195c2be4de3873a00826f0c0f71bbf065c13d4db389ca13526bbc5670b71213e02681ca909b00dc6d9483b90e22142415c5730c211f961ad82c68eff213c41b41af832206ba3b7c1911aed17ae3b7877e8b8306442b981ac8afb17042be85ea8e57064439545eb8bd614e441a885d10551cae2b681ac8e471c8c280872a87270dac1c946a3809a13521bdc36906f61a8c3f2883b1099377602381c89bb707140e3800f0a8a081a41cc5770ed706440d445ed8ed620e20fac07b07f617b40fa4dd9832200e42bc81ac9baf160c2dc482f8a721dac41745d186da012421b858d0749173e2e785d10a291e8e3cd885f0f4518660c886189bab0dac01c8579071d374e3a187649ba30dac01c857907211e8642e87a09b9f174c30944178a461032208c41709fe10426e6c84f0fc5372e0c880390af206aa6e4c5dd011208126b9c68b04f517b62f687a110ba20d230cc27504ee002429f81ae8c2b185429e86188f1b21c43c640cb8ad616da064c0c9001e032a6b8cd711add306e6b98c1b051a32026b9c28b051e30f2513c03d0afe06e24e5c9cb0b46289a6b8cd710cae35ca5cbcb8b171e09045cb4dc797162e2411c8b8e9b8b022428a4dc3971e2e1411f8b8a9b83155c31986129b7f12ec25c8081010a14526dec0830ba6081a6ddc85510ae1f623f7c8590b7f211c3f745bd8b7e14ec2de4db98a6236721e3c24f1b6d0eee1e383bb09a936de2ec864c9b6b363c0bc83db82ae00821eac3db097a0f526d9c36b092a15d41c94db18e821d926d7c5d70baa14526d6c865101936ae0ab808a9b53203c42b87849b4f2a9c2f18aaa9b4b0f7c1ff4da387d611026d0c53309aa1d1c28a476d8eda201a6cfc53107320f8c22c843a9b3b0e6421f4d9b87c610324b4c2c312d13666347827a8ca31764103464f8ca215143274d978f2a20a443c4d958d92155a6c9c15105de0b726c8c0870409363e097815502f1363612d81cc9b1715a42db4d898bee181c2ab4d8785d20bf450c4d858bf218242ab4d83862a360613582a09aff09ac17282929afb138c3684d7b829601b41624d7982e605540894d77806a06ba6bac0f704f1) (ReplayFast.packedGroup 6 0x3e960ab80b702e13e8e1d284d49023122440884069f431b7440e4f9f860a31027cec77910b53e6e2a386aa90db0b743e8c7d110d93e660f486789f2f0f9c20a4f958ffe3e4e01080a901c93e4634486aa9f1f0e6421c4f8d89ea100a77dc5fd1df53e2e1ef881c9f1312fc269814a9f0f180423486809f0b0e5c72640b5816a02ec0104377808e0dda7c1c5a51d91366e22d8d9a9e471afc7914f3988d63ce27c0c57907253dfe1b883d69efb119c0744f7b873211c27bcc37109153dde2e686129eeb0dc47b9c6931c653dc626784409edf0d340b94f6d900a21dc39a4e959d2a123237acef90de93dae20f8e610e5d3da626981729ecf1464083869f09193d9628784149ec71b1c1a687549ec31b6c7acc6b91eb13d7e00881128f2720143c94f5d8c461cca7adc4b50da13d66310872e9eaf00cc2084f559b120f94206462d8aae0fa431684389ea721cc7088f149ea3138c7774f4f8db63d3635c872e9e97005c089476d8eda21aa7a4c6df1e8f1ae43984f459b5e10d41f74f43873210ea7a0c3e7081d3cfe1cb84209e7b13040bc4f3b8ade184279cc07101dd219609b88649e6f1c2c28a4f3590461b52799c17509a6144c3aa4f319cc2107a1fec37309160ff4408c7f910213cbe3de8d809e5b10947308732901b145c1b9880d09153cae20f865f10931db44244f299cf61082793c12f00413c9635c8f238db61cc2790c51108813c7e1a981769e3b15d41c74f1b87c610e2359c62508491ab6359853f0d593c6609780fc8a7336bc3264003800614e278bc6c70e9d3c5629086dd05ee1be2765c5d904093b1601c8579035d3ace372874e9ca71b943a64e4f9dfa1d32726c3df083d39167198e35806e0e3a716c3e30875376e31183370e69370642b867e9b6b0e641e84d8d805e00cc24c4d79826e011426a4a27814e0082438c03509392196098802090bf14ac71a449788fa125a42bc5cd1b8107d62af81f490ab3b14765484b826a39322b0c1351c9d0dee2b0837a908f14d46da483d8a6a35e2419c6bf1d6520b622f8e44905314c472941a18aca0682413c5351c5920960ca8dda8fbf07545134377832636320dcc18d037107ce0c781f286d30da41bb437986d20de2210c52b0841123623b848c891311dc24447318a5a1cc20b4c52f02d11cce29687328e5f14b439747378a5a1cda213c52b084d10962958424883f14ac20f44238a56108a3e8c7df0fa11eee3ef87ba903f20a440f477990521de23c4c8290f111fc641487f08fc3217c3f047f9908e1fe23d5c8470f551e7e423879e9033215c40c482390ae21523dbc8570f6d206e432881a81e3219407847f590ca1fd23dac8650f691a164388684903b21c440e47c790e21f1a3d7c8710f5d1f4e3e9883c90431f4c41947e78fa61f9a3bbc8270eed1dce41387728d0b212c3424539905a14e227cc82309f1207e41284f8903b207c27c481b904213e225bc81b096d206640c84b68ef3207425b40f18ef203c2789c0171bbd38de27285231c6d3c4609481728e6b14b439a4d7d8d7a35f274ec5251d39380e2998e029db313a476c4d9d88be3672754c6e51d51217629a885c9c63065c7184def831e37ba6eec1931bb936f60ca8dbc9ae7065c6b943c78b1e0f1a6d1c5311b4536660cb8d988ca3065432841ad832206b21c5c36b07150e461b583908d2312043484d91832a364207ec48301f906ae0c881aa834f06440d341cb8326072a0e6c193039907fe0ca81fe8393064c0e441c78326071a0e2c1930389127e23e849e893311f424c449d88fa12721f7c36f07dd0e361b5838c871f0dac1c7443b8a6210ea1d2c36d0749081e0ca8206840306541004205832a0812101c195040510f6298843c887314c421c443f8a6210fa220c53108811d5629987548e9b14cc3a647518a661d4213cc19704f109d60cb827484ef065c13b4d75832e35d20bbc53502ed05c629a817082e714d40b9474f8a661d3a3a9c5330ea53a061a08e809c7f1b0471f4dc9832a37226c7c5351b1d3c3e093814a9e1b04d41a481798a6a05e2785c39b09a93c261cc846107b13c1e3ff802082eb14d40ba4f059cce1b42781c34d1c3d3c062a385b89dff047c1524e9d88fa1a9c74e4e038d8a380a77ec6a70d4a388a77dc5f51cc538762c285ba9c1f14c41cc84d48fff14d470e47e38d3e383a3bfc77f0fc51fb63ff87ec8ff720a43fd4e0f88ee14841828e0e9df3204c4354e0f8df20434707480d901a0ec277bce790da53bd605180a9004139f627185211cf93bce1ea83d30ad2161c2dc4ef18d7a1b42777c6b90db6148418286991d121be2776c8530d993bae50f8eeb1d3536ee6dd835c835306440d44eeb943e28641748eeb0a6605fc0c3896f11fe04a477682c5069a0c2c6774eed86260c5c0bb80af14013bae50f8a1905d228cc36f831b0a5a28bc35c87311dd338041ae4ee789be169436a4ee58dd21b9c2ab4ee388ba1032770c5030a261ca276fc8570fd93b762fe8edc8f171f7c3c54edd8bea155a76dc46b1d713b66094806f0295367631d8d9c9daf05fc4b74ed58dca0d3c7544ec78eae1b947634ed38d721b7c18d886f8daa2144438852d10de1cc2702c6df0a5a0cb435f87308f9338143e44ed18dbe0cb472c4ecf8a6a02bc0b8815502ae39dc0724ecd825214d405780ed02e2016c032815507b5)) (q (ReplayFast.packedGroup 6 0x181c5418a87020a146c54582bd14d21af41618ffd030605ec482898b1f9e311453e8373091636b442986d4988b01c46228343207a02bc269905901da396c0ef85ad08c2099c12f85d90c91311603887c515120af45348fdf1476311c0f28c450982134426983d308c22a143128c4f1cb63122622ca8914e20ca482b80ed01622a142238625189e311282bc7ff1512230445e8461150a18946278f1902ee02a401d8020989f0d7c1b09056988f28ec54483d508c22a1453886250652313c62383470c9d3f3e3e28a89057a29a45458fdf0b2e167c53e807107aa11845429059207a29c451d83290c4a3f3c82b83610eb2312282cc4c109a20f5a624ca8f1476193c624505798a60d941a383430c9d41563e28a87020a146c15e8a6915161af41618ffd0d263a52303c7c515122a1c082851b057a29a454586bd1fbe181c349902b0306165c2cf890514fa01c4825c46707a9181e082860706c21d648258a8ea09f060c482504b94e20cb461546078a4e29c430387230e423f3c372832d151d181e46088bd0c1a17dc3038a0b05e6310c7e7870b06560cb44c58a8f1cc640c2821c40d0a1e3a9281ac6e50eb240cc3905019874202b421d50158a9a1aba809c2ed1a553e7e03890149ecf1af47444f1982aa04bc0b94e6f85020a824d5c26b135530ee23580ee9277055478c492382a60bc436e903e90630cac091902102a61f0e3e1879502d11b4636888630dfd1f1615e8923058620c40bd894b126e24f475687c52041248e1618831123b05ec4aa48319fbe0b0c15e88312086248c48e835f155230ec55f826b1cde24ec1968b149cdf396c3608277184d30ee58384dd16261a7c7b388150f76404a4a8c0af1b79247641889c11cde0af47ef88310586410c491895106ca24741778abe923b2c1c61d8f9f162a1d64356891d16253e7e1968abe9da3060c48a4e6f857a20c45544b318a4e1834393495186260d1c554893b962a047c7378abe924720c41618954923f183420a491d8d3e3102418cfdf05860af47fe883106c20d8c48e894b1ffa1a7428d810d1d2a1af449b491d8206247434e851b1d2a1af47f287590d5a3e7c555491d9576040c1778c3b209226f45529019065230cc52c8275025e40f2418c2c3057a2cc4418891d068e26f4081869d1d5a20543dd89a905de0a4c135899a923b0af41618b311062040c7fe891d12a22a9248ec69d0a363f9474a4831906224ec34e8ead021a24dc40a893d0f7640d2418c3471246247448f87738d3a3ab408682ef04d634fa02cc5a700b21dcc4184b31857a0b0c7ef8b31021a1a7428d8ffd209e043434e8fe520952cc65988aa51276254655d811f1fa22c2a49dc93512a224ec61aced10f923812598cb311cb61b0413b894b1cb6134c08189bd154a2aec80c8c3506522cd6824903d14b12cc635685331296040c4de8aa516122aec80c90330d3214840a88fd90dba30dc59a8b3116661edc27c827704ea0f74347905382aa1452828c3df0845413e74a8c550d6a396c356504d8306241a825cffd0a363a52824c1831221411e3018726a08b143c3a85043820604344a74f2782663c9a820c0af02e939be35f826b1cdd40fe135832b1ce24082814c6e52051312619b8c48a07b0d0c81dc0af02ed40e625f84c11c853e767ce86d4a06f08d46de822aa06b09ac1778292a067140c28083471ed240c61a3874ea05f0d0c0bb4e658a563992816c6390cf140ae26d8ef79dee1232814c72506be396a813c6dd0bc61bea810c123204140961f785149f73027c7dc8168a0471a7c62548118a2e0dcc40850218656360240fc81f10d5407e19481ef19b540760ff820504aa3f6e37687549ad7123469fcfdb0525323e6b58d3f050a323a80dc25503fd406655d826b1549405e2f486faa02b16d423583d4a0272a2c7ec8abe9d131a6474450118d321a5c543500f8c0608d2806d00d201e32f410b8bbca01f082c1068bc8a01b31945d7821118b1402e2a386aea01333ec5eb8211198d401e01a90058aee06ba801c33506520cdc4d65001806e0e4a7ffce670da93ff626d84e312953fee1e583bf09a93fe62c3858509a93fde2bb86ae9f7f15a47df4e4b84d6241a6a2cd451fee392c6994ff785020a146434d45992a35146ad47c58f8a20527fac5350a660d627f9c11f1b013f8e7f189149fe3136c7f7c69d0a2e3a527f6c4db0a2e1a7435e8e949fd70dcc2454fe99df237fa7f3c6991e0b1b6c78287309fcb1ae435e8aac9fc725540c089c09fc3001c1014fdf8586045a5b5c46301dd2d965a18b6b04fa2d926a2c27d1a893f763e2887a9fb7204c3dc4fd985e238327ebc4c102e53f567338e049d133a247424e498d7a3814196826b1c9221d27e9c11f1fa309ac19686bf1cdf3b4473782a09d2f1af474b4fcf86c60d7c6264fcd8732117c1ec4fcb8c721d4a6cdc6011b353f2631b8f1a9f8f18e43a8411b8a4e180420641178236002408b4fc58d2e1b421fec4d907f93f0e31187349f83020c0104fbf8ace1c8a7dec0c108813eee36d87e29057174c4154fb98f2610927dbc6df06621cc27dac8231af93ece1b785149f6318dc21c4faf89a605e27aec3311eb93a0e35c86d08b6716b42d985568fcf1b7474147978fce1e5a7d6cd0b090e30c2320c6410c7a155a7d5ce391c661c840888fa98ae20e3a7d3c6bd0da5) (ReplayFast.packedGroup 6 0x26ae68382d5199118fe4d5816f1356422c72d83090eb21b943a886c509a63a04854863f1a0e0a64538832b05aa262c42e8177040a0ddc64d50a9838e341c14c8ca8a14f28ec0f78a70a14b176410050a3920a42360be898a98af39dc07749aba11609ac84f89ab1cb612fc17186c5098a134c3ac86e50ea23a0429988cb119a315c16185eb127a149484684e30306040c0bd862b1b5e173448489a9029a1c840bb87c10d260ddc6c6906f01de07ac2cb8d8b1f4e119c4298ab70f0641fa62bd08b04d6427c4f2819b18ad41ee484817d1351315e72d89e51356422c18486c50eb23a04164909520f6071c52381b318ad41ee4f288cd11961b943a886390c7e2af473185a118ce31ac14c856720f6315a846c5250dca398c353908d0e41427e1848a1921160c24740909f142142860ea8c56a13f09ac50549ab9d024274845498f931e26ac4cf509d95162afc1358aa8a1370cac69d508182a640841959080a13332ec673820f18c5425e00b8118a0f71b1426984bf0dca064c0e381cb0c7e001400880150086398c0a581190a4a41ea84ac4d3097e069c0189093806a052a848c903030624c2847ce330231423625f905b1c6615c48435089a1122f1a845c7591d0241746765089841a318a843c01d003e398a842c69d2055420e2b9876aa1031efc73682d8a0ff147c04b816286ef163c1bb507d8a4a17f483dc6a70e4141e62da8fcca0ef0d1c3e05075817a02dc01050738d0210bc33c5071806a127a7ebc5031fae1272837c03500721262836c5430016155408986ab1c7141ae29e864ca0d30734362858f0ea9419e31b84630cfd41961be8f9e988f3bf4623867c89e31c9c6238724883f13c420f506389ea107a830c8231cad417e2b786aaa0b738cc82d8e38a0bb09dc347868d0e9d03de71c8e3301ee416e01b8112a0af11ac2da83d8a06b11ac6ea4fdf9dca3e42798c399085e0f6274bc5930399371e6c78dc702f2211c28883a10875371e2688133087631161f580208f3314440bc476989ca1e621c4c45501222f3a150c5450b6d05be54582bd14d21af4161893309c6230445e816f03062414033817b1316371c51d82a115060394077809b0162110c2348467150a2a2453e83970c4a167c3b48424854317ac45e88c102de0b0c4998389030624140bd898b1b8e28ec0338a8b09c60af453480e501de026c05882a1150a1394235838307be3a5c4018805104621dc62283471d9235f42cb869320b238cc28181729b8f0d0c81a42a194fa0fc408f86bd09c6110c1508a8508da14ac1cb83df01ca026c2108803103213cc6e38a8f1deb1d6c1a383649b8f0cdc3bd42a1816203920b7c2c312660af45348a8b0d7a138c0c189051b8e0c4c1b0817b13160d0c1a38a7114762a3c36f816f01ca03ac0f48071088629f41508a830ef62a142318a89188a167c7ff477b8c4e0e5c1ef8f310e6d0a86547846908ba2a243278a850c42167c6b6416f8626047c46088bd013602a405880a302de05b454280210c4e1cdc43a88770ef6391c40282a104d203f407f813f00a203bc2218e97084a0f7c1cb8a8308ce29f274bc443084610843128397151211ac53e4dc7858624cc46088bd02f6262c3e0cf190f81311e3728efb1c9d30ae0de825e8f833bd482a438986be0b0c499817b13163c640c1890506c60af4534811f15161af446088bd0bd63a5c81a8a3b1fbe415c04d80a90162028c6238a850042019c0778443185605cc26084d307121f045474389a06640c472d84991c721bac1c486aa9857110c5428fdf118222f4281851318562a3c3a89031097e1b0424c838307120e1c711846c9857047c3e0c6270f820a940d88dc7027a30aa82bc0e500ce4152623c0a3188d415678c817702ea04cc1ed50359e3240f4057813302ea03940ab806700413a5e78c8905022600bc07280af1d2e28ea7efc32914e1311e0f680af05c607fc1848a8d14e2311c10386dd02a2176c16f87511cda2a3c4398e049d2f29c41948d069893398c3a947c5814a02ac010405d80ce017401045eb8f8a31245458a87057a29a42f58e9715193f3e36e86f89cd31d3c73487509ef301c40764c498f8a0b0c49945eb8f8a0b0c2f58932988f02bc05186508fd70e5c40683b10fd61fd40ad8da48c0f07a407745eb8f8a0b0c5458ffd150e146c08286070eba05ec4c585eb10e638646d68f79189117ae303875d0f8a2a1c15e8a69023e2a2c35e847705863ff42f58c49188e3b54547852d102e413c1ca83431f3e02bc53e8175072e1444542863b08813126082851b1016123424581830d2624147cf8a7d06e62a0c29386011d4a11a4287840c988f1f1451d8607150e146c15e8a69023e2a2c35e847705863ff46238a8f0a5a312419b8817150a0e5453881510dbe207439b83dd0c3610e4231904e989f020c3284c478c0e1d743e28a87020a0af45348fdf068e29c41948c4c8bd71d7454381050a36047c46088bd06e2122c40a85eb027e060c028890501ca02bc0588a3b150a312454786e5068e40c43a88c470d8a1b0431585750aad312631383370e6e1b7c53846078f8a2a1c082851b057a29a41618a8b1ffa415430383710916202c70c817b131631241a38343188a28ea624c8c1117a311c5478e0514e1311e3ac86e5206a40c43a885cd0ae2398a622ca890d7a376c54746078f8a))) (q (q (ReplayFast.packedGroup 6 0x455637286390eae1d328a9c4e9029601cc162515188aa111c487514f90e639b416e514da0a221243314ea78d723a9a367c6cf094e1b5a8a5c6b9229318847d0c7351cc241426d1c1531f411bd626d86f4817302e46d15147825601840a54f4388c23d0a8a2c6b90dbe18847b551438d8e1b0413c5141826a0d240bb4f7988d63de27f5c5171fd543de2a58193032a1544324826093470c5418d89a2a10309ac84050278a3a409a81fc153207d40a63ac9028a03b020c80e480d89b22032860c4e31f4d2d5e0bf8b5686430c8487b4ddb8d7e376a097c12f02e11a167fe8b0688f7138c76440f188f603c223cc4790d090b6e2ba82daa16f160c8604f6f8b1e42da05bc3eb016d20b609a8f6e834314cc416418b8316068289fc68d0a9a151c326868f0ea93a762728e9c9e8f1b7c18d8f46988b10fc21e83a1188936ce23e8db29e8b14540428f44a27b01141de83a4a2730dac1b685490a82139489c513b8a9215042dd91370b71203e34f880f091944e61e883d300e216e2635c46718d544d61b585530a82139c890c6ab1c651bd634b86f4a16b192c220501b8a261c9a6dac36f06da4484898913500de406c3ac875d217e239c47788d311ee053c26f86b9057e23240918ec9067221443c68e1902d21cd404d861b0c4236d280dc5530a92448485a82bf226a050c23f814906da44c403688a70a8201bc2dd800d035a00540e5910109aa1b2c1b2874b11de406c46450b5a24244c489a806d114e0b8c184913911de230446f90b5116544e61b5852509ce051424c5135a2420b0c89a50bfa17e239a89ad131224200342a48541002a229c89a81ad226e16ec5c382bf039544de2358c6aa26b229c890800d0a92150400a85b9057e072c0d68b86a2670dac1b684e907ad44c60be8886a25f05ec450512d8306221a08dc469023544ae0cc8bb30432082a894c78b02c5449e865822ca24b14cc23f836d1f631b1c892411b86d60dbc08d4c6b86d60db403784e907a52e4e231836f06da3ec25c3cb87172631ac0e88ca2a24b04b426a5123830a224a890c17b1125406e31f88cd068a22e41a388a1203620c4460501b86de0db404d809f1b6b110446b46ff814e0fac21d46f58a321bd4246439188be36d216dc49507210b6616d84f705b11bde37b84ed0dfd3f56041901a96b3138c7ea8ec8969f25bc0bd892e96772d3c59d821916b1447e31a862f0aad44762058dd4a237001400380cc8fbf0cbc4b8418d831a1f7a88cc4cd0976052a88bc195040a153c010511582fe2712889c18512493b5e29a8ed6a2230abc887c589038d4436880910b93922c8e5918b3b042e2d3a884c56d03ce295e01881aa83c3078452b51078a8a184a87ac9c302f6255a5abc17b127d2c6e59d8b1b03ae2d5a878c589039526d687a89b495630ccc5494a578b12010c0e54a4f8c42295a4bfc5330a6a25fc55890f1149d43b62c781c6968b011c0e24ab1956225fe876897e956314cc29a8a4f134a0cec5584a4b968a2c6c0e88b3a92ff14cc29a897f14960c9c4bb497f8a6614d418c831b12fd441602181c8a207010c0e2510196762d5c0e98b4492c3141c27d90468b97172c4b5833513c1172e19d833712c117262e485cb103e1bf287fc033071d43f60c388faa1f714d40bf8966a1f30c9c190831b132543de19c832d1349293e2998535148a25e41998a4ea1c700f487150f586562ac2879c1ed045d43c61978331136943be2c781c8a1db14cc29a832506460c5c4d650eb8a661d9212bc257019943a6196833312c1439e4e789d306662572872c53d0b71438e2c081b8904317ec2ab45a78b4e20843ce50dfa1c2437a0c0c9671256060447e50e182f624aa86fc53512cd43762c78ddc9a47341466382411a45408e198833b12d90a7e0869022853b0a7c25a829ca1b7020c1268202a0830d0c8204dab8c4e1cca56dc44708962b6a05bc0b71b5543661e4856b00660e42408c4d91021435e07a8081004115f62ad857ca1ab118c33d4f5d8dbe3d72834c04720d1434e09a833f02ed434635e85a50da5433e27380650222052a866cbc918ca086c67b50cb846a0802864c0330ad60f241c750c78ba615cc1128612a18b16842cf89eca1870894841491d923a2702855c5a1214306cc6514b898a4a149c1c949d98ae215d439149d593b2167c4ea4b87970e075c0e98b88970f42845c34c8398e6085c5ec4a3598e2085c5eb4a2599ea2f4410b8c6a88df18dc23786809397272451289cb1469317e0178078977f059c4bd4bb39766317c5df820f1761317e10a90aa97672f9c641820d19a5082e1058211042e317a105cbc304162eca860c6671aed42fe477859f11a542f600980151cc542ee6338d01043233ba85cc8e711a6112c46b50b7849e071a85ac19b0f771a743dd50b39f7e16e2856c1ef19a142ae10d8c5ca13f17ac164463f8c7e1d641b2509582de0b22845ca0d04d6286a72dc32b065225ca3ddcead021a20543dd8294935707bc62c463fa15a18fc8458e5b06121d643728751098a3a0429982c9212a26ac2ec82052156001c00b85250e3a04645348c7305060a1462a49ab9cb60c248568e810eb20b2484a863f213e422c53489ab13ba42c60cd8c72a15f413449b50ad8c7e422c72d8309098a1d6437287511d0214cc2f58525215626ac54a50ab9b921764854cd910a29) (ReplayFast.packedGroup 6 0x29dc4f4925d10a638443f38aaea4e71a6453b51ff8c0a08d2825ce37209649cc2b491fea52b05fc562527389ce148c3b4837d00de043c1e98de307ce49ca949d293246d39e67568e79246d4a4e4298e1114f50ece1cb844507654a3e0bd817f127e2b1c53b83050d324a3c5688a7b10ce208c91b89e905824a4a947c17f14ee4a3c949ca9b12462aba948c04703954a3e34c817f02f624fc16089e9251e214c7088f15155d4a3e34c925d251b3b6c562528b9e1e00823d8c123066a1ec2944c5710ade38ca943c6991de14a1604f92838c4a2122940c4e30d7a3e7293fc74f0e9a18e41a84423899e12fc2da84229c5b1174716527d813603aa93dc8230d9949e603680ee8d670e5c35952778606498a93ac2f50df5041e28c8106a4e7119c1be840ea4e3167c54f526f81363af2936c46b07a53e0e26f8f82a4d7054c091878d0f7a1f1c0b482a505be026c0d881ed04c549a623480ee9c531a5c714526788d210422cdc59b00053a36363834b1d190c8e1918a3ca4cb0f8c22e84129f8b136c7e252638bca1bda930c3831b1a41bc01d4f85888a3e1292fce2b244539fe28c8e7ea4bb1694367504b86fa01bc825525b8896198a92cc4c30a29495e26f859f072e11dc7ce52559b761b3a927c6ad249d494e1868d56a4a316f46a3524f861a356a7c8c6ad0a1e14047c883850ade1032926c6392445212633188490849470636391c09eb712a47ad524b8f6e0a4a6f8c4991be238e2924c46b0d013dfe1ca8f7ea45f12a4917522b8b3e137c41186d70962395a8f2c4df23c92ac619c8ab0956b0f7c91549e393c6168455a524782564732922cbd917320344602507980e641e291fd23f20222a32785c6c91e150e2e2b8838a90ab1d5c42a4e999d320d72921c6bd0da1490669d8c4d0506322a91fd0110d3a2c2291ec5e119a5380e70185b6a4772e1c4e45239837607aa91bc5a10d9d48d62ee83eea46711246d252319dbe0ec2257c4af103548be4118f5aa45b186c911522b88921082914c59f08f5489e15584d49bc70db46f152099dca4822912c5710ace0f427bac86523aa383a36bc8231dbe1b5c7ba83b0a4471b1c1a58754a4431b1c1a58fcaa43f068c117521d8956206a90dc6c70e99203e43286c72399041e083880ea433159c2db4771831a00f43b852178d2e1be235bc6b7000548563628754a2fb1b943ab917d22a93a363a78e8d0ea9484e3538e38a42312c44058eb5084d36e62308db8a41f167c2288662a41b1b943ab90469d530d2c754520b888e027c6964793888e027c0b487931a59482639387250d4a3612211c07107b1059e0b384229d7f1b3c75f865ea40f0f7c75a881d240b12ac7265203a4062abc1938ac2a4070c641998ad6a31f18dc8c752018a8647fe2aa86aaa3fb03bc21780e4a3f70cbc52651f98a7a17fc103822ea3ef17fc2bb822e9f3714ec7cd51f590da1f9a8f9c5410aa61aaa8ddc53b237547c62a485530d9645c28f7c5410a9216da8f6cff90b6d42d62a4836d0a9e0dbc85a50018a7640028f5c0b308d947a638682349d2b136c74a51e792462a928f2c59f23c13e0601c8f80a3c7174c10349d993b20e2a8f0c6b90dbe0ccc43750b39c0642ca8efc035035947762f386649b7b09446de51db806a468a8ecc1ef0bce33128ebc28119dd475636486c31b09474e7fc8d76a3a307140e3804b0b2502fe05f804ea39f022410351cd873a36ca8e5cdc90a2913ae2e98204880f06440ca822a880310042758406a3934724199832b1559472656183391529471e3ac918aa38b399c72b51c38caa16844ea51c183820aea73fc4db1cfd1bd637a8aa4a2eb14546d79174a37f174c30751bd8ad23e6c2dc51bb8a8a183a344c6890ddd46e629e854d0d5546de8d5905ea36b0d0478b51b38d8e1d4a8d8c4bb0a2946be0dd825ea35b15bc2b8849ea35714fc2a6860e9b4714bc6d151a9924627928d3c39d07b146962e98200a34715cc0d751a18c36099a8cfc0b31b71467602f80eca337382c27c5199816603aa8cbc8670f6e0a528cac5e906061bda8c9c577035946468c883330676291a8c8cac3065e29827f3c6b91fcd3ed67da8866a31f118c21e518d874211028c5c6e50e4d462629883991b65461e3ad8364a30b020c13351838fea0ffa237c46f0cf146061998f48a2ff18dc372874d22fb3bec39340938bd2024c2014f7b87ae3dec1ea517b8386165237fc3990dfd45e62bb86aaa2ef10f4220839908e945d632383eea02b14f480a5173868a18fa87cc1ef05bd125e39484e5092d3e366c6814a9d83218c3674a99862e18941ae8663108a1f6a4d6c31f06322a624d1d0f9134626b26a4c2fb0d321be269bc6251a5a21243304d2d8c4a4142669cec10da933362768f8c959f377c15d4a7b8d32178c37b4a758b5616c472042d185a21a6434b8a7485a329ec34e8ace859f0b3c66c8d3705a63522167c2d119a60b3c66642d185aa0b44696517186da11fc26a4f0f89ce043c787516f83ca0f0c01d516d815607048ab516b8972131c0a5516998e2347c1078cc6a2cf2f5c2438ba8a2cb342410a8cc0a2c714f42a285baa2c304ac027515fa1061dac2bb8720a2bb0dcc2d28d6897472e8c6b081d71915456e6e482650c7618bc1f7515999e233ec2438c289d6f12f475b5157873a013a89dc06f227644ca4d1c3191345)) (q (ReplayFast.packedGroup 6 0x197a908c41508220f8c23952038c021194206504b89021aba7e4c0b31ee711747b6c3e308793c6e30687289d231a747784e7b87c649642204e798dba179493a4e5f88ca19ea6cac5311d2132461c38498876f16f45c3405580aa0eda646c3e308b23e3a628c6c706821d4a282c1ef04910ed61f181a083f71c9c39285fd0d5d059e7e4817f16ae059c0fd850500a201b453b814513d216941da8acb188f1a7462343b593d2169446788d1074e149c2738e3b09321a4c35286a706e20ed41ca8397159211741f18f1b0c821fbc3b285bd18a11fbe2938e5e876b137c36787ef0769289e0cd8c908a0b07ec26f817f14ee289c565869d0a0a3dcc54d4505991a1412623cead1b5a214c367450582fe29dc5138acb0d3a14145688e7913d1289e0fd8b5702fe14145688a77144e0b0454d86bd1cf6395a513cb5709ce3aec088817f02ce233c4688f0f188e2b2422e83e301ce40645134c4782fe2d5c46888cf0a0a2b440fd859f09ce3c3c75d8111072e112c942904b149914160bf8b5714ee07ec26f850515961a746238ef124ba3d2454d4c4782fe2b2c7b68a768a0b059c0bf8a77119e23447e485051536048c6238ad71fa22aba282c16716ae05fc46788d11f9218042348527025a433c787847d01ce104c208850507ce0f9401080491b2932361608b56974b2e9464681d11971365609684e7070a13543618d94a3bb0bcc557504b8f8a0392754d2b110e507ee0bf81fb1d5229dc54d8acb1fdf1a7426d8f739de23db64298dad1d593aa690881fb16ae05fc53b904b15a107ee5ab816702fe3f2427381fb252a01bc63584671c6e0df477988cf0b5907ee0b381fb252a419416241fb82fe2d5c0b38fc90a4e11a4300812d219e139c94a806f06fa3c3c1e9840d07ce233c6f1416782fe2b1c0b381fb02fe29dc54d8acb0d7a3aa20b3c16703f62d5c0bf8a7715961a747568dad10a649747a4c2c113d107ee7a4816709be07ec0bf8a7715a22a6c2cf86bd1cf61b527a4c1fb02fe29dc54d81231eda3d2456b4f6d82fe3f240fd8a9b02ce137c1d38b5714ee139c29286e50eae3eac3498ef11cf721443de9021155d07ee0bf81fb158d393e1cf84d483f707ec5ab816709be0b040bf89e915ae16948f08aae91470c0483f41fb9f9214945ab812d09ce059c1d384df219e0b040bf847d0a661b943639125119e135445183951c9e2b44228922b1006210c7f791dd1592287c1d0839f1cf621642df83b7076201441b88f0f1c66008435286a707d636142ab864103f6177a73dc45113d2139c915884323ba287c46783a708fa49743498e331c7237641c7810f0ae200841f58515010e08ba727c6e509ce149472748a38dca139c29283a70b3e169445189eb1c9f1d5c7278faa82cf05fc73d8ac715ae29dc35c8f7302fe39ec56b8a7702ce2a6c0918f499c922aba6cbc6211eda39320b3cb5702fe2b147e48e9d08fa39ec56b84e900de2b1c09682c102ce12a42528d9715a24a34564844707be45145574d9796ae05fc0a78ebd0136480c7a48d9702d1059e5ab817f158a04b416089e91f923a7423e8e7b15ae1ae4274806f158e484456885a10daa214475a8e19251a2b24223862107be059c39a528d8a623c24916cff90b7148465ab817f2519482e01b83d29cf705fc73d8ac49ee72b2c754c4db258939ee0bf8b571d522a6c0378a77155e39ec4184ea996ae13a4037817f14ee2b1c096814b01fe3aa45688f7320972b2c34e904a9ee705fc5ab82c113d213a409686c71f921b94299847d0a4a36cc707839515923fbc40188231d7248dc1dc8f729fdf111c9058e4d245a2932754c6c702fe29dc5638fc90dca2d5c0b287571d524b0c3a68855149a2b2c30d8ac9013e136c7f78ead07be4842962c10d1fdd4b0e78784e70a4a11f43ab86e50a661b1c892874d0e9e215431582a7258200640ac9024a5831b943ab907d1dfa38fc7114f4995ae480c7a48aae98a32fcc0ad8c50a57f1b7c43752bd866a1e4a95dc2f3143d4ae62d08ec88f871f0c3d84e178dca1d5c70b52b7820a123295ac00b003a044a42ac6e510a93d56038928e8b5b149c23380711c6e0df435283d50b5a3d542d952b39c72127c2728dd4a56339b416f4c478dca1d5c62352af8ae20e4a752c37311a90b6e01b82da86471af472b431f863e0c8a623c469188e3a923e9c7d30f394ab624c8f1d1c7121be35c886ea557149c3069264a55300d40d352a7814a0392952c0e501de1184066526189d2044493052a3832e064c15d52a181ca03bc04d844308414a7e301830a935b0c9c4d6529d8eae18e430084690cf94a6e2d09254a5331a4c34e8e371295470609b91c0837f06fc8ab516d8b42198a02fc05f026e45b294bc6a524bd4a3e23380eea4e70ec4929c7ef1cad3f260bf8ad502fe3f2453b84db0fc61b74557504b858227a473c8a769f9305fc5ab8acb251e05fc29785231f92412c2909253158a137c53b8a9b15a21a6418281230d7a3bc42cf86d110a6178470886f909e63e741cb92651591494e947904b1f921d9c0bf82c10b7a29dc56890c5060a494a825c46720953f26947817f0a5e11a4939904b0a422b1426f8a7715361a641828eef02461af47788ad710a2214c70886f909e6205c1ca83971f922b22825c7690222412a939d28f08d205fc09682c1219e1484825929524e6) (ReplayFast.packedGroup 6 0x28c6de87c1006a08ac8f18234877f01bc072809b057e0efc5898a8b060a260a1dfc4c900de3b6c161928f12e61db403780ef247e3b6c07282c31b7a0d943af80ff0d5a1184221809b057e4a3c27487c30fce02ac2658a63006a164496984cf077e09543aa86d90dea26642d08d1894c72e1c69b82348b2300d44c644cb8396400458c44c980de03bc230844301ca026c76d82bf05864a3c17189831b4e298c16182bf00de039404d80ef01fe3b6c1718983251e369c3f3876d247e0d8c1af852902821ab423084e90156029407a8591099600d48668119131a098424184c9077e3d1436c86f513322dbe2d08d1a8b23213c0e585910b1e2dba265c09b0fce132c5c340f581ea05623f3c9df13ae20c44f244cba47e14a43568597077e34dc11781f904aa0fbc5b784c50996145436c87e70de92dbe3a991c916de2dc426a4da79372262c4df896715ea270a69bd1bb1aed1f9e91f897d0fce2aec81f8a868deb2aac5508da70de9260e4e08b131552260c55f47e789b6123477b8e0b0d7a219c5558a690fce2a5258cc84f039616241eb4b0181064b4a535c3090eb21c8a4e3c76d00de4a3c27485430a96002c00e82c30726267c08c814a933f01bc27484d120b249b42dc476d9db601bc3b682c30322064c2a58543114a16e45c3476d8eda0b0c89d499d919a232447788f31182248c450498f860a0bdc5384987951a0bbc560497d8a3e14845784973937226fc4c589c312ce25a61828af48edb01bc787928f09d23b6c07280ef0886118498782c3057e26743e28a6b05c60d7c1b182750f821db45a2897312d2267c4c7897d036632ba4b9c2bf12e6290c54b832f1a0d25ce03780ef08c2039404d8edb251e048c4c3476d89d23c3c1618a6b06c60d7c17182bf013611f43e1876d12e625ec08e8967138e003c04181c514f6464c6ec81ad131a38cc29d853d099e140432687552006341a53dd1d3045d271e6f18021131a011c5c38a4b1ff2271a535d2d30106378c4c682350ba6183c1c091bb1aee0f5a4c6cdd9035a15b41eb47c394c61f0c53d8123029e26323e1cb0114d61af4091814f0f8529ae1828a6a960329ec091814f060a2a1451d92bd1505298e5318a7b0d7a053c3e18b01131b297c19a898c8f87296c4fa83350f852c0658089d113de4af44f84b018d7a2c045418a530d321ec441d92369603178c57a8a851a6e28ea57ac699252529ee5558a41154629a45508aa713be1a6431285e30b423afa531c4b3024629045518aa713be168494249c79aee16e429e856d045e26860418206933b01bc2748383219e044424e91bd20b126665448831157926365878afd0f262bc24c4ca471476248c52f4987930e290c54b832f1311261e4c38a4914c6260e1958982930f0cd44c38b0115ea2c640a78792930f2afc4c1c6dd02a63a2c3c78e6d213a0b724b9c76d12f625cc4c68999138d25ce4e1899912e6261c4c188011c22409a4ccc6bd13521b740a8826b132f0ca4739476d932e26644c0899d12ea26844d6876d14f526260a78a4115462a843c98aa692e7261c4b9898d135a2622987c06f01ca3c3c74e852524c21f1418482c3035a40da8e9ca4b23a62e1a986c5c10462069a985c4db150d4c061a3863f151a4c2c25f82bf02520d1c0b9850d0e5a14d417b8a69261a08dc194816f23a24c0465b836319614c2e1a3863f151a4c3c54582bf261629a2987c129068e05cc28987550a1a140c42e8f190a6a139c7c684d50ba222f46f1530d825205cc2818f19151e230445e8a3b0c7e02d45468a8b1f1a4c2e80886bd150e4c2678a930790ce208c7e2530580621caa981c31106c94c065348a3b25ff06cc4eb52fd82de275a8e1c08303fd3cde241847d023129fe38f8f3693ab470c4ea85a514fd4bee68d865b1a253e3627381111f191a2e3458276a5e704a43ff817101da055473b4e8b82a6048c19581688fc31b943ab8dfc8f37149483e8e8b0e4115762ae818d06d21f843cd4dbda5e608d46de822aa5e700d42e081ad046214f40418251040d086610c92f2a30b08048c28204a5f3176c102501384d6404a97bc2bd03914bd621c843d0742030a866c223034d086610c8bd3042e433210cc21904362f22979cc6d175e087486652f18b263e8a977c5db04014bb629286e50e414bae07a8112a5d30c947e152e78d7a1ec284ad095058d4b963638754a5c713440b84e618e6a398421352e1825205da96fc22523454b76562845715a138262538e08a13f17741014d2da13e0b1a4d6c4471a59268e4d689a2a1a3137c8684fc7868a3f1a211c46b08453fae26c8feaa28f13a48a3412f82aa04ba8e7c5dd239d3cd626f8f349d473ecc751506d889e198a2e4c5c50b913eae00e906c8ef714947d541f5888a1dea0c7c18f03e93dc67b88752a5b719fc2058678a5b30f942ef52d78c0a119420952d587360f42969c2310b8208aa05cc39f01714b4634f9276a59f401c8ed87288d6315bc35852cd86de0dac20a52cb8906120413c4fc98c8e3f228c6c3e323193f1e3ad8fc6a593179437d52c78d36000a961c58b0d951bfe23086fe8b5f16bc96152c589820aea549c32f15254b0e2d48556a56317a4201529587ce022a946c60508260f948e782309f6711fc7d952758422332292cc6e50eae1d3431b86310a6611f42738efd09aa004c1d2465f8b3e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d41a68177242a478c058882d0a263c6432a922d14c605bc1608a77030a24ca916d13f1bbd48561a6813502ee29c40578905030e48528f1c34d026a05dc4828a7123c6485653b930123eb060c49951e3830e24128ebc82d0a263d8a8e9c0af228146f679384d4a3770e5c1ef92a0a2eb01b4072444d872e11342124f2d8c4e3cb28a7c6df0e65024e1ef80929e0b1a5c35c8f04a02f1484183901689170414245514b90163ad47c25149815e1f046c680e4a08b146c95b4f71a08a3dc289dc51f012248ca894c5250a2939ee2938e7a9d0f3a1c0b1502f825240ba87ec5d707dd25ae288850308ce0dfc20749638662189c36f873686770cec197833112d50cee4b1833b13cd43c62b6922ca1cb15dc8ef50cd8d721cd2859c1c721da4852854c5670c1d424e291837d0819400e1a780c10eaa143c289844109a205e2800c6b91e5d3fc628c86971ce93fb63ad92209f6302d41288f189e5f1a7474a4ea79b92174c8544ad9889e3a9a009c0130032031a566c4811bbd29e60948170948b027494149938dba1a6417d826b0d7a25dc2778d491d1221842548f2e92ef1af416e8e73245e1f2a4bac69f17590c6618c897713260c5c4ba4977862a0c744bb40d799fe340c32b8d0081a7035c0698b7e863f14cc7d8431986320c7a1e0c21518b10b461688ad9159a1a7c53c4045878201141d24a3f970a036c5d34979948a25e41958a3e947b0b5411c829914793f46299873b22e93ee62c283bb0b793ebe05890d29df31a5c78a8ef91cfd3d060ab81709def1b948594ebf92f6392e0bd89309c4f016c03781431f4537b60ef90f0856b474415a8dec9bdf148418392c89b7b0e5c7dc4da786860d923e4c33105ea1f247db464b8b0643943254d978dbe0cb46b8c26b229e381265bc15105e643e25b9cb7323a232da17ac6dd05ea43e269cc6dd05ee054416e4c7786be0d8c6834c759bfa305e289882c884f206c40284ab084d013602681c890db1b7443686f8975b1b7413582f123e92dc612e867e85db0bb48404b199f5e1d52580cd8d255929ee09a817294d70cc495f4a63a5ca1b1c86e82ba938f0ba495d408b87da177c289808a909f082430947a789820ad43d244118c0a10423d2c84f0396012c26a479d8eea02623bbc77702fe05f44854777a1fa26c2144c28902b605745e442899752057c614427f84fe0a243bb828b04fa30da146c15b02ba2ec213fc79d04fe32141438c7484ff09fc1468c768f3b305c60c828118391dde1448c33050a3102144c28f05120a0c698420b801e001c03a40a19766082c10e8213175901fe03f8def01421ddc3d240018f3a1e9c0dc800103e5267e2b585ba80c313a46f1802100c20f4a4ccc3470c7d2636058846325e5260e09580a902e125ce03784e90a460df43b4846724c20f4c0878f411bc520c61af82c68fcf23e40c3893e8d0724140c38a7686f7121c341837a8f871b947a2874c8f1f0a9c13a476d83a232a237ac9091c962412377c6ef0dea307c13f8c788deb0a2413e8c388ddf321c62182831a6516462b486aa8997001c58044c9800a004408c9146877f111c6cb41a585de34ca0a9d129102900ee161913b057e271c03780e50136069418484c9099601bc947876d057e3b6c072809b01de11840d289c7058644ec18484c902a613a429483bf00760d94386823523263fdc6ec8577006a151c4cf814a807701bc16182bf1db603940d28591251e1db404d80ef08c2271c89d83090992054c6de8359007609441184591861213a4372863f0eb242cc1a28dbd168a3adc377415394d2262c5428a8315122a1c53881230a5e1f0c1ef84770a2e054c195878f0f26206c51d86df22e62a3a294c2751c6203e40a543bf938e0b0c89d81a50612132403780ef08c2110c072809b1db60afc3b6928f0a52164401d80ff1b7a18fc37a91c9077e1f9c5518aa1154e452c55647e7824620c44cc87e715851bd64cd89c1137226f44e286bf1fe100ee0d2830900de039415f82c309d2451c01d81c5163209346ec822a807701bc274814b024e047475b914705860afc0728591138e44ec0d28309099203bc76d876d251e1bbc1e186f5045600ec7e046f581de118422180e5013606642e090c7000e4a941308313068a1bd44c189730fce2664586497395522a544b98aa493072c2c58a8ac312e70bbc3dd47e78d7e3f4455b914915711bd64cd89c1135239244e246ef87ae37645c3459189d242dc1bb8b871bb2170482c90928a530c24535872306c216444cd89a9138a0cb429444c980de039476c8129207a13222c8d1c90a5333848eb8d04877f2bec586909d162a188469c41a580de03bc23080e501363b6c161913b057e271c3b6928f09d21ab41df8ed9228e3adc0a5916b1f1214a4266812704ea132c2c88dd9131a069482c8007133e165c0ac92a50a8a151c2c183ef0a2a1bbc1a2875306c61bd44e08b1315522a2c7138abe8deb48fc36788510f1a30bc4b986f50f8729a47458a708deb33ec13f8cea8b2316445c381cb038a09348dd822e8b230f0c69b803b1f8208ba265c9670fce27da1dfc06f01ca3b6c161913b057e271c3b6928f09d203fc0a083bf015240f405184cb09920d7c1b187c11e2200d4286859114f627cc4ef89ef13ee3fb44eb45918d5a089c10386510a7a15142dc8b8713ea27dc91f8d708993) (ReplayFast.packedGroup 6 0x23646988d106d623bc04688d50d2a046c23488f30dba0bac0a884111166105c43087c70d3622e418b82e68d3711a408d88f305d6105c2a7801b06d61044102869a882f148436e836b06de3c5437d86970bc2105c46f469b90c238647a388f702fe18e4450834f015e0992208c46908211a565b988d08b37148c89a408d91ae23445b988ef09be023445385a502fe22842cd8f850c361a5476988f68d2b475c162459b91de169422284df072e200c40288231dbe21dc7648ec307623d1c464805706e623dc78187e1112644d446f409588fe0db4273831e811b23bc0bf88a1088a0f7c1cb854f0036152400a82e902a20614449806d0252023404a880110e63e142108f470c36026c47b91d702ee0d3c10388b9039a406a04ac7830fea44aa046c185112604a4036853507be137c43e839706ce056c04a808d01ca4a840578801100622e47368dad1046391c18b8feb11be139c16091711182232435a8ef11cb2360436a86950d361b8c09281210b3544ae28f844502c6369407f83730296139c46f501b888a0f7c1cb8f8520361082845c4650c0a424a836c6972611406e1228243192d3d4e0828ef89ddb1b947d94ecb8df238447764d718b3e41b265ac13502ed32be6da88a0994744c445040a1a256028250bca1718cd326e17b90269933144c3904b73830e221a0f3c1e726092d1e285850709a9288e27d84fd1ff1286e03480ee942f2f2c1068cbe942b140c80d4a0f94c20c5c5614a03a0de1caa4ffc5251ca238cc1b585569397149471948ad8d8e1d9240bc1e323251fa679286971ea512de52088ad14c10ece1cb847706e6205c25b87e9100a0eca457c33f06860d1c1898a611482291c6b88a3a915b24c47e98a3a8f7f4c5414847798a6a02bc820903d0ef214340ab84c109a61e942a2858f040a09923bcc0af2082097c13381571d950a6e14d829705910b4e0588e3d0a2205d214dc2d31db64cbc4e48129207a28040d98a1b0d7a0b4c14b85350f7e22bc4568a03142a26347c184df142e214442d852b072e1ef44e5829b1fce28743ad834720722dca14dc8ad052e0c4c4ff829b250a28743bc875b168d272e4568297053a0c4c4ff8f19250a287413a875b195d1efe4e581b30652283c13587be941f281426f8a6b141e1d6c1a3930125251efe14e87bf1cda34e250dca1b0652054484549cb8b4a288a169c9c9025240f49978a0103661bc43ff81ff052e4ccc4e58ed91c6232646578c9b062232d4169830514053266094903d14021ffc0ff836106c6286464c8cac939716f44e58ca2a66704a481e829722072d1488180e4a65f04a481e8a3113324cbc51953318a4e3652997c9ff1432282c6b8c1510dbe0bbc6b8532d9dd23d72995c1710a2238f2994c877100a3e12831c59f10dd3d361cb844b0c42418c7a653278206146c7975001821a40026b1c3311ac5400628d9000a64b144420652e1869a04d40b985131d1948761a780af25c13dae36d86b9088e0f7c7b08621243a3daa991c09102c54c8631091451e99207e40f9026a63f21848135145a28a487690e8872a63b136c34b9242a6371a6436851bb8d7e1cd21d9c3b300a246ea98cd06f20094bc635192f097d70dcc5f550538906414a98bc69d1a7d366e2938d9aa5e714649794833823e20ca98ac7b50f7d4c4e3de8d8293ff0cdc19689fe9a7f3ab4177810d1a7d4c463608276a61f18ac2ef4dc380ae370a979c4d9091932c62338412993306cc1948c9905a632c2656c1b319594b2615790ec871b00dc1c652bf88163ea295ec145109a0f5a95dc3471f8e38bc2898f68a117286c36e8a0d21160bc4738ce7105394ade0a3814109a94a960e390ed0d8a394a949c17702ea134c2899030a50b071c5a281c50a92001482a528389ce14d4094902f1f1a47c405a4cad865232b2936c7cb1c8e0a727d9c01b003e05647d9523388be3e3a8f1c6bd1c4943e60be8910a1e7151c2dd4e25821a3892842d08310721c8a41ec4e51c6638e41c1883c91ff060c47f4e258a3642123cec3151c4913c629286e509e1169e2738e32831b15fc1d680270abe15740c685e70b4d1e5e29190708acb00cc7d44479816a211a136c6bd0d2a09b423c4379905e1e72173c2e721f1062e2b283790f2e062a43dd1e3151e29c48798331147621ec49991d3209d43ce43d893321e6413a43dc87b057e29da879d1d3147643cc54491e3151e29c47ae8877100a04d443d8a77067e05dc04d8e210dbe22f44608faf0f8248cc5428a7d135a25ac5415233813602c4542844b072e3cb243dc35b0d0643cc54491e3151e29c418d91d3147621ec7ae514ba2963faa879d0f3062629c48f18a8f067e29dc5458f4710f721ec3ee82e906b943ce09a817721e602bc48286830306485615f8932a1e704d40b98513029a387c0bb91e3151e29c445e88c11476485453b82bf1266060c48287c101622a1454583310dbe1ae44b188731cda36b47088cb71416411c54685211cfa3c54543869320e20bdc37d82df0bc243ca838c03920e1411e3ae8309208d48568f18a8f14e20cc409a81730a22053470f81770dbe14b445e88c106b60ba40c2868312661f040588f8d150a2a1c54584770a363fc47a38a8d10e6206c1ef87ef1505478e538834d105a144c6fe92151476478c54487e10eb62a341868a7705d648be18b8ceea3c7)) (q (ReplayFast.packedGroup 6 0x171c11e90e30f4607ca609c6c31bc91f9e3f3893f0306242a3f3c1850fcd25e68b38bcc8f4f134c3d3407f848601fa2aec31912f1009e013855c86f70a1c1bd451d8446359a070c0e11825024e28e80929437119c50d50458dda4c3a81dc75b2575062e1a39292805b00b40c5448b89ba122a0c7c215031d20ae112882a84b30964964501b854e09da801c4dd20893fd60ef91108b231a1c2c841bf826e06fa7d6c34b23813dc685a8052902f00c440b4f6b811248d27b0c089213d2e4e5c980529eb309346ee854521b53d4e195926a8daf137c36b44978a4a125a763ce811d8d3d3629592069e431d5c8bf4f03888e4532780c1e922dd1dee273877a8a2f147495843fd8a2e0ff20c7c5c5031d3a4626d8e909ddb149c9014ab180e2415a0dfc063037d0c9e1938ab08d4700d4089404b9fea073402586a29dbf04a486787c084b7096c86e4ed381f635ca6d7c27b1b5d3b0e0c189169d4b244c0c189529cfb47d44824c9585060a1c64a4c918a463242650cfad1a4d074e6508c6903a63432714c0af2385381e2e98df49b6b0654003801b010641526b7cf191bbd359e3b581a70a7a001c1024ca3a38607fc0ab817498d7060c4864c4fa2c619e2049c449012501ae274806b0295304e06d8bce976b099c0ff4b7991fa060c495437f882611cc1bf841496db073c1644b6784aa313a58cc35f1e31235e1b18c3102b62f62469c0af04cd22d61b18bb490fb2d5c88989b08fe314fc78047e98c8e400a35bc34f0c8e03047b890030e722c6230fc64702520d3c060900302f2133c790461d8dca1d5c3a8459b8fd223ca1f0cb8707c113e60b3877680a7014c466447f900621d47a6441ba3e6044c24f43e1843227221bac36b001a007c08991f309390d9e31383250e69046e33586691a2504562d18ec280a7014c47741018a66328a046c6df1eb1014e08a808d11ae14ac4738151023613e447986dd0a420bdc45a88f716ce187c30e862511720d142cd88df08ee136c34b8ef91e2a0404085886110d6219c40e87f11026208c1f0841b0912014c77888c880a7136c43e836708fe0db418f82c109d2229c85f88d31d861b341ba80530d6d166e47988e70a9e150404a859b226a232446a860f0a060b9c2f18f1116da0cac4504b6789f223cc17b85210dba046c0a8811511ce235c2958b6711be166c46a8447240e4c7a5b3c4f911e61b7426d87e3118122d6479852b1ec23dac43988d51c22166c37c87e98d2e237a27cc11b022a239c04688d706d61fa447b84f90dbe3d6446f887509ce14944118e3311821a4c61a923711920b0445347e991ce235c2a7801b0a9200543ac899922e6228432688b9019a189404f8c1289f3045447388d711ee1b7c7ac88731b5a22d208dc11511ce023446b889309f2046c47b86df0d723d6443a87e918d6237c99388c08fd3208c27190bf0da913e646b808d022a13e444988f30dba0bdc7a988df0a4644b4479836b06de103c290844308ce42fc46984e306d60dbc20a85e10df621ac43387f110463b0c23d805711920af445344f9912605442a788e70a8223541ef84470a3e13e447b811b11e6183c17b85e305ce2de41b18b6689f314ac36f9320823726648974115811a235c29587e9112605440bd81831142221c08a88d507be147c08d899911ee1b7c35c8d6f1ace237c23b84f91c1622d675688c08237147c1ef8151112614ac47986dd0236237c23b919b1cf9046e479889302f622846da88f71ea2230208ac36b06de046c234841111e622d436e8521022a148c7148db5081a23dc2f08f251c0e1bea08ac8f3112600342a9801f0a82045446f86a90d2e04146174db586d6154c2a08db49c530dac2a985411ade23dc6dac75b206640e48904d6f865a0cc446491d31171359e5b98c6b0982234c81e81f5117122d617b82f31169328e4cc8eec98d713945b9c52506d6003400f811309312a66094903c8fd3023454c88d716e61fa44508db513391fa615f8129207a22e446487e90eb626641a39033226a4a4c46f877326011fa646483290d7a04a429a913711a60dac47b91f10dbe258c0fa84e710e6235446f8e6d023610443f48cb714612dce15f808c9533328c0468a99025214d400685490a82005416182bf035a47c40e584e9029216ec5b94a99803600543ad8a9896f70d1c7884b73970e229a54cc3472576031c949481fa01a48ea34ad3071c51023604688d10d2a448c89b8b728d2b2344046869511de235c4738151103e237c89c844308ce23541ef851f16f6448c174806f2266165c0bf8a991142487445c4b7b91ce234447788d70a56153c2a4864911ee1d9436f8f470c4221cc5bd881a903f054429584770a36207c47b86df1e8e06144398893103631ac1ef88d4903f207c2749122903f0614449912511921dcc460469b830e244220bc4e9063d02364778417103e14941b58d6709ce38cc349849901fe234404691ef217e230434d80950d9e23246b6c8530f6a35fa6b3d12311a1207e04688e7011a207c47790b908da47bc1b588d30b3e359c75288de903f105c29388d1011a47bc46b82e9217e42e4473869b0a661b947d98187030a221c4498129153222e41a7903a8d37153c2a488e711ae23dc32487650c4235b220bc08d0ece23bc47988c123de1a648f990bf1add0bae08f928085cf1b7429583df103d) (ReplayFast.packedGroup 6 0x47440a28b8680fb2aa434c88c3118e2314372851316f6267417b86d90b2e29d44ef872b033a066c0cf807d190a2a9203ec69905ee054429084771d5a34fc712817d10162054705826f0d76368c3c5886702c61bf403e85c307e60de2642c6eb0dca142c280853309ce448c8988e4102823fe2395c5010dca1bac2898b7b133a231453a872b15521d6c37687bb154a139c8988e630d56388c642835f0ea51cae554819922f21cac3dd907115493b067608f149e970bdc0a8826b06560b7492587ca8e7b047437c802d0e7a3d2c280851316f61bac37286d9057e09dc8f7912301fe0bdc0a891f7213a2aa44e0832b02fa0b7448a87cf0f2a3a2c04d814501c947de29086991d0a219c3db8823246e47dc7ec899aa3ef248c8fac2c313bd47be35691c10d3e043477c91e785ee054484e8aa9138234c4195817d06220b7448a803b0f962b8c70592f2a3832c1c8f389bc9e97144c5bd82bf1e0d1cf6016851316f6262c39e817d12091cf6016851316f6262c37c873d065647ba39ec02d1e96144c5bd898b0e761cf408e86f905ee054429086d9238247be15f8a68a3832a2c54486bd2382282c73c88610f8e0bd47a98a3aa3832a2c544803b14fa167c0b7836324a13d2e39e811d0df200b42898b7b05ee1b9415f898b14d20cac5458d4f062205f4482803b02de27542de8d608e7b047437c802d0e7a0d14544851316f60bdc37686e5131605f44828f4b151600ec53e859f02de0d7c2de8d569e970c445058201214e335a783cb0d154e248c4df4ccb8bc62b4217dc82d212900b617d802d0a26332c14b82c6999721f44168a9a8e8f001c7a542fb85f6140437286eb224637842738f07061a047437c802d23620bdc37685130a1614cc094882d1e221d243a3834f00962a6c526826b1a5e332c65542fb8dca0c3408e86f905ee00b428982d10d5a0bec8d8c77715a6059c4d842fb85f63c42783c02d14ed260e09489831e0d39761358a9a8df300b455786f91cba2af28cdc17b1351397608e8a711cba04ec0bd89a922de45fe1a3875b0dd61bb437285130a0220b482090391e32062c1b28d2d20b6268418891f70d5545be0c189089cbb2afc49e8699060a1484289850f0db214045bd89a90a5e053c8b78abb08ee0434756880b102a382c40e878b10ce05f40b186fd12120fcc2f08e5d156d45be2898b7b1352053c46688cb09ce0afc54a812302fa24248a68a47066a45bc0b487911c8e4b9c8b3516f8a1e026c04f918f157145363ad86ed0a020d1431c8d491891030e1b680531726030c31b84408df300b45578a71023a148436c8305229a2afc34c86f910ce208c91b9167858627928a6c3050a42144c36c8abf0d321be44338823227224f46be8a95105a26a289cc17b1279384e41d92e6905f09ac70944ef85e2138c08f826b0d7a0ca474484ef1ce500064178000a26b04ec84a513383d60b22895c82d123937ee289850102e63c64260905a9a934a24899411d8a2604746a48b7b1bf5352608e86e5005a35248958ad4a26719e4898c56b0ad238ca896c5ff0cf1047608e912d0dca44be0bd89c2823b0474289882d058d04766a4912d0dca144c36c834715822c4c1778151225e4104416817314be2aac08e832904d61af4739512f8dca3b0a896c6e512ad44ae37286d9057e2b044e18b1315560bbc81f4dfb805a1b9456a47458e8a1bac372850f0a0214cc6f8912b25120e046fd8414870314ec285850120b638cc00880f307023e8a895c5010dca3eac1ba87450dd61aac720905b0b1a03cc5a34d498dca2a32016c6e5005a2a34895802d05fe1b941ad830d1a92144c788873d19f944ae3f28513105a00b46a4c17f1315012e2c9804a9a53277c13589e485f71cf46ad402d8dca0d6c1868d29005a44ac3758513105a09dc17d86ed0db235243f28f110e920d3c52e8abf1552427472c8d2f199649b26a4c5210db21a646a4886710461b3c2cb8185030e1a64289882d05f60d6c896893d132624da896c6eb0a2620b413b86e50a163c4439e8747069e356c69982c50d5a3e6c8bc86f500da07ac273804aa25700b469482fb0db214843ce8e991a911f763ee835c8f3b05fc4e0402d8a261e74416802d06b621f2016c17f0059448e2738df0805b144c3ce882d1a520bec1ad802d0d322702016c6e5061a33ec372830d0dd6140435686ab22f215d42b4856f090a139c6f8814500593a1e29081511d0e3c52016ccf5171a319467883ad03ae0864016479d862634a417d86e506b60c34375851304ee05fc891879d0fca3c444cd5123a24605fc4d4512386260d6c289912182e604a41634d2982fe34a437289c2856b0b0415a4d299a521b945604d298dd6144c41682770dca0be41ad830d1a5209ac5554d298a2620b43728aab0dda1b9436c83151cb234a43e58749069e391c697829d14be332e122823d180e268466551138f8e1f52811c135015e05e2566c48315991f7e81187df1439444612891c292bb274c19c895c96d305845b450e38356001c27550dd83ca1caa86dc033255d009e1d68026a173120423e86aea16b1734326509f897246c2109d09f216a2ef41098bc8a16b087410a8cbca13f2f4c662821119ed39ae6ea90e51c65030e00a801b0185136626c8e6aa0af14c426184330a290d461a8921b06ad37960088017018517b62f685f08f47))) (q (q (ReplayFast.packedGroup 6 0x76c7528bb30bc60dfc635892c91873da43a9488b805a041c1a2873b06ca222c5b381070dd60a7c0298e2b0dca0c44461802d020e0d1403e86eb0dca37ec8bc856f045d230e03e8513105a34b2445c1070a2600b41a281748b5f14844a6894f1d0a219c41192370bd624a2277c6eb0dda38ac624429f917a01f4447811d0df200b403e92b5020e0d140ca8543032e1bac37281030d5616bc34c88ea820f01f4277811705f600b437c811d020e0a7c0bd888b126a248c4a7488b821a222c77c89389117043434f86d91e950a7e0bd83410dca24c44a5832f0d5a0a7a083c07d0a26222c083882d1249041e17d888b09de047437c82f70a26041c41689bc820f1b6426e8106911701f469684ef80fa222c277892509de0bec04f807d005a047437c85211186254c4aa86991d0a219c4119237057a24aa461c4ef05f601f408e86f9126e248c4aa44ef823a1be401682fb09de05ec445809f112f0af43a244ef91160bec37c811d0db205ec4cd897b09de2702445c02d068e01f437586e5182e144c28081731e3237ec26081331f361aac8bc85691be207340898d8d22650bee445807d0a260bea445c07d0e571cac4c540c39cb6030c4c04791865225ea0c0cea503021cf47f14745938226fc4b3873d8d3211be2d08ec0883705ec4df426f8536284204fc07d005a1bac37285130a021d6c04f834704de305c81c817302ea134c09987530c6e45fc06387471be234b2137c02d00fa3fb41378d2c87e7064c0ca826084df00b43ad809f1c5e12fc28986b700a601f437285011f56453204fc09f00fa34b4137809f00fa1be408e86eb0dca0fcc84a866702f6266c333810304ee0bdc1358c3312de27043a3869925f234c435591790ade2eca1f9c07d013e1404372841b212a00b404f875b00fa1be41f9811c84df027c016875b00fa1be408e86e50a020c44137841b08de0fce333817b1336040c17b81510dda1b64135811f1382227434c86bd052639cc3da83130652214c4bd90c10c72165c1f94667924a247449189368837007c006836b083511be03e809f212909be04f807d1a590726135826e81870cac1978a36813f00b43ad807d023a1bac37285010d8e0d0404f8543256a4a8c2608fab0d56030c461889c8187222c0bd8896813f00b41a086eb013e1d6c28086e5098211bc6f886ad0262377c03e86f901860d941888223039217fe2d7815b17be2fb416a8bc48b5f312c61282d5186d072691f891c818700b41a0875b06ca00b41a086eb013e04dc7f6875b18a218c428780c30a021b942608e2308de37c439e81c906221bb403e84d10262377c2ff85af0cce47e41178007134201e407286bb895e1aea2ffc6ad0e8a2e1c3c8827f062217fc11789a101ca2de23c8c95f02f6249a3a2c745000e47e4981474580ea01e4924846b24491cf62f5802c88df00b47f6875b18a218dc04f86eb0a1e030c71186c70982140403e8117226204c4089802f0a660e042ba90590e8a04dc9448747019a039423745c3800a3d7a04fc6eb005a1d6c628850f1fda030c71185c300fa1be404f832f1c9512be0bd84ae813f1b94375802d0eb6314431b850f1fda030c71185c30e7a1e4430d807d02f6246c04f8f9108d212be0be88f8813f04740bd852f00fa1be40a885210db2252449889411286027c222905107be36f42578800923700b41a0807d023a144c68288c78d3244aa3c8c02d0eb631443188fed06821b1c03e811d0dd61b9428085330f22045c35688c382f6252c34f810d18a91e468e684e51be2378497b82ba8e7b01f4395c17b1265170e4c5802d0eb6314431b86311fda0d0403e811d0df21b942e186990d760af41b283110bfe1cac48d8ec10b2e169492489208e5700b415e83410d8e01f408e86eb0dda1b942808533020625ec4b3872b0e7a0aec6cc8de10022005c0048df1040e033427289b700f2370a39ec96712f637740e49105001e47341038dc3136d1cae34c81170d5a30ba35dc925030623ea2e1c07d0a2644aa1f9d12d18910de60868d6a84df0ca40d98e70833b1814209407d8a0200b403e88c10a262dec4c588bd0e7a1d6c08e86f905ee1bac37686e50db22a2c0ce83451fda18e47e58a69189212fc35a832b1a921ab48088d4d062217fc33c85af14ea29f44eb90d11ea621420cec07d005a2a2c2898b7b13161cf437c850f14760afc534817d120a067474587911c8e4b9c97e419d8136027c8c78a8480fb00b4280851316f61be408e86eb0dca01f407f810d22460afc8e0407d8e7a00b437c811d00fa144c5bd89c1033a067e15f899a833b1a642898b7b113a228436c8773137a3f6427387b30f8e3964194914d12f501f639e802d0a262dec08e86f905ee1b9428786d900fa0a5c81f832b02fa39643e787951d16026c0ce84e7133a23ac48a918f229a2bec04f8a5c833b1be408e807d0dd60a5c13b86d905ee40fc016851316f61b9435691c10d3e479a03ec02d057e00b439e875b023a1be417b86d915521a6403e819f04de2a940ce829484df1a6417b81510a4211dc756817d1016205470589071b461e2c43381630dfa17841f9868108d22a820cec5010dca144c5bd899d0dd6448c0ce91f4833f0bdc29087b30f6e3ad443386fd02fa17844838edb0d0219e454f846308d2186c5518f85154106760e784e7118a142c2998199229a) (ReplayFast.packedGroup 6 0x100c3fe878b20fe03fc53e806f228e498471c8f0f02961c2438d835f099a18fc4f38a3b254e43dc01049e7846e225c8ec49e188a20e9c2f380970a3e19541ef84030fe61ff475a878b1e7e41fc04d80ff0e5611b454384e71602039a4eec51b08ee29c40a88a850a562a0c22380970bce0f7c20187f3103a1b7c4e9c35f0c7e2a3a4e7c67d0cf211ac8b1499186be18fa197c32f0662264243dc35f139e21ec73e91d32129273e5388309139e328c4948a3a939f2664547487b86be21ea4e6c151129d26960ff91c312db021c0b8487b918222f443d494f8dbe07bc1988ea91f6d21ee0948173029a140c0bb8f19133229c4171894f10f62a3c5458a3b14d240f405a92831c0a2414543887310ea023c28d87831046058c07f82c300d6275c7c18a7c929f04a4538899910ba0c2411b81ff03de0d8c15f8cdb203e253c536494d852e2534196833912d925364a68a1c930314947629319139525c6292849e83bb00c40ee81a692bf2ea410a8c2c878331cc664820d17b1083e26e820f04360f02107cbaf041e2ef24aec94f14720cb451b494f86620cdc53349399272319a4a6c971142609ac84d49399a02083c65f4935800e425a445cacd111524b629e853f1e260812494c1ef066232fa493c56d0edd225e6e4820103fe4054043889692430ccc683491b8062069a463c27704ea153400b8204918713ec2838720912f11f428a488b9da61452436c74725d6409237cc56d0b711a268eb825b02ed082e02080c9018e055c788820a8bf7148c29a815707ce1be428a860d0bf61a22432c5271e351dfe3bf89668f4f0544436433b8676439a3d1c7a3139a273c19689d28f471e8c198832913c11e8e4ee833713cd1dfe0be88fc8b97172c4ae89cc8ee3183429392108e8b027479647398dfa04a41a3817716f605540a6850313be27944fb89d7114e229429081290d321dcc5d689f306523e3405a89d08dfb259c37881650df727dc4eb89df13f246a44b346f98a463e5a376c5e326351ade0348c3a8d5702c4075468587c63b8a2d7c8af1e2115ee0cd855d98b2318c5d7821509ba1c6c638905b050e045c60a44dd98da33141068bd284ff157c13f877f0be1124617c82e914e50e0669489d686ff36448e54319863215741bf8329066a26921bfca9313290bee0c2895485ab474491d42cf9e8a05e214fc525242509fe2af802b06d1074604180c6823b14ec883409f83aa08f404f410780f6074410687a281ef149c209409f804a1dc203ec527081d01162b982290edd00b6289811d0df200b404f810705f6011435b829f00fa05ec44b827e80fb047437c807d013e041c17d80450a261adc14f8647005a0bdc33382bd01ee3234167429f820e011428986b700fa2472022c2fb00fa1be408e837f008a199c48e827f8a42138c0bd8f67133501161bf82fb005a027c03e86f9023a1bac37285130db2140415e804504fe0b5489586990e720a7a16ac5010dca1bac03e802d057a01141bf82fb013e1be408e85131be2139489582cf8d321ce44a089530b3e3b0214fc7e30b5d09fe26b8df103031a147fe84dd12a903de4a1895315ea24aa022c07d022e1bac6f080ff01ee1b1c02982fb053e00b40838345013e04742898045098213942488493057616f40e18e410af6066446382fb023a1be417b8521052a1edc4338fce808b01f408b86eb1bc21b1c029829f005a041c1a286ed0dca1404299827f070245e408e86f9005a01f404f8107068a0dfc3758de10a02045c37286ed053e014c363827f226214cc1c085750a7603dc17d850b03021e9c978804509a901d64df817b12a5011628086e50dda1bac03e8107005a0d1414f80530d8e378413f8533022e0e042ba853b1f5a03dc287841505aa36340228075059e093407542d58a1e140407b86e50dda1bac03e8107005a0d1414f80530d8e378413f8533022e0e042ba84152262027c7bd82cf049a0392167c6eb1bc200b40838345013e047437c86e5045e0c4416780a1052728a42f18a2c83031d1c02982bb10ca00bc82c850f0a02105423680ef030109fe08b85570d56070c82d80f3057503de363805305f60a7c0168107068a01f437586ed0dca140482f80f70526155c7158c4903860aec13082bd06c6130409890c304fe416c08b4293820e03dc7d686e50dd6417c2f086c706fe0bec0168345013e01f408e86f905ee148428986d90a660af437d80ff022e0e0426084e50576317c89581810d3203bc07286fd08da0934433860b0f6e0c441498d4d05aa335237dc02d057a178428086fa81ef17841bf8053053e041c01686eb0a02378415e80f71c561bee8d682fb00fa047437c82f70a42144c36c912b0d321bf443588130e8903de01681071b3203e415e86eb1bc21b9482f85e10d8e0dfc029829f013e01f408e86f905ee148437686d90a16140429986fb10d6204c3a280f7235a127c25e85571f7245ea3a2c2fb005a027c03e86f9023a144c89586991d5a16bc39cc17b0e890dfe289837f105a1b94375905f005a041c1a2807d1bf634b21bfc88b0a26041c01683451186305c2898107005a014c14f834500fa14040b98f1902ea130405a837f06c634b4837823486ff041c289802d068a05d4029829f1e3202d439c86eb182e09dc4459041013e01f408e86f905ee1b9428785010622407413082cf0592)) (q (ReplayFast.packedGroup 6 0x75c50b833b03362efc5fe41d78eba0d940618265142e0cec0cd8c6f048e2ff2052c75d06ca1c2c38d801d06120af431781d7014a07745a78faf0152028c055c053019a22c442540a5814a02cc055826100a6064c0e182731db907763ae836506120af4841862f0c02075c061871b0e3e0b8c74082410ce603bc0208079219207741e7819b1396228c78c8faf0146014c01081970ab909063ae83650186075c18482bd21061c2c38f801d0c5e3a0433f846301c6014c0ee8b8703260aa402387c1019a005c6df857a83af1d741b28309057a420c00e862f0c6615440e185890cfe038c3e789c914022e8c5cb824103ae346a120cc93048231823e7c36506120af48418e81018642c40ee45518c6600243ae836506120af438d871f003a18bc171826110f6130409a905b0aa22d3c48e80c303361332319c00d001617f43ae83650e161c6c00e82bd1dba1b0c34882a90c66038c03485bb0cfd18ce00e875d06ca0c2415e862f04c2420c2a8863314022e5c3b6c76d18e518ce85880c28aa30d9418482bd1d02272406181dd93a227243f989e4803b1d741b281dd003a18ec31a80a50156014c319871b0e1619ac2a892b51dba03bc01782728aa31f3c3ae8365057a154400e863503ba029431d80530c66180487e866b0bfa1c2c38d871f0156030c17188571146066c86f88b304e63b7444a817b111109ce2aa86c304e60082459c00b00123b740ac848114fd228e266891c90af38e44b880ef09ca43fa319c7cf0eba0d942a880c306120af431782e3041e06647628839255224744b884cd8f760ece4de82b782f6252a053c285050e307a00ec7cf0aa207743ae82bd06ca0c2474084cd08c6029c00e82b703521a0200ec6330a621c7c38d870b0c0217f47d9801d02b23d142628acd0766131c951401d803a215c361827384e61a42266ce810eba0af42a887cf1146077412d83650612194c29d85830ed63e1c15b871f0e16133443d8011002e0332266c4c7099a04dc7a280810199228e3ae8365061214f42fa876b056d1f3e2a8875d057a077412d8365061218bc74085351e32388470f813523a63ebc286887b0ca636bc7289015057612fc3e745518eba0af40ee825b06ca0c2474089c9169e3c647108e1f026a474c7d788b30a26457c2a88e510ca621ee2a386c9159d15468e981351c3e3c646b982bb097e1b24329853d0aa240543e086b71b1a16ec5c341dd8eba0d9418482bd1d02434c0ee881110f6225e5a782b78eba0d9418482b7018521ee33580ea856f18bc15b4811834e00c407242b7927242c419d41dd8eba0d9418482bd0c5e097c31d863503260aa415b805307661d741b2830921a62d3c3ae836506120af4317825f041e077407243b38e361c2c1d9462f8ffa1fdc075804308d6001c27582050c5e313a3fec08316ce13ac4e7820480871fdc07580e508d601e40078043040a18bc13347f783fe470c07580e5001e001c23580788fe707bc65f8331232225644fd89c50206066c78c89ab0d4630823e7c5250612260482d871b041d1f36231843a8e6f44e44d444f582f6271226cc10d1d5a36a445143b38d223b72061c36305c629c44e986df0186136427a833315161ae41d98a3b214e32dc3e68e6d0f5621cc39b89630c362a14231867d0bc218045418097043d0ece4e984f5018613641b1887b15161ae453883330e56054436f830905c605bc1af82bf14d2048c1d987f3035224e40f682df0f961f3c7368e470f2a21cc1528e8b0e6e06c404d91a0876713d406184d910f61cac15f8a6902460d7c4e9836315161ae453883330a5a1c6c385860107662a0c75c809714fa1dec543838b17d50ece541872b08d6118c53e877b150a137c1d98a868fe73e1c54192490d0219e453e84630c362a14994873689eb21ec4c544d990f6428a061ca8914e2274c18480c3046e0d7c26c40c3818628ea26ec1831231054e086851b02a63ab226cc3311252188c8528d02865f02d482a41fd89ce2602061c36314e221ec4c59173151e0ccc39590a30612030c2938525150e2774202832e818721ec85180c30e5607f4201c06f251d10060a580ff02c507f64c88a7d14e221ec4c58a8f23ca2a2a061c87b14e20c24201872b150607f454380c3147645cc547840513160ccc197ca83150e179c53e8451012e204434984010fe61f1c1b98a8f0dbe02cc0a882e305be07b419784d906be357226ccec509b910162308eb8880311441b98400865f2a3c2968a8708ee2a0c28f881d07ba3d0c53e838b08a20dcc20087f71c163fac07f8ca08187179c04b851f14e2054443d830905c608dc0f7821f0f521eb43e387890ff6204c83f80c309b21c848d2832f05be13d42028487198d0cbe189863f065d136636c86e5065e32da061c51f10f61cac53883090d261c6c26c8a7d057e1bfc06181ff06be33620fec87b1506179c04b872b0a6229c40a8830905c6139c0fe8a3b03de087c3d6878920fe03fc71c87090e36225c5e141fd89ce179c04b851f14e2054443d82e3016607f471c89cb01fe0dc483f87870ff2101420083dd08a23d0c53e41fd81660c24273898108fa14c4384871b1f661ff408784dd01ca06541bf81fd1ced1ff627387fd00de2c023fec0b301c9100e541887b13ba1cac54384e7150a014c32a8a7102a20c24171851f012e179c22383df13c2) (q (ReplayFast.packedGroup 6 0x440c4558e7703ad008e00582c306121d740f086790cfa008c46390a51ace45cc54c82530086150c5054043861217647b78d67118e030c021819b2202318c0538c710e121c7459c837e80870e0467640238eba002c184804303c219e433e835f0c7e118c16186f10fe603941bb857f0186083c7628839034e18640ee8023046e02ac5de8cc722ca32ec6628c2107f60dea2bfc9c91a0e2e1c30c81dd153215fa3f9c14300ca052407181a702ee083c5058543259609dc345868d0a8e230c713467d857e002a0f0c00b057e1d7400583090586010c33781390cfa0d7c8b187fd230a0784072467d8eba002c18482c3035204e410785ff86120b0c0d4835f0c7e09bc505854304ee14fc879454389264902137ca9919460a6c13789fc8087002c161830902721d74340867d0b561fcc0d485bb22c614fc2a085430ad20d7c15f863f04ee010c683855f0aff124c505455f931a2a643294493929a28420c6c5270b76267c2b4904282733b6c00540438186426405391688017002c18480430113180c118400b80161d7404481390f9a06345a78ced08732c6413a418d943209ac5084139811204e4021820f0c0217d46fa80c300161d740c68e31031f063c21c8493041a31ca249cc73050a2f5a21ccc73050a331a0c7d0891975063604481390086083c30085f51bea06342f584cb08fa0d7c79c870b0e3e17f4061800b0eba38e44b88857097613047d484630cd60024751827502b240f421c9089031d10e621c8d230bfe291a21cc285079f0a1c60a425b80a6157429880b11f65075e0778b870cd609843d1418f98b6333c1478c22831b002c16441398112010c005875d1d8a186409c88390352069c8418811255200c433c825b06be18fc0ee823703ae030c0558cc719760a1c61040ab92be063c1e78b7f176e2f345e880ab03190f3e5fa828717b9063e10a8ce7050e347a09cc0890bd61d740f28f870872078c072835f02de002c30c8ec50086195409c8a11169e02bc500882f17b23324685818f1a4104e604485eb0eba07947c3843903b6078c0e78ec5008619540678139079d10e629285f5234637d483843cf977a45940158cc519862e2c64b855f075a016209cc08906be17ac0ed81e50016186476281910eba04e44b8871b0aee1a9433c833b079e2edc5e38a3d17950f3e10a8d01194a28f4673413981121d740228bd9042a348202cc03d0afe0162044c0890086002c3ae8439201a222444a857b1aea225c0b783cf0e8e3514353849316e604e43838fdf114619e4079858f02d701740f541398eba10e4021900d1112002c04488950af635d444b816f16ca35142498b730d4e1d1c1e7852508fa3e1c39385f5048e3b741f7886d0a2a0014004806703d6164c09c816b06c9228e3838fdf0cf216342c58b46912f002c21c8043201a075a444c04308724034005875d111222562f581d6911315ec13b86ef212910e63ae8439200e33f40ae8c3088733b143ae872323b610e4303c9710bd515761b7855c88731d748424089811210e488480ee8873010c005900d0872075a137c237221e09ba21cc0890c0d09be6648ca90472341a120c36d06de10e402941d784de2d3a044c67308c6014c021800b042602240f282c881131d746968fbf0a4a1c9c16483cf03ad010e0058d2d0a4a0904005875d008618bc16488892222094c0448f9901c922263ae804306c91fde8e4899b13520cb44e247cf85de0c0450c47cd8186282a021c2e3048207b400580431c5242543e68937127a249484089548f9b002c84a835f0c7e222a021c35f0482372429287f700161d74021871b0e121a9435387f30f9e0b2423586790f9a077c5da404386be18fc171875d0a4a09043fb800b1ca2364410082052082132c021872102de1b64444888ba33605ec4cd8fd31389222649b893d124a40fc4aa4043800e020c02147f79b921fba044c2410c0217d41028083011203ac23587f70bd6149426587070f99212e04180ea838b07145c347f7840a003c003808300f203923f9c67d1faa03aa3e7c195067642923e6c007010e1d1c84f92ac8483002c12082c88c6705ec4de42418eba0c241b286030e4606542f585250d4e411c28786e904820944129855d03ae19e2120d12713420902317d1a525de1c9a2d5c67d0b061a022bdc5250dce1a94392455d86da1f340294551990633f2265c747002e001c292905b12e213947d443cf832e22a495a86ee867718ec029911e848f118c6e041d78b563b92055cb7f176e07545e840a581d22d9c33e400b80160d7c055800b014a1d740eb86030e46090640b80e4814b02943ae82bd00160cf410481d704121fdc80640ab801602ac104824122220d7c80642418eba075a0eed08303521dac33c90730a7614f432940ab80160cf419f875d014a02ac30183090e460af42658817232600145b580cc815702ac00541d786be0af484240a580160cf405280ab867e2d3a052c75d0c060c244b08a150e4608b48939015239e1ba400ec47d2251002e3ae836506120af4317801d014a19e433e81a908d6118c8b1805303ae083c5a785351c42387c09a91d3014602a4288851301561c8400585691116304c2dd85890575075e3ae82bd06ca0c2400e80a50cf206a43178e8121a6099444b40a5803a1d741b28309057a18bc7409083014a434c1328b4f0186) (ReplayFast.packedGroup 6 0x13347408310899b252c08b8a8702061334552855f04d605ec4de83471e3209d41b18c38899b133458586c7068200b41b1874e899b0c241bdca8716123d44583429b899a28ac179857f160e0afc55285cb161617fc4de832b0c6629640f7829b1612149c3ac837a85370544290829a8c6745cc584862f92462a1a2ffcb07057e2a94179834713323c6454386ad247e09d41358d308b970afc55285bb986a2a1a2c3d0f9137915fe515894b0b762a94319857f16160bcc4cc85868aff252c2bf8b068b7728ac17985bb16163a042c345bb960e252c0a88a2b05e60ecc35c894f14b2474c82444cd899a17ac15f89f3154a2a1c58385a1186a2c2c1448b09247e3b02266c4cd05122c2417b8587960e252c08b86ad247e2a1c0818c408aff2d642d085eb13e513362668d2c8abf252c5858fd31549133626685eb06ca27cc19f8b07161606042d091e11379133608b82e5150e19542af860d255608d457b894b160e2c2c0cc862102060bbc61f84cd23a6193a2afc6550ebd0b96488818312950b7618a82e504d60b741ae45438eae0d6476342dda2260b721bbc60d0dca3d8c1a681290d8e4a8c29387ff243a4b341bb882c89f720b428987671bf90dde28886510f8210544b58376887311a407781450871138678c80b502ed13160f7830b197910e6302846908223b6421c44938d7e253a21cc377071703bc07590d916ce19ea1bdc62f19ad0d661ac926886ef3744117435988d2181420890d90d01095e1a1825685eb11a405780ea85ab1b1c1a0875b005a1d3a14dce790fa20bd2144c527061218348e3426f865232da12dc30906c909662088dd923fd095e50d87c0848f2ad47bf8da4822b112c9298114840308d41159289237d07ee19f87c083c349ec23f411589c2015c08a41dd83ba2c0c3128a6483bb188c52741d7a0de39ac8c992b2839702341ef91448287403411589c88273017407640a7806208ba011c0b108c610f4414851125c5001605380050ce603bc002800b00460b0c09c80a70bfa16ec2c385471c3a06343ae8065028a050c0a48a23168e4ab40fd40058eba001469380a70c06072c505875d001604e401182c3057e029c3019083000a072c51789c91a8a1a747188277183615ec2d28a208397029c301800b00460b0c3ae90830aa1006651a8cfa800b029c301800b00460b0c3ae90830bea17f40c682bf06ca04e438c80190a8e15242a586af048e063c0028b1b2215001678784e708fa152c2a480ef01ca19ac00281110f8a080480682d4800b139c9568eb71f12052c00280070b2a04a412b418f89ce072a00cc0a70e32002c2fe818d0272063c33580190d5e139c07781cb828a2c0200cc18f0eba002c01180a70bea006433581cb0c760d9415f85550aa6157c1ac41cb86ca194c5b880ea831f029c38387190c06002c01182c30eba420c2fa85fd031a0afc33f846300a6063c0ca82051ed6155c00780870902072c8868514831f002c01180a70c060b0c841818f057e0b0c54c81c7201a27245c381450511063e3ae867f0032002c01182bf014e180c161908306ca0d640c792910396016c072418f84c6038c40f40198eba419c05385f50016008c3ae8b9313320d9429985fd0e32063409c818f1ca612fc26984c5099e3bec843801907de05646d0418f857e0d940ee818f028a05240e28b012095063e33580ee814f002c01182bf05861d741b28723014e1a0433c846304b2014c0c781d709f613f4292901503ba0714072825d0ca626644d0911b25a6084c986923a83bb1d2c34386ca83af002c3ae802306ca0afc053868108c6014c0c786790e4e471c28585070dce1ba432986cb04ba03940e2c1491c4d063e3ae86790e4614ec2a3854b0c6a18c4357852509ce1c9c1ac81291145029e3ae80230e46002c15f82c306ca04e47df8e1d0b76402c2c3852509ce280c393868b168e05040a1900f014e1bbc505418d80160b0c09c875d08d23e1c30085ab0319008e09c875d0016008c2348f870c0216ac300875d05860632053c0e52222083a011c02306121d74005835f05860afc0a081450c7e4aa471880a71392063c54c826f02ee02a40e2418f9416124c63b40a78eba002c011830905864aa40a280a701ca1ff410740a780460c2409c875d001617d46fa870b23b61dec49a8205057e38c4053818f0185029e005802306121d740a280ef0ce6039415f8e3106be18fc16191db014e27242bf8ba322062a6424940a786121f32011c00b057e008a021c28f19d5008e01185f50c020c246fa800b0eba0b0c84180430186029c1af863f03ae066c60f8c9518f1075e16181d715320e0467089e521d227ea0ebc2010f46285a055cb2b167a0a1c59f40a78016008c385830905861d74841871f0bea18046fa80430186231c13a801104ee151c0e5835f0d1a40a412d8197027217f42dd8a1703ae052400487c101f6049c00b92cb16ba31cc26a8e2714fe066c82b915b0b95010e011871f0e160c2400582c30eba420c3008139139217fc053804306be4b2c13b868d04ea10e431f85470022005c09380fb03962e1c683910102921f7c26a8e2714fe280482b915a814f0c2430085f51bea1d74385877b0716281c5048a0522ba2832021c75d001604e42ff830900461c7c385825b0586420c2fa835f0c7e49042a18a9902523c6414d87ff0402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14340bc44b5955a27ec0d98a60894f0c9418d8a46890b24144838c35121110860c3890286ef06144a942ff85d20be4538404d89aa164c02641f1986a2a320dbc34914f506d617f851b0d3e38247dd40299fd21232001c79d030e245417d921d15161e4c52e8029161a1f8400140f18b6a4922014c2fb243a297455f831715160be40948793005a12141ad8003069a3d8c0bb867d013602c457d802906ee2bbc4d687dd101100a655f830b215a28ba001cabf062e054447488ed05f2043428d8aa9213a0d7416e84a70faa1f5c37186e10d421ef43e387830f6a0a7421082d902c60a440db81b5096a07c401480f100051e4e3c9818712291e4e3e887930f3a1b1c17d812d172600b41a687ff1bfa3d8c78c92a30ce2315a3c9c79d05f648743c9851b157e2aa45458b1302a225d23e8c35b0ece12143568491061a356c3e6ca8b0d3e2c4a3d6c60b10411ea67f58edb15c51e4e3c98a97063a29223d1c57107a91e6605887991c791e4e18b831514851dee1a787531e32014c1974753869e1fa4060873989a605da384c22723491bbe38a87668d371b1c1a6838b8ea60e2c3aa46879ca617e473141338266455a33ec65116ce25b2093c011024e3e8a31dc34d10f918d65428a7d22962a0a319c52b1f16250a2afc5470abd18be32380531c5517fe2868170894f09ac6bf8d6b0f6612a425393128b974bfc53445bb9862161e7188cec8ac70d6c3f3455f8a9a1932282c60d1d4113ee0588f7289db02c47164405816205da1d9cfa5017a0082090c12116090d661ef84470a3e188c29681511eba1b7c1ac4125813a1132090cb0706f60ecc34d410988420a7416c86e10dc604840928f5b021206dc0f892c687670dec1d9840514b20b94552817f137a0c7435e88dd11b22aec174835d0faa1f5c3ec87bd0f8e1e0c3da88231cae2b7c76c80ff08422a1a255c1b31d5e4ae2210c2e902a20c741358d831cb20a446bf829d05b2048409284ed0dc21b8c2b181b703e2058c014800287670dec34d83b3080a0dec172812d137a296455d82e9062e108457582c113e60d742d087d51c323d74585834d23ae05dc30d809b01623c0c57b4427869a05da210cabb062e04b4005835d0faa1ebc70c8f5d161613ec1a691d706ee05dc30d8a2b0136141220fc0a9009d10161bd82e507661a6c2028aa5137a487458585bb157510168e989bc876705fc1bd438b8dca1d9a173c44719361894173437b80162b2a02fc135204602bc02f896b108d072e36f852d03950bae29586bd0b3e112c72b839710a20bac75a841e85cf3d3443042e580162b2c0c2894a84df0e5c522426590763e0a0c6c5e71461002e55d800b031a099413785cb161509be0948b7b0eb60afc0aa8e430d8209e43ad903b057e0d1c5528a59105e2a1a132c18d04ca00142c342659576002c15f89bd16122a943178b06831b2c1455d800b0b9609940c689991615099600582bf0c66002a0c6cabb0016172c0c6421f8b3e137c437418d9576161c58289bd16160b9c13282e5031a2bac0058a590c7e0c4c3ac8e81160e2a94091879315ee0dec10f8a2b061217ac4f992a5150e06cc177803b0b7a4314659421f812e0bcc2f381ef043e1ea43d687c70ff63334137437b80160634575840506f50b9e55d8b0500160afc0c68aeb16120e2c55282f70dba409c43087c71cb22a1a132c26522e62c2a132c5871612002c0c682e701660b945758abb05ee2c1436e8b0b068a191c13281ed204e21843e382df057e0e2e4de832b15490dee2288ade85cf2bdc58482e515d60e2c0378abb06f6147c17b8b0507be409c173886109563ad4794438b85ca11b455d8aeb06f6147c17b8b0507be409c173886109563ad493e842086f7111c582435990e621dc40d880524090bd629683df0c4e36ac439842710ed0b960a78151134d0ade27f850f0e49095e01691b48017095c55d8b09056e2c1400582e4856f06345758b071296045c54382ef02060adc585855f076641247d782f515ee201443b808c856f1d6431f835f1885095e4a58abb160e095c15b875b0bfe2c2a15bc2f7160e252c0c68aeb03022c14813886110ce3ad4411818312220adc4de82f5154a4a1c95c816f13e5095e3788b0704ae252a17ad1d31f5e434c52c8af7013626b214dc521060a1a64765418d831a2aea12bc117150e1ab491f810318a906360c68b0b0b960d644a58151031a2c2c12b8b05160e0ecc35c829b0eba2c24824846905ea1f24515860508220e2c118429b8dbe369c52c8fb7066221cc7368cb705350d664a5818d1616095c58283590eba0dea2ffcf51150d0d66171894b02a206345858257160a2c1c1d986b920920d64515894f05eb0bd452c418d84ae2c140c6875b160e1ab491f8d26831b06344cc85868aff0824188429b94560d6482442578536095c2bf85ff14560c24319cb07154a2a1c61a8b0b161248fc76085a10bd61ce22ffc57f154a0a6c2ff8633161517fe10486df186a17fa319c29b13220824188829a8aff0afc12b44cd818205da12bc29b099a15fc12b45ff9c0a1f344398b091c2237ba12bcaa51456252c12b8b0b065a31da12bcb070d7a237c46d817b137a266458486dd1bde218443387c7104609bc0c18e5714b2244412b8ade8aff0a6c2668a2b129605441718b070afe2c2c1d986b9026a253c59a457f8536) (ReplayFast.packedGroup 6 0x3c20c4c317031221fc0adca0306b9042629a836d06de014c8b880b108821d2c0bb40f19e1e04a48678f94809f15f43f28deb048a1bc403688550eae042445e8a0b150a180c93480f1150629f428f83df088a013c543837304e212fc729861b0c6a3e140ad9183100109c65438a8514fa0e5c541844507be22ec45f80030d7a054417f835b112e0e3407f82710c6a0ff4406404f8eae2e4c02741099726000c1ad8773021222c418585871455042613580030ee61d5c42a86bd00da054417f860324d203c44fe8af711ba236456f8aeb071a12fc729861b1f0a200440187830f6a39b44118e4702110e364f0800306b6225c29480ff071a2e6c69e8d43075a0fec79a878502c5280e3ea87d70fb21ef43e387830f6a208c08449fd84d61d5c27389f38a5233b2122c31700060bfc1228aab14d2148474c8e84848b0d6c18682ff048a1a563b38cfc848b000c35e806d02521ffc5c98245117a2a3434a8a871203433c7878f92848b0d6c18681290ffe0bfc29a8003129e1dcc13588f1161211f42738edf219e3c3c29480211a6602a43a18741009609123f2c2ff030e241c482890312020d743ea87d70fb21ef43e387830f6a208c3f2457d830e277448443fd8afa0ff24eec1290ffe2a5400186bd14e2232c466835b13a62aec27390cf112e043c0a28f929113000c1ad8aad158624644448b0b0ee62a3a472cedf15490de628d800309b60de2470cff9226216e2027c1290ffe3b7c86792ed1e1e496477e8021099e19e40548ff5009d221647288e102122a22440c1b305391f964848881110a04222b1c909129e245a18dc5211d09029e1ad887d127a277417e80a706360604001430f9262273449e40a78ac61f948e989dd061e19543f280a706b62564498893d069a1a6c18b81ef214a32fa1bcc69d06f10c3e05389dd05fa1f941ad895912a60d343f092e1061e24c4917893c93bb3a6c053c003014e24f41748377863606067748f46814f000c1ad80a712b21f9c43e888f112624f41748377069e474c057877b126e05dc0ba83150982140c072879d00ce06044ee892a86ef24f44988317014e0ba444688931122223c1ad887d0fce256432a802d12660d743ea87d70fb21ef43e387830f6a208c084893723ae37f409a834d0cfa0b343b387c103460ddc677410980060c5c17486bd04d636040848e5893cf3fec2db43778e2a08ba053c35b16ae029c4ac8953124a1f843f240a786b61f9c43e8377111e224c4ac89e718ea474c1a6813523ae1f0433e86710cd2029c07749e78006255c49e8937129e24ca4f0c51b0a3e2baa014c4db0d2e00a24eecdbb257109be227859f04dd274e28d810d1e5d0c9697483251dd11a5628c869484830904622433b86763b3212dc75d04b51de61a18778939f136c7824855800a215219dc36d067526ae1a49022934f089c703448b8a36122a410c4e710411f0e29987c2933f146498e4993828e4af23bcd1d30ef125d62538a0e92db064c9424963832a3ec24afc5311cf509166558c07048a34ba4a7c315132525366f183d8929741bc115462d899e1b0c3164901862a0c744804939895a06d2459c6c124fd22ae1a784ee8493026c124479d815e1e4c8a444f1a26216da248cf8d09c1000e0c3800285f704b41a484e0824b189c09242dd8c02119446d909280070bec2488003160e2afc48a82e911560b74278879c8dc71d5c45944f1957e297418b88eb11de3b7c1a68b150dbe0d7470086e285bb1e7417d8003160e139c47588ef09220d6c0948edf219e1ffc1a982dd0eae13c444b830b1c62043c0a286032582008472986790152133c7fa916085bb2aa455f8151157e2c4c36e82dd151522ae48a82fb11561e72494c589149523b629886c91c9d23a62ab86a7070a169a46fd06f045d236e1f3876906fa1194087806091870e1c208433b8a82154c19d48b38d8e394c318862b0dca13c43cdd29f0f35161e3ab84f089232c344598a5d05f623ac47780030242061c48a879d1dbe0c4c2c38b1509222afa2c3c8b314ba0bec47588ef000604840c389150f3a04a43ff8edf0626433c273835b069a2afc174835d0faa1ef43e388c3112e42742c348c395522afc18984e711d623bc6e98897213a043c71882d9053a008411e823b01523022459c2fb0f3a061c48a88aba3a64874454cabf15522c5461a8a8a914711f4273831f224a1b1c09685330d360d342c692a3005a37f43b38525114636bc32684370742363c4238d73022238e2451c12d056b0ad415d4897825235ea44ac6e50a4a0a7c94b8e3889df13bc734488991ea0d4c47b8ede8ffb1ff48a04871986a275a436c0b11b711e9e29087a690af254c3f98b109077177c96c84ff1c8a38e20cec469033920860888c90903f189492d4809986a24ca0f8c1f1158118be71f862e8ffb043c08880b48fe72a9c5448fd315791fa631393291b551f7e01c83d48fbb2a9c52d81b313e910ee21d80528fa33b1443847a9958629840f78a328f27064c0ca825e8e67014c3e241b58a563e2a001c79d030e245417d8a8b00062afc18d81b516261b7c0a8810d0a5a146c23b8c351552474c52e8733161a1b8c4398dad10360f743f787a915dd1cce0018abf06361246248932c8dc736ac3998afb0c36008a001c00316291b86274907886770cec1b78fbd00a51a8604b890c8d3f)) (q (ReplayFast.packedGroup 6 0x293453b8a9b15ae148419b8f2310e638446ff869915a508f61b08cee830b1a642908e748007061400141b9843634820c3c6a7252d05fe9078a82807b14d41674023805a4932001c17f0006008c01e898b05f20ddc4d441819336262c0adcc351351029e35c8fc31cce4ae201ec17f007a008c17489a8807b05fc053815b007a061c0118003138a23ec3728181249a0b044df89670b4206e44de8c47131506e616089670dca49344df92230c8e26ec30d88a1113a11f42738525112a0c7c08781110f8a05140dc89b71d3a497c35280e70772272a0dcc44b2456210c8b64181814e0b04011897b12ce000c3638533113a029c096898b030226fc2d08c47137a11f42738525063e01344d4831725360d7434987d9139638e46ec8145037226e44b983b6837311f42d081b9136e383c1dd83b91376111c5d241b988a248aa0c0c0030dca008c450889d014e0d6c3ab86e310aa26a42a1921b137a26ec0a88317262e26e44f0861b08ee0434756852b07be452c405881d136e1ebc16b82491d79056e0bf803d004627140c388fb02b6266c0538003131637ac03689a90ee626f42738181137e14a418a826b0d7a0d6c676835d19c2337c3a187d50fb21bbc67487bd1046339c32b8d8309521b520c0c5251352262c37288a1113a0d6c8aa8757253a41f42c386c50d82108c7318efb13fe0c2c4db81f9205a1a4c26f88df0b2e4ab47d380ff1ad9056e011898b133625ec18e889f1136056c4d4403d830205fc001802d06b606e47468023007a266a0dcc17f004625ec4e1898b1352000c18d83171d3106060119114807b270c4d4894f1315008e01e80a70046060400186b923a60d24094800306b6061c34191411e32387c443888313a602d47c68910830306e4057835b22ea0b12025c1f11555008e001803d00960bf411e84a700460604523402385fa008c001423d88420bf400186b9139a061c48441b9830e1212025c03d0096029a0a6c053016215747b8404b830e000c35c81290a6a012c0a688b9116e28ec523890313a63d1c3ff8a5910ea11f427390cf1dbe208c16082b313a21354773827114a105362538187029a000c25382ff00471ae41928ee90d723d1c8668367157a186c0118ab8829b0bfc00181811211012e17f84a7030e1cb41ad8353090a3c440a6804b148228ec6cb8a4680970bfc788814d009e012c6f5404f9422282c6cb8a1880970bfc00186b9064a04a40bb80b100a602a4788814d1e321ffc1ad872d0096277436f8f4710e639b416f81ed009e22f454480210c06487a027c12902ee02c402980030d7230d44e988c511c9012e3b1830d1a9d00f6053803d0096013c160921d00060d6c0168e8d249a06e40908187120a23f448985a1188d06e61a781290d8e4a8c30f80530ffa139c44a404f809e029a0c4cf110267140c7c641098c0a397a027c61f00a60d3c90e81290006061c4418909120e24140c4877312221494248404b814e00f447b88f50252061c7678918807b013c053838d087209a401e82c10412029c134806d025226943ff82fd0a6a000c31a8b4d197a15f435e86a119fa0d7467787d50fae1f643a087bd0f8e1e0c3da8dad1046429c75681b90242395c27390cf1e1e0424294804b19be09ac4658ab3004202a409941b9957a221452d403d871a01b40e78439025208244d2818705fa000c1ad8655048a0c2c65e803d1c2e131404b8bc8807b15f467e86a10d7a04a429a8b4d171a33bc1ae87430e821f543ec8cf90f7a208c01e8c9d054a012c7ad84e7247d00f62e3803d0b0208f40dc87d30c5109a6053812906b6158c6f5834d0d8e228c0bb8689057609a409046a1862a0c745234635841237da2beca4103de2a522b1c0a7030e0bf41228dea898b294c0f78ab6887308243d48975025226941ad84390582000c4fd82fd04120d6c547830b03361eec62e8b0b1072069c27387d088730d4c65f43fda19e4a2a1c6c18705fa0824094835b120626942628908848b0b041224379811e1a820c4c9050ac6241a027c0a7009e0b040c4426984d23c641ad82ff1bbe0de489f80b10d050626027818702520d6c0c4834d0d8e1a240bb8f1905760bfc1348ddf048a228c89f812101620de44824245869a3c6409486c70d120aec6ef855310ba4a8c63a91d706b61f84338830d18ae240c91789088313013c0c38003146629845618975123227ec174818916220d742d0929b0fb62114547869302521ffc47b88f50a6a000c623869916162c5c23e84e7219e3b7c29282b31c721354087827100422b9c1d0881f15fd062647a88f7030e24644c68aff15860ba44fd89750006091458584390a362bcc0c48edb15cd091654788f511ee263457f81290ffe27ec29a847d09ce433c76f82b309aa0e541388ae70b4a0d7492a87d90d3209142928b1684e33b640878de2848b208c27385a50dae4974222869315e638e40a29268809f061c02788888313136c2d28373088a1faa078cfa90469013e09487e50ffe15f40018deb00da013c52088b9116e28ec3b9890114b1013e3f281290afa1ffc6f5806d00060bfc18b804f11922314534835d0fae36b475689011549013e2be83170fca37ac036800305fe1af402780f115120d743ea87d91d6a208c72b8a7d1eaa2a0c072809b016226b454240f180060bfc3b98121031204a4273810900da) (ReplayFast.packedGroup 6 0x2be419886271a95096e3278b1114c22bfc3128cf884b324644848915122623f4481823d89c6168453541cb827634b41848cfd03960c54184813b0eba1fcc1648361030612140fa81dd029a07c431187c11a96019c8fe864e83eb149481e84c116e61e720e5c30902062ab40e58c430af635d4699826b1585072e47b88f5061204ec0c1891905920d843e081a300ce08d4115895101c903de0018a770006287c084806113622b5c0e580f715960d6c56940f782760b1c0018ad715a60b3407b8ac7155e07d456486ab08c62b4411e8461158908f627180030b3e29ac8e98a4c83eb1b7c0a8851f0d72000c0da8ad123a6293419882f503ea026c7bc8ac481ef000c569852515ae2344467860d255616b45648ac5155e1ae427181350006096c07b83dd0a2206dc5268171066208f207bc7ef01ee1054568844306e211fc2cf92308397018409d87e6836b111c0e5410980c204240da8a8d13162a3c50585210db605bc1db833f07d229c40a8904f21a6474c7d78365013628ec542875f066209641c643e9867e0d8c538904f23a628ec1988d06876f05bc4eb8a69076e0fa4538832d19dd0fa618988af1e463f7441943b786c60d7c538832d1a0d0e3617a8a8286ef0cc450041f186620cdc54a41dd896e291a0dac061021206d44e189c51ea227020dac183036a28c448b8b13162e0d6c00583770ebe2c3c56081f115560cfc8e98faf0c9e297c0ee8d6286ef23c44798ac103e21b7c55591d31f5e07ec52f8afd0d6e0cc457287e911862bc20dac18306ee1d7c0da8f51161a24544548abf067e474c7d7864f14ba188c6b141b586ee148447a88f7162a2c4448c84e30d320e3457f8ac302a21b7418d8e891d8221842568fe50b3e06d40fd8e2115ce25ac579437786ee1b6c7a88a2f11d623bc48a83b715de0fa457188a90d6e07ea1f4c8a9157e474c7d78a5d033e2bea1dbc8ef11d649a430284691eae158445443778a4228cc58a891909c60ddc579838d15fe2b0c0a886dd06363a2449c8860871b3ebc1ae437791ee23d4934860508d23d5c2b0835d9fca3a24561435b8d724c9a17fc4e31d11096e1ca839709da2b2211ec09b05fd03ce079905a833f0cc43f4410980c2000c56a8a7701132b5c7a88ad280c304241ae80610112067a0adc15b1335029e161896681130afc11e800b1152013c18b8fe509b602241a18a99205e030412d84850586274c4eb8a8506b62a22044c00b09b6274c51d8a7112ba29a47db81510dbe21cc73682df03da022454480a706ed02261848088847b0afc09485251f1a139c29a831523e222a4027823d05bb0d0c270404f946628640a8804e847b0b7411e8a89151e28ec538895d14d23d7443a88231c8e12ac1bbc2c313ad08f67f282dd061204a42928f8d047a0ddc1c686df186a2a9c54f8a411eba3a74198887310ea39b44118d930586277c0d69237050a31921c6ca47152a2af419b8ddb10ea208c72384ab22cd0dde1bb8c35154e29048e28f5c86ef291c54a8abd238a376a16ec309025214947c6875d0c06411c39186e90586464c893423d86122b0c5308aad065209ac11e80bc853b0a7416184b4817b15ec13b8d3280c30d740848003143e29dc4d88ad715a61ae41bb800314ee2b5c5578c351536234446782fb0a4a139c23e800315ae2abc61a8a9b0dbe054456986b9025214d446888cf149a0cc47db887310ea39b441182df03da0b7456887651cae2b1474e92611e163b940308ac706b22b248c486c323aa155c39083e90d26007491b815702aa27a401080bd037d018674e8ee50a4a498423e860d0a0a1da41be86a5021e17ec2ab806125b2116432742dd8a4a139c23e86b9025214d400188d1119e3e341c68ac51d3a3c2c16e8ac70a3e0edc564836705ea49bc48543b788be18b48c4438d8d723b9c7a4437793a62b2a1b3c627089202747d0435d8212000c49f8959126624944aa892f0d720be4001893f04920cfc09a893d0612223c449852506ba0d9c1bb84e509c220f41b2906f23d10dde4a989551282167c15e85bd19e90d9e184875d19f90d76001893f067e25641848931066233ba1adc5a115b10bfe3138e608213000c0848a1f048b28cc4978a1902a20afc0274109848a0bfc0848925033f262c4e289a9186a067a084c31d057e0422192c6dd0fc5042618e8959127a255c4aa82bd12660c6c4308e191e9e186c43388230d321ae429081510db624ac7778ec1246e3b9c250859712a625046ce81090c66252218ec237049216bc2818155062a4a0c0058317009600a60148a7114d22a2c1968ff0805314840868029155230d455f431795862a3c556877316290c5646588c511ea30d445e42ff800626c449f800314ee2b5c5578c35153623444678ad50ec62b4c34c924f05f70d240948e1f1f1a0bea17ec5211bfd0be64e9800a848b091416b82bf00062b545268a7715ae2abc198818515a50b5e4ac893d12ae24cc4988331030a2552122c245049209a416b8aab14d2290454a8331030a2aa216bc26903e20b3c4c58a8b0a4229c435f8a3b1f6e21cc7088dff12ba0b5a174c03b058629f47c1838085af4044273847d0a6a28ec16191d10b9631dc64e42cf8a4230d452383371e4621cc7088dff0d322afa134cb1715862a3c5568a6104d60ca43d38699162909264ac8937101224f2122c00315aa))) (q (q (ReplayFast.packedGroup 6 0x12140538527011a09a40278029030a262c06188bd151629a40948a7102a20cb424988af14763c646a792832616015a0c2c029009e023c0ad80a70a4e0234134804f0052082445483150d7202d461a89d300160b0c049815393ca066c45a8bb0816b1ae454a8151139a22bc5208f192506054c00540a7811a09a402780a7016a05f448b40b582fa2454482829d0309029e0468269009e06d40468269057e013c36d8029014e0de40468269044209a40278029016a0c741678a688443262c4dc85e9202e21a43d582c312ce066c11042cf8d7e030653889cd1475029e0468269009e030448a8905122e0614053829d86720afc483429583360a52053c08d04d2030448280a7122d03060468269009e03040da422d82fa270a0dac2bf00950306046817d04d2013c01480c113162a2c35c8a7102a21f2451d82bf0639030613480a7857e09a40278029016a270435c89d3014e002a05ac269009e22a418e8185059e07c452040a793821a6477782fd09be219c4db87b70ed203fc14a819b014d024e2738ec52632169a046c8f902fa02344a1892501262554134804f0d7202d402786b90a3e24cc134802904121494124893d061e38840a891410a26030415e8949125606d40cd829d12a5024e492808d128623e4134804f0052255c36d901710d61fec049894904920cfc09a84cd05ad023647c817d011a249205ac22d0015023647c8955016a255c293804f0d7224cc134802904120924187893d1c42450428980c1057a2524495819b053a254c0468621089e1684758429d8eba457c63940b5809e1ae4014808f111e24cc44982690a42061434c831305fa21ac4098ead0016148c78c829d126e04d4187893d02ee02d4743838701fe3a2426b8498853b0a5c1244269800609a44d8829d05b3059c569429d8eee09a602782690539092e1258734853b000c53b8acb20022b4a134c003127e013c014800314ee23444678ad30d722abc0a88d97139a2a6c17d8a4c84b319d410c41ed86c62f9a0ecc1d912b617a44a241d98bca179c4a341cb82a2365a0bfc219201a4a246e7407f84120c2a027c04f12b22a3c0018ad7162a01fc0058ead1b5a214c74881d880ff00a403f81cb02fa24640018ad70412139c4c081ed15e6025c0bf82bf048b472463b417f951e2ec40cd817e83db0824273898111ea2a3c4b982c303da0d8c58a8b1115ce167c4fd85bd144d07b658a8b1115ce167c4fd85bd033632020ecc2bf1559072e0018ad7000a096203fcb15151e000c56b814f0052082458b85210d3205f448c807f00161ab408684d91d5a2bcc40a8e0b0f16219c0b192d10dee2c442f0821b24ce3b14638407f951e2c5458b869900062b5c014807f162249dc4338823246e05fe16189fa80ff2a3c58a8b170d3200a403f8af31db646545738867104605fa03fca8f162a2c5c47a802912e601fc573417f89be497477889fb05822ab203fc4690d3249a493c805113f6066c92e85a510b21e7c0ec404f951e000c56b8959009e002c15f8316809f00a44ac800315ae271409488f711ea082415f804f0a4a3e3416e82bf155a2b0c13587a914c20ca416c87cb1c8e0a72027c00315ae271418e82688053013c0bd8028807f05f412d4029839609140e5804f03da002c014803f057e255201fd21509b6146c0868ead0d3a05f44058e19007e01fc35c8fbb230240ac49e8ac100760014559859f157901fe15f8958807f24248c089188053072c0f6800b0a3611dc027814f0a5e09248e48317115200a435c84db13a629a45388a8d02461b7c702887310ea21dc43c817d1cda206c40c88450f2a096c16f8e8b0076001401f841d14fa2a2403f8a85255605fa1adc17d12290ba60be8906845b274c49941ed8396013c0f682bf05864724454822d061205f412d803b000a16f41ad90c5157a2a9c5448c3505d10d6e6a383611aad0ba65618aad13f62b9c132c2652041096e2428918845b22a48e4817d045a2a345478a69120a29c4792887310ea39b441182e91a7108b68e4822d15862ab44918b16845b061402541ed88fa053c44989591266223c4aa893d04921ae436f833323020614439887512ae39b441183090a4a0b7c0f684af000a254c72b894109ca0af449585a1246e47843499299094a416c4e58943077e005c0048dd912923dd41164239993a08e465e425982fa24620e5c003009e0706569810982ca13e207bc94b25a501862d28ec0809f018408480f7009e262c5478a0b061244d409a833f151629c42718cfd00af1ae40b789d70eba2a240bb85a10daa29ac4288a3b1c3203040468a84809f018408480f7009e25bc1848cfd03960c244e2810302761d744e089bf09c61ae415e836112ce168436a88511c32060c47d825913521b7c046872f1376186c0598db904ce26dc2de81c100ae30f462f8ba084b327044df89670b4227144bd862319f2192c67a41cb82b62712027c061021203dc0e58a33009e0cfc12d82591a9e23fc8e9837714310966030810901ee072c519804f04b2096e50c825b1402474c47f425b866231da027c061021203dc02781cb83960cfc184836504b30af419f81350eba05dc0c1825923a6030448c8909122a244c47e838d121d096619f82591f5e193c12d835b148e297452d89d114aa0e3627186b90b423ffc046435b86b6188c67c435b957a) (ReplayFast.packedGroup 6 0x45e42c8816a88ff149c27684c31b2903c66ea80f0877f0d0c81e847f20810d261b7834886e70dcc6e341b5836a0efa270c0cf0fcd10ee1a684e0849b002c21d4047849a011a123c449048d13e629e883a8693208446d41278906049a02fc34900bd01660ea805889ef0bdc3d344f5959a36ba139c55304e509fe1fd827e89c304d434444dd8eae1b941a8861c863b0c7448c435b86b6270226cced112a90cce19683331335133600188d0898b000c54d42e985d2266a25dd16f127906e663981b917b112de00189b0896b000c55744af985a34242438d1e895b1d0c0ba447f8a0613043ce422188fe088402942e782a21b7429082e6894f3ed478a44a5821226c2249c0b109da13440bb441d888e0f7c28b43f38c720d141f9875b0c723f1c1a28fcb09de140420e449182f62702176cdfd058d0886323822083df07bc176448597b234841fd8d0a88ff0d2c27744778b06279a22fc6970a323f144318fce8643268c19044458f8a03aa21dc003135d10e626f8e92833f1b7c0cf40d381a628fa150c53d05410c9e5e580db171d0c8619089b515390c861938320884714ac92b432f9e320cba190c3211329108635e8efe81c3178c271924281bf03845c880df16fd037606e8ba6871b146490b427b84f60e3220ec4bf1a910fa600189e88753120437583a90e9d09a63238053032a09a21dfcae115da111457c43b7806203ba1d4c5330e920bf207cc0f904e90e366aa8b9f075a35421c3cee50d2236121bcc1e301dd0d761ae8bc886ef000c467437386da0dbc21d435d97fe0354679433f844a438a19ecb8d179203746794331958a1114564420d98f633441068be0863b060c4ac43178c121a1a18ac33115ad0c3e2f785370be5032e1be80ca85fb1454043865085f71b9459842f98062464a16fc5032649069e3b581a70a7a3f8216ec5011ec90a361468c1885af000c4f542cf80062b4214ec00314990a4e239918d08e9011e02381d084f709ec6a983af173909ee1d483ab174109a612984ee84b717646db86ff040d01e6007800700f1096629a91bc84933c9c0bc424580721052110c34b236507ee0f285bc83eb19ac7bb41f18c1e42a43d141e1953629340d989e883bb2b1c56583731589072e2ed89a0836b2b6c56e845115d106360c686230369063657f862514c106065618aad065229820b1ce5d155d056e2e991cf1be6081a08ec27b0a2904160828ad481830304587818d15e104166658ac68183060414940a78a7e153430840579b6a13aa01fc51b1cfe2054705878b10ce058c27b9216805300a40278cfc8053012c027803f027600a4060815b151e029c0828209000629dc0e591db0e261d745448a8b03ba047402b84e514fa48642cf8a2483bb08240e591db0e1a1d745448a8b1c6e29f42cf8a2502de16f20e5c70d0e061c4c10489711c723b1425d900d08fa3a9a053c13b014e04165438117020a30a2053c13b0a4a029c0018a771516138c3ae8a8903ba072c54141dd8a4a2a2c35c8a8904121da453e859f04323b144b886850d26078454241cb812e05fe2f38be682b70304827803e8183056c014803f009e012c09d87470412030408b8525014f1d1c05340c1a3b613ac80640a78412084c10c92f9259d012e02580c1007e029c0278029151e04ec54586b90e5607741b240c1809602260018a768097022401f804f014e03040bf81cb06ca3d4419f804a839722a419f8364818300a401f804f014e040c6218209162a2c5c34c8d5b200e1542044c03f0006022456a40a7807e029c09d81cb0e5600a40538a8f15161ae40018a77041205bc3bc80c083bb000c53b88af139a29c20e5c03f014e413a0c0c5e50bd22bb2053c0a70ec600a401f804f02761d7c0ad817f03964bac0c08e2100962c5a0e5c02f006a0964077418182764ad4089801f0a4207ec45484e31ea20d720adc03f009e040c614404f80520824027815b01860c2a027c03f0276040c02783630302045c6184181809e056c0148363039600fc08182090a4a0af40bd81830302259c0cd8c31255231ca0c0c2bd00520824710851322be31cc0cd89e513f627dc47e86b923a606020e5c04f007e040c09d81cb022e0d8c61841cb805200fc027815b027620c44458363027608240c1825b03ea07746518d0703e22ab480f8ac2836b188452a417f89ea04ec0bd891d1ea2270a0adc57f005102d627185210d32179436840a7807e060c26e8ec31ea22452027c07f005100fe13480a712660afc0148269014e054c5388151007e24cc0278a69092628ec54c898b016a29a20a9c20901860c4205ac33919de0d8467e40a784d2029c15f817f014e00fc134804f0052082445483150d720b0c4e980b50016066c2738185190e0d840a98c7b2392056a0c2c8390fa2069a0bfc269014e0afc0bf4181939a27420bfc269007e029c02788a9062a1ae41af89d30016054c122815a82a7139c29a812923e23b7a05ac9e50396277a053c03f04d2013c014824912aa24f435c830f23a60cf44928333124202361b18cee80af08240bf403f811a00fc15f8268807f00fc0468269057e015c027818100520de40538269009e02d40618a6914e205441968493115e2f8205ac04f04d222a435c802906f20be4134808d062a22a4053804f005208242928093016a30d4161815280af09a404682bf009e)) (q (ReplayFast.packedGroup 6 0x3f1c121835f0e9e1ad40a8811f02763b0c84886dd132d090e6998e311885069603581a5045b09b415e82c3126d069607b806b052e08b4184875d0c061c8c15189e513ae0e0434581a4845b03dc035822d0bd605bc16189550b5e255c49e869904d6224c4ab804b09ee0fcc1948930845b0a5c4fc86fb13ca275c1c089f70d3227e417b804b09ee40ec19489d081ef0b840b780f70276090c116916e860b0b2474089e505d305744eb42e181ee01ac2dc40f7848603dc151c16f058624f4116c2ef045a00a207bc06b01ee09b649582bf13bd03de03589f7052e090c03582c913ca0e044eb931705de002c07b8028848701ac1048001027616e415e816f215e3b4427186bd0306245c48481338a423a22000c00105860afc12189f713ca27e44eb813313bd00062d7892b111a22444ab893312a624f415e85210dba05444aa89370d321af4742826b175a3b047448861065216642ce84a3095212843de87c704da0a8c17085c90001090e2d782c3057e27dc4f286fb13f222944fd89d70702277c34c86dd02a204a45bd877312ee140c00583291f1a1dec4e8422d93321aea0e3c1cf069101ae0e3806b03172afc545815d85de00a2035c06b038e00a425d82ef1cf901ae0e3806b061205743ae860312c21c8c50a8231045a04a40b88da7031508b60e38242841700a41778a8e82bb0afc0e7820b048600a41b288af068608b417785cb02b908b60e7822d1529082e15f81cf06c2090c29a81291e2200a4281850d04160bbc5348a8f15120cb436f85a110de33fc26b88e12615082e788850302522a5446588cd14e23fbc0058f8d065e082c5234243a0f6090c0be802905de262a121c02905de24120e3c06b0eb2266418481c719fa0bbc85140f78dca45cc299830908fa149427391c702b603da0e3c99920f5053612b82c882670cb472484a91fcd01ae03585af00960afc16a85ef038e04cc73e81831d4a1cf44aa406b80d60802099c183127901ae0a685af039e0b240358ac1122e23c44798aab151a2c4c3b9800b02fa270c094813316f501ae0168fc7068a071c035909d02fa270478c827519be0d8c676406b805a3f1c0e782c904860ba4817861f02524c04029869906363b0443385a10b4a1edc4718aa715c23f6429e80ff00d50ba684682998d3211bc78342439196233455e8a9514e22bd47f78ab7001620840be853d1351071e484890512261cf448a414d829a16bc0e3836304ae013a0e3c5af057e073c1008341005a4b9467786bb212204d421d867d047105360a681cf038d05360a6836104020d1c1218a4114ba26244bd4243848606cc1744243839e05720a6c2430299082e0e781b30416060619b81808487461c100420b993e20948768b45197e340c1218c00829b073c0a681c786be0d8c1718c77009e00b482e90b30ea21d3c6768ca909a61bd414c8a3d02fa266c33e8cc8829b2db40a681cf0d163e6c0e38df904160d846768ca91a36160484e420b839e05347cd8df9038e1ab4273847d23e648041008533060a2dec094850302aa3e348c9820b0a310c160e78335060a05f44df8563133505360a68200845b06cc0aec15d195108062d7802882bb20948768b45199234941218c04829b05341a3836119fa263c11685da829b073c0a682010d7625b426c81cf1d4a424485785ef02ba16840d990a1193a34dc3798ca4840305340e7802d21661644788850302aa09d410085c7247e427452e8aa9195a2afa2e3cd0519f6263c2be420189ce169c6ec82008b23073c01690b3066a0c140be85908b5f263c4c345919372262c4e18969137d0c164848917120a23ec4918906829b073c0a686bb060a38dc2de84d9039e25b47529091215642ba182c305001515f65608a5f06522aaa182c1cf12da17bc26c869702bb329c84881b3215d053629981cf005a42cc0a6800b0b223c4478c81290a1a09d40bb85af02ba48fc3e6415d82ba42745898a8b060a34c20aec00b0afa057455345af8a6e40da2c8c00b039e00b42e3923f0b22165c2d74591988e164435e8a68829b073c23e84e70a4638ec087814d028a050428c40f197f205846294037806e03c22f9c76d173117be76189568bc70c1402545db920a0c1448b45c7a1660cd64fb89c115520cd452e45b9830623f22d7c2e902bb146c35e8fef1d2a2a240ae85a119e9164626d86d310a21ef4712898b14761ec453445818b421f722bec5a1247e34622bdd0e112cd158e2d090a112f515864b390ab1d7d0cd619a81b3193d15764cd86bd138626fc4dc83050dd915564ea89db1522168c5404517860e498a1a4c5a513c50cee232852306fa0d2420742719db2043c037846b226e04a486784e70ffe3b7c19d8271083e2ac415785168a8704a42a1805300de1ffc480454d861a1a5220fc0211bc6107a2a1c0b126550ece76f800a826704cc29e420b8a7a05dc1d9820a8a7b0d0c19745378b7a13a4878452f953204a4788817712da140c28880b1170e3764077891f08d90f6e09483da8a57195c6884519970e3fe46bb85b90a7a449a28bc535168a17fc8e8414da1ca376401a908e80cb019454c814d025214d478881770f821434058854b0aaa1b2c0e243db82e245841ed418b8396473c4d0801d202905ae1a38f19133200b45c98fc70eb640cc8da9031031640e41648d2d0d82028c834905b1f56) (q (ReplayFast.packedGroup 6 0x25fc030403785820afc01b81fd09ce14940a181a5031e082c5259101028a0f2424c420b806e07f4160910b0285063e0fe910b0a4a292c880818f0c0216f20d2cb3b1dae287a0a1c2c1057e00dc0fe814304323baa0a1c037057e0b0423e84e7025a3fe40a1870703fa149423e8ea7201a3baa0a1c1fd093605145c389c90432050c0d28550806f00dc11a8525041508461088d0d1a2a196468b42118422197432d8d1c842314ac68740378a4a00dc105c2c101c100de306822b04161834301803b025a139c292847d0936169c01b8f0b0a0e43ac392420b83ae1494386870716ba139c23e812d11da3dac364854b0a923c2c26a8515255a0e8c0438e8e809b1c34380847d0eca22b40c3804d07c1075e292812d1f1907264948b1a838f0844610848719810696292847d0e062c8c753418b843a34820c0cec524cd05ae10a8cc882d30af44e4414f81661cca0a6c68b1caa09da091c525241103de0ae8a8881c3139c6ec906f2326169a046c4e31d3d01ae19b836680c7018c8d3406196a62d44026404f85c6013a025c26b05e234ca01dc06b007617ac15e816f0586018400285af011a05ac025408d8b5e267439b8151011a12440bd899b138609ac35e811f0dba080473983f305c10236333895680c301ac01d85eb058605bc15e8061061202344cc802910ae0bbc4668abf152a24f456183bf0d7a047c2718a470302376c43a88231c8e39bc741408d8e6e0bbc032c0290eb233f2030c03b057a05bc03585eb00c208240e7800112fa16bc07080f700520d1c78c8275024601944778aa9077e023452e8363105d048e01d82bd068e3c6413a806b0bd605bc4798aab077e0234135857d06c634ea032c2090076073c03585eb0002138c15e816f0586018407b85af00520d1c016897d01c2019474484e50d6a0dd43a78363011903865608abd157e2a5455b869901c103de4be849109c605ec2ae406180d6018493480610c0a01ac234803b03d2078c34083630469018601d8061051203dc161816f02ba1cda07bc03b00d60c2430682350346078c2f58523259a0efc184860d0462101c07287c103960d845984061841200ec0e7806b00020b0c0b782bd1eaa01840918201068e03da091c06b00760af40b782c30bd608240e780011eaa018409185af0206148c025802d0e9e1d4425f86c50d82186c1ba8fab0f5a49940a6806515562b9458782eb15f9053684e85ba80c32afc560817b1ea226a4561834700c1048e035803b1eaa08240e785eb00020b0c0b782bd06c20d8c3af806101ee124c029808c81ef44bc032891c811b101c83b83bf0346019c81b80e480cb1a642538ec124e22a9a030c5af157e2a545608abd15661cdc27186990b3e1af408f92870a42124c7658851157213cc732403b811a018401d89e513f60c1409d8871045900ee046818b011a01ac030800501ee00ec03280290592082c17791d3151224cc11e8a3a80cb01ac030808d01ee00ec0028abd00520b248e98faf031a193c0af8bd48077001415f803b005216f4032836102460bbc5b78a8882472dbc55e40f7811a03dc39b802905de1caa07bc08d00d6018400282bf007600a407b820b05de1b7c1998a89043e29f207bc08d057e3f94035803b00c200145618a95157a26a407b8ab304da048c19c814f0016137c8318e570a4a139c27988510f1a1ef470c8e6502d20a9439a8ab9013606c430d92ab04ce063c0eb83610be502360308e81011a002c0a6815b93ca277c4eb877313ed0536046800b00c21d648b98e81254a2664035800506123bdc0a68075123a16840ad817b0ac2266a0adc937214224c20a6c03b01ee0534545909d05de0434121414d96de2a243b98aa681ef29c454a8abf038e478a046c0610eb245cc14486e50a6601ac184847d0a4a471c0ad814d0076139c0eb822a80cb001401d85bd00ca14ba030c20100d601844fc808d068e3c644f2802d034a434c7d7813523a603da0d2c9d713ee229c45289df05921dcc1d9408d8dfa0afc2bd406180d600b4030808d057e0d044ab817b0392270a046c0610b5e01ac55581a51386023416441a595822a34555817b12ae00ec589826515c90186016806b00c20afc16a8341034a072686991d31f5e04d478c80f6834b1cdc395891d0e7a01d2030c5af00d60694164803b00c202360358347025205dc0588053243a02340e49301065209ac52e88b7262e0eca0e4c12902ee02c402988cb14e22afc76f8fef0015069601685af00d606947e382c9007616f40e48a9514d20a6455441c9805a3f1c1a2829b03920ba44e08ae30656168c15142e983920a642d0898b06560a8e6a383631ac10a6e5598a7113522afc0e38abd09be3e0c09186bd053625a442884f3156e39947e48ab8834b01ac16481a50076018654a8a6915522a7c34c8060834b16bc03582c9007606920e4cf071511069613681510dba069454581c914b9069617082c90a661af422f800b08fa139c8e882a3011a1d6c0d242e186561e42151c2990b7a28ec2aa90a084db2acc4d48a47157e384c7c1408d811a341a0d2c35f19f903de16a922d14c501ae03580f7034a09b415182bd20990a8e4f289df05aa0ba2136c1a501ee01ac1368309054617ac0b78525241a00a4177916e854701ac2dc81a484db04ec2dc816f020645bc7e9826b063a16bc14b875b005a) (ReplayFast.packedGroup 6 0x84e10a8978841b18fc027420b841607b209ecc31027a2e62105c03b200e235a0fec1d706c634820f6c3630076075c0dc800083af00ec30a81c99322013a0d2c363032f00ec1e080008327064c57c819708922bb20cbc913032745440c9844f1219064e8a88ae8830f45945e0402f805e482a0bfc6030001050e0a1837682d31b1c0c98197069a04d415d40f5832a064420380f48287050c1b1803b000206540c883c082a700ec0a98000829f00ec1884143832a0644080c03b01eb4034000406b8d7e01aa056c53b20d5014e00681951f8100fe1d080ad22c1007e84180bc8037000c53b803b0002007c01d800101861d6400d8cfc803f00a400dc2f314e100561808028801b003400a8525099a040401d8001119a0bcc0144015899a005401d80010a9e150430b88f311aa0c1c2f4809703da2fda00ac03b001a014c1b5836f0a9e150429180f4801b133401d8001002a23cc18388ef0b36002c2a985410d52003400f8119118206bc756810d1c16307401f886704361bda00ac8ef000600540a78caf002b05a4029836b06de15242a084cd0076000400a804f110e023c00d8d9b00fa233422c82f3217e16dc5f2401b80760004047854f0a82235446682f317d21d74473861302fd005601d8053001a153c00f836d0036150400a84ed000a184c88b8142824f049c67e4169899a2664657414f821222620a1c03b000200342a081af041d049e93a8bd881eb4b34207845b0c21039e10c8000817b084c11880008143318c1e78c70812b08cc050800081170f942e7840c80ef14cc407404b829e0392000c001009605ec4978003143e01dc15f8a1080ef28c45178a0b12462862025c003143e28bc505804b0c7e3a043ac8313142228643e78fef04d601dc63b80bc8097022c50540018006287c000804b1422282c740808a8097039c0008a0b1462000c50f8a11145e0b5434c8a19145a3c544338823246e05a2000ca2f012a28c40018a1f052e039c505869912de0d1c78c8a19062209d42538f150096219c3ad8823000248dc51640e79462178c50540958006287c505896f1332022e3e7802880ef000c0058a1e809b0b3c2f380fc80933a041bb8e81006e149423e84e7063e1b1c0968049231201341a6808b00ee03d424c82c1041501de026834d1d021ddc23e84e7063e01242928095006e087c0458087009a1d0c04080770b4e0ee4363812d231244f4073408b843e01343a1834b0d8e012474e84e7012a00dc37281d708fa0c7c299801d239e022c6f1808507da01dc11e855681fb000c563408b825a043c15380fc809b1b9497286c70a660124096918909ce025401b81c91d02149423e831f009a22540c387fd0b4e38dc89e83b901163d14121408b83ae1b1c2998049248e1b9404a8037039204b48c4804d030e11f4273831f0a4a169c1dc913d112a1ff474090d70485013637292e5006e1494299864d09ea050a024c21f09ce025401b81c90dca3a040eb852508fa0c7c299812d00920e84093804d0e86191c21584310a2a050c04580fb0349022e299847d0dca149428a810f01ea021c6b98de10b4e14fc0458e3482873a043638533025a139c23e82b48117149420983850e2a050c0fe8003143e022c1068301138e29ba045caaf23f626c2026c21f009204b404a847d09ce0c7c0eb8e81006e07241d0812704ca1b942928533009a043c010824107d6145404380770b4e4afc2928095006e087c024812d08fa139c18f81d71d0207241d0812704ca013408780210a661b941f58515010e01dc2d38241011614fc71a845d0eed022e74081d708fa139c18f80490742025401b821f025a07240938265009a043c01085330dca14941f58515010e01dc394830b09f2169c2ab8579045d01de35386a50e1a022c2ab404d843e0124096809508fa139c18f81d71d0200dc0e483a1024e099429284f10a66126c16092ad0e221c340708f6d08ba01dc11a804c84cb075c23e84e7063e0e8437280370a4a025421b842d0866415c86b808124464bd424d829f255a1a9438692ab0aae07fc2ef41278d360d342e88846809300dc23e84e7063e04b41d28049084e049a0d2cd730935049e23e84e7063e00dc1d280490d8e14cc6bc800f024e087c04a85250dca3a040d281872446169c0ac801d1fa21024121c0e70eed069623e84e7063e00dc1d2800f0a661b1c093821f012a0724372852502b200748e78539034a0fbc474847d09ce0c7c01b83a5001e14cc37286c7024e056404a81c90a4a14e43aa86a5047b0a9c34841a58a661b9436384e708fa0c7c01b83a51af204b429284f1012a3a040eb85cf09f21c441609193034a013210fc6e51d0237f40e0c4b700060702105d13d1d7507263728e810fc21d5c92684dd0b0e18ac3cd41a58582075c969418f94ee0bbc55741438a4a1c34306838f0b4d00de273847d025a23b4364854b0a9214ec0eb8525006e0afc16080e102863c2c7fc859309aa16341d1818f0936169c08781451c6a00845c383e70416069407780e50816020c0e4420b8a4a11f438287150a2a021c0e4c22f0615069696d847305ae4bec692418f825a11f427386c9028613542c680370e22394c0274143806e050c3888b5c8287149416080e1057e126c0a281c900c314d44fb90fb0212259201bc6c9025a139c23e82bf058200dc2c981c3055e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a405183b7004106761f6819d08d2079433d419d88d20fb40518191033a14240c081a303ce16ac2c686310b1609641c0803b07da06742878f550ec63744247804f0e51079e1f6846903020d2434081e724d10d2623483ef015e02c4329875706920ff601d830c87e71d0c329419d88d206741b7840c87df028c05485d70baa069a1f6c30b08d208261db8344834f14d48298191004200e420741238412069a00fc209003d00060918000830308240c043eba5ae00020cec19d000100ee01d800085470a8c00043e78412295a17dc2fb0001029e10480a68127082404941f5841207d202bc20900ad0a5e14b800087c3082470d43db8a0a00021e7cb3100010f26104891a877f082449643b3841226921d2c77100010e8e1048ea6871f08242754387a11600021c2c209255106a610481a887031044000437f841220e21bac2091be90dbe1048ec486db0824977436b84123d821b3d1ff00010d9610490048697082479d4349a51a00021a3c209092d0d1610491a2868308248ed433984124692118c23100010cd6104910886670824852432f84123f52195c20921050c7e1049006863b08246e5431b841237220adc15b00010c5e2fc8000845308a400041a3834600020d7c209035d089e1138000844b08940004223844600020fcc1f900010c461048d8683ef07dc00041ab841206aa0ffc20903fd0c2e30280008613082430a43078412185a102c2090409080e1048202846b08d4000422f845e0002182c60b00010c0e3048000845708ac00042f184121842167c86500010af63068000852b04d4785417d859e00ec0328abd00022c3c183817d12a60bc45538a8902062c3418d869910ce1edc15e829513e90bc60328b0f02fa254c55e8b0d094e1a64544417d859e006c0be80f680cb0b3c01d800115120c0403282cf06be0b3c01d800115120c0431f802885d30d2c78b42c98a2a173c1f7417d82fa244a15fc03b000212740dc40f7937e2af407b82cf0076000455e82f30036244c0478b7b068e18fc0aa82bf06222a9c544827504d62f6a12bcf63069a04a48e98f1902ee02c42af8ddf0582298a0e3c44906ce12c43a2416f9e82008205ac2c302de0af412b82090c32071c66f81990592427400a875b016a24dc5558a9502060c6c34c9196816b1af4135893d158202d455e42c9838e1d6400a4257860205ba0e3c30119f901d648e85a100e906e6005819ba2b212bc10e8978832f40248ac81c712f1061e01d90830156359c05e40ab807600040c382570156006c16440ab84ae0ba401d800106c61dfc05588c7078102ae01d80010186066c1b18b5d0372065c385871b0e3e13ac75380071e6e02aa12bc36304ae013a174c03b00020ba40c3cdcb21064aa441c8d6712e2002c0c384ae85d300ec0008363034a06e401d805706861c220d3c1a7003d01de2ec8100801b003403b4123801a048a170c00d13050b5e006907485ab003429e42b5801a0f6a157c00d083d0a960068444854700341c34259801a0962124c00d04910a7e00683fc8273003409c429b801a22aa14cc00d08f10a5e006831680bf003402f428d801a13ba144c00d1dbd09b6006898c80bb003402e4267801a161a132c00d1e4d090e0068962848300342d6423d801a45f2119c00d1e4108c600691d4845b00343e0421f801a415210dc00d0b6508660068640842b003477241ef801a398a0eac00d1c81073e0068846830b00346c4415b801a3612080c00d0aad0086006802081cf0c1c01440978076000400a8a8280370b0c00d81430202039c09d803b000208b44fa89d713ee27e42f283030d7a1a64290899f0a2e1b44005886b10ce135c26f87fb104627b4367806f12e6165c4f78f09012e10744f8401b81ce00ec000801b002a266401d800122e63a044b389e513a2277c0f789f682030afc08080e702b6002a080c00d0076139c00280e7057e050c0c281011dbe1bea080c03b00020d841af855081cf00ec00080e70432030c0cd8101027a07542fb871f0e16073c841836316822d0c1bf83c083ab039c1b1803b000206e408082bf01ce00ec09e8363042a073c408891b0ed614ec9488b991952075468d4219829e039a10ac143039e06a42de806f12e613246f685f281cf04040e7803b042a16f403780e7251e37a2073c03b039e08540d480e6842b08540e7803b1ace085408081cf007600045128219170e3d640724219839e01bc0a2855503360c041464215839e00ec000801f2019040615f800500760c440e7803b0202359c00f41018202084e01d8551000104060e7803b00021d6c1b082130ef204043fb90ba820300ec33a8101109613aa109c03b0002084c8d2900c842700ec073420b846a039a082c755085244fa060c0c10076000c08241fd958a2b242258ad083db4b7448541d9825a21f20ebc52320be127a08ecacd023907260018ac4827b07f401d8001027a075c0e482c303b1075e0f6803b0426249c3b7813d0416075c09d81170d46085414b835f06c6078c78c86bb01de086474e92ed08da47f420d87f701ad086601d80c103f9085609e81fd0076000415e8aa70bce2a82109c13d0bd6082c01d81ed1d8a25c4188413d807607b4954891b06c604f401d81ed2552082c0fe8ec503ae0004109800b0a3a061a109c971093a139c0ec41878426331c0c384871841) (ReplayFast.packedGroup 6 0xec147819d06550a3e022822a834b06bc01d4045851e00ec0d280450bea15fa126c91d0d3243d2022c24d007601142b9832b06de181c183428f807604f4184822b024e15cc389870d035e08ac01d9071007200d40cb800a80b30ebc02c407580ea15ea10fcf1905ae087a146cfd7093d09961b5826501850a260c3882a84eb0d6c3bf85a102f907fe2b980350355039e1b5836d1be607fa002c0e7211a0012132c3e1000e4b7a0c5ccfd03162f62073c0890076001406780d101ce369c73e812914e20ecc85382f31979039e044803b0eb61d7407340058112001448240e781ce2a32002c0050402034400d8ef50e55098e1be8e371dda3a7435283e50201019e033822c81471b940514261840a00ea12fd0cb0129097622586b280ef0c6c01d405b832a01da01fc05b007d083e107822e849b0dd4008422ba01a08aa124c25305f908e636083a884533fe46f3418f831e0d9a06cc9b3049a311c4c2405d80ba2e4406c8b84844f068c11a40a1a4720b1a02ec05d014108961c78224841b083403f4221897e4b12106c35f041a15fa03bc58300ed07f60f183c883e31adc11641d9865e03aa0e9cce90cae33920c9c5350529041e575891108922bda06ec6691ec61d8a06cc0d516fd017606c805c81430374601401184920042021c0a10086309c1428c2e80870a0c0214011820e00ec377819303861a3434781d303861204346801100760a9c059830d01f20d4c0b8871f057a1f0a0e9c2e30e9e00a20e1d01b1add064e01d81c0820f08a401d86ef01a2038c38d81f1236d038e6398d27050a33b2062c03b058d02ce07d8274802307c4124801080df00ec43e40618d8e0aea008c3fd002207f40c982290286034401d871b06061c540628c8f016608c415180610c8a11b423880e300de0392071c03b01a208a40fe871b0e2a050c06280b304ba076411c40618076034411481fd00221c6c38a8143018a02cc18182310546070c0c98c8f044e018413185950736038a059c32106aa359464582851a75018606882290326004438d8715191e050c0628317060607f4113803b00c2056c15187f10d86077c1aa826080c3050c2a385890166098c1aa82b101c6086c1e683cb0be601847858b4b16922df45948b41020e2c72071d1eb08e90316181862f052d02ce2c1858904c100460fe8229028600ec566801104ea09dc00b80fb23561a3c38f871505120d54132401183fa064c1138229028600ec18683030e2a0c5c110871f0e160a9c154825f04c221f415482a705562b3416090b70166192443d8011002e03ec0628f4500c2074c0718b86851314cc14b864705910996718868b01a241741908d6519160a3c62640b381661dda11fcd5f19120a1469a423984620c0c70a82a283fb0ff418181430e2a0a6c0274193800600ec0c98239047e095c0fe81ec84af242c22a817c83fb05f45638c8d03f908e611c8003088600ec12b91990661095e0c98443007609240be8447233e2b22124c03b047f05fc186423980760c3401d82bd01f9064e0c9804e83e30af41fe41938c7207c40c941fd9592113c48541f180761bba0dac17d01fa111c0c241938c72191c2e68443007607f418281f1036a064c037c07100de0b320fec6390c8e050c01d828d04ba05f42218185089e03ac0bc41f7800607f20f8c305060607c40da418580062b220bcc003121505ce00182d882a7043c01040d182a6022203cc46700f1030e1b7841481471f8412b405d980603445e7400980120174051817302f21d9c0614179802a0d3c05781910a4e061415e81a3017a07dc0bc8248830b005437285270c8606143948577035e091418d80bc830b00543728527069e02bc6c781910a6a15cc0c2829b09021c3471f8275039f0e8c8d74173802a017490e8173059505e62888015069e02bc0c8823882e7474c02e40a3802a0174321807f002a0d3c0578191044608a412f80a302e6140c2888245082a09940e78c2b1bb105ce05781910a6a26ac0b982490982131c26981a30f4901760bc830d047e00241bc855f002a05e401681910a6a0bb409487ff00fe0f6c20185770d5e01742e8847d09ce0a243a584d485db0054016823f05d901760c8812f01ca017417c423f8a4e05e400a87430e2a08fc20a8511105a448211fc0150e86064401c822c8473091410f4179802a00240c881790abe0d2417d8743053a0edc188823f065e0e040c2858f047233ba11fc33317fe33bc11f8cbc876f0054372852703220af41678381076e028c0bb857703221304132906f0d5d0ede29a8651239e003c00381570a2a131c0e7438196ce02f217dc01506920bec67e8311862247721a4c0c300121d9a0bcc01508ba02c41f184ed203213441bc80c30e761d0c0bc85030691030e001808b01862aba1bcc3e308ba406400a85270dca11fc1a4c157034d030e17b8cfc802b00540c040b583c60f9a00ac03b0402061c05a803b002a030a0c7c18f069200240c3875e8693063c0f3c363033b02d401d418f80121d920c0c003031e00a2051c1572529002623480eb08d20de4004830b0ae611a41f380ee8117000c56a40098302002429183811ba23d540454009833a0024045cdd9070100260ce80a30012079c0aa8483016202bc23481910a6a0c740d5808b0a7615b433d868107e608b20f3c57303560c2a051c4690322)) (q (ReplayFast.packedGroup 6 0xe8a03bc045005e0444115807700762c8c08c810d0a2a1d7433a8f9101f5044601d85eb06550436017803b0456046459180770a2a00b4381875e80fb011403b810d10560a24386807d08160d04303407d808a0dbc03e410d8cea0822082c75d0eb6080203cc38f010636d435d80eb00f2039207dc03b005e00641b08f110016006c1ad869d214503e60ec867a80ff00c41a24065840e19447ed404982c60342017c1d506c6070407c83630e0a0b8c014802f0fce0b1c09a8f6323a619f2017c2e300521d5c00180f906c61c14094802f04c20d347b18b6702ed00be3ab806500fe0d8c25a853501f2088c38a87050e2e1c440a1802f01a211f424d81110092044c718877b1536194413581d319cd03e600180fb0e2a01fc117819906c61c5c38880d105c603e40278757096a2b4c032810d00920412086c1510332050c06882e3098a3fbc13586bd15960a442d387b30f721ed43de878910a6408472b89b1158a150c1be890b01fa147c99141058f76048207cc363096a03ec38a807f045e06641b187170e22050c06882e3020a013c56987bb159641c407c82a9045a03441718313069a131413587bf1fe504161b1893e81f70d8c06880fb0006040c49f40fb8e2203fc24d836301a2043406c40f986c621f207bc00925ca0052076c975149a0c5455740d980062b2a065c46509ca098c1be85a925a902ce2cf84df24e5016e729828500b6473c11c403f8222054a017c2bb005e0d8c1108765005a00fc14b82a7203620c414d8e310a8e454c2db403f805e0d8c3b38acd0e2e1d9401690eb0442050c2c1873f1bae374c27a85b703d2040401f864d073202cc28a8105086a03b456687650196105c3f340b38442160c2db802f06c643ac3b3871700fe13d401f864d07320a543778765005a2b34089851101f602cc0ac84171c7a1f9a01fc29506c61bbc3b387170eca00b4017807f159a43ac1108dd70226050c06c80fb0166056416082ab007e1f9c057813881b30d8c3b282950dde1d9c38b802d005e01fc56690eb0442375c08981e90b0616dc7e8820f16ce3df41b186ef052a088401785830b6e083c5b380cb1e1a1dda065c2c71c6203e48a9407f86c601fa017c22106c600bc15d8765005a1d9c38b90eb01b20ac40a38165025203dc0b9800304c2242c23e85a709ce3fe48f683c301960e2407e41738582375c7b1414786c600bc3bb40d9855200be15c836305761d9401782cd058e077c06c4061869a018206cc63b038500be1b182bb21d61d94377829504420a3c0a28147028200bc2db82a123da161423e8935041e039412a8206805f08841b182bb0eca43ac3b3828f02e60b040ef8141028e051438b802d05620a540a180d10b2e000c15780d908fa3e3408785a71c6e00bc1dd83c3036a1d0439f82a5042e08fa157c14304c21ffc7c6810f055d05ce2cb8dd7058a012434d8172851f0d8c15d87670562126c2cb828e85770d8c0278757061905ce00180d982e6036215cc2b11c7e013a158c3630e220c32089c281045d00fe29a86770eca22b423b8f62805f1bfc1cc8461028600bc089803f00410aa61b187e6854711cc998847485370ae407c42978eaa4b94988429586c60c341b181e5059a0b1409682950eae013a14ac1e50b7a01d40f290eb0a6d0a2e0018ad28443165c1b1828b0441070e43e81c300c304d4030422186c60a542b585690a7e0a5c16685b103be1d943b387170536374c172849f1c663784110429b8d3621f214bc363052a0b8c14b830d0eae00a214bc7650ece012409042958ad615a42cb8363058a0b1c2d887670e2e169c147c121051703440018c4715a50a1e0028a88804f009c654428584d21d32140c0871b8909561288255071500de35386a5006e040213fc0e50eed0986068800302422b4c7f78a9a84bf050c6f18992842f0c4c9728318832b06440ca809484270e547ce41d58afe0ff20d3c0310fbd052e0ea904503de1d3209eccf1171a33d40138c9c82332c845a682171671025e12f85d90b9a025203ac48308fa04f403a803906de04647c0850909fa004420983c5098e12e40a5807506de025a09ec13d08fa12047fb413d80ea0dbc03a847d1f02142c167813c829f078c6ec413d80ea11f47c0850909fa0fac03a80390af206943b38b5a812f11f404b8f80815719cc8634075827a07f409e814f04462d2c40b8075074e02aa0a7c13d102e04f4018814f03c617020a7c07509fa00ec285847d0e52000c1688b3316d22c9a09ec13d007601d48b584b909860f5c0f282cc827b12e426183d70ada0f4c03a81a68157004401d80d10902120c1868ddf0de202ac09e814f0b8a09fa0d3c1af1e0206a20a7cb1f164e0a1c592413d965e2ddc1438b6081572dd4596828716bd025e01d850d0a16142426384fd0fce21f423387ff02e202a40d34075806a3cda022c03b00ea0c2402285d3060e15cc2b880ab0eb619d42b783630032001401d83bf012e0a2c1428cde812f318c1408c7f18fa2ec41fb8096815702ac03a814e815701142e9803b00ea0c1c2b9855080eb0114055813d042600ec02285d30156213c2b390c7027a2894130807500af015c1a1833880eb01d400d827484c300ec59187030e2617ac23e83a28427431c10940ab808a174c13080ab000e17f40d2875d042502ae4d380ab0586132c2f54045808a) (ReplayFast.packedGroup 6 0x5920f7c00b149907a6005854c8117002c04540f5801603d429a91d103c203120ebc00b09c1042600587e681fb002c07e801707e20fe40ec90350075030e00580fc814f002c0fb407980160422013c079004e0dfa03cc05900b6005c38680788063002c3bb402780160c7c1b78365000e029c01385230062030c3b34031844a015a013c31f06de029c1b2803107e21ab42938265046e075c0f281db1a162e640138d1a83af0c7c1b780a70d5a149c061c70d0185029e09380430e1a029c0eb86b083cf002c18841df801621f20ecc3fb043a054a0eac31d070a0dfc0cd4011802209ea0e9c011044d06560088194812f004404b4119802204620e8c0112315063e008818e839b00441e741c58022201a0cdc0110335048e00881228387004416741c180220d9a00fc011003d0536008814c8003004400041b9802208d20dac011056d06b60088ee0824f004409341a58022099a0cec011202506660088e16832f004411e418b802227620c3c011046505e60088b2282e700447df416b80222ee20b2c01117c9058e008872482b300445f14153802233c20a4c0111aa5051e0088728827b0044391413980221c9a089c01119f104460088d58821b004460541058022310207dc0111a5503d60088b4c81c7004466f40d980223552068c01119e903160088c9c817b00445c040a580222f2204cc011171902560088cbc812700446ab407b8022303200dc01b172901be008802f0bce04f201dcd0f002233cc10e8bce8017002c008806f031600ea037c011001600ec037838f0aa2001c2b981a480df004400581270075016e008822a806f00dc162405980221542023c6eb116501060018a9b053a0ca425a40258caa18e431b804f0eb619b43388043002233d4012835d02f10096008802f0ab62f246798047008232745c6833d004a016202bc0110315013e0088cfc8083004402081d10179012600587608087004405e402f802233da015cc6904fa338a014c00b0ecd005e1058011802e083401d802f01a20b8c001802918ea2a6c5698fef1596005c0178c75041a00ec00882c709ce01244f94017841a00ec00184a5041a000c01d8ad28023010c02782cd0056015c0178bab008600446ec8bef102e2fec243804f0292127406c4011802e00bc008404f802e00bc0274057802e00bc0a28043059a013e01d81fd0781010e00b802f03c600461e08010805700ac00b80430023004411740438056005c01783c0805700c4021803b061a013c0178031008600440f19193035a15640158d210b8a00ec02d800300f614ec17186f100ae17c441a87a103e608dc8828ca90eee0784416802880b7000c048890a8057013c01881e3035a15646ec8043002200bc067848500f600440178d211a161714015809903aa1dd437885ec809f005c0178cc880870d1400b802f1a4205ac5ec4017809e01bc04a801702522d9c0bb82530cf9005e05280170a7e016c10681d5012a1b94299806f044600ec01780d101c603145c382c5028a1b1c1748eb3239e406c021871d01260922071c0a500b608340378223007603d2052c0170a7602541278651001e073405290ee802f038c10681d5012a00bc1348651239e1b942998087003a24d400b822301a203ec02140e3841a075404a802f04d2194437285330446004438e90b902250316106803b07d10296160806e80b7038c06281d50dca0834008802f00b61c8427e80950b0601bc299803b058a1b1c1748777020a18dc33781c5014904162c1825b0b79038e062820d012a2d9c01d81e904fd0316017820d03aa016c008805700de02545b38a7880b702542ec81d50dca050c017871d0ad207bc02d4095805e0754372921b041a1d4401d82c5012a07a40628251248a03940bc40c5805e0754372921b00de083401d82c5012a07a43a68f89041a0754017803b0dca1d441a891cf243601bc162809503be07a43a686c1099e134c2998143018a149400e8f8d021e05b415a40c5841a09dc111802f01a224d4103901501c501be106806f005e013c63a80c4812b0834008802f0cf202540be406f841a01ba04ac0951a3503ee01791430f1e1d3a061c31b018503d63bb806d03d5025669086571a49024e01780d116c62d041418b3680fb00d486e40798ade174c178407780062a6c56b832d0969015e2818c9880330514193400b80ae0064005803b005e0f241054057803200bc00581e30415011635286a702010066017800b04160064017819d06c200bc005803b063a0dfc1c2828d008900661b08019001600ec01781e7030e0c741bf8385008a0afc24f84bf09ce1aec28080e5065e1d541004045837200ea00dc21d16fd0066017800b012a00ec0ce801e801700ec0178019001617ac00d822b0ae6477c18e837f032d006e02280190bd60d8400d807900750066082801b007600bc03b85d300fa024c1a5801900ae09343954093807600bc03e8b23008a01dc291847d0e060e8a03ec04500ee0414291847d003600ec03e882b0d761c0c29a83a280ef0414022803b005e08ac2b983450f2e1c348dc82f08037041403b84e7008a148c944802f0076024c11585d31646208423e801b01ea04341788513010e1c3419c849b068e0b5401f812b058647b413a8a2480ef01dc38986ad022201dc28180fa80ef00ec01781111646046411580770a26))) (q (q (ReplayFast.packedGroup 6 0x23c230846b012a007c00b8043005e07940ed811300de176411b8203015a001c0d7409581ae007e05e805b02de007c88e801f03920314068401f817a05bc047805b0ae6119c0fa83a7018a033c04c809500b6076c00f40c582de02f402d808f0ce605e4062854503ca1be20bcc16f0ce602f40fd805a82df03bc04740c58ace19cc233884e817b0314072408f8236023c0bc811a811f023c05e41538dca051a089c16f0225034604c815301a105e606d80a4818b020c1c7409f82f2145204ac0d1018a0254089809f0149069610c844081cb0394069811a82a70eb40a9416f8cae0342097c12f02dd046e00181ce8047110c228802281ab070c0444065802207dc0be8003038a050c0b6828701261af43b9837b04e206948328201011625f417f405f80f2024a004c6c7069a068c02f8009105a055c032805a80832f6408d80d51809002e0058040806f002c01b4077801601da076c00b01d9073e005890a838b002c54d418180160602004c00b0011070e0058256809b002c02641bd80160a720ddc00b098906de00581e0835b002c1c541a380161a6a0cec00b1ba5065e00588ac8317002c87541678016059a0bac00b22a505ce0058db082db002c1624169801627a20a6c00b119d052e0058ac88293002c1664139801629da099c00b0ec9045600583568203002c1a940fb801626c207bcb8703d607ca073c301050d0376005876281b314d40ef40d786de005a03ac47d00ea374205dc00b03b902ce00584b6814f002c56b40a180163c7a044c00b158d019e00591b080ab002c044404789fe143c09c402d80160b1a015c00b02fe18e49108e531daa065c81680470d8a13fc0b9810103f2052a011cf8f039100460058011005607dc0e480890126137c001808b15361af409940118016004401580550b5e0d34016802318ea3d8c01280dd0ce219b4017809701b203dc6ea814907ea030a008c00b039200ac02a8169012616bc1a685970b4a07cc016802318ea3d8c01280dd0ce2019c04b801101ee3752049c00b0515018631b91d680ab015401581e880ab16bc015c00b00062b4c0308a9b0d7a081c0e4817d24a6002c001802b03de07240498ad309be081c0be859f0a66015448581ed04de061405080a7239e02cc281850d02ae039c328844122ee0e541d88371074902ce37281750e86257c8bb40a780160284001820702fa00ac0f7809315a6072402a890b04de06140f680610b3e1b9429980a701661784256895f08ea45dc21f84ff0a1212f426883a1073e051c74b8d8b19ba32e411d8c0e8167002c001820702fa2b4c0e4805503da018454d86bd09be167c66940a780160284001820702fa00ac0f78ad303920154485826f030a07b40308a9b0d7a137c2cf815502ae48f428885030392137c2cf81ad0d261b3442c88450cc6186c21e91770526050c02d82450041028600586e5040e000c0be8ad30392167c0158061008201540f680a110b22114331861b0cca178402189a105422d5410880d702da0a8a050c00b02fa02840e440558016000c01581ef15a6018454d86bd0392137c103817d0b3e01540538185072e0ec41b880b30136097483088028167002c0e4817d15a62a6c31282eb127e0e5c2cf8a790a0602cc42888591d6a21147c2885f018502ce00581c902fa2b4c050c32315350156005800315a6018454d86bd0392081c0be8e570016000c0fb802b00c201045698a9b10a21ef402a893f1fe6022202ac00b016201540e4809300062b4c26f820702fa167c094806d14f23e940bb85110e8610f422084fb08860e5475b83a10762050c01f81dc80ab002c001802b03de01840fb804115a62a6c0e484df040e05f42cf81f31d9221443de888104d60222015c00b00062b4c0308a9b0d7a072426f820702fa167c3a98185072e00ac0f98ec9022a216449f85bf243a0154485402b8016000c3a9818515a6018454d86bd040e05f40e480a1121600ac30d8e5710b221146b8402b8dca0d3c3aa86c1040e1d4c05084730006029c03081f71e32002c39c80bb09a62a6c13c814301120a64135819d01f6068c01540a1801607240018753030a0e5c10380a7069e2b4c0308a9b0d7a05f4372921d015e24fc78c87932452047c17580b310b2108c30d83710b7e0b943aa88d30872149425f84d30d8a06f4028849909e20a6401a80a080c3002c0018ad30392081c0be859f0dca14cc1a6869b0c3605343a980a7030a0e5c0c589e903763c640db80610a0614346b981ad0bc2197c795883f07be3ad406184250386026c0e7418b80161d4c0c291d3121645b43f68eaa829b002c103869b00062b4c0e4817d0b3e05340538185072e186c1a6813502ee026c424414d8016000c0a6834d026a075c202890a829b002c00181ef040e1a6c1a6813503922b4c0be859f0146242c0f6826f030a0b042de8d0d085e05da049c00b040e1b940fb81c91bfa024c292820901120534001800b153605f4569826b0b3e3502049c00b0516000c005820704121b940e4817d0b3e024c0c581c506220af20c5c00b031607746b442098dca05cc70142078016081c14541a582860692103c00b0fc207dc1bb84c5034a000c565877314ed061600581848403002c49f41f7801612d20e4c00b039100960058dfd1ec61d9c06e802480ab168c22b805483e7002c1f44165875a) (ReplayFast.packedGroup 6 0x24c0c2801f1c9a12cc41f87bd00060072016c001107e3ad43de80030032030c0c08011012606ec11b886d030a007c3128e4d096600760fb800b0037360409c400180320604008801b0c3618940c2886d0032006c31281850302050c00e81090022195401c8129231211f42728399006a001c74e8525000249843a0821e803b000c049803b0375006e00180190186147c0c080110126050c0dd86550036214c3fa802d02360354048916d0cc619840f985970182060c100812909d201cc7bd837107fe44ec1ee818500760e643728535003a3a748c4838302aa1b0416b81a4805b006c42987b50032060400181bb005e1a4c020802d040101060088ed9008603fc02a8e0d03ed00be00d88511d6a000c00c80c30302004429a8655005e061400f90511c9a026c1ca8041005a0804013812909d2143426a817302ed00b609d802c808307dc173808b008204f2017c01101623d0c6dc82d3033a011200dc019030200440dd80930d7a1954017801b003e02c47a18db90a22009c6be847b011a1a4c2cb81f300e20114784819d1e7901160da80398b5e07a2013c003004d00be0c08093000606ec01c8041005e0744292803b80760dea017c655018216bc017404380aa0bbc0fb4039807201062f08660807f000c049803b9fde04e201cc1810caa024c33185a103e6165c00c81bb00521b940088093000601547f7837b09ca14940a386931afa0804094807324c200e47bd849502e900e60948ed90ffe3c3c12f401980be02ca00bc6930d2e022c0038527057a054a007c1830235003600c80d9000e00640168f81007215e45c48dd921ba375427281910066005c95986a5009a0004022815b009600ec0078063239a00341598197008611ac0fc811b01da0c9a01dc033032200e403a8f811baa15e45c4801921ba001c016804d042a005c95980450d4a056c025800100760e641dc804300820a042ee81f900a6047449d80cc807713941ec803b09aa065c235811b01a600fc021893b03f23792025c137009501367c080191baa139403a819303bd005e7c080390af22e2400c8dd509ca01d40c88007109a1d1c2e180171e160854139815b028d012e098803e80830174074811a806f06340be4019806600e403a8f811baa15e45c48019006e451c787803f8086014c0724037a5661a940708191000e0c5c383815b04360e6c88c91471e1e3e24072802103b602047a28594806b14cc36284d480333e0442680390af22e240708dd5032200cc003803500fa076c00c814702c60c5c0bf818b248e42f40994019821e1394007894d0256025416080070a261b9400c804302fe01dc01b811b08e20c9c04782d7022900660e5824304a2012c3fb8019023500d67c080390af22e240708dd5109a01d40c88033007e0504160810f09ca001c072808301020214021817f006a141c37286e7042a08a41cd92b700ee4b0c01b811b08e20c9c05b80b9022900de170806e806b058c0c5801c806700cc01a80370af23e046ea8b8900e6038201bc0350066001c02685751e3a0e4c039814300820c5c01b404d806a010486d8145093500d601a814f0083001c0dc403b855a489a01ac565077a00cc86d8035000e0c5c0a1804509ca11f40a4802d00e2064c35d40358286139423e8007005a08c4265825903bd005e07992b2800f001c04c81fd002d001e04c80ab006a174c102808706360264003870300fe046404f403580b615cc05a8098804f29e41004023898e1a7a00dc00301a9001e29380270082001c05284ff0086110c07c80eb004605f2003c0410a4a149c02c8f81004e0cd401a81c9000e00ec1d5801a80772f3410e8d08806b016405285250a4e3e0401384ff006a3e7c0be8093003e38f4026403580b20cd4003856d008214942938f81004e06ac02b80350e1e066c01d8aeb179a0fd45e940a5808214942938059004e110c08d80a5066a037a052c11b017607242218f81021213a41ea83d100e60e640ea8106808314942938059004e13fc3898719014a046c05d81c902363e042218127218e010433f92330b6a07fc65081068083049c19780408177114c06140a580b21c4c01380a503c6049c22180e901060892052c0590e2615cc19f812680b3005c38980588047007c19780230185009e01380170a4a149c05280271f0202ec0ec80c28177057c017403b843a058461640278e2600ec01380ab80fe016201dc7130a4a149c7c08058804f1c4c02c87130076149c68580270156049a013c0a50e2600ec29381271732346c86383ad039211ac013403b80761c4c68940a5817a149c2928003002e3e045e680a502fa02ec0f3802e8177179c04440a58a4a029405e803b08d6000c29380ba817b029429285270e262fc4093805901563e04863857317e62fbc23581c9075a02d45c140a597b214942938713002e00ec0848f81014a11d405e83c909d206a47bd40bd89d201cc0f28f7a814b195407380a48133079c0034095873a06fc8b0802c811f0e8405f406f812601360b380b2804f036c08d401f8186111c0c24007811e007c0178099012a001c0e4816f00ae009c93380fd0cee05940ac4027803e0254017817d0bca013416e80270116149c0a3404d803e01340174007811e03bc047846b02fa023c230846b012a007c00b8043005e001c09181a9046e044c1e3806e800f)) (q (ReplayFast.packedGroup 6 0x5ec05980010276075c0069141038a053476a8753001e1dec049817d0296186c175800501c9003e006800f069e3cca007c34f001a05da002c00502350036057811a800f001c0154001800206f2005c00702fd001603481c88003017c0598001026a001400181850286060403086c700220d340be918907321e640d6809306f618f402a8ead0d3a36b4429923703e6042420b84e900e61204011821b1e6100260ae8054800b08dc0018419000a046c04e80090016003400b8313001e004c053862703ee1b7c8a781c710e621d443b80c31cda38444118805196e113418581c9002a022c2d7809302120cec1c6837a802b000c29381470196024c349837b09b63a0a007c0170626003400580090caa001408d809d0006050c053862703ee1b7c8a781c710e621d443b80c31cda36b44118805196e113418581c9002a003c0868c110b5e0bdc293814701960c3c049869306f620dc35c84db0d9a146c6e6848d0912156c0858368802b07342d7807a801f0024001800f002e0c4c00580a7000a046c00081f70dbe071c061809d0c4e453c43b8805089a072423288731cda32dc1858dad026a08dc3368097034e11941858003028605c409785110029005e0028031002e32d400040178016000c11b8005083203240538627000204d4004811b013a29ec42e851103ee03b406386df229e071c4398877018639b46d68805196e113418581c908ca00561c3801505bd0036289850f0db214040058009000a046c04e8003001a0c4c05386271b56071c0fb887310ee030c7368805196e11341f581c8802b0dec1b8848b09920802007c00500610036002800114f600c2005c0050062002400087e1000a16bc60b8024801308dc20c8009006e193c0998d24801305f400086c7000a046c20c8237012609bc0e48009019204d41a6882d10ba1434063882709d2075a004c005023600040eb8031025a109a002c00502fa189420c82370006002c045800703ee002432780a7026604441ac8089057a149c0e68047027a0b7465882db01e100260fb800b0116024c001814d000a106400082370a661b1c3728019026a0024008834d0146068c10080ad0abe015408182ef001a048408b86af0d3a0412006c47d0a4a47346d984e5007a16340ab81551b6e42d4010906f041d002e0fb86f10126000c0a6800502fa189420c8001046e0bdc173800b0112002403c80fa80130024008400b8c9e01240884005800600140338003029a00041a681f100210016001800501120034005808a800b000c05380050392067c0fb40058002005c0458093000a01e40598135000611ac00680890a3e001c0bf8195046e1adc0fb80ed02a21b7c17a809b233a04ba006c007002a0702002c003014d00060b68001001a017c0598129000605340dd801b046e003c08d806d01421ffc04980a9053e0dec7f78004801f003c0dd80030002029c19b802710ee201400d800d00d6049406181c908ca01cc2da83d506fa00fc1bd4001801e017c059800100ca046c04e800d002213a409481bb003600bc061851f0122007c03985b5005a00740fb402d8f021e1c75a87f9048d007e02f80b30002019408d8003001a006c0dd802f0186024411b81b7003e1d5c9528bba803f017c059800100ca046c11b8003036e003400d81bb005e030c048801109d2024c29a808b005a0dec23e91d1003d00b635e802c805f000c0a680930d7a00440cc833b01160dec016d06d03ed009e31391ba803700040be400f800205f400d81c9004e061402f81bb0166003437081f30366000c0a180a704da1afc19b811b001e00b4049400f991a003c30d824a805b003437081f30006050c136811b014e06cc29884e9046e030c048802d005e443c5db402f872200cc7e6402d83e60cdc0d982370006022c06e89cf06f611f48e88ca8804f003400d81c909d2000411b8533030a0ed40d086e109fe14240f991d100be06ec0d980b300ca050c061811b030e024400fc5af02d5006e00d83a70032000c00880a68037000c0e281f7186a0152006c00d03be000400180a700ca0422006c1df0002000c296817d001a07141008143030a047c35f833703ae046c058801b0116001c0bf809309c6007c43a87350e62186c27990d51052165c109401f80021cb40be800702fe118c05882371c8e20cc0f981d302020dca006c003040206ec31380010e5a05f40ef86bf066e1cd443a88771046391c402883303e6006c045800702fe024c0c18d7d08f6108408d86930b2e06c409e818f01863e140e48f9f00e2003407b401b80021cb40be80178de2002e2f18004800306ec32a80030032050c0498181002200040058017003625cc01d401780061a4c00b8e3706f5006e0018201023e024c271801108ce050c6be885310b636b43be900306f613943b4837d1c6e03fc09f805103ee3bcc25382410115002e08481f7037600640c0801109d2002c039852900aa09ac17780e2801f026c04e8d9f0309002e00c8003046e007c07a4001803206040088093037608dc00180c3000220fc42088430f7a1e0c411801b0236003c100812903ee002c00e84ab02d1007603984e90006054400e801f85de04e200ec0910a3e100200dc001107e1ef400c81810022024c0dd8237000600b400e80b11e860b4c2888313004e07dc08f801a803b186c41f8eb50186) (q (ReplayFast.packedGroup 2 0x7dc0048093000200140be8055000600347568fef0d3a36b40dd8853058248dc0f94005801606540034003800a000c100400d800a000c100800306f6000c0a68001012601e4059812903ee00241a781890ef5001e3ab8006800b00142d78183009e00040bd80b3000a00a406e8639001d00160fb80090006) (ReplayFast.packedGroup 0 0xaa003404984db0002022c19281f68003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31968 : (runProg 6 (evenMask 217) (s31968,get4 s31968 0) p31968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 57] [40] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h48 h64 h70 h78 h88 h90 h92 h93 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31968 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1090 u93 93),(R (R Z5426 u48 48) u112 112),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1966,(R (R Z7110 u24 24) u88 88),Z1966,Z1966⟩,Z2774⟩,⟨⟨(R u65 Z231 65),(R (R Z4029 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1314,(R (R Z5622 u90 90) u124 124),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7456,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u14 Z466 14),(R Z4815 u93 93),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u14 Z1536 14),(R Z5850 u124 124),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u109 Z2316 109),(R (R Z7663 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3185⟩,⟨⟨(R u16 Z782 16),(R Z5235 u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1771,(R Z6722 u70 70),Z1771,Z1771⟩,(R u49 Z2588 49),Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1121 u24 24),Z5475,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2018,(R (R Z7215 u24 24) u88 88),Z2018,Z2018⟩,Z2795⟩,⟨⟨Z323,(R (R Z4236 u48 48) u112 112),Z323,Z323⟩,⟨(R Z1383 u28 28),(R (R Z5682 u48 48) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2210 43),(R (R Z7506 u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2966⟩,⟨⟨(R u43 Z528 43),Z4928,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1579,(R (R (R Z6054 u24 24) u70 70) u88 88),Z1579,Z1579⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3205⟩,⟨⟨Z906,Z5256,Z906,Z906⟩,⟨(R u107 Z1828 107),Z6851,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2646,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1163,(R (R Z5527 u48 48) u112 112),Z1163,Z1163⟩,⟨Z2048,Z7263,Z2048,Z2048⟩,Z2830⟩,⟨⟨Z346,(R (R (R Z4452 u48 48) u90 90) u112 112),Z346,Z346⟩,⟨(R u92 Z1447 92),(R (R (R Z5745 u48 48) u93 93) u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2230 107),(R (R Z7571 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u92 Z594 92),(R (R Z5024 u48 48) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1605,(R Z6346 u64 64),Z1605,Z1605⟩,⟨(R u113 Z2509 113),(R Z7726 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3244⟩,⟨⟨Z979,(R (R (R Z5304 u48 48) u112 112) u124 124),Z979,Z979⟩,⟨Z1870,(R Z6964 u70 70),Z1870,Z1870⟩,(R u49 Z2682 49),Z3575⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,⟨(R Z1196 u88 88),(R (R Z5580 u48 48) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2082,(R Z7422 u64 64),Z2082,Z2082⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u16 Z371 16),(R (R Z4693 u48 48) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1491,(R (R Z5807 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u43 Z2251 43),(R (R Z7635 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u14 Z688 14),Z5196,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u92 Z1658 92),Z6518,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2530 49),(R Z7811 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3312 u124 124)⟩,⟨⟨Z1025,Z5362,Z1025,Z1025⟩,⟨(R u45 Z1905 45),(R Z7001 u70 70),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2734,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5437 u90 90),Z1095,Z1095⟩,⟨Z1970,Z7125,Z1970,Z1970⟩,Z2778⟩,⟨⟨(R u65 Z239 65),Z4058,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1324,(R (R (R Z5643 u48 48) u90 90) u112 112),Z1324,Z1324⟩,⟨Z2176,Z7462,Z2176,Z2176⟩,(R u113 Z2924 113)⟩,⟨⟨(R u14 Z476 14),(R (R (R Z4854 u48 48) u93 93) u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1560,(R (R Z5855 u48 48) u112 112),Z1560,Z1560⟩,⟨(R u109 Z2322 109),(R (R Z7669 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3191⟩,⟨⟨Z830,(R Z5240 u90 90),Z830,Z830⟩,⟨Z1777,(R (R Z6794 u24 24) u88 88),Z1777,Z1777⟩,(R u113 Z2605 113),Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,(R (R Z5483 u48 48) u112 112),Z1139,Z1139⟩,⟨Z2025,(R (R Z7229 u24 24) u88 88),Z2025,Z2025⟩,Z2809⟩,⟨⟨Z331,(R Z4318 u90 90),Z331,Z331⟩,⟨(R u92 Z1388 92),(R (R (R Z5699 u48 48) u112 112) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2214 43),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 Z545 107),Z4946,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1583,(R (R Z6098 u64 64) u70 70),Z1583,Z1583⟩,⟨(R (R Z2381 u78 78) u112 112),Z7697,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3209⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5263 u48 48) u93 93) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1849,(R (R (R Z6905 u24 24) u70 70) u88 88),Z1849,Z1849⟩,Z2660,Z3527⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1172 u24 24),(R (R Z5539 u93 93) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2053,Z7269,Z2053,Z2053⟩,Z2834⟩,⟨⟨Z350,(R (R Z4496 u48 48) u112 112),Z350,Z350⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R Z5769 u48 48) u112 112),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u107 Z2235 107),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u92 Z611 92),(R (R Z5037 u48 48) u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1615,(R Z6398 u64 64),Z1615,Z1615⟩,⟨(R u113 Z2513 113),Z7772,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3252⟩,⟨⟨Z985,(R (R Z5322 u48 48) u112 112),Z985,Z985⟩,⟨Z1879,(R (R (R Z6973 u24 24) u70 70) u88 88),Z1879,Z1879⟩,(R u49 Z2699 49),Z3591⟩⟩,⟨⟨⟨Z180,Z3877,Z180,Z180⟩,⟨Z1254,(R (R (R Z5593 u48 48) u90 90) u112 112),Z1254,Z1254⟩,⟨Z2091,(R (R Z7428 u24 24) u88 88),Z2091,Z2091⟩,Z2868⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (R Z4697 u48 48) u112 112) u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u14 Z1522 14),(R (R Z5818 u48 48) u112 112),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u107 Z2277 107),(R (R Z7640 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z750,(R Z5205 u124 124),Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6594,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7826 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3325⟩,⟨⟨(R u92 Z1035 92),(R (R Z5377 u48 48) u112 112),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 Z1930 109),(R (R Z7008 u64 64) u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2754,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R (R Z5449 u48 48) u112 112),Z1103,Z1103⟩,⟨(R Z1992 u70 70),Z7167,(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2782⟩,⟨⟨(R u14 Z262 14),(R (R Z4103 u48 48) u112 112),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1328 u28 28),(R (R Z5647 u90 90) u124 124),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2196,(R Z7482 u64 64),Z2196,Z2196⟩,Z2942⟩,⟨⟨Z500,(R (R Z4889 u48 48) u112 112),Z500,Z500⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R Z5865 u48 48) u112 112),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u109 Z2326 109),(R (R Z7675 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3197⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5246 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R (R Z6823 u24 24) u88 88),Z1781,Z1781⟩,(R u113 Z2616 113),Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5501 u48 48) u112 112),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2034,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2034,Z2034⟩,Z2818⟩,⟨⟨Z335,(R (R Z4350 u48 48) u112 112),Z335,Z335⟩,⟨(R u92 Z1392 92),(R Z5716 u93 93),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2222 43),Z7531,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u107 Z554 107),(R (R Z4974 u48 48) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1587,Z6225,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7703,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z936,(R (R Z5272 u48 48) u112 112),Z936,Z936⟩,⟨Z1858,(R Z6937 u70 70),Z1858,Z1858⟩,Z2667,Z3540⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1188,(R (R Z5554 u48 48) u112 112),Z1188,Z1188⟩,⟨Z2061,(R Z7286 u64 64),Z2061,Z2061⟩,Z2838⟩,⟨⟨Z354,(R (R Z4572 u48 48) u112 112),Z354,Z354⟩,⟨Z1468,(R (R Z5779 u48 48) u112 112),Z1468,Z1468⟩,⟨(R u107 Z2239 107),Z7597,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5046,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1619 u93 93),(R (R Z6462 u24 24) u88 88),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u113 Z2517 113),Z7776,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3261⟩,⟨⟨Z992,(R (R Z5335 u48 48) u112 112),Z992,Z992⟩,⟨Z1884,(R (R (R Z6977 u24 24) u70 70) u88 88),Z1884,Z1884⟩,(R u113 Z2713 113),Z3596⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,⟨Z1267,(R (R (R (R Z5603 u48 48) u90 90) u93 93) u112 112),Z1267,Z1267⟩,⟨(R Z2099 u112 112),(R (R Z7432 u24 24) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2874⟩,⟨⟨Z429,(R (R Z4702 u48 48) u112 112),Z429,Z429⟩,⟨Z1526,(R (R Z5830 u48 48) u112 112),Z1526,Z1526⟩,⟨(R u45 Z2306 45),(R (R Z7653 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3158⟩,⟨⟨(R Z772 u80 80),Z5221,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1731,Z6624,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z7851 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3351⟩,⟨⟨Z1056,(R (R Z5398 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1943,(R (R Z7026 u64 64) u70 70),Z1943,Z1943⟩,Z2759,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R (R (R Z5459 u48 48) u93 93) u112 112),Z1113,Z1113⟩,⟨Z1996,Z7193,Z1996,Z1996⟩,Z2786⟩,⟨⟨Z270,Z4216,Z270,Z270⟩,⟨Z1371,(R Z5662 u93 93),Z1371,Z1371⟩,⟨Z2203,Z7493,Z2203,Z2203⟩,Z2959⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4897 u48 48) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1575,(R Z5869 u124 124),Z1575,Z1575⟩,⟨(R u45 Z2335 45),(R (R Z7680 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3201⟩,⟨⟨Z883,Z5251,Z883,Z883⟩,⟨(R u107 Z1815 107),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2633,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1159,(R (R Z5510 u90 90) u93 93),Z1159,Z1159⟩,⟨Z2043,(R Z7247 u64 64),Z2043,Z2043⟩,Z2822⟩,⟨⟨Z342,(R (R Z4404 u48 48) u112 112),Z342,Z342⟩,⟨Z1398,(R (R (R Z5733 u48 48) u93 93) u112 112),Z1398,Z1398⟩,⟨(R u107 Z2226 107),Z7552,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z559,(R Z4999 u124 124),Z559,Z559⟩,⟨Z1591,(R (R Z6302 u24 24) u88 88),Z1591,Z1591⟩,⟨(R u49 Z2505 49),Z7709,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3238⟩,⟨⟨Z959,(R (R Z5287 u48 48) u112 112),Z959,Z959⟩,⟨Z1864,(R Z6950 u70 70),Z1864,Z1864⟩,(R Z2676 u124 124),Z3569⟩⟩,⟨⟨⟨Z164,Z3862,Z164,Z164⟩,⟨Z1192,(R (R Z5572 u48 48) u112 112),Z1192,Z1192⟩,⟨Z2076,(R (R Z7411 u24 24) u88 88),Z2076,Z2076⟩,Z2843⟩,⟨⟨Z360,(R (R Z4673 u48 48) u112 112),Z360,Z360⟩,⟨Z1487,(R Z5786 u124 124),Z1487,Z1487⟩,⟨(R u43 Z2244 43),Z7608,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5050 u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1624 u93 93),(R (R Z6480 u24 24) u88 88),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨Z2522,(R Z7795 u64 64),Z2522,Z2522⟩,Z3294⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5348 u90 90),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1888,(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),Z1888,Z1888⟩,(R u113 Z2720 113),Z3616⟩⟩,⟨⟨⟨Z191,Z3885,Z191,Z191⟩,⟨(R Z1304 u90 90),(R (R Z5614 u90 90) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7443 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u65 Z446 65),(R (R Z4746 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u14 Z1531 14),(R (R Z5843 u48 48) u112 112),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u45 Z2312 45),(R (R Z7657 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z776,Z5225,Z776,Z776⟩,⟨Z1755,(R Z6697 u64 64),Z1755,Z1755⟩,(R u113 Z2558 113),Z3403⟩,⟨⟨Z1072,(R (R Z5410 u48 48) u112 112),Z1072,Z1072⟩,⟨Z1959,(R (R Z7035 u64 64) u70 70),Z1959,Z1959⟩,Z2769,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1091,(R (R Z5432 u90 90) u93 93),Z1091,Z1091⟩,⟨Z1967,(R (R Z7112 u24 24) u88 88),Z1967,Z1967⟩,Z2775⟩,⟨⟨(R u65 Z232 65),(R (R Z4030 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,(R (R (R Z5627 u48 48) u90 90) u112 112),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7457,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u14 Z471 14),(R (R Z4821 u48 48) u112 112),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1537,Z5852,Z1537,Z1537⟩,⟨(R u109 Z2317 109),(R (R Z7664 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3186⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z5236 u90 90) u93 93),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1772,(R (R Z6730 u64 64) u70 70),Z1772,Z1772⟩,(R u113 Z2602 113),Z3452⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨Z1126,(R (R Z5476 u48 48) u112 112),Z1126,Z1126⟩,⟨Z2020,Z7216,Z2020,Z2020⟩,Z2796⟩,⟨⟨Z328,Z4274,Z328,Z328⟩,⟨(R Z1384 u28 28),(R (R Z5688 u48 48) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2211 43),(R (R Z7507 u24 24) u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2971⟩,⟨⟨(R u43 Z531 43),Z4931,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1580,(R (R (R Z6056 u24 24) u70 70) u88 88),Z1580,Z1580⟩,⟨(R u109 Z2360 109),(R (R Z7685 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3206⟩,⟨⟨Z921,Z5257,Z921,Z921⟩,⟨(R u107 Z1830 107),(R Z6862 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2647,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1164,(R Z5529 u124 124),Z1164,Z1164⟩,⟨Z2049,(R Z7264 u64 64),Z2049,Z2049⟩,Z2831⟩,⟨⟨Z347,(R (R Z4493 u48 48) u112 112),Z347,Z347⟩,⟨(R u92 Z1456 92),(R (R (R Z5746 u48 48) u93 93) u112 112),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2232 107),(R (R Z7573 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u92 Z599 92),(R (R Z5031 u48 48) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1606,(R Z6348 u64 64),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z7729 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3246⟩,⟨⟨Z980,(R (R Z5305 u48 48) u112 112),Z980,Z980⟩,⟨Z1875,(R Z6967 u70 70),Z1875,Z1875⟩,(R u49 Z2687 49),Z3578⟩⟩,⟨⟨⟨Z177,Z3874,Z177,Z177⟩,⟨(R Z1197 u88 88),(R Z5584 u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2085,(R (R Z7423 u24 24) u88 88),Z2085,Z2085⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z386,(R (R Z4694 u48 48) u112 112),Z386,Z386⟩,⟨Z1519,(R (R (R Z5808 u48 48) u112 112) u124 124),Z1519,Z1519⟩,⟨(R u43 Z2252 43),(R (R Z7637 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u14 Z696 14),(R Z5197 u93 93),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u92 Z1664 92),(R Z6530 u64 64),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u49 Z2531 49),(R Z7816 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u92 Z1029 92),(R Z5364 u93 93),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u109 Z1918 109),(R Z7002 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2748,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R (R (R Z5438 u48 48) u90 90) u112 112),Z1100,Z1100⟩,⟨Z1981,Z7142,Z1981,Z1981⟩,Z2779⟩,⟨⟨(R Z244 u70 70),(R Z4070 u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1325,(R (R (R (R Z5644 u48 48) u90 90) u112 112) u124 124),Z1325,Z1325⟩,⟨Z2177,(R Z7467 u64 64),Z2177,Z2177⟩,(R u113 Z2928 113)⟩,⟨⟨(R u14 Z477 14),(R (R Z4863 u48 48) u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R Z5856 u48 48) u112 112),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3193⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5242 u48 48) u90 90) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,(R (R Z6806 u24 24) u88 88),Z1778,Z1778⟩,(R u113 Z2612 113),Z3458⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5494 u48 48) u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2028,(R (R Z7230 u24 24) u88 88),Z2028,Z2028⟩,Z2815⟩,⟨⟨Z332,Z4322,Z332,Z332⟩,⟨(R u92 Z1389 92),(R (R Z5700 u48 48) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2216 43),Z7513,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨(R u107 Z547 107),(R (R Z4947 u48 48) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1584,Z6174,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7699,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3210⟩,⟨⟨Z932,(R (R Z5265 u93 93) u124 124),Z932,Z932⟩,⟨Z1850,(R (R Z6916 u64 64) u70 70),Z1850,Z1850⟩,Z2661,Z3531⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3833,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1173 u24 24),(R Z5541 u93 93),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2055,Z7270,Z2055,Z2055⟩,Z2835⟩,⟨⟨Z351,(R (R (R Z4534 u48 48) u93 93) u112 112),Z351,Z351⟩,⟨(R (R u92 Z1464 92) u124 124),(R (R Z5774 u48 48) u112 112),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u107 Z2236 107),Z7579,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z613 u80 80),(R (R Z5042 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1616,(R (R Z6402 u24 24) u88 88),Z1616,Z1616⟩,⟨(R u113 Z2514 113),Z7773,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3255⟩,⟨⟨Z986,(R Z5324 u124 124),Z986,Z986⟩,⟨Z1880,(R (R (R Z6974 u24 24) u70 70) u88 88),Z1880,Z1880⟩,(R u49 Z2700 49),Z3593⟩⟩,⟨⟨⟨Z182,Z3878,Z182,Z182⟩,⟨Z1255,(R Z5594 u90 90),Z1255,Z1255⟩,⟨Z2094,(R (R Z7429 u24 24) u88 88),Z2094,Z2094⟩,Z2869⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z4698 u48 48) u112 112) u124 124),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1523,(R (R Z5823 u48 48) u112 112),Z1523,Z1523⟩,⟨(R u45 Z2299 45),(R (R Z7641 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z762,Z5207,Z762,Z762⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6600 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7842 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3328⟩,⟨⟨(R Z1038 u88 88),Z5378,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1931 109),(R Z7009 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2756,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,Z5453,Z1104,Z1104⟩,⟨(R Z1993 u70 70),(R Z7171 u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2783⟩,⟨⟨Z263,(R (R Z4104 u48 48) u112 112),Z263,Z263⟩,⟨(R Z1330 u28 28),(R Z5653 u93 93),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2197,(R Z7487 u64 64),Z2197,Z2197⟩,Z2946⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4894 u48 48) u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1572,(R (R (R Z5866 u48 48) u112 112) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3198⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5247 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R (R Z6824 u24 24) u88 88),Z1782,Z1782⟩,(R u113 Z2617 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1146 u70 70),(R (R Z5502 u48 48) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2035,Z7239,Z2035,Z2035⟩,Z2819⟩,⟨⟨Z336,(R (R Z4352 u48 48) u112 112),Z336,Z336⟩,⟨(R u92 Z1393 92),(R (R (R Z5720 u48 48) u93 93) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2223 43),Z7534,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4986 u48 48) u90 90) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,Z6226,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7704 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z941,(R Z5274 u124 124),Z941,Z941⟩,⟨Z1859,(R Z6942 u70 70),Z1859,Z1859⟩,Z2670,Z3563⟩⟩,⟨⟨⟨Z151,Z3859,Z151,Z151⟩,⟨Z1189,(R (R Z5561 u48 48) u112 112),Z1189,Z1189⟩,⟨Z2062,(R Z7291 u64 64),Z2062,Z2062⟩,Z2839⟩,⟨⟨(R u16 Z355 16),(R (R Z4604 u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1471,(R (R (R Z5780 u48 48) u112 112) u124 124),Z1471,Z1471⟩,⟨(R u107 Z2240 107),Z7601,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u45 Z634 45),(R (R Z5047 u48 48) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1620 u93 93),(R (R Z6464 u24 24) u88 88),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2518 113),Z7777,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3262⟩,⟨⟨Z993,Z5339,Z993,Z993⟩,⟨Z1885,(R (R (R Z6978 u24 24) u70 70) u88 88),Z1885,Z1885⟩,(R u113 Z2714 113),Z3613⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,⟨Z1296,(R (R (R Z5605 u90 90) u93 93) u124 124),Z1296,Z1296⟩,⟨(R Z2100 u112 112),(R (R (R Z7433 u24 24) u64 64) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2878⟩,⟨⟨(R u65 Z434 65),(R (R Z4704 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u14 Z1527 14),(R (R Z5831 u48 48) u112 112),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u45 Z2307 45),(R (R Z7654 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3176⟩,⟨⟨(R Z773 u80 80),(R Z5222 u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1742,(R Z6626 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R Z7852 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3357⟩,⟨⟨Z1065,(R (R Z5403 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1953,(R (R Z7030 u64 64) u70 70),Z1953,Z1953⟩,Z2760,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R Z5461 u93 93) u124 124),Z1114,Z1114⟩,⟨Z1999,Z7197,Z1999,Z1999⟩,Z2787⟩,⟨⟨Z300,(R (R Z4233 u48 48) u112 112),Z300,Z300⟩,⟨Z1372,(R (R Z5667 u48 48) u112 112),Z1372,Z1372⟩,⟨Z2204,(R Z7500 u64 64),Z2204,Z2204⟩,Z2961⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4921,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1576,(R (R Z5984 u24 24) u88 88),Z1576,Z1576⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3202⟩,⟨⟨Z894,(R (R Z5253 u48 48) u112 112),Z894,Z894⟩,⟨(R u107 Z1818 107),(R Z6838 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2636,Z3500⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3823,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1160,(R (R (R Z5516 u48 48) u90 90) u112 112),Z1160,Z1160⟩,⟨Z2044,Z7257,Z2044,Z2044⟩,Z2823⟩,⟨⟨Z343,(R (R (R Z4449 u48 48) u90 90) u112 112),Z343,Z343⟩,⟨Z1412,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1412,Z1412⟩,⟨(R u107 Z2227 107),(R (R Z7567 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3007 43)⟩,⟨⟨Z565,(R Z5006 u93 93),Z565,Z565⟩,⟨Z1592,(R (R Z6304 u24 24) u88 88),Z1592,Z1592⟩,⟨(R u113 Z2506 113),(R Z7711 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3239⟩,⟨⟨Z967,(R (R Z5293 u48 48) u112 112),Z967,Z967⟩,⟨Z1866,(R (R Z6958 u64 64) u70 70),Z1866,Z1866⟩,(R Z2678 u124 124),Z3570⟩⟩,⟨⟨⟨Z172,Z3863,Z172,Z172⟩,⟨Z1193,(R (R Z5577 u48 48) u112 112),Z1193,Z1193⟩,⟨Z2078,Z7412,Z2078,Z2078⟩,Z2846⟩,⟨⟨(R u16 Z364 16),(R (R Z4674 u48 48) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1488,(R (R Z5791 u48 48) u112 112),Z1488,Z1488⟩,⟨(R u43 Z2245 43),(R Z7611 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z5052,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1625,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R Z7796 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3299⟩,⟨⟨(R u92 Z1017 92),(R (R Z5349 u90 90) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1889,(R Z6983 u70 70),Z1889,Z1889⟩,(R u113 Z2725 113),Z3617⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5615 u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7453,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u65 Z449 65),(R (R Z4779 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1532,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1532,Z1532⟩,⟨(R u109 Z2313 109),(R (R Z7658 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R Z5230 u48 48) u112 112),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1756,(R Z6705 u64 64),Z1756,Z1756⟩,Z2574,Z3434⟩,⟨⟨Z1078,(R (R Z5411 u48 48) u112 112),Z1078,Z1078⟩,⟨Z1962,(R (R Z7036 u64 64) u70 70),Z1962,Z1962⟩,Z2770,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1093 u93 93),(R Z5434 u90 90),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1968,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1968,Z1968⟩,Z2776⟩,⟨⟨(R u65 Z233 65),(R (R Z4031 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,(R (R (R Z5633 u48 48) u90 90) u112 112),Z1316,Z1316⟩,⟨Z2155,Z7459,Z2155,Z2155⟩,Z2916⟩,⟨⟨(R u14 Z472 14),(R (R (R Z4833 u48 48) u90 90) u112 112),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u14 Z1538 14),(R (R Z5853 u48 48) u112 112),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u109 Z2319 109),(R (R Z7665 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3188⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z5237 u90 90),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1774,(R (R Z6736 u24 24) u88 88),Z1774,Z1774⟩,(R u113 Z2603 113),Z3454⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z5477,Z1128,Z1128⟩,⟨Z2021,Z7225,Z2021,Z2021⟩,Z2797⟩,⟨⟨Z329,(R (R Z4294 u48 48) u112 112),Z329,Z329⟩,⟨(R Z1385 u28 28),(R (R Z5693 u48 48) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2212 43),(R (R Z7508 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2978⟩,⟨⟨(R u43 Z532 43),(R (R Z4932 u48 48) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1581,(R Z6058 u70 70),Z1581,Z1581⟩,⟨(R u109 Z2361 109),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3207⟩,⟨⟨Z928,(R Z5258 u93 93),Z928,Z928⟩,⟨Z1833,Z6869,Z1833,Z1833⟩,Z2648,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z5532 u93 93),Z1167,Z1167⟩,⟨Z2050,Z7266,Z2050,Z2050⟩,Z2832⟩,⟨⟨Z348,(R (R Z4494 u48 48) u112 112),Z348,Z348⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R Z5756 u48 48) u112 112),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u107 Z2233 107),(R (R Z7574 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u92 Z605 92),Z5032,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1607,(R (R Z6356 u24 24) u88 88),Z1607,Z1607⟩,⟨(R u113 Z2511 113),(R Z7732 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3248⟩,⟨⟨Z983,(R (R Z5306 u48 48) u112 112),Z983,Z983⟩,⟨Z1876,(R Z6969 u70 70),Z1876,Z1876⟩,(R u49 Z2688 49),Z3579⟩⟩,⟨⟨⟨Z178,Z3875,Z178,Z178⟩,⟨(R Z1198 u88 88),Z5586,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2087,(R (R Z7425 u24 24) u88 88),Z2087,Z2087⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z4695 u48 48) u112 112),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1520,(R (R Z5809 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u107 Z2270 107),(R (R Z7638 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z724,Z5198,Z724,Z724⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6532 u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z7817 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u92 Z1030 92),(R (R (R Z5368 u48 48) u93 93) u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z1924 109),(R Z7004 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2749,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R (R Z5440 u90 90) u124 124),Z1101,Z1101⟩,⟨Z1990,(R Z7144 u64 64),Z1990,Z1990⟩,Z2780⟩,⟨⟨(R u14 Z256 14),(R (R Z4101 u48 48) u112 112),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1326,(R (R (R Z5645 u48 48) u90 90) u112 112),Z1326,Z1326⟩,⟨Z2178,Z7474,Z2178,Z2178⟩,(R u113 Z2934 113)⟩,⟨⟨(R u14 Z478 14),(R (R Z4878 u48 48) u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z5863 u48 48) u112 112) u124 124),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u109 Z2324 109),(R (R Z7673 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3195⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5243 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,(R (R Z6820 u24 24) u88 88),Z1779,Z1779⟩,(R u113 Z2613 113),Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),(R (R Z5499 u48 48) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2029,(R (R Z7234 u24 24) u88 88),Z2029,Z2029⟩,Z2816⟩,⟨⟨Z333,(R Z4326 u93 93),Z333,Z333⟩,⟨(R u92 Z1390 92),(R (R Z5701 u48 48) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2217 43),Z7514,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨(R u107 Z548 107),Z4958,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1585,Z6206,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7701,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3211⟩,⟨⟨(R Z933 u90 90),(R Z5267 u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1853,(R Z6933 u70 70),Z1853,Z1853⟩,Z2664,Z3533⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,(R (R Z5546 u48 48) u112 112),Z1186,Z1186⟩,⟨Z2056,(R Z7271 u64 64),Z2056,Z2056⟩,Z2836⟩,⟨⟨Z352,(R (R (R Z4536 u48 48) u93 93) u112 112),Z352,Z352⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R Z5776 u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R u107 Z2237 107),Z7584,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z618,Z5043,Z618,Z618⟩,⟨Z1617,(R (R Z6458 u24 24) u88 88),Z1617,Z1617⟩,⟨(R u113 Z2515 113),Z7774,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3258⟩,⟨⟨Z988,Z5328,Z988,Z988⟩,⟨Z1882,(R (R (R Z6975 u24 24) u70 70) u88 88),Z1882,Z1882⟩,(R u113 Z2708 113),Z3594⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,⟨Z1258,(R Z5597 u90 90),Z1258,Z1258⟩,⟨(R Z2096 u112 112),(R (R Z7430 u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2871⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4699 u48 48) u112 112) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1524,(R (R Z5828 u48 48) u112 112),Z1524,Z1524⟩,⟨(R u45 Z2300 45),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z764,(R Z5211 u93 93),Z764,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6613,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7847 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3337⟩,⟨⟨Z1042,(R (R Z5385 u48 48) u112 112),Z1042,Z1042⟩,⟨(R u109 Z1936 109),(R Z7014 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2757,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z5455 u93 93),Z1105,Z1105⟩,⟨(R Z1994 u70 70),(R (R Z7190 u24 24) u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2784⟩,⟨⟨(R u14 Z265 14),Z4190,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1333 u28 28),(R (R (R Z5658 u48 48) u93 93) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2201,(R Z7488 u64 64),Z2201,Z2201⟩,Z2950⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4895 u48 48) u112 112) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1573,(R (R (R Z5867 u48 48) u112 112) u124 124),Z1573,Z1573⟩,⟨(R u109 Z2328 109),(R (R Z7678 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3199⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5248,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,(R (R Z6825 u24 24) u88 88),Z1784,Z1784⟩,Z2626,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5503 u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2038,Z7240,Z2038,Z2038⟩,Z2820⟩,⟨⟨Z340,Z4364,Z340,Z340⟩,⟨(R u92 Z1394 92),(R Z5721 u93 93),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2224 43),(R Z7538 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2999⟩,⟨⟨(R u107 Z557 107),Z4996,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1589,Z6227,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7706,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z953,Z5276,Z953,Z953⟩,⟨Z1861,(R (R Z6945 u64 64) u70 70),Z1861,Z1861⟩,Z2673,Z3564⟩⟩,⟨⟨⟨Z160,Z3860,Z160,Z160⟩,⟨Z1190,(R (R Z5567 u48 48) u112 112),Z1190,Z1190⟩,⟨Z2065,(R Z7292 u64 64),Z2065,Z2065⟩,Z2840⟩,⟨⟨Z357,(R (R Z4632 u48 48) u112 112),Z357,Z357⟩,⟨Z1477,(R (R Z5781 u48 48) u112 112),Z1477,Z1477⟩,⟨(R u107 Z2241 107),Z7603,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5048 u48 48) u112 112) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1621 u93 93),(R (R Z6474 u24 24) u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2519 113),Z7782,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3263⟩,⟨⟨Z999,(R Z5343 u90 90),Z999,Z999⟩,⟨Z1886,(R (R (R Z6979 u24 24) u70 70) u88 88),Z1886,Z1886⟩,(R u113 Z2718 113),Z3614⟩⟩,⟨⟨⟨Z188,Z3883,Z188,Z188⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5611 u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R Z2101 u112 112),Z7435,(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2880⟩,⟨⟨(R u65 Z437 65),(R (R Z4706 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1528,(R Z5835 u124 124),Z1528,Z1528⟩,⟨(R u45 Z2309 45),(R (R Z7655 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z774 u80 80),Z5223,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1745,Z6646,Z1745,Z1745⟩,(R u113 Z2556 113),Z3380⟩,⟨⟨Z1067,(R (R Z5408 u48 48) u112 112),Z1067,Z1067⟩,⟨Z1955,(R Z7032 u70 70),Z1955,Z1955⟩,Z2762,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R Z5463 u93 93),Z1115,Z1115⟩,⟨Z2009,Z7200,Z2009,Z2009⟩,Z2790⟩,⟨⟨Z310,(R (R Z4234 u48 48) u112 112),Z310,Z310⟩,⟨(R Z1381 u28 28),Z5671,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2205,(R (R Z7503 u24 24) u88 88),Z2205,Z2205⟩,Z2962⟩,⟨⟨Z512,Z4925,Z512,Z512⟩,⟨Z1577,(R Z6026 u64 64),Z1577,Z1577⟩,⟨(R u45 Z2337 45),(R (R Z7682 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3203⟩,⟨⟨Z897,Z5254,Z897,Z897⟩,⟨(R u107 Z1819 107),Z6849,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2639,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,(R Z5521 u93 93),Z1161,Z1161⟩,⟨Z2046,Z7260,Z2046,Z2046⟩,Z2827⟩,⟨⟨Z344,(R (R (R Z4450 u48 48) u90 90) u112 112),Z344,Z344⟩,⟨(R u92 Z1444 92),(R (R (R Z5743 u48 48) u93 93) u112 112),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2228 107),(R (R Z7569 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1603,Z6306,Z1603,Z1603⟩,⟨(R u113 Z2507 113),(R Z7717 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3241⟩,⟨⟨Z968,(R (R Z5298 u48 48) u112 112),Z968,Z968⟩,⟨Z1867,(R (R (R Z6959 u24 24) u70 70) u88 88),Z1867,Z1867⟩,(R Z2679 u124 124),Z3572⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,⟨Z1194,(R (R (R Z5578 u48 48) u112 112) u124 124),Z1194,Z1194⟩,⟨Z2079,Z7414,Z2079,Z2079⟩,Z2852⟩,⟨⟨Z366,(R (R Z4675 u48 48) u112 112),Z366,Z366⟩,⟨Z1489,(R (R Z5797 u48 48) u112 112),Z1489,Z1489⟩,⟨(R u43 Z2246 43),Z7618,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z5194,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z7799,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3305⟩,⟨⟨Z1018,(R Z5352 u93 93),Z1018,Z1018⟩,⟨Z1890,(R Z6988 u70 70),Z1890,Z1890⟩,(R u113 Z2726 113),Z3619⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z3954 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1312,(R (R (R Z5620 u48 48) u90 90) u112 112),Z1312,Z1312⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7454,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2890 u88 88)⟩,⟨⟨Z455,(R (R Z4794 u48 48) u112 112),Z455,Z455⟩,⟨(R u14 Z1533 14),(R (R Z5845 u48 48) u112 112),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 Z2314 109),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3183⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z5232 u124 124),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1768,(R Z6706 u64 64),Z1768,Z1768⟩,(R u49 Z2576 49),Z3437⟩,⟨⟨Z1084,Z5419,Z1084,Z1084⟩,⟨Z1964,(R (R Z7070 u24 24) u88 88),Z1964,Z1964⟩,Z2771,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1094 u93 93),(R Z5435 u90 90),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1969,Z7119,Z1969,Z1969⟩,Z2777⟩,⟨⟨(R u65 Z237 65),(R (R Z4032 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1317,(R (R (R Z5638 u48 48) u90 90) u112 112),Z1317,Z1317⟩,⟨Z2175,(R Z7460 u64 64),Z2175,Z2175⟩,(R u113 Z2921 113)⟩,⟨⟨Z475,(R (R Z4844 u48 48) u112 112),Z475,Z475⟩,⟨(R u14 Z1539 14),(R (R (R Z5854 u48 48) u112 112) u124 124),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u109 Z2320 109),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3189⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z5239 u90 90),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1775,(R (R Z6781 u24 24) u88 88),Z1775,Z1775⟩,(R u113 Z2604 113),Z3455⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,(R Z5478 u124 124),Z1130,Z1130⟩,⟨Z2022,(R (R Z7227 u24 24) u88 88),Z2022,Z2022⟩,Z2807⟩,⟨⟨Z330,(R (R Z4296 u48 48) u112 112),Z330,Z330⟩,⟨(R u92 Z1387 92),(R (R Z5698 u48 48) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2213 43),(R (R Z7510 u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2989⟩,⟨⟨(R u107 Z542 107),(R Z4939 u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,(R Z6094 u70 70),Z1582,Z1582⟩,⟨(R u109 Z2363 109),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3208⟩,⟨⟨(R Z930 u90 90),(R Z5262 u93 93),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1837,(R (R (R Z6889 u24 24) u70 70) u88 88),Z1837,Z1837⟩,Z2651,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R (R Z5537 u48 48) u93 93) u112 112),Z1168,Z1168⟩,⟨Z2052,Z7267,Z2052,Z2052⟩,Z2833⟩,⟨⟨Z349,(R (R Z4495 u48 48) u112 112),Z349,Z349⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R Z5763 u48 48) u112 112),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u107 Z2234 107),(R (R Z7576 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u92 Z607 92),Z5034,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1608,(R Z6397 u64 64),Z1608,Z1608⟩,⟨(R u113 Z2512 113),Z7771,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3250⟩,⟨⟨Z984,Z5308,Z984,Z984⟩,⟨Z1877,(R (R (R Z6971 u24 24) u70 70) u88 88),Z1877,Z1877⟩,(R u49 Z2694 49),Z3589⟩⟩,⟨⟨⟨Z179,Z3876,Z179,Z179⟩,⟨(R Z1199 u88 88),(R (R Z5587 u90 90) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2088,(R (R Z7426 u24 24) u88 88),Z2088,Z2088⟩,Z2867⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4696 u48 48) u112 112),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1521,(R (R Z5810 u48 48) u112 112),Z1521,Z1521⟩,⟨(R u107 Z2272 107),(R (R Z7639 u24 24) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u16 Z732 16),(R (R Z5203 u48 48) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1678,Z6585,Z1678,Z1678⟩,⟨(R u113 Z2549 113),Z7818,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z1031,(R Z5372 u93 93),Z1031,Z1031⟩,⟨(R u109 Z1925 109),(R Z7005 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2750,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z5442 u90 90),Z1102,Z1102⟩,⟨(R Z1991 u70 70),Z7158,(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2781⟩,⟨⟨(R u14 Z261 14),(R (R Z4102 u48 48) u112 112),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1327,(R (R (R Z5646 u48 48) u90 90) u112 112),Z1327,Z1327⟩,⟨Z2195,(R Z7478 u64 64),Z2195,Z2195⟩,(R u113 Z2937 113)⟩,⟨⟨Z489,(R (R Z4884 u48 48) u112 112),Z489,Z489⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5864 u48 48) u112 112),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2325 109),(R (R Z7674 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3196⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5244 u90 90) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,(R (R Z6821 u24 24) u88 88),Z1780,Z1780⟩,(R u113 Z2614 113),Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (R Z5500 u48 48) u112 112) u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2032,(R (R Z7236 u24 24) u88 88),Z2032,Z2032⟩,Z2817⟩,⟨⟨Z334,(R Z4328 u93 93),Z334,Z334⟩,⟨(R u92 Z1391 92),(R (R (R Z5712 u48 48) u93 93) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2218 43),(R Z7521 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z4961 u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1586,Z6218,Z1586,Z1586⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7702,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z934 u90 90),Z5271,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1856,(R (R (R Z6934 u24 24) u70 70) u88 88),Z1856,Z1856⟩,Z2666,Z3536⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨Z1187,Z5550,Z1187,Z1187⟩,⟨Z2059,Z7284,Z2059,Z2059⟩,Z2837⟩,⟨⟨Z353,(R (R Z4570 u48 48) u112 112),Z353,Z353⟩,⟨Z1467,Z5777,Z1467,Z1467⟩,⟨(R u107 Z2238 107),Z7586,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z5044 u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1618,(R (R Z6460 u24 24) u88 88),Z1618,Z1618⟩,⟨(R u113 Z2516 113),(R Z7775 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3260⟩,⟨⟨Z989,(R Z5329 u93 93),Z989,Z989⟩,⟨Z1883,(R (R (R Z6976 u24 24) u70 70) u88 88),Z1883,Z1883⟩,(R u113 Z2712 113),Z3595⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,⟨Z1261,(R (R Z5598 u90 90) u93 93),Z1261,Z1261⟩,⟨(R Z2097 u112 112),(R (R Z7431 u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2872⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z4700 u48 48) u112 112) u124 124),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u14 Z1525 14),(R (R (R Z5829 u48 48) u112 112) u124 124),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u45 Z2301 45),(R (R Z7652 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3153 u93 93)⟩,⟨⟨Z767,(R (R Z5217 u48 48) u112 112),Z767,Z767⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6622,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7848 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3339⟩,⟨⟨Z1044,(R (R Z5392 u48 48) u112 112),Z1044,Z1044⟩,⟨Z1939,(R (R Z7021 u64 64) u70 70),Z1939,Z1939⟩,Z2758,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R Z5457 u93 93),Z1112,Z1112⟩,⟨(R Z1995 u70 70),Z7191,(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2785⟩,⟨⟨(R u14 Z267 14),(R Z4202 u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1360,(R (R Z5660 u93 93) u124 124),Z1360,Z1360⟩,⟨Z2202,(R (R Z7489 u24 24) u88 88),Z2202,Z2202⟩,Z2958⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4896 u48 48) u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1574,(R (R Z5868 u48 48) u112 112),Z1574,Z1574⟩,⟨(R u45 Z2334 45),(R (R Z7679 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3200⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5250,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z6826 u24 24) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2628,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R Z5509 u90 90),Z1148,Z1148⟩,⟨Z2041,Z7246,Z2041,Z2041⟩,Z2821⟩,⟨⟨Z341,(R (R Z4402 u48 48) u112 112),Z341,Z341⟩,⟨(R u92 Z1395 92),(R (R (R Z5727 u48 48) u93 93) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2225 43),(R Z7545 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u107 Z558 107),(R (R Z4997 u48 48) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1590,(R Z6230 u64 64),Z1590,Z1590⟩,⟨(R u49 Z2491 49),Z7708,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3237⟩,⟨⟨Z954,(R (R Z5280 u48 48) u112 112),Z954,Z954⟩,⟨Z1862,(R (R (R Z6947 u24 24) u70 70) u88 88),Z1862,Z1862⟩,(R Z2675 u124 124),Z3566⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1191,Z5570,Z1191,Z1191⟩,⟨Z2068,(R (R Z7399 u24 24) u88 88),Z2068,Z2068⟩,Z2841⟩,⟨⟨(R u16 Z358 16),(R (R Z4656 u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1484,(R (R Z5782 u48 48) u112 112),Z1484,Z1484⟩,⟨Z2242,(R Z7604 u64 64),Z2242,Z2242⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z5049 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1622 u93 93),(R (R Z6476 u24 24) u88 88),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2521 113),(R Z7790 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3292⟩,⟨⟨Z1005,(R (R (R Z5347 u48 48) u90 90) u112 112),Z1005,Z1005⟩,⟨Z1887,(R (R (R Z6980 u24 24) u70 70) u88 88),Z1887,Z1887⟩,(R u113 Z2719 113),Z3615⟩⟩,⟨⟨⟨Z190,Z3884,Z190,Z190⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (R Z5612 u48 48) u90 90) u112 112),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7442,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2883⟩,⟨⟨(R u65 Z440 65),(R (R Z4708 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u14 Z1529 14),(R (R Z5838 u48 48) u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u45 Z2311 45),(R (R Z7656 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z775 u80 80),(R Z5224 u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1754,Z6694,Z1754,Z1754⟩,(R u113 Z2557 113),Z3388⟩,⟨⟨Z1071,(R (R (R Z5409 u48 48) u112 112) u124 124),Z1071,Z1071⟩,⟨Z1956,(R (R Z7033 u64 64) u70 70),Z1956,Z1956⟩,Z2768,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1119 u24 24),(R (R Z5468 u48 48) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2017,(R Z7201 u64 64),Z2017,Z2017⟩,Z2793⟩,⟨⟨Z320,(R (R Z4235 u48 48) u112 112),Z320,Z320⟩,⟨(R Z1382 u28 28),(R (R Z5675 u48 48) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2206,(R (R Z7504 u24 24) u88 88),Z2206,Z2206⟩,Z2965⟩,⟨⟨(R u43 Z522 43),(R Z4926 u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1578,(R Z6034 u70 70),Z1578,Z1578⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7683 u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3204⟩,⟨⟨Z898,(R Z5255 u124 124),Z898,Z898⟩,⟨(R u107 Z1827 107),Z6850,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2645,Z3512⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1162,Z5522,Z1162,Z1162⟩,⟨Z2047,Z7262,Z2047,Z2047⟩,Z2828⟩,⟨⟨Z345,(R (R (R Z4451 u48 48) u90 90) u112 112),Z345,Z345⟩,⟨(R u92 Z1445 92),(R (R (R (R Z5744 u48 48) u93 93) u112 112) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2229 107),(R (R Z7570 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z589 u28 28),(R (R Z5016 u48 48) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1604,Z6342,Z1604,Z1604⟩,⟨(R u113 Z2508 113),(R Z7722 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3242⟩,⟨⟨Z970,(R (R Z5303 u48 48) u112 112),Z970,Z970⟩,⟨Z1869,(R Z6962 u70 70),Z1869,Z1869⟩,(R Z2680 u124 124),Z3574⟩⟩,⟨⟨⟨Z174,Z3868,Z174,Z174⟩,⟨(R Z1195 u88 88),(R (R Z5579 u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2081,Z7419,Z2081,Z2081⟩,(R Z2861 u64 64)⟩,⟨⟨(R u16 Z368 16),(R (R Z4676 u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1490,(R (R Z5802 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u43 Z2250 43),(R (R Z7634 u24 24) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z5195 u90 90),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u92 Z1652 92),Z6506,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2528 49),Z7806,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u92 Z1024 92),(R (R Z5358 u48 48) u112 112),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u45 Z1892 45),(R Z6990 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2731,Z3620⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3955 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1313,(R Z5621 u90 90),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7455,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2891 u88 88)⟩,⟨⟨Z459,(R (R Z4808 u48 48) u112 112),Z459,Z459⟩,⟨(R u14 Z1535 14),(R (R Z5846 u48 48) u112 112),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 Z2315 109),(R (R Z7662 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z5234,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1770,(R (R (R Z6719 u24 24) u70 70) u88 88),Z1770,Z1770⟩,(R u49 Z2579 49),Z3439⟩,⟨⟨(R Z1089 u93 93),(R Z5420 u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1965,(R (R Z7109 u24 24) u88 88),Z1965,Z1965⟩,Z2773,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31968 ok31968)
