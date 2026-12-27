import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s27917 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822131141761518780444) (lf 90117) (lf 90117)) (node (lf 3288719377) (lf 9298239996915272777818) (lf 3288719377) (lf 3288719377)) (node (lf 133605092909203) (lf 9224317869750525509644) (lf 133605092909203) (lf 133605092909203)) (lf 66528440148023)) (node (node (lf 351306060776202250) (lf 7379535385880762466334) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 1531963) (lf 141296774037518) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 7748380190965030502422) (lf 51133398278171) (lf 51133398278171)) (lf 114852675792886373586534460)) (node (node (lf 963870386419859607) (lf 9371927868729675431980) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 96718788214909369626001440) (lf 141300532297778) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1071986461069115418) (lf 1827033) (lf 1827033)) (lf 3457327)) (node (node (lf 1368103) (lf 9150666024534118629430) (lf 1368103) (lf 1368103)) (node (lf 128656686547082) (lf 675614714251886600) (lf 128656686547082) (lf 128656686547082)) (lf 69826438094895) (lf 5756068777307456864272))) (node (node (node (lf 110511187435657) (lf 8855220867485170778140) (lf 110511187435657) (lf 110511187435657)) (node (lf 3624304691) (lf 725156514947497992) (lf 3624304691) (lf 3624304691)) (node (lf 14832804051) (lf 945833992576516110) (lf 14832804051) (lf 14832804051)) (lf 1144050661371822294)) (node (node (lf 44533509398537) (lf 9298086841542593069086) (lf 44533509398537) (lf 44533509398537)) (node (lf 137451705696443) (lf 88520752578582) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 8781541974282720559126) (lf 8389369947) (lf 8389369947)) (lf 140204578824415)) (node (node (lf 50029859659787) (lf 8855274920576303972398) (lf 50029859659787) (lf 50029859659787)) (node (lf 5704884297) (lf 1157554859894734918) (lf 5704884297) (lf 5704884297)) (node (lf 66528037642313) (lf 8707809049979369701414) (lf 66528037642313) (lf 66528037642313)) (lf 3391821)) (node (node (lf 11342766217) (lf 8855364999165921312826) (lf 11342766217) (lf 11342766217)) (node (lf 61028197523471) (lf 1062924286098292744) (lf 61028197523471) (lf 61028197523471)) (lf 1080995317913600174) (lf 9150296708473952649232))) (node (node (node (lf 1155211) (lf 9371783744745506291740) (lf 1155211) (lf 1155211)) (node (lf 30239992635415) (lf 1157555955245629448) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 1098956382189010958) (lf 122609976631495) (lf 122609976631495)) (lf 9445854497302812229816)) (node (node (lf 12147957907) (lf 8855256902879259574312) (lf 12147957907) (lf 12147957907)) (node (lf 16980091061) (lf 1157562553255018518) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 891803990382395418) (lf 6376087639) (lf 6376087639)) (lf 3449251)) (node (node (lf 34636696870935) (lf 9150548926545760272430) (lf 34636696870935) (lf 34636696870935)) (node (lf 117661570236615) (lf 1126027460996972648) (lf 117661570236615) (lf 117661570236615)) (node (lf 1117024664621220008) (lf 1062964968028782642) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473761)) (node (node (lf 7315267629) (lf 8855355999663247949896) (lf 7315267629) (lf 7315267629)) (node (lf 131405532684431) (lf 9224011624975863758860) (lf 131405532684431) (lf 131405532684431)) (lf 9445818464107209818288) (lf 8043681215233716191248))) (node (node (node (lf 95118293082253) (lf 8043555122140730982430) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974220062870) (lf 1157533965281181708) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 8781713106670514438158) (lf 5973385289) (lf 5973385289)) (lf 9372081034555501134010)) (node (node (lf 47830836387863) (lf 9372026945722454507560) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 134151224066074) (lf 17114325179) (lf 17114325179)) (node (lf 14967038111) (lf 945864778902454298) (lf 14967038111) (lf 14967038111)) (lf 3522841)) (node (node (lf 999903581619609742) (lf 8043618185729653817398) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128106595147913) (lf 5239505895649074839560) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 9076843034835289964626) (lf 132507057873069) (lf 132507057873069)) (lf 3506553)) (node (node (lf 7449600047) (lf 9372081008709192351820) (lf 7449600047) (lf 7449600047)) (node (lf 16174948557) (lf 7305658327697637818380) (lf 16174948557) (lf 16174948557)) (lf 68177573347380) (lf 9371765728147973521432)))) (node (node (node (node (lf 872488965) (lf 9150296715071022415900) (lf 872488965) (lf 872488965)) (node (lf 3288670225) (lf 9372063014101892137072) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970819895442) (lf 675618011176157198) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 65978684325942)) (node (node (lf 113810124955787) (lf 7896044219945569435678) (lf 113810124955787) (lf 113810124955787)) (node (lf 8254890043) (lf 1044923633766301710) (lf 8254890043) (lf 8254890043)) (node (lf 67626072694811) (lf 9002758787979561713686) (lf 67626072694811) (lf 67626072694811)) (lf 9445872513899808129212)) (node (node (lf 10330573028833030774806) (lf 8855247898978539700270) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564833) (lf 127554154201138) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 1126035154961088538) (lf 1810641) (lf 1810641)) (lf 3424565)) (node (node (lf 100617059377319) (lf 9372080996614564446262) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315529805) (lf 9224047651573859532808) (lf 7315529805) (lf 7315529805)) (lf 69276682272814) (lf 6346382602065745772560))) (node (node (node (lf 109961364504713) (lf 6863008536317934354460) (lf 109961364504713) (lf 109961364504713)) (node (lf 64325255864371) (lf 88519813054472) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 1098956382188814350) (lf 1761367) (lf 1761367)) (lf 1144050111280234678)) (node (node (lf 82209907429036952849055752) (lf 9150566932148176764958) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 1157533965952270358) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 8781596017478249103382) (lf 8389369933) (lf 8389369933)) (lf 9445881521099197104318)) (node (node (lf 405355854314037258) (lf 7600959373956556062766) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 46184589230084) (lf 1157552661676752978) (lf 46184589230084) (lf 46184589230084)) (node (lf 65978214719560) (lf 8781713119864653971494) (lf 65978214719560) (lf 65978214719560)) (lf 3539279)) (node (node (lf 15637815465) (lf 8043744288718243676218) (lf 15637815465) (lf 15637815465)) (node (lf 12322920488879407095822) (lf 8781596009781667708936) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 62129856946281) (lf 9297933711458680799248))) (node (node (node (lf 24740152582149) (lf 8043708243428550230044) (lf 24740152582149) (lf 24740152582149)) (node (lf 93696104730989123407855638) (lf 1157560353292206088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 8560181040999756775438) (lf 135804116164759) (lf 135804116164759)) (lf 69827377979483)) (node (node (lf 14295670931) (lf 9297996775047603634216) (lf 14295670931) (lf 14295670931)) (node (lf 4228341815) (lf 10804936730) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 1071947978161569818) (lf 6376054863) (lf 6376054863)) (lf 3383707)) (node (node (lf 52231030431771) (lf 9371927869829187059758) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 1108015261510713452) (lf 1646665) (lf 1646665)) (node (lf 1941739) (lf 1126015363751493682) (lf 1941739) (lf 1941739)) (lf 3375473)) (node (node (lf 11879686285) (lf 9371873840927309676616) (lf 11879686285) (lf 11879686285)) (node (lf 7583965263) (lf 8781325796003048243212) (lf 7583965263) (lf 7583965263)) (lf 16846332147) (lf 9372080975723843518480))) (node (node (node (lf 774704907479523466) (lf 8043564129339985739806) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825639449) (lf 1157552656979132428) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 9224480000436622770190) (lf 5973286937) (lf 5973286937)) (lf 9372076526007534436538)) (node (node (lf 47282624118807) (lf 9297942734051098345516) (lf 47282624118807) (lf 47282624118807)) (node (lf 12819226783) (lf 137449758998554) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 1098987168514752538) (lf 778333) (lf 778333)) (lf 3473693)) (node (node (lf 270365) (lf 7896107283534492270646) (lf 270365) (lf 270365)) (node (lf 1044953874296258696) (lf 630578717978099720) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091565) (lf 9224444009022999085138) (lf 139104396091565) (lf 139104396091565)) (lf 3416479)) (node (node (lf 97318524477583) (lf 9150666037728258162766) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 9076545758776975998988) (lf 16174948497) (lf 16174948497)) (lf 139104933028053) (lf 9371864807339775852568)))) (node (node (node (node (lf 13745036271621) (lf 8043537106642709839900) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879702697) (lf 88520216551438) (lf 11879702697) (lf 11879702697)) (node (lf 64327403610195) (lf 7748308128972945932302) (lf 64327403610195) (lf 64327403610195)) (lf 136905775538359)) (node (node (lf 927837190414786698) (lf 9297996769550045495326) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 67624193450011) (lf 1157555955648282638) (lf 67624193450011) (lf 67624193450011)) (node (lf 16846135515) (lf 945838390623223830) (lf 16846135515) (lf 16846135515)) (lf 69827243663455)) (node (node (lf 14563877015) (lf 7896026214343152943150) (lf 14563877015) (lf 14563877015)) (node (lf 1548449) (lf 141303619682354) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 1062940778772709414) (lf 2105561) (lf 2105561)) (lf 3375425)) (node (node (lf 1384489) (lf 9150485882748046737466) (lf 1384489) (lf 1384489)) (node (lf 15906513101) (lf 945830694041632776) (lf 15906513101) (lf 15906513101)) (lf 140203907735727) (lf 8043483056850111528976))) (node (node (node (lf 1138699) (lf 7527109337371195686940) (lf 1138699) (lf 1138699)) (node (lf 1515701) (lf 891801246032773128) (lf 1515701) (lf 1515701)) (node (lf 65426780905495) (lf 8781397854696597929998) (lf 65426780905495) (lf 65426780905495)) (lf 66528440295513)) (node (node (lf 114908697043081) (lf 9298239963929923944478) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107765) (lf 1062938032812687382) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 8707908120375079010326) (lf 14832853197) (lf 14832853197)) (lf 1056893)) (node (node (lf 10478164998020239958042) (lf 9298077843139431333934) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630279) (lf 1157559258746617938) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 945864778902454322) (lf 136905372803273) (lf 136905372803273)) (lf 3424599)) (node (node (lf 8560118009301034123400) (lf 9298140900131284402234) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405666967751) (lf 5534662810227242549260) (lf 131405666967751) (lf 131405666967751)) (lf 111225898279995991998988336) (lf 6862999522521609830416))) (node (node (node (lf 42334217805837) (lf 9150566931048665137180) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642742935) (lf 1157503178955145228) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 8560235084195285319694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69277555056698)) (node (node (lf 14295670941) (lf 9371846801737359360040) (lf 14295670941) (lf 14295670941)) (node (lf 4228309039) (lf 115459526115354) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 108856349179930) (lf 6375989279) (lf 6375989279)) (lf 3457297)) (node (node (lf 52231030431759) (lf 9372062977818008420398) (lf 52231030431759) (lf 52231030431759)) (node (lf 57729259986953) (lf 1157559260625666158) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1099009158747635762) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 15906218125) (lf 9150548940839411433544) (lf 15906218125) (lf 15906218125)) (node (lf 5436448785) (lf 891789696731136012) (lf 5436448785) (lf 5436448785)) (lf 16846315731) (lf 6420178589958019465240))) (node (node (node (lf 918828892453732493) (lf 6862999530218191224862) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639513) (lf 1125988426924900364) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 945838390623027222) (lf 16711885015) (lf 16711885015)) (lf 68727732019293)) (node (node (lf 100615985504407) (lf 8043618180232095678508) (lf 100615985504407) (lf 100615985504407)) (node (lf 516153) (lf 1157533967026012198) (lf 516153) (lf 516153)) (node (lf 761937) (lf 1062964968028782618) (lf 761937) (lf 761937)) (lf 3490079)) (node (node (lf 1319069) (lf 9371864823832450269238) (lf 1319069) (lf 1319069)) (node (lf 15772278989) (lf 5534662808028219293704) (lf 15772278989) (lf 15772278989)) (lf 1135039063399415980) (lf 3539325)) (node (node (lf 131403384938639) (lf 9372081009808703979598) (lf 131403384938639) (lf 131403384938639)) (node (lf 5772050515) (lf 1044912086343630860) (lf 5772050515) (lf 5772050515)) (lf 1135043461982863572) (lf 6346391615862070296604)))) (node (node (node (node (lf 324272368384024580) (lf 9297933718055750565916) (lf 324272368384024580) (lf 324272368384024580)) (node (lf 11879686289) (lf 141303216980001) (lf 11879686289) (lf 11879686289)) (node (lf 7852466261) (lf 9224047654872394416142) (lf 7852466261) (lf 7852466261)) (lf 140204310421719)) (node (node (lf 44531361898509) (lf 9371864810638310735902) (lf 44531361898509) (lf 44531361898509)) (node (lf 8254873627) (lf 1157560353694859278) (lf 8254873627) (lf 8254873627)) (node (lf 1126021967399051474) (lf 1098960780235522070) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 115457138711704186634616894)) (node (node (lf 32437539397643) (lf 7379535394676855488558) (lf 32437539397643) (lf 32437539397643)) (node (lf 1450145) (lf 1157540566243360838) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 1125991174495420454) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506497)) (node (node (lf 89464347826477860678582280) (lf 8855355991966666555450) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15906480269) (lf 7305658325498614562824) (lf 15906480269) (lf 15906480269)) (lf 131407411798191) (lf 6862900443329807499280))) (node (node (node (lf 1812062219) (lf 8043618171436002656284) (lf 1812062219) (lf 1812062219)) (node (lf 31339772796967) (lf 1044923633363648520) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 945833992576712718) (lf 135804250415315) (lf 135804250415315)) (lf 113643749955258445950812216)) (node (node (lf 1237139) (lf 7379481348182792060968) (lf 1237139) (lf 1237139)) (node (lf 12685107381) (lf 1098966829831716886) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 9224434968838395494422) (lf 16980353237) (lf 16980353237)) (lf 2105597)) (node (node (lf 14832607389) (lf 9298086850338686091310) (lf 14832607389) (lf 14832607389)) (node (lf 5235081287) (lf 1157554862176436328) (lf 5235081287) (lf 5235081287)) (node (lf 136355549880520) (lf 1098987168514752562) (lf 136355549880520) (lf 136355549880520)) (lf 3539291)) (node (node (lf 3087368202) (lf 9372026955618059157562) (lf 3087368202) (lf 3087368202)) (node (lf 16040845519) (lf 7748272099076415275020) (lf 16040845519) (lf 16040845519)) (lf 132507192107185) (lf 7896044212248988041232))) (node (node (node (lf 112709673787531) (lf 9372080982320913285148) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107989974287311014) (lf 747686058225090572) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401685) (lf 9224317870850037137422) (lf 5973401685) (lf 5973401685)) (lf 140204713140459)) (node (node (lf 116560313417874) (lf 8855401018067335692328) (lf 116560313417874) (lf 116560313417874)) (node (lf 8523341871) (lf 129753177489434) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 130849266090010) (lf 17114587355) (lf 17114587355)) (lf 3408153)) (node (node (lf 122608365592727) (lf 9297996781644673400884) (lf 122608365592727) (lf 122608365592727)) (node (lf 99135754527527676485877768) (lf 1157560360539963508) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792233005) (lf 9224317901636362715206) (lf 68726792233005) (lf 68726792233005)) (lf 3408249)) (node (node (lf 3288719375) (lf 9372081006510169096264) (lf 3288719375) (lf 3288719375)) (node (lf 14027448525) (lf 1098955282677186572) (lf 14027448525) (lf 14027448525)) (lf 68727597867061) (lf 8855148807692109463576))) (node (node (node (lf 43433863553039) (lf 8043600158137004769310) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 141296773840910) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 1098960780235325462) (lf 16711885001) (lf 16711885001)) (lf 114852675792889672658419804)) (node (node (lf 118209782145171) (lf 9298077842039919706156) (lf 118209782145171) (lf 118209782145171)) (node (lf 499761) (lf 1157555957258895398) (lf 499761) (lf 499761)) (node (lf 1056849) (lf 1062977062656868378) (lf 1056849) (lf 1056849)) (lf 3506473)) (node (node (lf 12081004712) (lf 9371900852629469298742) (lf 12081004712) (lf 12081004712)) (node (lf 15772262539) (lf 8559928836122088685576) (lf 15772262539) (lf 15772262539)) (lf 1957999) (lf 3441023)) (node (node (lf 1071961176731410574) (lf 9150666042126304673878) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 133605092925651) (lf 1125976880844259340) (lf 133605092925651) (lf 133605092925651)) (lf 1135043461982617780) (lf 6862900449926877265948))))) (node (node (node (node (node (lf 81924) (lf 7895918118056491204636) (lf 81924) (lf 81924)) (node (lf 3288703017) (lf 9372026973210245202010) (lf 3288703017) (lf 3288703017)) (node (lf 133605361344659) (lf 8707908114877520871436) (lf 133605361344659) (lf 133605361344659)) (lf 69826975031351)) (node (node (lf 351306061715726346) (lf 7527109338470707314718) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 4094124083) (lf 1157533965415399438) (lf 4094124083) (lf 4094124083)) (node (lf 67626206978075) (lf 8560036930209727168534) (lf 67626206978075) (lf 67626206978075)) (lf 139105067245805)) (node (node (lf 963870386419851410) (lf 9372026947921477763116) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564861) (lf 115459526115378) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1126029657402867738) (lf 1827025) (lf 1827025)) (lf 3506479)) (node (node (lf 3087335463) (lf 9372026953419035902006) (lf 3087335463) (lf 3087335463)) (node (lf 128657491853450) (lf 7748308125674411048968) (lf 128657491853450) (lf 128657491853450)) (lf 69276749652046) (lf 5829855753602429288464))) (node (node (node (lf 110512261177481) (lf 9371729701549977747484) (lf 110512261177481) (lf 110512261177481)) (node (lf 3892740147) (lf 1157502079175065608) (lf 3892740147) (lf 3892740147)) (node (lf 16443416787) (lf 1044913185855062030) (lf 16443416787) (lf 16443416787)) (lf 1144050661371822262)) (node (node (lf 82208726765350394861289480) (lf 8043735266125826129950) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16778756283) (lf 1157516373765963798) (lf 16778756283) (lf 16778756283)) (node (lf 6241869853) (lf 9224263832052555104278) (lf 6241869853) (lf 6241869853)) (lf 140204578824383)) (node (node (lf 50031738740763) (lf 9150422825756193669166) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704851461) (lf 1157555959406379078) (lf 5704851461) (lf 5704851461)) (node (lf 66528037642281) (lf 9076743931454231822374) (lf 66528037642281) (lf 66528037642281)) (lf 3457357)) (node (node (lf 15637749927) (lf 9298086856935755857978) (lf 15637749927) (lf 15637749927)) (node (lf 61029271330831) (lf 1071931485487251464) (lf 61029271330831) (lf 61029271330831)) (lf 1144046262788145326) (lf 9297870661063897497616))) (node (node (node (lf 1171595) (lf 8043681221830785957916) (lf 1171595) (lf 1171595)) (node (lf 65424633258023) (lf 1098966828892192776) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976631447) (lf 1107963581577969678) (lf 122609976631447) (lf 122609976631447)) (lf 9445854497302006923448)) (node (node (lf 14295441555) (lf 9150404808059149271080) (lf 14295441555) (lf 14295441555)) (node (lf 12684992669) (lf 91262015512602) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 945847186716147738) (lf 6376087631) (lf 6376087631)) (lf 3482023)) (node (node (lf 52228882915351) (lf 9371909855430677545006) (lf 52228882915351) (lf 52228882915351)) (node (lf 13826064583) (lf 1157562558757945448) (lf 13826064583) (lf 13826064583)) (node (lf 1117024664621220008) (lf 1071972167417741362) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490145)) (node (node (lf 4094009357) (lf 9371864833728054919240) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125265038) (lf 675616911664529420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818464106941382832) (lf 9371864802941729341456))) (node (node (node (lf 112710479126669) (lf 9371720695450234617886) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655861) (lf 945844441829752844) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 9076870019049658892302) (lf 8120901717) (lf 8120901717)) (lf 9372081034555501002938)) (node (node (lf 47832447000599) (lf 9372062974519473537064) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 141303619682330) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 1044943972181000218) (lf 17114587343) (lf 17114587343)) (lf 3375389)) (node (node (lf 8191210140627843072142) (lf 9150422830154240180278) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1044953874766045382) (lf 5534653800828964536328) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 139104127639725) (lf 9224416987425234813010) (lf 139104127639725) (lf 139104127639725)) (lf 3539321)) (node (node (lf 7449468943) (lf 9150539936938691559502) (lf 7449468943) (lf 7449468943)) (node (lf 14027432081) (lf 7748380185467472363532) (lf 14027432081) (lf 14027432081)) (lf 139104664576213) (lf 8043618169236979400728)))) (node (node (node (node (lf 73733) (lf 9297870667660967264284) (lf 73733) (lf 73733)) (node (lf 7583703081) (lf 9372081028500401651824) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970954113170) (lf 6124994650483552600078) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 69277219209270)) (node (node (lf 113811198828687) (lf 8043618172535514284062) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624059232283) (lf 1157552657113350158) (lf 67624059232283) (lf 67624059232283)) (node (lf 12765696389844770185242) (lf 9076545764274534137878) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 9445872510601273245884)) (node (node (lf 84628054252200188107210760) (lf 9371756733043346669614) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105535) (lf 141302814277682) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 891803990382493734) (lf 2105565) (lf 2105565)) (lf 3359031)) (node (node (lf 11678318759) (lf 7527172404258653405242) (lf 11678318759) (lf 11678318759)) (node (lf 5436448781) (lf 747672307484540936) (lf 5436448781) (lf 5436448781)) (lf 140203907735787) (lf 6715317483540607893520))) (node (node (node (lf 109962438246537) (lf 8043600157037493141532) (lf 109962438246537) (lf 109962438246537)) (node (lf 64325524299827) (lf 1157516372826439688) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003847) (lf 1107963581577773070) (lf 65426781003847) (lf 65426781003847)) (lf 66528440393833)) (node (node (lf 79724190736521) (lf 9298140884738121613342) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 945844442500841494) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 9002956946363166375958) (lf 6241755165) (lf 6241755165)) (lf 9445881518900173848766)) (node (node (lf 1286173) (lf 8855337970971087274030) (lf 1286173) (lf 1286173)) (node (lf 5100863492) (lf 1062964971585765458) (lf 5100863492) (lf 5100863492)) (node (lf 65978214719528) (lf 9076861025044543668262) (lf 65978214719528) (lf 65978214719528)) (lf 3391829)) (node (node (lf 12416524425) (lf 9298122885732774887482) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929432590) (lf 9224317867551502254088) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129722695761) (lf 9371720687753653223440))) (node (node (node (lf 24740957921293) (lf 8043735265026314502172) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 1125988426656464904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 8707754993589701623822) (lf 135804653068487) (lf 135804653068487)) (lf 69827377979451)) (node (node (lf 12147990681) (lf 9371783751342576058408) (lf 12147990681) (lf 12147990681)) (node (lf 4228341807) (lf 17247387674) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 1098969576328445978) (lf 8523604055) (lf 8523604055)) (lf 3375377)) (node (node (lf 34636696838159) (lf 9150666020136072118318) (lf 34636696838159) (lf 34636696838159)) (node (lf 5436416071) (lf 1157560360003092588) (lf 5436416071) (lf 5436416071)) (node (lf 16846282987) (lf 1062977062656868402) (lf 16846282987) (lf 16846282987)) (lf 3408241)) (node (node (lf 15906250925) (lf 8855392028460266979400) (lf 15906250925) (lf 15906250925)) (node (lf 5436465169) (lf 9224047653772882788364) (lf 5436465169) (lf 5436465169)) (lf 16443662547) (lf 5829873772398985314328))) (node (node (node (lf 918820095555379338) (lf 8855220868584682405918) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639541) (lf 1157554856002420748) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 747680004065935382) (lf 8120901657) (lf 8120901657)) (lf 2072701)) (node (node (lf 87421443301523) (lf 9371729710346070769708) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325167) (lf 141304022384666) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 1107994367903711258) (lf 778329) (lf 778329)) (lf 3490077)) (node (node (lf 270361) (lf 8855337975369133785142) (lf 270361) (lf 270361)) (node (lf 8560262142083443769480) (lf 7748263089678137262088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057627309) (lf 3441021)) (node (node (lf 131403519221927) (lf 9298239990318203011150) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 9224119711366920847372) (lf 1728595) (lf 1728595)) (lf 139104933028021) (lf 9372026936926361485336)))) (node (node (node (node (lf 22541666230281) (lf 6862963500321660567580) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702673) (lf 10805583898) (lf 11879702673) (lf 11879702673)) (node (lf 6241820755) (lf 8707538820807587446798) (lf 6241820755) (lf 6241820755)) (lf 140204444672215)) (node (node (lf 927837191354318991) (lf 9371783745845017919518) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3959840795) (lf 1098966829294845966) (lf 3959840795) (lf 3959840795)) (node (lf 14967070931) (lf 1044917583901769750) (lf 14967070931) (lf 14967070931)) (lf 69827243663423)) (node (node (lf 7969822190145161576584) (lf 9150404811357684154414) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105533) (lf 141303753916466) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 1071947978161668134) (lf 1777825) (lf 1777825)) (lf 3408193)) (node (node (lf 26940786663433) (lf 9298059835337991585850) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432077) (lf 1062924286098096136) (lf 14027432077) (lf 14027432077)) (lf 132507191861423) (lf 9297861653864642740240))) (node (node (node (lf 1006739467) (lf 7600896313666168111132) (lf 1006739467) (lf 1006739467)) (node (lf 1548469) (lf 1157533965012746248) (lf 1548469) (lf 1548469)) (node (lf 103367511432038939215151126) (lf 9076545759876487626766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66528440295481)) (node (node (lf 7674638256168252850316) (lf 9372026940224896368670) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 1157554856673509398) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 9003056025554968707094) (lf 16980353243) (lf 16980353243)) (lf 1056889)) (node (node (lf 85837127663781805736280076) (lf 9371864819434403758126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 1157560358258262098) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803241) (lf 1044943972181000242) (lf 136905372803241) (lf 136905372803241)) (lf 3539287)) (node (node (lf 3959808045) (lf 9371927876426256826426) (lf 3959808045) (lf 3959808045)) (node (lf 14966972615) (lf 639588114645499916) (lf 14966972615) (lf 14966972615)) (lf 111225898279995991730552880) (lf 6863008529720864587792))) (node (node (node (lf 2804031208790383738884) (lf 9298140883638609985564) (lf 2804031208790383738884) (lf 2804031208790383738884)) (node (lf 135802505322663) (lf 725162012774154252) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 8707809036785230168078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68177976049722)) (node (node (lf 98966516727954) (lf 9371864816135868874792) (lf 98966516727954) (lf 98966516727954)) (node (lf 4228309023) (lf 141301337702426) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 115454224252954) (lf 8523603999) (lf 8523603999)) (lf 3490065)) (node (node (lf 86441664369572614550798358) (lf 9372080992216517935150) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5436416009) (lf 1157560360137310318) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930637) (lf 1108016358136594482) (lf 68727060930637) (lf 68727060930637)) (lf 3506545)) (node (node (lf 1062952877965025420) (lf 9371909869724328706120) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965257) (lf 945832893064888332) (lf 7583965257) (lf 7583965257)) (lf 1126035163149394130) (lf 6862900447727854010392))) (node (node (node (lf 1171471) (lf 7822230222052832739358) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 1157562552583929868) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 1044917583901573142) (lf 14564384921) (lf 14564384921)) (lf 68727732019261)) (node (node (lf 118208171548823) (lf 9297996777246626889772) (lf 118208171548823) (lf 118208171548823)) (node (lf 516145) (lf 1157540564095877158) (lf 516145) (lf 516145)) (node (lf 729169) (lf 1071972167417741338) (lf 729169) (lf 729169)) (lf 3522847)) (node (node (lf 1319065) (lf 8855364996966898057270) (lf 1319065) (lf 1319065)) (node (lf 13893214347) (lf 639585915622244360) (lf 13893214347) (lf 13893214347)) (lf 1080994218401956012) (lf 3359103)) (node (node (lf 855780697969049742) (lf 9298239993616737894484) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6040485971) (lf 1062926485121548300) (lf 6040485971) (lf 6040485971)) (lf 1135043461982863540) (lf 6420178592157042720796)))) (node (node (node (node (lf 324281164477046788) (lf 9371720694350722990108) (lf 324281164477046788) (lf 324281164477046788)) (node (lf 16174686381) (lf 141303619682337) (lf 16174686381) (lf 16174686381)) (node (lf 7852499029) (lf 747675606019424270) (lf 7852499029) (lf 7852499029)) (lf 140204310421687)) (node (node (lf 26939175854089) (lf 8043708244528061857822) (lf 26939175854089) (lf 26939175854089)) (node (lf 12752224443) (lf 1125977980355747854) (lf 12752224443) (lf 12752224443)) (node (lf 1810525) (lf 1107967979624480790) (lf 1810525) (lf 1810525)) (lf 115457138711704186097745982)) (node (node (lf 50029725442059) (lf 7600896323561772761134) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105521) (lf 1044943976006484038) (lf 2105521) (lf 2105521)) (node (lf 1990891) (lf 8707755006783841157158) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 10920940896786848227336) (lf 9298077849736501100602) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 130306155323533) (lf 7748380183268449107976) (lf 130306155323533) (lf 130306155323533)) (lf 140203773255855) (lf 7600770206279531741200))) (node (node (node (lf 122891) (lf 8855274910680699322396) (lf 122891) (lf 122891)) (node (lf 65424767508503) (lf 1157552656710696968) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 1044913185855258638) (lf 119311441748119) (lf 119311441748119)) (lf 113643749955258445145505848)) (node (node (lf 1728659) (lf 8855220874082240544808) (lf 1728659) (lf 1728659)) (node (lf 12685107357) (lf 1157559254720086038) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 9076870023447705403414) (lf 14832803997) (lf 14832803997)) (lf 2105593)) (node (node (lf 990895282853224588) (lf 9371873826633658515502) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5771952199) (lf 1157555961688080488) (lf 5771952199) (lf 5771952199)) (node (lf 136355549880488) (lf 1107994367903711282) (lf 136355549880488) (lf 136355549880488)) (lf 3375457)) (node (node (lf 3892674570) (lf 9298276008120105762874) (lf 3892674570) (lf 3892674570)) (node (lf 16040714383) (lf 8707502790911056789516) (lf 16040714383) (lf 16040714383)) (lf 132507192074417) (lf 8043618164838932889616))) (node (node (node (lf 95118293049483) (lf 6862945487022662680606) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107989974287310998) (lf 1157516373094875148) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401673) (lf 8707908115977032499214) (lf 5973401673) (lf 5973401673)) (lf 140204578857179)) (node (node (lf 116560313417880) (lf 9150548923247225389096) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341855) (lf 141303082745882) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 134148203626522) (lf 14967070879) (lf 14967070879)) (lf 3424537)) (node (node (lf 855771900802154638) (lf 9371864822732938641460) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 128107132035271) (lf 1157562559563251828) (lf 128107132035271) (lf 128107132035271)) (node (lf 61579966644268) (lf 9224434995226674561094) (lf 61579966644268) (lf 61579966644268)) (lf 3424633)) (node (node (lf 4228243495) (lf 9371900864724097204300) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 1107962482066145292) (lf 14027448521) (lf 14027448521)) (lf 66528305913909) (lf 9150296712871999160344))) (node (node (node (lf 43432789794827) (lf 8855256897381701435422) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622745) (lf 1157516373229092878) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 1107967979624284182) (lf 14564270233) (lf 14564270233)) (lf 114852675792889672658419772)) (node (node (lf 819742003801809042) (lf 9371864818334892130348) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 466993) (lf 1157559255793827878) (lf 466993) (lf 466993)) (node (lf 663585) (lf 1071984262045827098) (lf 663585) (lf 663585)) (lf 3522857)) (node (node (lf 1409192) (lf 8855401025763917086774) (lf 1409192) (lf 1409192)) (node (lf 15772377295) (lf 8781289765007005958152) (lf 15772377295) (lf 15772377295)) (lf 69826572574799) (lf 3473791)) (node (node (lf 8781505959783715618958) (lf 9372026971011221946454) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 133605361361107) (lf 8781541968785162420236) (lf 133605361361107) (lf 133605361361107)) (lf 2023543) (lf 7379409283991684235292))))) (node (node (node (node (node (lf 1204363) (lf 8043492070646436053020) (lf 1204363) (lf 1204363)) (node (lf 3288702993) (lf 9298276025712291807322) (lf 3288702993) (lf 3288702993)) (node (lf 981902380739747986) (lf 9224470992137856385036) (lf 981902380739747986) (lf 981902380739747986)) (lf 69277286588502)) (node (node (lf 113811198713999) (lf 7600896314765679738910) (lf 113811198713999) (lf 113811198713999)) (node (lf 33539064487963) (lf 945844441963970574) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626341195859) (lf 8707610882799672016918) (lf 67626341195859) (lf 67626341195859)) (lf 139105067245757)) (node (node (lf 1253401) (lf 9372080991117006307372) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 115457378631730) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 1099009158747635738) (lf 2105567) (lf 2105567)) (lf 3375413)) (node (node (lf 3624206375) (lf 9298276005921082507318) (lf 3624206375) (lf 3624206375)) (node (lf 128657491869834) (lf 8781325793804024987656) (lf 128657491869834) (lf 128657491869834)) (lf 69276749652014) (lf 6862873421732043227152))) (node (node (node (lf 110512261243017) (lf 6862999529118679597084) (lf 110512261243017) (lf 110512261243017)) (node (lf 3892756531) (lf 1157503178686709768) (lf 3892756531) (lf 3892756531)) (node (lf 16443449557) (lf 1062927584632979470) (lf 16443449557) (lf 16443449557)) (lf 1117028513516011702)) (node (node (lf 82209907429036952849072140) (lf 8043744273325080887326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16778772667) (lf 88520752775190) (lf 16778772667) (lf 16778772667)) (node (lf 8389369941) (lf 8560235088593331830806) (lf 8389369941) (lf 8389369941)) (lf 140204310257855)) (node (node (lf 50031738707979) (lf 9297996778346138517550) (lf 50031738707979) (lf 50031738707979)) (node (lf 5704884229) (lf 1157560357452955718) (lf 5704884229) (lf 5704884229)) (node (lf 62129453998121) (lf 9224317884044176670758) (lf 62129453998121) (lf 62129453998121)) (lf 3359055)) (node (node (lf 97318121824393) (lf 9371873833230728282170) (lf 97318121824393) (lf 97318121824393)) (node (lf 12322920488879407095878) (lf 7748524298456525225992) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 1144045712696787118) (lf 6862963493724590800912))) (node (node (node (lf 1155085) (lf 8043699236229295472668) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 1157559253780561928) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 1125977980355887118) (lf 135804116164807) (lf 135804116164807)) (lf 9445854496202495295672)) (node (node (lf 12147990675) (lf 9371765736944066543656) (lf 12147990675) (lf 12147990675)) (node (lf 16980091053) (lf 91270269943834) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 1044926379994693658) (lf 8523604059) (lf 8523604059)) (lf 3514795)) (node (node (lf 34636696870927) (lf 8855419035764380090414) (lf 34636696870927) (lf 34636696870927)) (node (lf 14362935495) (lf 1157555961956515948) (lf 14362935495) (lf 14362935495)) (node (lf 16040960235) (lf 1098993765584617522) (lf 16040960235) (lf 16040960235)) (lf 3514795)) (node (node (lf 7315234829) (lf 8855365006862502707272) (lf 7315234829) (lf 7315234829)) (node (lf 5436465229) (lf 675616913275142156) (lf 5436465229) (lf 5436465229)) (lf 9445818463007429755056) (lf 8043744265628499492880))) (node (node (node (lf 112711552868493) (lf 6862972508620426952734) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 1157540562351046668) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 9224443971639603740686) (lf 5973385241) (lf 5973385241)) (lf 9372081034554964132026)) (node (node (lf 47832447049751) (lf 9372080988917983051816) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 135250735710234) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 1062958370958917658) (lf 14966972575) (lf 14966972575)) (lf 3391773)) (node (node (lf 1318945) (lf 9297996782744185028662) (lf 1318945) (lf 1318945)) (node (lf 972891882211819656) (lf 630578716367486984) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 130307900154029) (lf 8781713144053909782610) (lf 130307900154029) (lf 130307900154029)) (lf 3375485)) (node (node (lf 61026049777679) (lf 9298140911126400680014) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 8707610877302113878028) (lf 16174948553) (lf 16174948553)) (lf 139104664576181) (lf 9297996766251510611992)))) (node (node (node (node (lf 106501) (lf 9371657643955939688476) (lf 106501) (lf 106501)) (node (lf 7583703057) (lf 9372081032898448162936) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 675618012786769934) (lf 1744981) (lf 1744981)) (lf 140204444672243)) (node (node (lf 783713206245908618) (lf 8855274911780210950174) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228341787) (lf 1062938032275816462) (lf 4228341787) (lf 4228341787)) (node (lf 14832853203) (lf 9224119716864478986262) (lf 14832853203) (lf 14832853203)) (lf 2089087)) (node (node (lf 10330573028833030774792) (lf 6863008546213539004462) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548473) (lf 141303082745906) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 945847186716246054) (lf 1810593) (lf 1810593)) (lf 3506487)) (node (node (lf 12215189671) (lf 8043681238323460374586) (lf 12215189671) (lf 12215189671)) (node (lf 7315496973) (lf 74770146344968) (lf 7315496973) (lf 7315496973)) (lf 132507192090799) (lf 6862891436130552741904))) (node (node (node (lf 109962438312073) (lf 9371765730346996776988) (lf 109962438312073) (lf 109962438312073)) (node (lf 11363716799950966136882) (lf 88519813251080) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 47834326425623) (lf 1125977980355690510) (lf 47834326425623) (lf 47834326425623)) (lf 66528440393817)) (node (node (lf 114908697059469) (lf 9371927861033094037534) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107771) (lf 1044923634303172630) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 9076743922658138800150) (lf 8389369885) (lf 8389369885)) (lf 2105473)) (node (node (lf 33537051025421) (lf 9150485876150976970798) (lf 33537051025421) (lf 33537051025421)) (node (lf 5637734404) (lf 1157554860700041298) (lf 5637734404) (lf 5637734404)) (node (lf 61579698176040) (lf 9076870032243798425638) (lf 61579698176040) (lf 61579698176040)) (lf 3424597)) (node (node (lf 15637881001) (lf 8855419042361449857082) (lf 15637881001) (lf 15637881001)) (node (lf 14027448519) (lf 9224416946743304585224) (lf 14027448519) (lf 14027448519)) (lf 62129722695729) (lf 8855220860888101011472))) (node (node (node (lf 42333143965709) (lf 8043744272225569259548) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107859607) (lf 1157562552315494408) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 8781541969884674048014) (lf 122609976533143) (lf 122609976533143)) (lf 68727731871803)) (node (node (lf 14295474329) (lf 7600959370658021179432) (lf 14295474329) (lf 14295474329)) (node (lf 4228341791) (lf 108862456250394) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 1107976775717404698) (lf 6376054815) (lf 6376054815)) (lf 3408145)) (node (node (lf 52228882882575) (lf 9298239972726016966702) (lf 52228882882575) (lf 52228882882575)) (node (lf 7047028807) (lf 1126029660020228204) (lf 7047028807) (lf 7047028807)) (node (lf 1958123) (lf 1071984262045827122) (lf 1958123) (lf 1958123)) (lf 3441009)) (node (node (lf 12684992653) (lf 9298113886230101524552) (lf 12684992653) (lf 12684992653)) (node (lf 5436448841) (lf 747674506507796492) (lf 5436448841) (lf 5436448841)) (lf 16846348531) (lf 6862891440528599253016))) (node (node (node (lf 918828891648401546) (lf 9150368773764572102686) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825541145) (lf 1157555955514064908) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 82466727739414) (lf 14564384981) (lf 14564384981)) (lf 68727732084845)) (node (node (lf 100615582834835) (lf 9371765739143089799212) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325151) (lf 91270270042150) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 1126008766681628698) (lf 778321) (lf 778321)) (lf 3359007)) (node (node (lf 270353) (lf 9150485880549023481910) (lf 270353) (lf 270353)) (node (lf 1044953874766045320) (lf 8781280757807751200776) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 139104127393965) (lf 3473789)) (node (node (lf 105015105872015) (lf 9372026966613175435342) (lf 105015105872015) (lf 105015105872015)) (node (lf 50033618231379) (lf 891789696731332620) (lf 50033618231379) (lf 50033618231379)) (lf 136905641074869) (lf 9372080980121890029592)))) (node (node (node (node (lf 40133852274697) (lf 7527046286976412385308) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686383) (lf 141302814277665) (lf 16174686383) (lf 16174686383)) (node (lf 64327672045651) (lf 8781325797102559870990) (lf 64327672045651) (lf 64327672045651)) (lf 140204444672183)) (node (node (lf 927837191354310794) (lf 8043681222930297585694) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8254873651) (lf 1157559254183215118) (lf 8254873651) (lf 8254873651)) (node (lf 16846151899) (lf 1062931982679687190) (lf 16846151899) (lf 16846151899)) (lf 69826975227999)) (node (node (lf 32437673631771) (lf 9297978763947629002798) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 141304022384690) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 1098969576328544294) (lf 2105553) (lf 2105553)) (lf 3440961)) (node (node (lf 57727112241161) (lf 9371846811632964010042) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611405) (lf 1071931485487054856) (lf 15906611405) (lf 15906611405)) (lf 140203773485263) (lf 9371648630159615164432))) (node (node (node (lf 1812045835) (lf 7822257242551085383708) (lf 1812045835) (lf 1812045835)) (node (lf 2007221) (lf 945844441561317384) (lf 2007221) (lf 2007221)) (node (lf 103367511432038939215052822) (lf 9224119712466432475150) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 66528306077785)) (node (node (lf 7674638256168252850312) (lf 9298275992726942973982) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 1071945232067444758) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 9224416954439885979670) (lf 14832853149) (lf 14832853149)) (lf 1056881)) (node (node (lf 10478164998020239958028) (lf 7822347324439237607470) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 47284235075655) (lf 1126015366369067090) (lf 47284235075655) (lf 47284235075655)) (node (lf 132506789159081) (lf 1062958370958917682) (lf 132506789159081) (lf 132506789159081)) (lf 3359067)) (node (node (lf 3959808011) (lf 9150666026733141884986) (lf 3959808011) (lf 3959808011)) (node (lf 16040714439) (lf 639588116256112652) (lf 16040714439) (lf 16040714439)) (lf 111225898279994892218925104) (lf 9371765723749927010320))) (node (node (node (lf 2804103266384421666820) (lf 9371927859933582409756) (lf 2804103266384421666820) (lf 2804103266384421666820)) (node (lf 135801968320663) (lf 88520081489932) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 9002956941965119864846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69277487677498)) (node (node (lf 116558702772370) (lf 8855364989270316662824) (lf 116558702772370) (lf 116558702772370)) (node (lf 8523341879) (lf 127554154201114) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 127550328553498) (lf 14967070935) (lf 14967070935)) (lf 3522833)) (node (node (lf 86441664369572614550798350) (lf 9371765743541136310324) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5973286921) (lf 1126030759531855982) (lf 5973286921) (lf 5973286921)) (node (lf 68727060930605) (lf 1126035154961088562) (lf 68727060930605) (lf 68727060930605)) (lf 3539313)) (node (node (lf 1433647) (lf 9372026963314640552008) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 1044912086343434252) (lf 5436416017) (lf 5436416017)) (lf 2007157) (lf 7600770210677578252312))) (node (node (node (lf 25840603766799) (lf 8043591150937750011934) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 1157507577135939598) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 1062931982679490582) (lf 14564368585) (lf 14564368585)) (lf 68727329366109)) (node (node (lf 118209782161559) (lf 9371783753541599313964) (lf 118209782161559) (lf 118209782161559)) (node (lf 1056831) (lf 1157552658723962918) (lf 1056831) (lf 1056831)) (node (lf 1056857) (lf 1108000964973576218) (lf 1056857) (lf 1056857)) (lf 3424553)) (node (node (lf 1319057) (lf 9150512902146787754038) (lf 1319057) (lf 1319057)) (node (lf 15772377293) (lf 639585917232857096) (lf 15772377293) (lf 15772377293)) (lf 1135037413930401964) (lf 3383707)) (node (node (lf 1071961176731410598) (lf 9372026969911710318676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6040502355) (lf 1071933684510507020) (lf 6040502355) (lf 6040502355)) (lf 1117027414004367540) (lf 6641539521041959993372)))) (node (node (node (node (lf 324281165013917700) (lf 6862972507520915324956) (lf 324281165013917700) (lf 324281165013917700)) (node (lf 16174686377) (lf 134151224172660) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230546) (lf 78068681228302) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 135805995245751)) (node (node (lf 44531361898505) (lf 8855364983772758523934) (lf 44531361898505) (lf 44531361898505)) (node (lf 137451705696443) (lf 1125988427059118094) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869909) (lf 1125982378402398230) (lf 6241869909) (lf 6241869909)) (lf 115457138711701987074490430)) (node (node (lf 50031738724379) (lf 7822257252446690033710) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105505) (lf 1157552660871446598) (lf 2105505) (lf 2105505)) (node (lf 1982698) (lf 8781541983078813581350) (lf 1982698) (lf 1982698)) (lf 3547567)) (node (node (lf 11879653543) (lf 7896134307331279798330) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472298815628) (lf 8781397851398063046664) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1144046262788374734) (lf 8043492064049366286352))) (node (node (node (lf 221195) (lf 9150422815860589019164) (lf 221195) (lf 221195)) (node (lf 34638307680279) (lf 1157554855733985288) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415303) (lf 1062927584633176078) (lf 135804250415303) (lf 135804250415303)) (lf 113643749955257345633878072)) (node (node (lf 14161207443) (lf 9150368779262130241576) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 1157560354231730198) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 9224443976037650251798) (lf 16980353229) (lf 16980353229)) (lf 2105585)) (node (node (lf 1302559) (lf 8855392014166615818286) (lf 1302559) (lf 1302559)) (node (lf 5772001351) (lf 1157559260223012968) (lf 5772001351) (lf 5772001351)) (node (lf 131957033337000) (lf 1126008766681628722) (lf 131957033337000) (lf 131957033337000)) (lf 3408225)) (node (node (lf 3892690954) (lf 9372062984415078187066) (lf 3892690954) (lf 3892690954)) (node (lf 131406606491847) (lf 8781289767206029213708) (lf 131406606491847) (lf 131406606491847)) (lf 132507191877809) (lf 9297996761853464100880))) (node (node (node (lf 112710479093899) (lf 8043537107742221467678) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107986675685179542) (lf 88520081686540) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120901719) (lf 8781695092272004923406) (lf 8120901719) (lf 8120901719)) (lf 140204578791643)) (node (node (lf 1237015) (lf 9298140890235679752232) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 130852689133594) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 135247849472026) (lf 14967038159) (lf 14967038159)) (lf 3473689)) (node (node (lf 999887088878010510) (lf 9372026952319524274228) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 128107668906183) (lf 1126035157578367094) (lf 128107668906183) (lf 128107668906183)) (node (lf 68177036410924) (lf 9224444002425929318470) (lf 68177036410924) (lf 68177036410924)) (lf 3449251)) (node (node (lf 3154436111) (lf 9372026965513663807564) (lf 3154436111) (lf 3154436111)) (node (lf 16174948559) (lf 1125976880844062732) (lf 16174948559) (lf 16174948559)) (lf 68727329169461) (lf 9297870665461944008728))) (node (node (node (lf 207182076607324170) (lf 9297978755151535980574) (lf 207182076607324170) (lf 207182076607324170)) (node (lf 16711622837) (lf 78068681285646) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 1125982378402201622) (lf 16711884953) (lf 16711884953)) (lf 114852675792889672658288700)) (node (node (lf 963857191877664914) (lf 9371873825534146887724) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1056825) (lf 1157560355305472038) (lf 1056825) (lf 1056825)) (node (lf 106390194915959185433296928) (lf 1099005860212703258) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391789)) (node (node (lf 1474728) (lf 9371909859828724056118) (lf 1474728) (lf 1474728)) (node (lf 128657491869900) (lf 9002650693891923230728) (lf 128657491869900) (lf 128657491869900)) (lf 69826572574767) (lf 3506559)) (node (node (lf 1071961176664227982) (lf 9298276023513268551766) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 9224263826554996965388) (lf 120410819158163) (lf 120410819158163)) (lf 69827109511255) (lf 7526983236581629083676))))) (node (node (node (node (node (lf 1196170) (lf 8855148809891132719132) (lf 1196170) (lf 1196170)) (node (lf 7583703085) (lf 9372063002007264231514) (lf 7583703085) (lf 7583703085)) (node (lf 1089988771796639890) (lf 9224479999337111142412) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 69277286588470)) (node (node (lf 96217938911371) (lf 7822257243650597011486) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094124059) (lf 1157540562485264398) (lf 4094124059) (lf 4094124059)) (node (lf 67626341195803) (lf 8781397859094644441110) (lf 67626341195803) (lf 67626341195803)) (lf 9445872513900345000124)) (node (node (lf 10330428900450345598984) (lf 6862999539014284247086) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564849) (lf 141301337702450) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 1108016358136594458) (lf 1826977) (lf 1826977)) (lf 3391797)) (node (node (lf 3624255527) (lf 9372062982216054931510) (lf 3624255527) (lf 3624255527)) (node (lf 1679437) (lf 9002686722688942260232) (lf 1679437) (lf 1679437)) (lf 61580100878382) (lf 5829873768000938803216))) (node (node (node (lf 92369178460297) (lf 8043591149838238384156) (lf 92369178460297) (lf 92369178460297)) (node (lf 1482805) (lf 725162012505718792) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 1071934784021938190) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1144050661371592886)) (node (node (lf 82209907429036952849072136) (lf 8855419026968287068190) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 141297310908438) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 8707809041183276679190) (lf 6241820701) (lf 6241820701)) (lf 9445881521099733975230)) (node (node (lf 405355854179819530) (lf 9371783754641110941742) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 5637767240) (lf 1157562556476244038) (lf 5637767240) (lf 5637767240)) (node (lf 66527500509225) (lf 8707908129171172032550) (lf 66527500509225) (lf 66527500509225)) (lf 3457359)) (node (node (lf 128104447402121) (lf 8043735281518988918842) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322848423588720590862) (lf 8560235080896750436360) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1974385) (lf 8043555114444149587984))) (node (node (node (lf 42332338626571) (lf 9371864809538799108124) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424633159703) (lf 1107974028146950152) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 7748524301755060109326) (lf 118211661586583) (lf 118211661586583)) (lf 2056315)) (node (node (lf 14295474323) (lf 8043618178033072422952) (lf 14295474323) (lf 14295474323)) (node (lf 16980091037) (lf 91268122460186) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 1062940778772611098) (lf 6376087583) (lf 6376087583)) (lf 3547567)) (node (node (lf 52228882915343) (lf 9298140893534214635566) (lf 52228882915343) (lf 52228882915343)) (node (lf 14362984647) (lf 1157559260491448428) (lf 14362984647) (lf 14362984647)) (node (lf 16846266603) (lf 1108000964973576242) (lf 16846266603) (lf 16846266603)) (lf 3539297)) (node (node (lf 11068532865974057410572) (lf 9150512912042392404040) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465225) (lf 7748308127873434304524) (lf 5436465225) (lf 5436465225)) (lf 16577896691) (lf 9372026932528314974224))) (node (node (node (lf 112711552966797) (lf 7600842271570151194654) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639543) (lf 1044923633632083980) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 9224470993237368012814) (lf 8120901705) (lf 8120901705)) (lf 9298289549712696230074)) (node (node (lf 47281013456919) (lf 8855220876281263800364) (lf 47281013456919) (lf 47281013456919)) (node (lf 17114325175) (lf 141303753916442) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 1071965570347876378) (lf 17114587295) (lf 17114587295)) (lf 3440925)) (node (node (lf 270367) (lf 9371783759039157452854) (lf 270367) (lf 270367)) (node (lf 1044949476249747592) (lf 6124949611188743929864) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091597) (lf 9076870056433054236754) (lf 139104396091597) (lf 139104396091597)) (lf 3391869)) (node (node (lf 91277957943850287122137102) (lf 9371927887421373104206) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399313) (lf 8781397853597086302220) (lf 14027399313) (lf 14027399313)) (lf 134706483601589) (lf 9371783742546483036184)))) (node (node (node (node (lf 1122313) (lf 6862945485923151052828) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 88520082333708) (lf 11879702701) (lf 11879702701)) (node (lf 5973385299) (lf 7305586271203111387150) (lf 5973385299) (lf 5973385299)) (lf 136905775538391)) (node (node (lf 927828394321764490) (lf 9150422816960100646942) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8254906427) (lf 1157554856136638478) (lf 8254906427) (lf 8254906427)) (node (lf 138003542139091) (lf 891795194289471510) (lf 138003542139091) (lf 138003542139091)) (lf 69827243729007)) (node (node (lf 10268893321) (lf 7600878309163263246382) (lf 10268893321) (lf 10268893321)) (node (lf 1548465) (lf 141303216980018) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 1044926379994791974) (lf 1777873) (lf 1777873)) (lf 3522871)) (node (node (lf 12215238823) (lf 8855337977568157040698) (lf 12215238823) (lf 12215238823)) (node (lf 12249124504285802504204) (lf 891787497707880456) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 140203907735759) (lf 7895909104260166680592))) (node (node (node (lf 900812294652559497) (lf 7379535384781250838556) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1387172460931514421) (lf 141296371384328) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 65426781003799) (lf 747675606824828942) (lf 65426781003799) (lf 65426781003799)) (lf 66528440393785)) (node (node (lf 97316510998665) (lf 9150666011339979096094) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074909) (lf 1157552657650221078) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 9224317875248083648534) (lf 14832853205) (lf 14832853205)) (lf 1056895)) (node (node (lf 51129237069837) (lf 9371846805035894243374) (lf 51129237069837) (lf 51129237069837)) (node (lf 5637767172) (lf 1157555960211685458) (lf 5637767172) (lf 5637767172)) (node (lf 65977744687144) (lf 9224443984833743274022) (lf 65977744687144) (lf 65977744687144)) (lf 3359063)) (node (node (lf 15637749897) (lf 9150566947541339553850) (lf 15637749897) (lf 15637749897)) (node (lf 16040730831) (lf 9076870015751124008968) (lf 16040730831) (lf 16040730831)) (lf 111225898279995991999184944) (lf 9371729694952907980816))) (node (node (node (lf 42334217707533) (lf 8855419025868775440412) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669479) (lf 725157614727577612) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 9224263827654508593166) (lf 135804116066455) (lf 135804116066455)) (lf 69827243499579)) (node (node (lf 14295670937) (lf 7896107275837910876200) (lf 14295670937) (lf 14295670937)) (node (lf 8523341883) (lf 141300532297754) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 1125991174495322138) (lf 8523604047) (lf 8523604047)) (lf 3440913)) (node (node (lf 52231030431767) (lf 9372026949020989390894) (lf 52231030431767) (lf 52231030431767)) (node (lf 4899528713) (lf 1157562559026380908) (lf 4899528713) (lf 4899528713)) (node (lf 2056427) (lf 1071986461069115442) (lf 2056427) (lf 2056427)) (lf 3457393)) (node (node (lf 15906349229) (lf 8855401035659521736776) (lf 15906349229) (lf 15906349229)) (node (lf 7583965261) (lf 76969169600524) (lf 7583965261) (lf 7583965261)) (lf 16577880275) (lf 8043483061248158040088))) (node (node (node (lf 918828892453707914) (lf 9297942726354516951070) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639529) (lf 1098966829160628236) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 891795194289274902) (lf 14564384969) (lf 14564384969)) (lf 68727732084797)) (node (node (lf 118207768879251) (lf 7527109346167288709164) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 141298384650278) (lf 516157) (lf 516157)) (node (lf 761945) (lf 1044950569250865178) (lf 761945) (lf 761945)) (lf 3408159)) (node (node (lf 1319071) (lf 9371846809433940754486) (lf 1319071) (lf 1319071)) (node (lf 14698537165) (lf 9076428662987640897544) (lf 14698537165) (lf 14698537165)) (lf 1135039063399416012) (lf 3506557)) (node (node (lf 131404458746023) (lf 9372062995410194464846) (lf 131404458746023) (lf 131404458746023)) (node (lf 49483795300435) (lf 945832893065084940) (lf 49483795300435) (lf 49483795300435)) (lf 139104664330421) (lf 6198817663272125448220)))) (node (node (node (node (lf 40134926082057) (lf 8043555121041219354652) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 141303082745889) (lf 11879686313) (lf 11879686313)) (node (lf 7852433491) (lf 9076473702282449567758) (lf 7852433491) (lf 7852433491)) (lf 136905775308983)) (node (node (lf 9346855575561) (lf 8043699237328807100446) (lf 9346855575561) (lf 9346855575561)) (node (lf 67623924949019) (lf 1107974028549603342) (lf 67623924949019) (lf 67623924949019)) (node (lf 16846119123) (lf 1071939182068645910) (lf 16846119123) (lf 16846119123)) (lf 115457138711704186634747966)) (node (node (lf 50029859676187) (lf 9371765740242601426990) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105529) (lf 945864784204152902) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 1107976775717503014) (lf 1712289) (lf 1712289)) (lf 3473729)) (node (node (lf 10920724719606218145800) (lf 8043699252721969889338) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832738445) (lf 747672308289945608) (lf 14832738445) (lf 14832738445)) (lf 140203773485231) (lf 6420178585559972954128))) (node (node (node (lf 106507) (lf 7896044218846057807900) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 1157540562082611208) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 891790796242960398) (lf 119311441748167) (lf 119311441748167)) (lf 66528306077753)) (node (node (lf 7674638256168252833928) (lf 9372080983420424912926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 1157555956185153558) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 9076861016248450646038) (lf 14832804045) (lf 14832804045)) (lf 2105599)) (node (node (lf 14832345229) (lf 9150512897748741242926) (lf 14832345229) (lf 14832345229)) (node (lf 47284235075655) (lf 1157562557281550418) (lf 47284235075655) (lf 47284235075655)) (node (lf 136904835670185) (lf 1071965570347876402) (lf 136904835670185) (lf 136904835670185)) (lf 3391835)) (node (node (lf 3892690988) (lf 9298239979323086733370) (lf 3892690988) (lf 3892690988)) (node (lf 13893165199) (lf 7305550241306580729868) (lf 13893165199) (lf 13893165199)) (lf 132507192107241) (lf 7379535378184181071888))) (node (node (node (lf 95117487743115) (lf 9372026939125384740892) (lf 95117487743115) (lf 95117487743115)) (node (lf 855785096552431766) (lf 141296639623180) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9076798002144061472918) (lf 9076743918260092289038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204713140467)) (node (node (lf 116560313385106) (lf 9150512894450206359592) (lf 116560313385106) (lf 116560313385106)) (node (lf 4228243487) (lf 141302814277658) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 129749620244506) (lf 14967070927) (lf 14967070927)) (lf 3375385)) (node (node (lf 86441664369572614550765582) (lf 8043618184630142189620) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7047028745) (lf 1157562559160598638) (lf 7047028745) (lf 7047028745)) (node (lf 62129722466349) (lf 8781596043866528170054) (lf 62129722466349) (lf 62129722466349)) (lf 3375481)) (node (node (lf 3288719399) (lf 9372062992111659581512) (lf 3288719399) (lf 3288719399)) (node (lf 7583965201) (lf 1071933684510310412) (lf 7583965201) (lf 7583965201)) (lf 68727597867093) (lf 8043492068447412797464))) (node (node (node (lf 43432789811215) (lf 6863008537417445982238) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 88520215707662) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 1071939182068449302) (lf 14564368537) (lf 14564368537)) (lf 68727329366077)) (node (node (lf 100615985488019) (lf 8043699245025388494892) (lf 100615985488019) (lf 100615985488019)) (node (lf 499769) (lf 1157554857747251238) (lf 499769) (lf 499769)) (node (lf 729121) (lf 1126015363751493658) (lf 729121) (lf 729121)) (lf 3457321)) (node (node (lf 12148121769) (lf 9371873831031705026614) (lf 12148121769) (lf 12148121769)) (node (lf 14698520715) (lf 7748272096877392019464) (lf 14698520715) (lf 14698520715)) (lf 1135039063399170220) (lf 3408255)) (node (node (lf 1071953480082833550) (lf 9372081013107238862932) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 120410953392339) (lf 1098955282677383180) (lf 120410953392339) (lf 120410953392339)) (lf 1135041812513849524) (lf 6715326497336932417564)))) (node (node (node (node (lf 92919001391241) (lf 8043564128240474112028) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686353) (lf 137449759055994) (lf 16174686353) (lf 16174686353)) (node (lf 14564368595) (lf 891790796242763790) (lf 14564368595) (lf 14564368595)) (lf 140204310192311)) (node (node (lf 26939175837705) (lf 9150512888952648220702) (lf 26939175837705) (lf 26939175837705)) (node (lf 137451705696443) (lf 1157562552718147598) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 7748524306153106620438) (lf 6241869901) (lf 6241869901)) (lf 140204578889967)) (node (node (lf 32437673615371) (lf 8043618181331607306286) (lf 32437673615371) (lf 32437673615371)) (node (lf 9445588753034933305504) (lf 1062958374515998790) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908841) (lf 9224263840848648126502) (lf 1908841) (lf 1908841)) (lf 3490121)) (node (node (lf 12416524455) (lf 8043708259921224646714) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 945830694041829384) (lf 1695823) (lf 1695823)) (lf 1144046262788374702) (lf 8855148803294062952464))) (node (node (node (lf 9597722763) (lf 9297996768450533867548) (lf 9597722763) (lf 9597722763)) (node (lf 65425170161715) (lf 1071945231127920648) (lf 65425170161715) (lf 65425170161715)) (node (lf 119311441649815) (lf 1071934784022134798) (lf 119311441649815) (lf 119311441649815)) (lf 136905775554793)) (node (node (lf 10537345171) (lf 7379517376979811090472) (lf 10537345171) (lf 10537345171)) (node (lf 12685058205) (lf 1125988427595989014) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 91262820859930) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 17044242358287) (lf 9371900848231422787630) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211393167559) (lf 1157560359734657128) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355079848104) (lf 1044950569250865202) (lf 136355079848104) (lf 136355079848104)) (lf 3440993)) (node (node (lf 1417261) (lf 9372080998813587701818) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 9002650696090946486284) (lf 122609439662223) (lf 122609439662223)) (lf 9445818464107210014896) (lf 9371783738148436525072))) (node (node (node (lf 112711552835723) (lf 6862963501421172195358) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651826838) (lf 891801246301208588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 9076842997451894620174) (lf 5973401625) (lf 5973401625)) (lf 9372081034555501134042)) (node (node (lf 30238650343447) (lf 9371927866530652176424) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325103) (lf 141303216979994) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 137447141163034) (lf 17114587351) (lf 17114587351)) (lf 3490073)) (node (node (lf 999903581619609750) (lf 7896044233139708969014) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 119310502125705) (lf 1157562559697469558) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873101) (lf 8781695129655400267858) (lf 132507057873101) (lf 132507057873101)) (lf 3473785)) (node (node (lf 7449468967) (lf 9372062994310682837068) (lf 7449468967) (lf 7449468967)) (node (lf 14027432137) (lf 747674507313201164) (lf 14027432137) (lf 14027432137)) (lf 68177774944340) (lf 6862972505321892069400))) (node (node (node (lf 351297264683180042) (lf 9371765731446508404766) (lf 351297264683180042) (lf 351297264683180042)) (node (lf 16711622825) (lf 78073983025166) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 747680004871340054) (lf 1794139) (lf 1794139)) (lf 114852675792889672121417788)) (node (node (lf 963870386017198226) (lf 9298140892434703007788) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1056817) (lf 1157562554328760358) (lf 1056817) (lf 1056817)) (node (lf 1827037) (lf 1126027458379579418) (lf 1827037) (lf 1827037)) (lf 3359023)) (node (node (lf 1474732) (lf 9298140897932261146678) (lf 1474732) (lf 1474732)) (node (lf 119860593524874) (lf 675614712641273864) (lf 119860593524874) (lf 119860593524874)) (lf 62129856700463) (lf 3539327)) (node (node (lf 3288719405) (lf 9372081014206750490710) (lf 3288719405) (lf 3288719405)) (node (lf 133605361377491) (lf 8781596011980690964492) (lf 133605361377491) (lf 133605361377491)) (lf 69827109511223) (lf 7600770212876601507868))))))
set_option maxRecDepth 524288 in
private def p27917 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d42d783cf07920f5c2bc897112ee1ed41ce80ab0785391e105820d118a008c3da497d81ba17ec1fc86b70a22141459c83611642115c218897c9c830f5c0544e3b8c8e0a821fcce3b0a92154435b86bb130e1af44c186b913121ab4288850b0a0a15c42b783f91c8213bc279845d08c611ac4be89790fc2109c2ea80cd019e20b42f982b70b8e1a0422a8767021e1afc71f874b0f6a08342da4e4187f21ae435b86bb130e2624288850b1c8217542eb842712f1390671d85510d6e1aec4c386bd13061ae44c486ad0a2a0c7418d8e41105a05a425682b71c621a0417d826f04e21d9c3b788c50fc21afc362874b0dd616d409a83d307ae01144b787b5004a02da720c6bd0d7215242b785711c76154435b86bb130e260c3568e410c7a1d643ad87610d7e1b0436287670e9a1b7c72387e102d604340078e3f0f6a392610683d70b69391e35c86b713121ab406680cb12f225542528e4385621a02720c27104d61f8406589549c630adc256863d0d021cae3ac84fb8ed21d9a1fcc6b70d76261c71888c504de0fac35e86b90a9215bc2b88e3b13121ab439589791c820fe431e85d912aa13ec7218e3f0f6a004c722c0cf0fc138fe28a831d063638fa721c6bd0d7614ec51d44fb8d6e1af44c1820b0d76261c1378e3b0aa21ab4007819b0dea1bdc36086c30e9a1b742da84fb07a60f5c086896f0f6a00843f043f98d5a1ae435b89890d76261c71d83eb1c622314137872b12f2152422e897d07f21472720c6b70d7a260c10586bb130e09bc35c85490ade15c471d85510d5a145418e831b0eb61d7c36086c30e9a1bdc2da819b07ae003c3da8e3f80ca02da395c5d708c6129431e841d0e561d6271ec6bb0d7a14ea6c3c5cb1b0d38c635e86b90a9215c435b86bb130e2624189830b1c7a14742e8817712aa17647158e309c7b172c28e46e18d8e1b8271dc6bd0a921ae42b783870d6e1aec4c386bd130614844b78523118a145428f851106da00943f080230f6a003c35b86bb130e11ac13886bd13060f5c106816d0a42043436d86c10d9e02a471cc00d065538de5858295168538d635d86b91c6708d42f94e31853a259a717c11d0c9a2baa716c4ad026938ae5ad8295162138a6285831d062604ea713c0b902bd3896189830b122e0a7a711cb4503be2bda710c241030d387e22383469c3b12d409d4e1b8a66191270cce19055a0aa440c4e1990260ad441f4e17860218ec70acdef0e29384e1ef83649bdb37b409a4df58a0a1adc6fa4e11861614140b04e0f89fa1a643b9873a9c0b05c425a8e049c1b1afc383822e9c1706240f94e098b921472703c20f03a5381626b85189c07091411245c58d7a0f942e24e01848a091c5ef4dff8d7a17126fec713060137ee22083469bf316a42c34de99bd20c026fbc5c70c4505760b7815c9beb0f0c2a6859e9be71b1c3a34df18312095a6f7c6c10eb537b627e86e50ed21cf26f5c171097e019c09d472b8ed21caa3a1c6c50e8613f26f4c7110ee71dd43b94de78ed21c1a6f2c22f06021c1c3b487129bc711e432142dd85ba0b7c0c74de18a3a17242134ddf8a6e19126eec1731b8e144418f4ddb82ee036a6ecc135045e1b9c3ae87089baf173428e4dd5808201a20adc16f02b5374e2a3851c9ba312f43454dcf8082001a6e6c2dd0535372e118819f02f937260df81b89b8f05cc0894dc5856e36fa6e1c0bb000d37062a5851c8d3b1abc34e4dbf8d6212b418081350e2636f63b486e49b771ad42d98db986021d3c3a887169b6f173c2054db58ed21d2a6d9c7750e5d36c63a487258eea1c924f5c23502fd24c635e86b90d6e27c42be89ea91cf1ae447389309b5f142c282831d0616126405e815e9b5b0c6c185854d03e936ae28a831d063601940594da9807636560ee81bc9b0b1af435d8d94922f245c2a586bd0d761ae435b8d850b9a19842ce86210c460a041cf8429046e0ed4112833d1601369e22381029b0b245c2a586bd0d6e36142ce4da58d7a1aec29c8349067136161cf8d85122e1af435d83b51b4a369c19c8349069a14e459f4da78a961af435b82430b3e07540c34da5964a366c56749818d7a1aec292852713013656292852713f1361648b854b0d721adc189830b1b0a2c1c2e88d949b0b2c4c48b8d851b23152c6c6c6bd0d6e16726c2c39f076a2c044c2c42b0679245e35c86b706260c2c2a789170536199248bc9851b2211fc2a7818106360c2c58381f51b1a2c3c0c086bb0d6e0c5c18585cd162609640ef89171b0a0fd24b9c5810afa25ca6d1c5d9044536862ee83f2930b36446cb85c90b9a26145698d9b166526164c28ae316b2366e1498d88930b366c0c0830b062e096423f86bb0d7208844c283f2922f1aec35b81df122e244c6cfc5fd07e9367605c80069b37090c5ac847f1b33105c1f94d978a9e363635c86b71b19365614d86609b2707940c34d918a9e363e35c86b70ba236366bc8660930b176c2ee89849b17090455e4d89848608926c3c6bb0d72108c2f84d858c02360e301895091d318044f748e78d7a1ae447488e69b031aec35b84450c4135fe01f80ab012135f65a98243161d23a635e86b90aae15644a648e791d2154c4734d7b807e001a6bcc31306160a6a6bbc03d037935d628d8d73888e102a55bc1df156d35c601e8d6f83be06f26b6c1df167535ae59781df15e5) (q (ReplayFast.packedGroup 6 0x38442fc8899028a2b8a0a5c6bb0d6e277c235826b0d72278415886bd13ba0f5c106816d0e9a01143568505063a0c2c11787070d7e1b3436c8713014a0424180807301ba052c0b188988e9b1ed418d831303a61d324b7c46b02191d363a686b70d7a27743da86b913c2231647d855513d62d1a3a6c6b70d76277c35e89dd12de14844e1852311a625c43e187b50d7227842ec85d712b6276c0bb88fb0e9a23124b8c515063a0c6c01180b692df1ed435d86b713be1ae44f086bd13ba25bc4ad8987142e05dc4b888fb108e15545a380d10bae276a50bc7b506360c4c0e9817a930f1adc4b7823512b525c635b896f12b625c43da86b913c21af44ee8515063a0c6c0bb81af11f602dc3a687c293071af435d81a30a7525be4b887b50d761adc4ef86b913c21af418b830b044e17644b78b470be62c342e3853b1696068c4bec97d15ed25be35b86b913c21ed435e89dd06360c4c4b7497d84b225e6121814e92e30c4c3da831b0d6e1af44ee86b913c22ce44b7c55503a623ea4aac2210c020fc2476c8d30a4614ec59e48c581a2211a416c6e50ed21b623f0c6c30e9d1ed635c86bd0a9215ba3a6c12b037e1554025807114d516be35e86bb167a150e0d7854087f328cc1a68a3a829f1adc35e89830b5e25bc1e986bb130e148435c89890a8623b42aa86ad040e16d43a786c30e821c5c3a686c10db639141fc8b470bb2255450b87e104e205ac4bc846701a204240a7882c8a871adc35e89830d76261c2d7896f0a420fe435c8989118a17644aa87b512e2154c59c86bd0d7605dc2a147b58d6e1aec4c38a170fc209c40b585af12de119c35e898307a6391c727806700ca20b43da820d12fa1b3c36886c10d861b6c38b8741029e042a727c3f90a2a142c1ce48c58d6e285c3f08e450d7a260c1fc86b9131214542858b470aa625c472388c50739391e35b8a170fc216bc4b7800f002a38fc3da4a1792f21adc35e89830d76261c2d7896f0a42119c35c89890d5a285c06789551c1b0ac4135863d1c1a1d6250bc9790d6e1aec4c386b91312176450b4e458d7a1aec2d785391c89231602286b70d7a260c35d89870b5e25bc290846707a61ab4138863d0eb61b04462816b0d9e20b403087b5041a02a2462c0450d6e1af44c186bb130e16bc4b7852108ce1ae44c486ad1c6223142a987b500ca25c2722c5d512f21adc35e89830d76261c2d7896f0a42119c1fc86b9131214542858b390aaa154c4768971073a011403280670f6a20b4462827104d61f8450bc0cf12a925e635b89790b5e25dc285851507f21adc35c89890d7a260c2d7896f064225c41ce804500821aec4c3852116721554476806500ce1ed44168a1704e209ac3f089550182001a4bbc6bd0d7614e22d7c3f90d6e1aec4c386bd13061ae44c48e4512e2154c2d789790bae39545a3487f819235ea2d7c6b71c8a25c42d7800f0a2a0c7418d887f016e393c3da487f8b5e003c288851506ca391c35b86bd13061ae44c48e4512e2154c2d7800f07f2145418e831b000a00fc7088adb016a2a3c43f87b5027e01dc5598977067e040a723c5af001e144428a836d0a3e1adc35e89830d72262472289710aa61aec4c380071c8e03242ec89549c8b16bc00785150a22391428f836c9cab08d42fc4e459c8a0fe472a8b470a2a142c72c8e57073939661fc86bb0d7217e411382211619395e7228e550082391e35b86bb130e1ae44c486ad1c8e001c06480c712aa20b41358e309cab0fe435b86bb130e1ae44c485150a16175c2ec897912aa0e740648dce9c8b16bc00783f90d6e1aec4c386bd13061ae44c485150a22142c2aa8e4511da38fc3da839d06da010402280670a3e20b450b89791c8e23142ec89551ca703240034e478d6e1aec4c3846b0fc2030c00348c58d721adc4c482b7095a1af44c183d7041a05b435d89870d5a0c744624a178d721adc4c482b7095a1af44c183d7041a05b435d89870d5a0c742eb8463118b18f43ac875b0d7e1b0437286cf0e7e04cc05284fd028e01cc708887e8b5f145428885af0a3e0db435b86bd13061aec4c385af0a46231435c89891c8e009401187e10f6a05ac1eb8a1712e212a42a98e4f008a02a436687218d7e1c841c74e4f8d6e1af44c186b91312154c1fc831b062629ac02781d311d9285e35b86bd13061aec4c385af0a46231401187b5004a1f8450b8e4707f214542858e4f073939460bb85f89c9f1adc35e898307ae1aec4c3846b02d60114726c0a91c971b3c36086db0219053e06e86b90d6e26243568505063a0c2c25682b709fa0c040a7815f10fd16be1fc86b70d7a260c35c89890a2a142c2d785550aa623b44b8839d008a019403387b5105a05b410684ad056e25f436686bf0dca04d2722c6b70d7a260c35c89890aaa23b435d898704de09ac462817712a9390602f8006947b05dc29d497d808a01943da816d1c8116be1fc86b70d76261c35e89830d7226243568a3d16720d8472385af0e9a1b043ad8a1712fa25e42eb84630c7925f635b86bb130e0fe451e8a1716720d8435e89831c8e16bc3a686c10dea25f423587e1004a066c4624a1784de09c446280250fc125f61fc8a3d16720d8435b86bd1306391c2d7874d0d821d6c36d8a170d76261c35c89890d5a18f431d85d912fa25540858e448b5f0fe435b86bd13061ab428a850b0a0a) (ReplayFast.packedGroup 6 0x1ae435b86bd14160ad41e088b301461aec504801f0fd609c4235816b0d5a053c0c780df05a602143e38205002a37d6180810b0e2a37763ae86da810b145418e831b010a02d21e0ca170782001a6e6c857095a38b44168108956f1c541804a17863a285a1e0c505063a0c2c71341db853e26e2051c0a301a301046ce40a38d6e1af400f87eb01461af435b8505063a0c5c185815f04ae22cc06f814e8147028c55186bd0d6e034453a81db129e2adc1e085a283b72a8c0688a750d6e1af418d830b03ea0f040ed40d18d7a1adc18d830b00e60342051caa30d7a1adc18d830b014629d4068c1f31b99028e551801f01460754068801f0156009c554c19103050346185831b03ea2aa435e86b701a236941cf81db9b5a1672051caa30d6e1aec35e8a09003e1fac138846b02d61ae450586ad129e028c068851f156e076c0eb859f0a8a152c5598ac10cda19cc31e8e150601028e03986b70d761af4504801f0fd609c4235816b008a003c055810b0f8e1b6c10086c10d9e028a6e6c1dd129d286e37e87690d991c3e35e86b70a2a37d42d140ef82d63932076c6db0eba1b3a068c5150a220c6c18b81b106d61fa205fc6b70d761af4504801f0fd609c4235816b008a1ae45058abb0212175c2ec86d913ea257435f80d10dca38b442b401f803e02fc6e740eb8d721adc35e8a0b0d7628242eb85d913ea033c4ae40bf81ba1af435b86b914161aec50486ad01d602fc07780ed1166215c4fd814f0c4e1174300826705a62b9c58981151b4626e431c8e250ec6092c363870e91f7078c57c470b8eea1c2a066c29b1371007e18d831706260c2c6ee8045003e001c18e86b90d6e1af450586bb14121ab42858505061602ec06180c1017e057c4fa895d0bf2215c45984a50bae0ac450d8e2d15c61bac08b86c514061dbc24c86470cf9007e18e86b90d6e1af450586bb14121414185803f02c622cc00f8857019a23ec02e805b13ea01842bb89030bae05462ac8b46803f059c02286b90d6e1af450586bb14121ab418984ad056e38b437286bf0e26397c481801f11c209bc101830105a60b340a78dcd1371007e35b86bb0d7a2824012801f13aa1f1c10281509cbf1ae435b86bd141612b40b380451c5a1b9435f86cd007e003c18d830b00ae017c3e3806107a202a41008209129e23840d081f282a31af435b86b9141612b41ea86ad08ce05a439e84fd099a27ec38986cd056e144418b80a9014a003c00a81510fd60c046e3826701ea053a72ec0411cb71af435b85150a160c7418d831306ee010c1b98a03016604ec70889ed0f8e215c4598077022e29e272cc5510739395e1388639021a1d84727c7450dbd391e722834d1adb35b457a4e4595e2077c5914e438086001a719c5450b3938b615b81349c1b02ec2034dd98bb2390a499c6c502d61b7c08648d18d7a1adc46885211265234635e86b711a227526dac4fd014a1b443a04d8b8dda1cea57bc4fd14671b6c3ae873e942f00fc70846d18d861b42376c7750dd928562a2859e93bf04344168134810f0c740c780fb010e38424eec6b90d7639524edc31d068e03f40448e1093871aec35b85c70c42261e21483f092fb1aec35b83170616095c12c85c7089e1882423c10f017203fa1fcc3f906ae211a43fc7b512f91c2635e86b90d6e1c2443f8a0a92fb1aec35c8e33046a172c2e4851b06360c4c4be81d302fd25f6020850b0a0a12641c1495b961a2d2c18b830b12f9255611a817c9267149c47048d18a46234247dc6bb0d72033406585f891db1ae435b86bb141a1af450585150a220db44ec8521002a28ea469c60113f5231635d86b90d6e283430089fe90ff155c48247098d7a1adc3844847869e2c723f4c6bd0d76150435b8a090fd623844ea8527002e28ea3a6cb131b162bf2384c5530ab2240a36ac6bb0d72031c06285f8840f095431341e18d8e1b520a5c13f151501860308235029501860a5874d044e1aec35b89df0d7a277403088d30a461ed435c89e1040e175c4ed8709167219b433b8b4303c224cc3e1854b0a3a17342e88b0b167e255459447c386360c2c43f81f883c31aec35b89df0d7a277403088d30a4607540f0854b1676077c0c58af483c3075435d86b713be1af44ee806111a6148c50a814b041609bc3a680450d7227842cf8b3b03c203446df88468e131aec35e80610a75081e35d86b713be1af44ee806111d9052e0be80618e9a011435b86bb13be1ae44f086bd13ba1ab403089c308ce0f4c290814b11f605dc4ad85d91c19052e1038555056a071c2da8db50df901863a680450d6e1ae44f086bd13ba018400780230f8605b410683d701521b3435f86fd0296256c0bb88fb0aaa0ad40e3414b8d6e018401287e900461f0c35d89df0d7227842ec814a80c31d3435b86bb13be1ae44f080610bb2175c4ad89db02ee034428a831d063601c4037803f016901863a680450d761adc4ef86b913c2145418e831b0e121f0c05a803f00c2211c03784ad056e05dc4ad826b113305a46ec40618e9a1ed435b86b913c21af44ee806111891c263da86b70d72278435e89dd0e1205dc47d8555046a2d1a384c6bd0d6e27741eb820d02da1d3402286bb13be1ae44f086ad12b60ac4135814b0fd208bc38387090d7e1b0436687130dce029418088991c5a211a44cc0730d761ae435b831d019a))) (q (q (ReplayFast.packedGroup 6 0x1adc285831d0626007c02e813b10ad030e2bb870914d502de189830b053902760b4809c814705a4323809d89161cd436486e30261017635e86b7013a280c35b86bd0616141402e80dd063a057c45984c7022e1ae450582b7095a05a418981310dc61b2439a848b0c8e19340ed409d8d721adc35e8a0b056e12b40b4801f0d5a145428580a3013a1fac075813115c61bac43f86c50ede3964340409d81461adc35e830b0a0a017406e831d02be22cc35c8a0b0d762824288850b01c2037c4fd814f013a02dc4fa83f7093211542a7861d0cc102de138846b056e12b40b486ad062e0c2c2eb81310dca02dc12d409d80ba1adc35e830b0a0a037418e815f1166038435d8a0908d6028c23f86b914160adc2568169013a03344fa85d702621b9c36083f50e5a1072051c6b70d7a0c2c282805d01ba0c740af88b30626050c08a89b9018627d471d80a281871adc35e830b0a0a017406e831d02be22cc08a89b9013a03343f5813f01d6030c021837710fe2a52061c0c3000d033635b86bd0616141402e80dd063a057c459851101c2037c4fd814f07ee026422a40c9856e12b433e872b0c71030e35b86bd0616141402e80dd063a057c45981151372050c35c8a0b056e12b435d8a090d5a1444189829f0c8e125c05189f50192030c4ae87eb0bb209ac23580e10cfa27ec3b38455016f1afc2fd87590c71028e35c86b70d7a282c15b84ad02d2007c35d8a090d5a145418e831b0bae118c33e87670ede1afc36286d90e7a1bac27e8e2d071601841b789ed07960f1c3e389d5016e25c4010800f11c21fac137810c813b0c4c185854f0541026630e851c80bb1af435b86b914160adc02e86bf0ece12b435680990aa219fc32386e502d20c4c185829d02620a644dc4099803e1454285839d0d6e1af435c8a0b00ba1afc03086e5095a05a400f831b062638b402881d3120502160b4813480bb1adc35e81690d76282436c805d0fd611ac138810880bb1adc35e805d12ba1d6435d8a090d720c5c185808501d6033c55d89f508c60264133814f04b6171c2f84099862e03ac55d830b0d6e1aec35e8a090d5a18e42fd825b029e361c3ad4085803e1adc35e8515063a0c6c04287c7021e02da042c6b70d761af450480a313f6117439e86ef0d72282c2568169003e1ab404282f104ce053c078810f1166133427e8157013a026451140858eb21adc35e805d12ba1aec50480a313f6117404287130d72282c15b81690d5a0c4c185830101d618e4300814f01e222cc16680cc810b1af435b808481471adc35e805d12ba1c4c35c8a0b056e05a400f86bb14121ab428a831d063603cc07a88b3029e099c1698301021e02dc3e380858412081447081771205017635b86bb0d7a282436c805d0fd6021435c86b70d7a282c35d8a090bb2089c00f8151157617e443f80c30145054635b86bd003e145418e831b021e02e405b87c7009a0184051ce5b000d021635b86bb0d7a282413586b91416176415b84ad11310176135816908d6042200fc6b90d6e1af450586bb1412011400f87eb02d611ac13880a31b9a028c35c86b70d7a282c35d8a09010a25742ec805d000e02e436a8aba81471ae435b86bd14161aec504808512ba17641e088b3003e1fac138846b008a1ab418b830b01ba037c0a7825b0bf618e43ac86bf0dca031c0518856818f05ac2568e2c81471adc35d86bd1412007c3f5827108d61ab435c8a0b010a25742ec80dd078222cc06f814f062e0c2c12d85fb0c721d6435f87670e0e0ac4189822d00ba001c36a80c715c627d4252867d0c8e0a5c0ed405d8d721adc35e8a0b0d762824042895d0bb2016c02e89030aee018443f8150810b1af435d80850a76028a0cbc7510ded02fe07c8346814702142cc86b70d7a238405185150a220db4007818d017e17540cb420382d6277a0cbc6b70d761af4504801f0fd611ac0b586ad062e0c2c15a8e570bf6096a05fc6b70d7a021447083c11166028c0c086bb1412007c3f5827108d605ac15a810d0dfa1b7405f86c312061bdc10181968b33007c01687e8817f028c35e86b7031a17ec4c183c111661aec504801f0fd611ac0b586b914161ab428a851103a202fc07089fb0c3a14742cc89f50bae2cf472b88d1001e0db22ccc0a30d7a1adc0c588e10d76282400f87eb04e211ac02280c90f86001c2cc805700be27b43e38061078a004c10480ee817f1ae435b86bd14162aec05f867515650ad635b86bd078222cc35d8a09003e1fac138846b02d61ae450586ad06260c2c06e80b90212001c36d86c105361c544dc82ad059a0c0410482030f8e015c48140858d6e1af41e088b301461aec504801f0fd609c4235816b0d72282c356817712060ad404280dd0172042407d86db03121b044a7871505ae07fc1804085846a05dc05181a11306021237ec3170616096c0a780df15762abc3158abc810b1adc35e89030d72282c35d8a090a2a1444285831706160db437e89d50bae0fe44fa83450686109c042844504b5234e35d86b71bed1d6e35b86bb0d7a28242888505157a115446946fd8d721adc35e8a0b12060ad41e088b301461aec504801f0fd609c4235816b008a1ab428a8511062e0c2c1b689d507f20d0c1a280850312253c16b81ff06021c4c38a86bf0d821bf43ad81c70c721c242fd806104b6397407c8006810b) (ReplayFast.packedGroup 6 0x842a186b90d6e1aec506831d0a220c5c03181130fda11ac138805880c7018c4c180630296111c0a586bd0d7614ec0c88a2b040e29244628184840f173c361414b856a291435c86b70a22142c51b8427082e27da031c2b5148a1ae435b86bb141a007c18d83171476148c31588e5149206c4227820680b3007c35b86b90a2a0c6c18e8021016a1f241eb820d02da043407786df0e8a1d4c02c851f11d9016600f86b70d72145418d831d004202d43e483d7041a1ab41e985b480431ae435b86bb141a007c00780590416018c011802111ca1fb429184f280c70164031820b001e0ad435c86b70d76283400f86ad06360c2c3e4816d0296148c472802503421fb42338afb04e211ac08680ef152a1b7c1e987450ea61b242d844678d6e1ae402c86bb141a007c0a5852311ca00943f681a10f9205b4031820b001e1ab418d830b0c6e18d408680ef0dbe1b6c3a2875d0ea61b3c05383d30b6215e40fd81e312a50f4e02286b90d6e145428585511c520e7442c804d13c1052e35b86b90f9205b402c80630416003c35d8a0d003e1ab40a585790b661d3c3aa87510e3a1b7437d826f11ca00943f6827112dd09be137819a8297150c02c836106360c2c0a581a103f2062a0a5cb3b15161ae435b831b0616052c57a4059801e150c19882b50d721adc35d8a0d003e1ab418d830b13b20f4c290846706b216bc38f87450ea625dc54580590f9200ac10681a10b662bd4364c57902970794364405992ee1ae435b89d9063a145418d80b300b2150c0a5834480b31ae435b82b50a22142c213805913ed052e2a18977003e1ae435b86bb141a276429080bb088e001c0a58aae80b3007c35c86b70d7628342908321082e278459480591b8516662e78d808a871adc35c851506360c742a180b50f921444185859906d6260c36981f30e1d16662cc86b70d72145418d831d0a8602d43e486bb141a007c4ec852112ee2a2c51d809714d116662cc8dce8d7f0c7470845998b32007c35c86b70d7628344ec85210d7a02e429c86d48b3314542a1851106c9150e35b86b9003e1aec50685430a42276428a85110a3e0d8a2a1c6b90d6e1aec50685430d7e150c2cc86b70d721b943e4816d001e1bac3a286df0d76283437988e5004a25bc3f646f3832238f2375c6b70d721b943e485430b32018c105800f0d76283400f86ad0df21d4c2d985790da606040d388e504de0662372c5430416003c35c86b70d762834011802111ca1fb4279c26f02d611ac08686df0e8a1be40cd4063801e1ae435b86bb141a007c18e8515063613cc27883d7079e1f244f080b3004600840328063008a23943f6890510b209bc15982028b33150c28a851106c5082e00f86b90d6e082c10688e500461f222a1c6b90d6e150c37285988da71454282831b06161b4a372c543020a0c7428a831b017200a400380410165150e35e86bb0a861b5635c86b70a0a0c2c18e8163116e2a2c557813f15ad1b4e1e181fb0b451b260fd89528b471ae435b89f1003e254c2bf86b90d6e27c435e89530b4601e454846c78e8a1b4a362c20d07ae0292361c6bb0d6e1882360cb1d155e10b4594414b8d721adc50b803f116e052c56b46bf84de09c447280250fd9166608787ec856b27ac2cc887f0d721adc35d831d0a2a142c282830b13ba108c1ce8565056a1afc2e386c30d8222da361cd9d0aed0ad635c86b7063a142c28283130616010c1bb829b02c204ec4df8665056a2162360ce27000d166643f86b90d6e0c74282830b00be001c05d80b902be166235fc5f31ca617c22ccc8b70aee171c71a45778d721adc35d8a0d0a22141418b830b08aa096c4ff814f0c02039455e445d8b8e117220ec4ad1c5a107434040c38d7a1ae4061806088bb270c20685f0883b1dbc1e0c7450dd50e2e2e3851c819b35e406640f381e621544208123101903ce0798893022e26ca066c50b019a1aec35c85050716107424c85cb078217c220ec6b90d6e17241fec54f0cc10f061fe800687170e2c35c86b70b92198a1c5c50b06260c7409d86b70a2a0c6c185838b019e26cc1e080b31c221efc449811714f201dc03a89a501e20ed40fc43c1819a145428583b706fe0e142a4839c86f302f42e58d72819f033c14c837887171ae435b885910aa210432680cf06f30a4c58a40cd80860332194c6c70de50ad635b80f3019f2bac14a8aca819b142c189831d02761af435c851506360c2c05980cf019a0ddc1b983791b1a07e4194857105690ca62858313063a04ec00f86b90d6e0ca442c855510350ca618e8e110a2a0c6c059801f0d721adc19485550f92254c4f8804b00f22942194c01f0d6e23f44758863120215fc08b8ade856b0c6c18581f90a2a0c7405986b714d62a3c5a281e30f5e208c02588ea819b1af435c80610aee1c2406641db9b7216d20a8c01f0d761adc4de8523119503ce08e81151159033e35e86b90a2a144418d83130616074c2a4856f06e636340fc80cf13060d0c0c581a106d9033e189831b06160a6c35b81d30a921af435c856f06ee19941b98d8d03f2033c1c386bb046a17e42068343069203ca078c6b701e2208a079c00d065103c635c86b712a62524717892681d7047457540cf8d6e294452d8a7314ae077414c8926819b1adc18d831314d6074c02ec05d0f2a01443d5405d809a013c40d401f8d7a)) (q (ReplayFast.packedGroup 6 0xf4e1ea83d28c6f160431b40c98d620322028c16b00a110760b4841c8eeb0abc44c47698d6238c23aec1691b7d1d660b48dc487fb11941fe47518eb2007a0a5c6b102951d1e3598dd88e8b1aec70d427584ea37c23a0c6bb1bbd18f6359863c8c771acc31d413382d204ca098c16902611a6635786988d371abc34d46978d5e1a5a31cc6b30c7119ee358867a815305b405440a582da02922dac6b50b6904360b5810c821305ac084410782d6041a085c16b021519f6358867c8d031ac434046798d6219e233fc6b10cfd16c635a85b08e3f1d1438f46f18e8a1bc2393c7510e4d1c8e3a887228e031d4438047318eba1cc239bc7690e6d1cd63ba873489fb1d1c27e473f8e8213f239ec73f09f91cee39e84fc8e331cec27e43018e320c0238bc7170601054e0b3815282ab059c0aa40a782da029a0abc16702ad230e35d8de286cf05d41b346c582da1b12082c4a30209230635a8e48917f11d470948bd82e2387245dc6b91ba122e62d18930816b05d405a40b382ea02ca09dc1710275058e0b7816282bf05bc0af45c38d7a170a2e0c6bd0b8116fe35e85be8d171ae434546458d761912355c6b70d55190e35d86428c831aec32048b3817a35d20b0c16f02c11aa635b86a88d4f1adc35346898d721a22343c6b90d0d1c761618dea8deb1d7437a471b860213f46f9871a8e231c4418046df86021c7438d41fd844a1b7c1fa41f783ee0c1c0fe4435807210d243fcd7d15f11bfe3ba86fe90c722244ce80770f71216634786548d9303ec30e80fc80b31ae435b80588d871b0c36986c890af19b459e46c98d721adc36446f78d1e007a2eec5dd13f91bae37586f68ecf1ae435b891b127624e4487864b0ece2bfa37ec6bb0d6e1bf4474814e8dfb17f430189748df72c8c2d48b208a4f18ac30445258d7a1bec29285270a462712292c6bd0d7627a429289c68dd71bac30186fc90ab033c38448238e9e2d4a396c6bb0e591bee35e86bb0df5206e593881b16bd1fa63f48afc8e5f2c7459f842b16511cb6396872f117a148445c482183ba23ea3f4caf108562bca375c6bb0dd61fa2406c6bb0d6e25a440689d2903710ac59b474f964610ac59746eb8d761d3c6c286ea901b17fc30189d08fd71af4030857d13811fa63a789d10a46233a3e1c6bb0d6e007c503852311bd1cae3958a9e8db71b6c36987c28f8f12244d947c38d72053c36d864b12fd1ed635e86b9003e280432589ac8f5f19b432947ad8d7a1adc23347ab870e15ba3cac48907e91cb635e86bb0e591d9e58a824115811d6e4f789370afa27a23acc6bd0d7627e42ff897a8e9f1af43a7474d885a0cf2383c70715461d341228aee8e9f23646c289ce8def1aec35b801f11a21bdc29289d68e5f148c292892c8e5b252c45d852712551cae185831704b22a4453d8a9915021a3c4bc47158bfe0892389c5a30d7a1adc4d0857d13491c3e11b82248e131af435d86b71236249c4918921121a17fc2bd8b528dfb1af435d86fd130225ac291896c8e0f1d341218247154d1bf635e86bb1182230c29088be8df7235446b852111991bde35d86b711a2238a2c4c68f0b110c7635d86b7063a1bdc2ff85fd12211bde35b86bb063a053c30089428de72d4c0ef8afc8dd7148446d46e595e6090c58346df8c06195236dc6b9029e1b564b0864912c91b4e327864d00391b2636189e70c962792361c6b90d6e267c4d286491345198601e81ba8c6f15ec3d6807710d5178e2bd89448b6729b40e28b448b5f23c432588fe81d703ac2d1c5810afe007a075c6bd01e215ec49088210c9e03aa2bbcadf05322d5a2a1caf903422902279c07700f221a2233c929139215f44e24435827e020a1fec16904da04321e9c015040a012c07743698bc614721b3c21901650c764898d8312810ad61b3850f06d1097e1ef84b10a31082e35a85b2840f1ae413e85eb0c81052e15b867e826b13f46c58156820b05a4155811d0261030e0b6804d095604d2043c1690566012c09a40638b9602ec211840880a309c423584fd1466042200ec051003a00fc35c86b7063a1414189830b000e02e405d829b02be26fc45b80cf0aee17341fe40518a161454028839d0a92007402186b90d6e0c7428283130616001c05c80bb0536057c4df88b7019e15dc02cc5cd0cc1014635c86b7063a142c18d831313c21ed40e989050186014409d8858804305b4138846b1c96029a00ec6b90d6e1aec506801f063a145418d8021016a1f2402c80630172001c00e89d912ee14845458097008229a200ec6bd02961aec29d8349010e041402c8191001600720a5c515004214441b6411393060db2043c6b90d6e018c05c800700b2145418d831d004202d43e485430fda005400989d911ca044c0a5833f0b460624043414b8172276a089c6b70d72145418d831d004202d43e4816d00c6037435d8a0d08d609c408486db0eba1b3c36f87450ea6016400988e50172001c00f83d7041a1ab418b830b0362147c2da85b307a615e436281fb12a607940208a5a80c7016435b86b90a2a0c6c18e8021016a1f240b685430662144428283170616044c0b187ed116e005400989d911ca018c19f89f10b4601dc53a80df1c162622031c6b90d6e1aec506846b04e20ad418b830b13fe03842668abb02121b5c3ba872f086a17ec31588c5155e26244c1825e80b3) (ReplayFast.packedGroup 6 0x1ae41a2861d1c52033c48c8907123a24844928923103a243413185db08c214843b441138ba6044c1a2834308022b02089c5150a221c1c0d081128e0f0c4c185829d062e0964384836f06e60cfc003831d017a2d7c38386da8e130c4c185829d10a9095e189830b053a1afc35c86bd0a3615bc1cc80cd14da0fe450a83171c7a062c12b85d304b202ec003837310a9095e0c58257068a0d0c396861d089e0dbc57a8b4316162abc12086da84af16640c586bb0d6e141418b830b113203ac31383470e12095a075c50b06261874227833f0ece04ec07546bf8d721af428d856f0732033453683f90d7e024448a85150a222a8c0d08983031e0db41a2861d1566111c2e9491587f21ae435e851b0ade0e6435f80910a2a144418b830b0b9a24540c7825b0342260c1b68345068603e45604915954629b2048c043076e02444b883428d7f29b42d180cd07f2285471e818b0d7e17442e68821122e142c28884270d762bd457e8afb15e629ec3158417076e278a35fc18b0d7d002601980088d7f29b428d83f91546010c1db8095070a36bc00345e396661a3c59b40eb8d7a168c07585e301e1053e2bd8920819b1ae435e851b0ade0e642e385cb0b9229b42b881bf07f2285428a85110a0a033428f891512fa053c383870906860db444c80b9021e0e1407d80430d7d245628a8511062e0c2c0c789fb04b60db41a1870981722b02066c1bf0e12053c4c180cd0e572d0c3478b3e829f0c4c185829d0d7225f40a7872b121a24543258a7514e51cae0a786bd104225cc1db872a8e130c4c185829d046e063c38380b9000e0dcc06787130e1129b650a83f90d721af428d856f0ae20e64536800d15962c3c1c38abd16a62c7459785d116ae2c8614a8d88963b1aec35c832f081a105c72a8b5095970e1c57c818f03162b2c5a98abd8b32171c5978abd16a12b2e18b830b0bf6096c1c386bb0d722b2c5a8832f081a3942565c387157a2cbc70f80bd15830dcc0034abd882e0cba559c3170616096a553c62b0a5d2a8e0f181df14f52a560ef81b894d31f843bd428188fe0a043314a618d9e296e6ee810c926724cc18049518b461af435d86b7129615ec4a84a238a8e38223d6cb27069a2d0a3d5ca69069a2982292c54900820e641c043f98fd61eac288851506c6152450a86bd0d7215c42b781bf070e0e641fc8aa30f5a14940c58e4714ea29a2292c72d0b4614921fcc1bf14b60fe471c8a228f5b1af435b87ad0b4624ac2bd892e9447288c005832a94b706440d08a9514da28cc52d4a95952a06845538d6d14e92a9e0d08aa70b4629d23f5c6bd0d76145428885390a7606bc1b247ab8d7a1ae42a485710ade0e642828515142a0f0c02187ab000e06fc1cf830b0fd62a9c0c781a11c7e023407bc0f702bd2ab614a8224954f29e45308e4514e929e61a6833894eb00dc0dc47eb8a921ae435e856f163a1eac1cf87eb03420fe419c47eb942a29d23d5c7ab142a152453c83990fd62a8e5368a9596462cec547c00d14d70d3419547eb8a92285453c818b0fd629ac53acd6d14e929e635e86b90add29d61cc8a69006e152435e86b91b9215c2535c5110a2a0d8c53547eb8316144428a83630f562bd4578872d069a1fac1cc8e3914b51eae2a486bd0d721eaa535c1df0e59285635e86b7142929962cd86aa94c709dc3214a5782da1cfc39e86d11bba029c17d810c857f04ec15f80d694a30b0c0e941f783ee07e4108818c949311d42368340948b16a42ad4a418c5614aa0d9c1d503660ec251dc1a3130206340be827305c6096a51bcaaf155a0c7a519c1df030528ae33e8a1789f637f2505c42f07e125e60d1818c92bb06bc1b0897902f60d0c10d895c941305f429b85f4940f1c3c0c64a03848e0612500c429081a101a4ffc4e502c1240e0df890293fb0e7c19e49fb8342062a4fbc27f118527d62a5896c93e30af4107831e93df06840bd49ed94ca298c18f49e995a62b4418f49e79b62082a4d2c9a503712796121822093c306e44efc1bf13bb2aa40bd49db87c237fa4ecc45101f9275e0b9850d02e2144c21380d493a7086c2e049d1844e05f24e7c243139306140c889c4938f06bc0be49c592d205f24e1c34f16e9270633b84a10e3526960df817a9343043c014499d88560cea4c4c3dd068526060d1818a92ff37a434d497b882e30a24bcc1af06c214f21d8c70f031d0d6e13b864084c30ec41ad834284bb0984182825c92eb17444ba4977817610842044975817610224b7c0bb081525b62e8851c92d717442054969844e08824aec3dd0b81253e11385f8928b16a4296494386920c9a332c2710e35198e332851b0cc525060f181b89277091c0c349378de20c02498c1dd030d24b6393873e92530fc400183230675244623f83f4921f07740dc49058c12181435782d511ae1a6a45dc2c11175240e0c8817a920308dc0c8818c82f306840bc48ff8016000a47ec3e3016911f623e80d691f708cc0bf48ed8cae1472475c6a10b3907ae0f588e9833a062a0ecc1d9060123961a7833a91c708dc0de81d5031d01561cf83428013025c004805491c307540c548df8526235246dc54b1c11236620b83f091af1d0c3be48d5844606ec11388d1837e05fa462c2811189233e2d888cd8fc21cfa462c60b07ea1a3423f8668913312c424c40eb88fe03aa0b4c1691bd9)))) (q (q (ReplayFast.packedGroup 6 0x334587829506260c2c14e814f0ca61ae4066829511e61aec4dd86bd136e00742a68a190d5a11fc26281c11336127c1e781d702a216b40bb85f312b206dc5a8822904560b6431a871a83af1ae435e89b7003a153450c86bb167614ec4c181771b5a2be42f98959124a075c5a8822904560b646dd41c1870e15720a7c0910d7a1ae428a8511037e14742a68b0f052a16cc0e0817b029e26dc49e837106ea1b0c4d884c3079206044c189ef0a862cec1b6835713250f2635c86bd136e0f242a6831b062e36b44928821121a35fc0d883a90a3e279a0a7c6bd0aaa156400f89990c920dd43da40b78a3a033423086d306260c2c05b8649003e01842aa8371053a1c4c0db40b7819a1184369857906360c2c2f880b703ea053c1b883ff11cd02de2f880cd08c21b4c35e86b90e2a1bdc05b4715819a118436986bd0d761ae435b83130616188c11b829d124a26dc0c485a90a76089458546f7803a16a44c1872a8be3033400e84610da61af435c857d016f02dc4db414f9172053a230c0cd08c2033c3d74599852a088a2adc3710a39118635d86b908c2156c2f885f3081a089c06686bd0d76166414a8b130dee1a3c5858971128614e22ccc0cd10b2088c589455b819a2d64715885888c31aec35b8623046e38d47158225162111762a685d2864f14b4481855a819b02445a78461019a2d6c35e86b90a2a144428587eb16860d8c3d6845d166e109c20b8327139a154c4e5445d88c22c9c28a85110a3e0d341b18b15067610a422e800111be2baa22ec32b065a0e1c2068e0d0b9e1c52066c461019a2c5428a85110a0a0d8c3d68d87166e166422e894f08a22d7c11b880c8b332cdc22e881a819b1aec35e853b0322260c57f8185046e234c066446181222d3c35e86bb0d7216645a1853906c20d24526800b06560cb41c6840d14e624545ad85f10a36174c2308b56922b010420b8dc3166d166648c8091169e16642a68b570b52007c28d86bb0d722c5448a8b5f0c5617fc5ad89690be524660488b4f0b3215345ab85a9153d245658a85990a361aec35b8623046e24522ccc091169e174c5ab85a91232166459b845d157a089c4da852b158306440be4abd962a27ce0678222936b2d6c35e86b90a22142c2ec85db084e27ca48ccb1501222d3c2e98b570b52007c5af89b5123217f42ff8d87166e253e35d86b907e2253c110491981222d3c2e98b570b520c6c185852906920d0c48c83b7046e03340fc818e936b2d7c189830b053a02445a785d316ae16a435e86bb16b618ac06789b4953f14a41a4834300aa0edc6fc81e3153d2ace1c28347119311fc4644aaf89a60b6c7074aa385b61a6a548c845112e04544cb48618fe2218408e885e94f702ac0144a6d878204c2534c1330d8a1b443744a158b522cba1d8c1d5076101864b880608def16a437b445d8d761ae422e4a05853206f2486caa31219278e4d8811510a527462cf899183aa262e01d81bc92fb0a6456d49739bde1cf249cc4170659053e00e86bd0d72053c49c4971803e154c00e494f844e10342fc4857803e00742d48856812b010c04a460581221aec35c868f003a18141fa83f10bae1b4c2068b47129e088a4a8c42f07e9253601e86b70a161414189830b0c8e122414c8499054226cc3da857d0379251e444887701c61f4a49fc649112524f62ab855513351c56067831306160a7404886bd0d761ae435b898f132626544c8898b0aa62d2c38a8b0c926b19dc38d491d873e0ce2411cb2f10460fc219ac5fd0669246658a8915819e0892486c82115211826122860892171ae435b81bd05030a041fa49098bf61a62483c5cd08a923763478b50919310a41fa48558d1e18123e1cafb122e2d6a3d5c19113a11d9e2a2851c82a31d9c0a886d30f851d9e35e86bb0d721d9c3698649136e26ec29188c88ecf1ae43da875b0a46237432588c68eb71aec35c8a050c9626ba396c31b061606340fa470994d216c2383c6bd0d6e0c6c18581f503e60eec2ce43ff837e06da02cc31306160a6c02c409187fe1fac2a4809103aa1af435c856f0ae20e1c1cc81bf14ea1eac35fc1b900020caa31bc62b0c090ffe04885490ba61454288850506360c2c1ff851d03f207d402183b713060d0c1a3836d03420634003861d01f211521ffc0910a92174c18d830b0a3a07e402183b7068e0ffc1c245d38d7a1adc1da859c81231524048851c88c700e400143ef882e0fba230ce3d130606445198afe81e31ae43da857d01e2247a200c4fb0e750fe63f086e881e315f4078425792a21af435d86b70eb5058e0ef8186829f15ec4a640f18c96251a066caff16be090c58a40918d7a1ae428d856f0d6e0c4c1858091019a0dbc075c29b0cc5033604885d10d7e0334536831306160a6c2858511084e03ac0a780f11235053e0648417160e044e1498ad281d71af435b893f127a15ec49a40c996220a4c57140918d7e1ae435e851b0ade0e640668a6d0ae20fe450a85510d6e1444285850506260c2c14e825702ee02446d581130bf61664213840101920d1c30e844f031e058c3b380eb12a211fc0788e2b029e00742ec890a829f1af435c86370af62a1c4a68da1121103c635e86b7029e249a064c31306160a7435d86b906de38a407880cf123e241c48e89251246207413585db08c61924064440186260c2c14e86bd0d76) (q (ReplayFast.packedGroup 6 0x22c35e86bb00ca03c46b68539069208ac57c85a3047e2bc43f48336847f022c033801d0a9e24340a7822b15f2168c02183b7070a1bf423f83ee8457245c00e414f811600742a780590de503c6032801d0a9e016435e86bb01e22bf459f8aa90a750196033801d0a9e363c02c86b90d6e144428289831616044c228872f05020192089c08b00ce00742a7831b0616063c0fc8043076e2aca078c01d0a9e1c1c18e842911b2019a05bc091016e2c340458225046e088c0a78227019b23440db40b781222c341498ada811700746c8839f0776153c2e9806700b2022c54189851531022e033801d0a9e01646c8839f0ba600ec0458b01130a2c4a045c01d0d6e153c35e859f03aa019c02c81bd0ba60a4c4858ae708562b3a033c01d0a9e363c35e86b7160e019c6c8859f07760754543803b022606f2033c01d0a9e363c0458b190a0a144402c845100c217245988091165a2ccc0338b290c561af435d831706162cbc1e7852b0a5227e40c8834906661bac6fc88e104b1022e00e854f1b1e01842e48b3101222cb402c8b3300ce2ca4315845d165e0f3c2948349068601541db8df903c62a1a033c6bb0d7a14ec0c8801d0a9e363c02c8b3313062bcc372818480cb1aec35c822307e2176c2ee40619b2e007605b851b0d7a1adc00e859f0e0e260c03080cd052a02dc28d86bd0d6e00742cf870703aa36341dd839f0ba62c2c5808a8100760ce40dc8351037e27bc5174061816e146c35e86b7003a167c0ea8d8d0776174c03081bd00762a0a030c061016e146c00e891d1b19018603080b70a361af435b801d0b3e1c1c0ea8d8d07761aec1a4853915160d4451283ff13dd018605b851b0d7a1adc4e8801d816e033404886bb0d6e1ab418d8313061608ac045801f003a03c42e3829d00ce2d1450c8b53161e01842aa86730ce20a546c489bd11ea2be40e9806513061efc59d820d07ae08941ba86310c6608fc242871a80cf022c00f824b0b52099c0338e37019a260c0ef829515dd019e06680910456022c00e801f0496099c33886730aaa0184189830b053a1adc18d88f50caa074c03280670912078c02287bf14d22102125c0b701e2171c048824a84cf02dc07885c70122099c125c24b1695099e045801d003e1af435d89710b5215540db81b91c6e000429c825586920caa125c31306160a74045822b019a024435d86b7161a0a5430282250c0226f2078c31306160a84078414f812207540c78e2281e30334045801d029e007c04886bd0d7603c45a389710aaa215c29c83490d7e077c4c18afa81e30334045801d029e03c4048866d12f9053e0488403168903c604580cd01221adc18d830b01e22d1c42b898303ea2bec0ef892681e3022c00e822b07d6033433680f0811708ac0668091016e1aec35c83130616053c2e3829d01162c345a382950762024404580cd016e053c58682950456171c5a3831306160a741f5850b0a0a19246d184990eb5022e11580b7029e171c066808b0cda2c44324864b0d761adc1fa84290e1e189a067c387073e0e02045c0cf019a0f24349869106260c2c05b814f053a08ac1f586bd0d761ae418d89b70afa15ec2d48925134607d40fc818100e60edc0458891049618740c48255135614ec360424b8d721aec4dd85fb0d6e1444282862712ca114c13380dd0496055c378870c87930c4c18580b7029e0a742e3822b019a024435d86b9168a2d44587866d052a0ec64dd86bb0d6e089411b8627044610a42ed83f0829f08ac06683b116a60f240a78d9e8793118435d86b906260c2c14e83c9137511861d8857687930ec411580cd0c920dd21d8c0cd0d1e08ac1f5894d15cd08ae05b80cd012208ac1d885cb0b9e11841e48b450d1e2d2a230c8dd16b10f2611580b70762173c06683c9052a0c4c185829d0d7a1aec35c866d137626dc230851516a618ac59d45158b521caa1e4c3c9161d1186189830b016e0ec414e85cf04561af435c831b062e26dc4c181f504b224944b2857d10fd0ec611580cd012202dc35e86b906360c4c1858b2d165e0ec42e38b31053a2c1c33682950f5e26dc23f857d0af60f3c3618925165207e41db8da5163108ae05b80cd0122007411585c70b9e2cc43368b2c8457007400f80cd012211841158b2d0aaa2c1c14a89831ad606da115c0910456260c4ad422b86260c2c05b829d0b96007400f80cd01221adc18d80610aaa19b47158b5911ea08ac72081d288c302dc066809108c22ce459d8b290b96215a230c31306160a7400f80b7019a024435d86b7079e172c2308b0d168e2d2c14a862b1379118600e801f0b52100e3368b50879f024450a8b2c87931a3c58943b18bc62cba1bdc9e311550dd65a981fd161d0dc608b883e845702dc066831706260c2c2e58403017a2c4455d825b053e091436d42298066000a05bc0b703af153428e40f181222b6c06686b70a16141459684990f8d02de0788091016e2d14066831306162c3414e82950e26075c01e8ada83af024405b80cd161a070614a81bc81e3024405b80cd06260c2c586829d052a03c41d88091016e070456d415182a224920e0c0cd052a35da0a8c9270c92247a078c091168a1ae435b831b061607d47118927124a192428e837b01e1053e2448ade816f147405b854d019a053c3368b51161e1aec35c85f3044e27ca0a7c0b70a9a) (ReplayFast.packedGroup 6 0xf5c36d86e10dbe0504084429182ea05bc0b2828b05221af408a88a911561e7437288a68dd705d40b2817102e620e442988510f221f3c427828b05221b96358827108d608341eb86df0db71d8c3aa86390cda16c222cc6470a0e0c2419a86a70bf61aa428683110d12147c14c84588da7214408a88a88d8715e40ba81710f2215641e5884f0b1e2122360c115095a22aa35ec16f02e205cc3eb81150f9d16be359827108d625cc31d44598af205d40b7816502e205cc44587bb136220e43f189af0d6212b4138846b0c761d7c3b087e10ab226b42c7899f09a20f2c3a143358a1a0c44323868902ea05bc0b88517063205cc07986af0d6e1ab444587bb136220e43f184d3095a1af419a8205041a082410085af135a231c0a889d31bfe14cc29a8593135e26344cf846b002a0f5403b8a56866b05c441c850d0622191c34489b1095a0adc0b7888b09a60b6c0b987e302ea1eec35781650a2e0c6422c83010dbe1dfc3b1869d0bf61b044d68dff0a3e0cd44d78531131a0f54234871a866b05c441c850d0622191c34489b1095a05bc44584d302e61f8c0ba87bb0d5e05942fe846b13521d0c31e83d5079619b44c68335133e0cfc58f46c182ca1b7c3aa81730fc605d43dd8513062a0f5c2ac871b0a3e11ac32189ae88b305bc44584d305b605cc3f181750f761abc289831502ca09b4132827104d2231c4b089af12ae1afc4d683d70d82190c13e85fb0c2e269c34e89a908b2235a360c51f0a6e082c4c6875308d21d0a35fc517063214cc6ff46bd8a1a0c44323868902de05c407986b70d5a20e44d882b71116134c16d81750f761abc28b83190af217044d6857d041a0f5c0a881730fc605d43dd816f1116059418c830903ea07e403986b912c20624463801304da1aee05386d10e2d1ae606f8265126e055a35bc16f02e2193c325837a8d5b05bc0b8864906e30dc44484693839a0182348c987068d05ae01d890e82cf05ac0b3842d01cd19c61a6833a8b0f078c2c346558d4e236c355427d84fa17b43224653807a000a31ac34507b60d1a318c5cd0a8e19a21ecc38307b20e12313c5470b921a0c33343cf80160f3a273c4e70d4d0c2e28d840a81230f642e880910ba225ac18584088c3b11141a34605883e10ec20246038a9a0e12300c17502e201aa2f8c69f0b3917960ba81730051178e0ba816f011d17760ba816f0ba70edc04745c582ea05bc0b880310076171401e803714aa174c03545db959a0d3c51445d386de023a2e2c03d14ed16ce31f85f28b4704c40a986ed0dc50bbe0848ddd156d03ae17782f101d602122c6c2b70cf915de1ab834d146109e613c8273031915ce0e8817e8ae30d841a14367804e00b41f383668ab308341eb820a81db09c4235810b01da029a2a1c07505ae055a297c2710c71073e24483f2839b11d4236834481170e0c1d683b3011612d424c41cb839e072c02c41c98392073402c452b807e07b404682e5031d14a6062806e8a33010c1db83808a2b17144c48dfe8a230d0c1a3846f06d9142e2a683bb07010946128818e8a0b10b41f844f78732074403644e5834226040be89ef09c70634171827300391386259868884ef068c13b818c88c3198c33485c90d1508562ce85a5042a37fa22ec0b918fd114e1a1834706eb13541ba4415880219f20d5c231035605f2208c3570655100e1f285c287ff068415e43ef83e2063a15ec17b057a05f21eec4e30d510f3e1a7832a8793138c53243b1892e25aa1bac46f00cd0cde53186110a390cce27284e70b490c7e0ba81730342009a18ec03b00050c6e0ba8173004d0b062b88573058212f4343431787ba164c10a85c2862713840ae430b88da0a9626e80608547125c1c142a18086153c1c1428186b618446e9426b8c2e0d6a133c4ef09ea13dc32582cf1455097e13f874084af12b427d8dbd0cfe0a64099424b84d6176431c423f832a14ba115c5610b1a170210cc5c1029f1a24089c54b01e3382434540eb905a0422064c5e5058214742a58688816f16dc2d04091896212dc204408b80de01ac10c80b4803b00744f84067803a097a032c01d1c09018600e851880b3007418f401f85460c0c152401d803a01842e48065003e024459e401f803a1ae435b8313061603ac033801d0a9e016405b80610b92022c0328b510b52007c5888b5908fe0fd406486030449024632389830f85019600e854f00b20c5c1858065046e09644c180f101222c4c112829315cd03c6585822505262b5a048c065046e019c05b808b0122149c3158429085603c42d486fb161e0d141a482210f5614ba078c06700ca08dc293842b085218ac2948349068a2c041128293159d019605b808b0d7a1aec032814f045618ac07885a91482252c0c8872c81e3053c05b822b0c5603c4033801d0a9e363c02c808b0c8e14442828a1902261144411874f082210543a8863707ea16ac262890481e302dc045801d0a9e016435e86bb0e0e252c0788912845702dc00e854f00b2022c5a98df90456245c57e422b873e019c00e854f00b2022c5a980b702262c941d08a9900860e140c6847f03220fd41998944829f0754115818f029d08ae0ea818f0c560754045801d121a08ac1db8257122e2be2115c067016e00742a78d8f00b2022c288850508a2391421587510a4e03c62d4887e80cb00742a78d8f00b2))) (q (q (ReplayFast.packedGroup 6 0x59428b83190b82163c115889b012621a41e584f30596284435d463b8d7a09b40ba816f022a1e7415581650d5e0b3c266411982de092408a81750f3a1af4050816502e20c44286863b02320bc4132827104d221e445488750d7e229c1eb861501e61a542fd8617114a132c34c877d0e861b04387c5eb0d151a560b78171022a185407981750f3a0f5c1558513062a0594103864306b61b0445586630a3e17545ae867d0eda1dbc3f087430d2a156230ac5130a0e0c2430a865506b5046614681188e1b0c541848258899f10cc345422b8a2e0c642c885c08233092408a863b02ea05bc3ce80a102ca05c418885170a1a0c6408c8205040208344308869114e08ac2e086c30af2164c2c88895113603cc23083d5099e1a2434d86c111ad1c2e33e88aa8233059412481150c760aac55b8ddd0d7a04640864707821a030c37fc01106551b0e28b83190a6a37fa33ac015021918ee0b786b50d66229c35f88a8823309240b781150d7a05d43ce8119050b0044001424982e20c4428681730492214c34582850a5f17ac2f480da899b004c1048932850b143418881710492214c345816f100a047c16686bd0a2e0c64428827108d618ec6ff884f0cea133415482a7050a205c41381771022148c58444cd82e205d43c883d7041a11ac13886b30baa141c0b283090dbe1c4418087630eaa1bb437f86c70c7a14bc29085230bf6210c35585790b621b0c0b881750f2205bc40285130a2e1344266814710922134053833f0dfb003c1b546c38a0e0c242fd86ab0af205c40ba8791041a05bc40286c3103e06e41e481c5109201dc36246c38a8601d450181e68ceb05c412488530a1a0c44344868b0b92153c334463b82e22144359850d06221a2434585d502de201416681750f22059428b83190a3e236c31e85c10ec6213c10686df05520a9c40b8a3d104d10ce28383090cb20e2c32a424982de05c440282cd02ea1e4435e85170cd60ab4124885104e211ac21986630cea147c31d82050402083440b881f109e16444e9463b8cd6198c23582710d6205c40ba879102de2014283816506121b7c3b187290eaa18ec2fd86ab0af21b0c6dd884f0b1e21242688077075119d6335827108d610cc33186b102e205d43c8850702ca145c18c83091bfe213c10683d70dbe0c043b18e4f0cea18ec6dd85fb0af21aaa33ac7710cd6198c05086750cf618ac5a486fb8b9a153c333467582e20c6428b8dff109e1484421876302ea1e441eb846b04e21ac40b7880502ca154c548867509fa1a5e0a181088ceb11ac28985070a2e143418486750a5e17ec355839d06c601041da860288671ac40b881750f2205bc40280a10a0e059428b831906122d3421986a701e6134c34b851f1bfe213c10685a912fd1a5e0b78171100a134c35881750f22059434b884f041a0f5c36f871b0ec619d431e469782de05c440284d30d6205d43c881650a2e0c642e085790d361de43be877f1bde1b7c31e82010cea207c3a1859307962122219c6b102e205d43c880a102de059428b85fb0866147c31d87570ec61dcc36f82050402083440b881f109e274c2c885790d2e03ca219c5fb01422d34358817102ea1e440b28517063237fc5a0884f041a148c2aa86df1022205c3b1824b02ee209a124c2ad0d6219ac0b78171100a0b340ba87910d7a0284289831502ca145c18c82490cc603cc5a684331bfe190c3228b41109e17ec2ea85a9041a1a5c3bb877f09f61b7c33e8269094a209c339c5ed109510ce050817102ea1e4419a8a4b002a004c421853710210cd60ba81730bca14dc0134291805e004c52542498cd6144c28383150612092435586a70c82152c2e4866684930ab4358816f02e2201416681750f221af405081650a2e0c640b985fb0c2a184c415810101be099455f869f0b82213c10682930e221c2c12440a18a0e0c2432383350d4e0a4430a861301420a640b781730202143418886470d1205d40b281710a2e0c6444587bb136220e43f189a912c21ac425682b701ca117c266826505a62ac43368ab90c7e37fc4d6820d07ae1c6a050c6470a0e0c2435385fb0d521434188868902de05940b984830912121c22c86db06e21ac405081170dca251c444845f0e7a1cc421940a18d6205bc0b9810102ea05940b887f90f1a20a441b80df04ca0b4c22f843315621ccc6d986730dc21c4438c80a1021511660b781710df50a4619a850d0622191c344816f02e20a4422c86fb82460474326880a88b3191c28383090d4e17ec354817502e21bdc22c86fb0dca045c3c683d7079620ec2c788328df71b6c23582710a1a0c44323868906e21ac4243848302ea05940b88517063216bc3a1851f0ec237fc31c866f0e361bcc08b878d041a20ea379c17502de1e64106888c88b3143418886470d120dc436d850706121aa42bc86a70bf61bcc22c46f782de05c4447811710790dc60b7817106e11bce0ba81710dca045c16b878d103a0f5c2c8883a8dcb05d40b7879907ae0f2c446858f11091b6e0b7817102e61f3408b87d288b30bcc17882f5090e120c0b7816502e2145c18c846b0b5e1d0c28f87610ea637fc31c866d0b62223408b883a8523191c2838309066a1aa42bc86a70bf61434188868902ea05bc0b28517063205cc22c8dff0dd60a4444587bb13621f8c4d789ad0d620adc138846b041a) (ReplayFast.packedGroup 6 0x5bc446826f02ea1e6418c83090a3e14dc42d801304da02a436786c70dea1d4c0cc820b030215e42be81f510c90cd60b781750f3205c43fc85170a1a0114026839d110504d628b8319026909be0b781750f32145c18c83d707aa223444081358a6237fa063c0f102de05c408c87f9094605d43cc86db02ca145c18c87430e7613f43b78dbd0dc2031c4468dff0d7e14c442d888104da19d2063c0f102de05c408c87f909461b6c05083110a2e143409a85d50d160dc40a585531106031c022839c826b05bc0ba879902e21fe4188850d0b1a224434585eb10e209a415786750e0d0466286831102321a2409a81458a9e118208cc26f02ea05c407881170f1a051441d83d7041a05bc09a80f30d5e046426386db014205941b8866309422d345aa85a916820cd437b827108d61c6c3a186770ec218f219ac17502e21e3419a8a4b002a004c4178537101d09be0ba817101e2045c3c6814510760f5c106816f026a03cc3578119098e1b6c0508513062a0594188850d0af21a6c3bd877d0fc2082c28f82910d120dc4250874308d61bdc137864485230c44286854b08c109be2ea877709f61df40b28171094219f43a182b108ca20942f68834828b05bc0b8813501e61abc08c817501e2045c3c684c70db6028428b831902e617046ff85790a3e053c34d83710cc61de43be877f09422d346f781450dee1afc2988291101d05160ba81710f1a0594138846b0c7a1d0c33b83cb0dbe20cc1008593103904d608c817502e203c408b878d098e0284289831502de059428b8319026a20ec2e0822b0b1e162c0a7881d1066024c1378371040201d41e58a8d153a1ac434f88db152e190454986f70c5a18bc49a4135823205c407881170db602842898507062a05bc1848173026a05142a186f70c2a184c414810101be2afc34f863a8a8715e40ba8171022e1e3440e807507ae083435a84c70db6059423585af0e861c6438187530dda079c10585430a46037c0c245af82e20c4428684a1107e18e4344414581e2045c0b881190a0e0c240a24135823203c408b850702e20c2409a81458d561aa42fd81450dee16bc250883f0c73196413745af81e21b6c235827102ea05c408b878d07ae083435a8119098e0594188850d0b5e1c6c3a185230ec2203c31c85d50d160dc470c82b1082b05dc41241458a0e0c24355817502e2045c3c683d7041a1ad426386db062a05bc0b283110a1a0c640b986150c2620a4080883701be0994558845f156a16a451b863f0d162ae44e08370826b05d40b881170f1a0f5c35a84c70db605942bc85970b3620cc03b826f028a1bdc30a8613105220dc06f845f02690516235814484df05c4188850d0942127441f883503370da4345414582ea05c43c683d7041a1ad428981650a2e1d0c38c84fd0ea61c940f0820b0756029c28f85210662003c1b5882e823305d40b880f1022e1e3409086db02de0bcc16d814502820b5c16980f3103a20a4115861510761bdc1eb828501d903c60b781710232222c13789ad01e20b6c16b80f30456247a078c171023220e40b7888b0a2e0c6413789ad0b82053c4f182b7095a15e40b987e3033626bc235827101e205d43dd80a102ca105407984d30d361df43bf87430dbe0f2c100899f0b26247a20ac517063217040ba87bb02de222c0b2822b0b1e247c4cf820109a20f2c38d43fd89a62a8a0a7c3110a1a053a137c17302321f8c0cd89af08d609c40788171107205d43dd816f11160594188850d041a0f5c12489e30d121a2c1378149055e0acc096895711e203bc177c01302ee231a137c16f111605c416d843301e505260a483d7041a1c6c180812f0d8e393c362813f021105261068148849308342358271056e09240a4c14902860bba124c2b7095a0f5c106846b04e21c6c0a08050833703c408c81730fc605c441c81750f7605bc44580a10a260c540b283110a1a1c3c0cd826d04ca09a4463896112ae1afc30a89ad01e60f5c26982490d16190412f89e30bf626342568469155d09260b987e302e220e40b7888b02ca17542f685eb134e278c2538465082903c608c816f111602840b883110a1a1abc3588a1f01e6278c32c80f083370464389870f049205cc3f18171107205d43dd816f11160284289831502ca0c046fe8ab71c9e13ec37a8697118e004c1fe89a704de191428f819a8d2f0464389870f049205d43dd80a10d7e1a5c1eb89ac8e2705bc445817105b60b4c079861512c11c3e0b88119107205bc44583110a1a0abc15b89570e1e278a34bc1730fc605c441c81750f7605bc445851302ca0c046fe8e4f09f61c2c4c6825f04de269c25384650d2e1c6a385ce4f08d219d2137c5d50bd2278c256867c849305d43dd8209041a231c35f89ac823302840ba816f02ca05c435e8249022a0aac3ce811909d613d4277846508be11a423588a3114a2254454826f0c2603cc32a86bb0dbe0824106885d0d86229a35dc51302de09b4134885d10ea17b412f46558a260c540b7877f0ee21a642fd86410baa17a438546138a26141c18a83090c2618ee32a864084df05bc0b882c9059e21e40cbc61501e504660b78249022a05d43ce82ab0d7a05940b8811910ba004c104826d0c7603cc35d88a70d6a133416488790c2a22a4291826d0412004c08686dd032e09ba266c26d09991aee0ba816f0f3a)) (q (ReplayFast.packedGroup 6 0x5d40b281730cd612b415b86670b921904125858f110a1f543cd8219113d092e15b84ad02ea05bc0b281730fb222343cf88af04330b2c100827114da0c020a2c1190226028409acadd0d1a160a08cc3110a1a0512089c0a10622143408c8145073e05d40b78517063204d42e0822b012629dc08987a300f221ba089c3110a1a044a09ac39f02ea05bc3cf88b10cb204d443580db8126036a09ac50d062205bc458868b02e61a340b881d50b0a032456e41198a0e0c243358663041619ac331839f014205bc289831502ea1a7c2a58ae50cce17245648641023229dc049822b03e22b14386824310f504660b780a101e2284c0ba813502321e6444680790456219209ac17502de1e74453822b09e5046615b84ad02de05940b984c3023204d41e5824b04561f4410c886c84970adc256816f02ca05cc3ec88af043311ac39d81d99b7a04c209ac17502de1e5c115879e82330adc0ba816f02ca05cc16580790f421e0c138810507820762078c0a102de05c40ba851706321fe4402878701e2201c2e0814f1016193457486630456163c08c40f182de05c440287f90142141c18480f1026a202c3268ae90cc6082e37d86aa83370754046413586221434344868b08660512078c17102de03c40a7880a82331fcc04987ff01b701e453b40c98192036a078c5a702de05c440287f901422b6428983150cd619342aa8ae90fe2198c34f854b0cce2b942e4864115c220242ec862b0fea031e51e8ad48143144c18a817502de05940b883110a1a05cc05080f1018e048c08e87cb0f0e046440386b5041a0f5c09a82190af2066c0798291059e1a2434d880b0eee1dec3b984a1055a13ec3f087190cfa082c23585d50a3e1914404419b843215e409a817101e2031c091817502de04743c38119100e0f5c35a816506221434133819b0ab21d4c3a184a1093a202c40086890d1619641b4419b81e2031c091811d04ce086409a817102ea05bc3c38119100e0f5c35a81250142144c18a81650622143428f819b0bf61a7c3448b4d1016128415685550e761cf443084fb1bde19f42ea86451012148c12587ef02ee1fd20cdc51f02e205bc0b987cb0a26141c18a83110a1a0c2435386430a96202413883350a86128424e880b033620022a1c26702e205d40b7878707ae1ad40b987cb02ca0d6e52d873c866b05c40ba816f0f0e05cc14287ca843304d40b880f1018e048c0ba816f023a1e1c08c880707ae083435a81730f96028428983150622143410c868b10161284156833501e6198c1678b4d16aa154c2bd87fd0ffe0d6c22f846b10062024320860f0ab50d6e0b7817302e21f2c28981650e321c6c3b9826504e21a643fb88090bf60d6a19ac50d06221a2c28383090d561bec354426782e205bc0b987cb08be11ac40186131011086609a817101e2031c091817502de04743c38119100e0f5c10686b502e61f2c05081650baa086440584a1055a19f43b7874308ca117c2358801100620242f686130fea03cc1348266843304d40b880f1018e048c0ba816f023a1e1c08c880707ae083435a81730f960594188850d0d12172410c85eb0bde2024400851d04e211ac24e86590e8603cc16782870601086628683110d1205140b8850d06221a240b9865901b70da406d413581e2031c091817102de047428383090982131440180f30a8605c407880c7023a048c0b783110a1a04d415682a710161fd4064868a826b031c0788123023a05bc0b884c501e6130c3ff859b0fe60b2c2bc81730f9613044018613101209c427581750f0e046440383d7041a1ad428981650a2e36ec180851f0a42393c3fd833f06d6003c086411981e2031c08e812302de05c428b83190b82046426284c301e6163c3ff411981e2031c091811d043204640b781710a2e0c642e0814f10160ab425086b102ea1e1c0b987cb0142144c18a81650e8613f43b786e10cfa175409a87fb002a0cd440486bf0c8200bc525869f0cc50cd60b7817302e21f2c138810c826b08640b7817102ea1e1c0b987cb026a1b0c40487ef04e2004c086421982de05cc0b887cb08d211ac3fd813510110466063816f01e2048c08e81710a2e0c642e0814f10160ab4358857902ea1e1c0b987cb0142059427683cb07aa1ffc3fd826f0b2604d407987f310120b3c100827112fd031e07880a102ea05bc0b281710622145c28683190db604643fc8799066a031c37b82710b1a13b41eb83cb111a22142e0826f0b2608642bc80f310ca0dc416c8201056e25fa2c6c16f02ea04643cc80f10db605c43fc80c70dee09c42358335094605942c680f3098a13f431680110236000a2c6c33501e21b6c06386f708d605bc0b881190ff2128c0b2858d09fa09c408d81750f320a14316c6e102191636078816f0232141c18484c109862224442858d0b2a0ed422b86a70b5f186428e44578d3e144c28383110a1a114422b85d1017a199c0cd84088b1b141c18485438d561aa430c854f0a390ac61c5868b0ccd09be28b83190b1e1702063c33502de0464078817104de0ac406384c1098a222430980f2866b05bc08c80a102e20c4428686af0d62287c07984cf11210ac60b7811902e21fe407886db0a260c54232845f08d2221c44488810c2603cc09a86f3066a150c321864504fa185c2f4887110ee0dc4158826905aa1d722a1c1350de6) (ReplayFast.packedGroup 6 0xc54184868f15ba264453b81f1158a096412186d481f705c45748ac9052a092c04e83110a1a1a1c02e81d5008a0c64184826f03f207d4039811301f61924063883e81f72b84509851302de05940b8831902e6224c42087e7137e131c251866f063e28a40098015119626540c481a30806097c4b389b9137a0b4c0fb40c7836e031c02580fa8227092c08989b284df01142a28ac904de2b1428e816f02e608941208aa101721b22137c1d503e2262c53b424b82de2ba4283831502ea0c4418c830902e61aa435385970b36092c53b8ac9052a14742e786190c3627a41a3810110c62b342168aa08497075428383090d4e1aa40f88ac51592092c2cb851c849705bc0b986190c3604047108aa082272ba4188850d013a1a1c051816f02e22b84445883913620b6c26984ad0cde044a115c20d0b610866490892308d6082e10683d7119d07de10683d703b311ac33241538d1e182a04ecae9013a01142a4851c8267152408cc04107320e0a07dc39914a9031e0df817502e201c452a804f009620c204ec51b0b8e172c564830902de0a5457285130a0e05d40b9809d070a2ab411b824504862a845628101031e11442e983b503ed02760b78173000a089411b824501f62a8202ecae900ba0274564817502de05c40b982950f321e143c687bf0f62131c25182db055e168c06f822481431c8c1c7409d86221434574817500ba054c11a868680bb031c574404582e202740ba8045037e3752022c09d020a0c4402e80a102ea1434022868915d20464099815382a6193432487be82a71ef432787c882670284574850d06221a2402e8ad90a0e0c2435486a703ae05d42e38ae10cda028c3de411981422ba402e80c782ea1eec051c29515910116051809d00be011408c85070612153c1c280c704321aaa063c54f00ba05d405083150622143418c83090d3e0ed45728acd08ae38243e2868b0856199c2e889e8808b028c04e805f00ba028402281bb0a2605d428b803b14ee177410585db06ca1eda022c0c7098e191c04e804500ba02840b8817502e6054c099878082a7031c2638647013a0c44022805d014214342a7846102a604ce25182ab03b204ca0a9c2cd098e191c18a817502e20c24115848b0e720ca40a980dd01c2037c3c7878b0c3e096a115c17502e20c4428684a1099e1e4a051c09d008a01740508171018e05d43d287a70f12131c05184a3055604cc32381d98dc6066e39a848a813b05c4050805d06320c440e98ad914aa07140ba87a50f4e028c32387890556128c06384c70139028e0ba83110a1a1a24574864d0f5101760508ad901460174020838d14a901761c383110a1a0c241c1837f0a9e15343448ae907ba180456c817502e20c4418c8a5503a601340e2805d102e192440c40a382e2028456c8175014606fc0e28dd514a9028e050822b14520c6418881d903a6028c02f80c7033629dc2ee83cf159908ae0508319062207640e980a300be0c7c562820b02d629da105c1750a26145c0b985dd14f6009c0d7836283b3028406381d914aa082c0a78a74841729dc03a8a7483b305d40b88dd4833701d401d81b8829f010c0ba816f033504d60d7817a814702840b880c706220c6408281d3102a23dc47784a3098e0aac05183110a1a1a24574864d11f1044e0aa81d90ddd0416020860081e318fc29c40c7822604d4063850d0622133a063c1350226141c18480c704150326138846b1c2d031e07880c7055604d43468113019205bc0508ad91426144c18a816502e615e434f854b15ca199c2e885c90c822b840828ad50c5616b42d588a90fb6128c303863705920994260845f0e35041657082ab0b4e05d40b7851f0a76053c08288a90f42128c2ac83f90261053e564822703462794562410582ea05bc0a788ab0f4615643a983c10209053e289816f0a1a17642eb842710e5031e09a81130192169c0b780a115b2144c18a822b0d3e152c572814f1122199c2aa85c910be1904570888f0bb218ac0638870829f053c115c1350226141c18486ab0a9e08662e683110a1a0ac209ac119022702840b7850706122ba408981350d5205160a2864d0c9622b20a2c93f111504d60b780a115d22b64089866d15c2141c18481350432222c4328649028a224a10cc50702de0c24326864b10d222b40a2c6a70b2e0e2a09ac16f01422ba456c81130cda2b84283817506120514326864b0f3a22b406d86a7026a226a0a2c16f01422ba456c81130cda2b8428381750612222c3cc864901b6224c44286a7026b16541c5411382de028456c8ae90a1a0c4434480c901e2284c45588910946193c15588b702260a3c0b781750f4608340b28301078204cc025804d0ab9044e0b9816f0fba0994138887d0c2a22d206dc1d502ea05bc1cf80da819302840b781750622145c286831901921a2457481130b8204d445588910f46193c45b822b0b1e092c06d886e826b0c6428b816f0a1a0c44064868901422ba408985c115b2141c184866d15c205144458649026a224a0a2c50702de0c24326864b115a04d6353858b0715044e44688a70c9a22c2064c16f0142044c08c80c9045622742cd813481930464089816f0192219c137886a8193046408980f1014205bc0b883110a1a05cc0a2854b0432092c45880c90d15092e0b7858f029e228210cc54b0d3e05bc5098513062a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b42b5859101ca265c07984ad0d020f44269840083ef1acc2a887690c7a26c43b185690dbe081447841f582d203ac07781750f7605cc3f1805d008a1544289831502ca1c4c0fa8a1d0c8a147c0ed89ad0e8a14c4463802f0026290a0fac05d0e2605a407580ef02ea1eec0b987e302de222c022855102ca05c431380fb01e61abc0fa89ad041a052436f84ef08ca1dc44d386810bd226c20fac16f02e20174022862701f607d4079416981d603bc0ba87bb02e61f8c0b7888b00ba01142a8816502e20bf4132827104d2024c06489570c2a03cc26981690bd617b407289a7095a1194340841d0ede012c026874311e22a441eb856b135905a60b987e304e20324132809304da231c17d80450a260c54188850d0e8a0a044d6868703ee0392075c1730fc6011428983110a1a175407589b10d0e05a4132827101260a04064416982ea1eec0b488f1040a03bc0b987e300ba059413e84f509de11ac04380c907821c4c180427d808a0c4428685d501d626c434385470a2609f425389a712da109a13ec1750f7605cc3f1816911e20f4c4c6804b040a1754077816f111601742898165010e080c37383c100263774463810904be050406486b3060103ae0ba87bb02d223c4025820502e61f8c0b7888b00ba12b413e80c908d609c43ac814101d509f62ea81750f7605a4478820503ee26b435880ef02e61f8c02e8513062a059432287130e8a14c4463898d04da1c2c18041698baa03bc0ba87bb02e61f8c0b7888b00ba01142898315025a039435884ad01420bec104820d118e26b43a2856b0192265c23583d1009a02140b486e70286377408440a1825a039425681750f7601142a881f7135a15ac4cb83d1009a02840ba87bb008a04b407281f7135a15ac4cb80ef0dd2030a0fbc4ad0d6203bc0ba87bb02e61f8c0b7888b00ba01142a88513062a05940b8824907ae032432287130a3e23043a987550fc21b1c36f81f704ca231c049825f0c2a2634079846909a61cfa096c0ef02ea1eec02285690ada26b44cb804d095604b43748084825b05d43dd83d7008a154405040ef80ba011417b82f9056604b415782b711e2255c4d88569135a0b4c0ba87bb07ae05cc3f180450aa2144c05480ef0d8e11942358753134e03242da851f04f90b4e478895702ea1eec0b982ef0fc50b2e34083d10801076e10683d703b50b260b881750f2220e402e8045040a083440b8569029d0ac62b386ac85230f5c46688c0851f0f4402687210e75054602e8289008a189c2ea855102de05c40b980fb01e614bc0b781710ff20b6c26381750f1a1b6c289831502e60dc435684a10cf21d943b687730fc21a6434d85fb0af2190c28f88c1107614cc2988151101d0a2602286270baa01742a88513062a05d40b7817102e6047409187870f9603ec079864f098a0b3c137880b055a19ec3b2876d0ee61f8434c869b0bf615e4321851f1182201c299853102a21fba137c17302e214ba116c16f02e20174022862701f603cc40282cd0d7a17540b2828b0d6e0a5c2f5882704d237f46f3822c829f05bc0b8884f022a229a00bc16f02e2017428383090d4e03cc28983150c861af4022817502e616dc2998531005e08640a78013002e1f0210cc16f02e2204408a885c83eb04640fa41f7802609b4054812d0dbd07d628983150c8605d43dd81730fc601142db85330a62231c0a8c02f0026053e5258a470d1e28fa08cc5170632171c31f87670b8503ee28383090d521a9c2a2838a8193017406489ae81cb01740b7817106f5036e1678698819305bc0b886d2812701740b7817112c221dc08b882880bb011402e809314aa151c08c40c780820e0a049c04500ba189c2a38093070600146e985d113ad024e022805d0c4e2b841c3800d01260cba051c0450a8e199c334809d8a8e23b2049c31506220c64184840d082e25d44f4405d8192017457480c7012605bc0ba8ac9052a222c3dd807501b629dc1dd899e8127028c48f405d8622143404e868702de2ba402280c90a8a141c0ba830902e6024c02e86a715920a543cc851d0c32186c08087b90f66039455040938192031c0b78ae9008a141c0ba830901f61a9c0a7815114ee0eec0494151942615443b3860d15920a542bc816f02ca05c40b988650fbe207426380770946246c2c78218829f053c3b38044829f05bc0b986190c362b2408082951542251c0a7807514ed03ee2bc80fb15c201142a28a130a260c540fb81510c8a16dc2cf4151840205bc0b2817303ea0a3c144864d0fda22dc50684c700ea05440aa41f5840205bc0b2817311261f9c4df89bd098e01d416b81550cde0546138893681f705bc5708513062a1a3432784c50c92054444882d900ea0554378877d0d3a17ec32080fa8193031c57485070622143418486a900ba027434380c903ea054432781f68497173c222840a83ef0544326895283eb07d456e40c995ba0324572868f129207d60f1814f14ed03265708add1426144c18a81650a2e0c640b985fb15920a540a887e3136226cc16c82010afa077c33789ad158a170c28f818b01921d144d741b78ece07d2089c3bb0c0503ee0b88add142601142a8816502e626c441f87e51376128c315846b15aa082c2db89b6818f0c44286824b013a1a1c02e8ae901f605c4564829503aa011408980c71081044e5728ac9052a) (q (ReplayFast.packedGroup 6 0xb340b987cf02ea1e44022816506221434070864705161a1c07d80f30d5e08b406482710e2e1b4414280a681c305cc0b880170f9e05d43c880e1107201740b78805023e0a12070c0a301d605c400b883902de201416681750f220114289831502ca029c36380e101da03243208115040e189c4138a1f054e0c02076c17102ea005c3c880eb02de20140b987cf062a0c2407680dd01be096c41540e182e205d400b879101d6029c36587730d8e20e40b78805059a05cc3e7805d0bf604bc06480ed01be03840a1882b109a1a6430f80f2825f028c0b88017107205bc40282cd008a059408a814906020aa41538817104e158c09780a4829305c402e804502de1abc1408a1e822b05cc0b880170f9e0994134882b104e185405240a381d605c400b883900ba05bc40282cd02ea1e44072811509d212a40a480a301e6055c0f380a70d9605a43b9890883cf05cc0b887cf02ea1e440ecc0150dfd05a60a48171002e20e407282ad0d6205bc40282cd02e61f3c02285510a260c540b286cd0d8e13ec180867b04e2175432080c882af05bc0b88017100a05d43c88319061201cc03a881f03f2005c0b8816f100a05d43c88077109201d440f805d014603cc0a480eb107201142a885790b260ff4384814e814705c40b78017100a05d43c88507061205a4424815700ea207c2cd83c90d5217340514157802e05c40b4884901ca0454252884b02de01742548a9109d220e415686b101d6201416681730f9e05d43c881650d7220ac30a80c904e21c5c18086d10de2029c0ab800f002a0384421884d067e22fa0b4c171002e039408a84a5109605bc02e84a9152213a441c82ad0d6203ac40282cd02e61f3c0ba879102ca01dc35c882b0c2a032413887170da21c9c053800f002a210c45f8331074d05260b8801710720a6402e411582e2005c41c80e5055a1ac4075816f100a0b340b987cf02ea1e4402e8165022a192c07980a1109201dc26886b903b220ac30a80c88143191c283830902de05c402e80e5002e20e432580f30d4e17ec354857901421654375812f8c1a147208ac171002e20e415686b101d605bc40282cd02e61f3c02e80450aa2144c18a81650cfe1d943b787710ee61b7c132827104d220ac06488270c2a03cc26986990e8617ec23286730c8103ae0b88017107205bc40282cd02e61f3c0ba879100ba01142a8851302ca13e427883d107ae0f2c548814f109215ac2af856701ca3864050867f0ee21b7c136826504e2204441580c90a660cda050c05d0a0e05bc0b883090c8e192c043c0f30b1e1aa200bc05d0142021c075828d002d03ae0ba816f00ba028408a879d008a05c435a86b1029e22ac2b38569112e01c40268a0e810f05d40b7805d014204543ce80450a0e05c41848205040208344308869029e15842b480870b221aa435580c38b9a199a043c17502de017405081150f3a08340a7804502e20814430856b112e15a436080e5055615440a2814b0ede0f04061401782de0174050811505561af40b281710622143400b84eb09de117c232846b08d2229445180c9112a184c35d80f30dbe195432386b70bd21a1a00bc16f00ba028408a86bd008a15440b8808704ca09c41348879019221d430a80f3014a039436086630d6e052c3b787650ee603ac26588a50c2e005c34a814e81d705d40b7805d014204543ce81650e860f5c34c814f0bf6005a052c0450a260c4428682070bd618c4343408782ea05bc02e80a1022a1e7415586bd008a1544289816502e2145c38b86df1bfa0c043f087711b7a393c385889501d6133405280870e361b042558a91021a159c007814f06da147c0ed408780ba028408a816f10ba22540ba879d055601142a88517063213a409785b1029e14d42e1808701ca19fc0a2858f0b2213cc44d408782ea05bc02e80a1022a1e7402281710ad2021c430412f80e605bc02e80a1022a011428381710a2e0c242bc83a311360f0c2a4833f114a132c07986a90d561734077c09d0ccd02960b280a1055637f407586df0ee21c5c3f086d102ea05bc02e81150f3a01142a8850702e20c2409780a509d2012c0268861152215b42b580e5029e19fc1158647028a15e435440eb82ea05bc02e80a1022a1e7415580450aa205c41e883d71522053c2b3856b01ca2184025825681430174022831502ea05bc0b281710a2e0c64184817311161f8c3dd80ef01d605a40fa80c90d6611ac050862701f603cc16d84d3029226b40fb851f0b8615e42a28249133e0c5c48f838b040201d438b86b90e02024c0f3818104b109260b2805d02de222c0ba87bb02e61f8c0fa80c90d6611ac0b480ef02e20114050862701f603cc16d8149135a134c0758551079601dc097820511e215a407284ad0e861dbc340412f8e2e1c6c368812f014902860b987e303ea032423586b302d203bc0ba87bb02de222c02e804502ca05c4188850d014226b4124814913620b6c3438281813a03ca050c16f11160174022850702e20c2405082db05ae03cc48f859104fb1aa4355812d8b9a374a050c1730fc607d4064846b0d6605a407580ef02ea1eec022855102ca05c428b831903ee147c2e1812d0dbe02843b888f1009629bc038856701ca12b4340412d82e61f8c0fa80c908d61acc07580ef02ea1eec0b7888b00ba01142a8816502e2081410088f1123e) (ReplayFast.packedGroup 6 0x174402880dd04b611544a340a18622143432386870d59026e0b781750f32059428f8535013501e600a83d506b501d600b816f02e21fe425181750f32013402e86db04e211ac35980450aa2059403a80790a3e024c04dc2911119024e28383090b6e09f203cc16f02ea1e6428981650a2e0c64049888d0b8601dc2bc86e50b22221438c84fd10ca1c94370862d00f20eac33a800f06620dac44040938aa2141c0b28309041615e413e407582de017400b86db009a01142a88507061213b426184c1110a222403a8077111a024c35586a90c32151c077409382de05d43cc827108d6144c28b8579076a08ac3a987550e1618b437e888080ef145c18c858f0b8501d60b784c1111213b42a885070612147c03a85b5111a16dc35586a90c32374a03ac16f090e05c43fc84a30aa20c44286874b09f601ce0a58371013a1a1a026c01700ba01142a88513062a05d40b7816502e205cc0398117094604743cc87d3111e013403b825f0c8a1d14440851f00ea223423486b511821d4c385874304ca13140cb809280ef013400b805d00e6045c0b7811d111e128c022855102e2145c18c85d50c4e03ec13780f306e2131435682b70d021d943b9807705e61bcc34d85330af2170a03bc5d500e6017400b811d022e05bc447826f06e20adc25180450aa21a043b687e10eca1dcc0b8862701f603cc35684c5009a05d43cc8513062a01dc17886990bf6190c28f853300ea16d444640778baa01cc02e8017023a045c0b7888f04de0dc415b84a3008a154434087710ede05c431380fb01e61abc02681650dbe01dc16a809280ef1abc0b781730fa605d43cc8513062a059418c83090e161b7c44082d90a6e219432181890b8e06da026c01700ba01cc08b816f023a223c0b987d302ea1e64022817110b6004c026862701f609bc07986ad0636292a026c05d002e01cc08e817302de045c3e981750f32004c104888f008a1544289831502e21904322807500ee02a4025804d10c2220c2b685650a3a0dc430686110c1e17340a2894702022afa03bc16f02ea1e6418a85130c8a01d428f81730fa6004c104826d0d9e1b1c6ee87530b6a223429880c9110101d61eb83d5111a14c44404073802e017402285510a260c540ba81710142054404d864500ea028c36d878d00e601dc1eb83d5107614c4417407782ea05c43c6880f0026082406d80a680e705d40b8878d101e004c136816f0ff20c5428986450a3e1544039813f00ee20cc06f883b11821d4c727810681bf141c0ba851702e614c42db802f0786289c227834481b705d40b8878d101e004c104826d062a144c322851f0d9e1b1c6ee87530b6a20ec298882f019311a408640a3862a144c00b81510c8a147c04d85fb00ba01140ba816f02e205cc09187870f96028c3f7826d0412004c06488070a6216dc01787fb147e11a41ea80db0df2066406f8a61014d037e0c0816f02e20c64184807303ca07ec3f940db82e205d40b7878707aa05cc3e584690a0e145c363871f014e0d64039833107420f0c3ff40c982de05cc0b8805d002e048c3e581750f0e004c022855111821d243a987730192099c079864f01b50326727826d021901d602e801701420c5428981510c8a147c022855100ea097c064817502de05940b886db0f1a1fe441d882f098e1ad410683d7118211a400a87530d8e1d0c054849f093a003419740c9862a144c00b81510c8a147c02e80450aa205d40b7817102e6049409187870f96201c3fd820d07ae230400a87530d8e02a4052c00d0005028e00b805d02de05c426284c101e6184c40140a182de05c437b81231011026e00b8513062a05443204075802e144c18a817100ea20f40a8874480eb005c02e8513062a05bc0b8812310120a243a2401780ba0114289831502ea05c400b88390f2201d4104820d1022053c04d80c90e8a14cc08c86428137011400b807500ba05c441c81750f2208340a7809b04122044100881f05f605bc40281730f9e0c2423580a10216037406f82751055028600b8075059203940b881750f22081440b804500ba20e4106814f0ad6211425483d105f20bfc0b788050aa2059436c8ddd09f61cf433f84d10142212204fc13f028e2bdc085409b82e205d43c882091022080440f8205102e05cc3e783150a2e0c640078015013e026c42185350362170c0e881f1149d01d60b78171002e20140b987cf02ea1e4441c805d01460384039813f00ea01dc40f88490286045417b82a7104e0294064846b021201140b8801701460384039816f100a05d43c88075103e01dc4248143107204541538827014a032402e82a9102e15a40a780f301da051c07582cd0aa21b5c36e87730fc204bc2da8523043104560b7817100ba005c05180e100e620140ba879100ea207c03b8849028603cc35780ed028e04fc41c82cd02e61f3c289831502ca047c0a480c9022a1c4455b87731bba1a6408585fb08ca19042f4884a829311ac1388df482870c64184859b03f1047e0b8801702de20140ba879100ba20e408f8173050a1f3a097c17106320c2434c869b0bfe15e4415818903f503b60b88175002e1e440b7880501c2017409f80a31072047c16681730f9e01140b283110a1a191c145868701f603cc357822d019211ac1388ab71bba0a1408540e1814603ac0b88017107201740b78805023e))) (q (q (ReplayFast.packedGroup 6 0x11fc04fc387070502761c38254813700f446f40938a96375a043c54b0be101e602185d280ef02e43024075817a35ca039c04109ed01762a280b680a3153c151404d80861772025c2ed09cd012618f84e4808b11c4135402180160d5c1964017858a12e434440158b6e14ea009c4310675004626c86a8801f141c0b78171061201142a8805d002e003c08e8123002603cc010801109d213b426187ff002a202c156867f0eda1f8402486a90d56151c061404982e205d40b787870af2163c1158806802b05bc0b8805d002603cc022809d0622143400a4021862214343238459002b03ec343401180ba003c146816f02e2017400980f3009a005c007811d02e6048c3e5846b02ea1e1c35980450aa2141c18480150eaa008443082a9040a004427884a1093e202c3fe8567100e16c42bc809d0d5100463b8855102de05940b884fd0cfe0044405402182e205d40b7878702ca008427e83d107ae1ff42b58806804305bc0b88048802b013402e8017001e04740b7817302e2048c3e5827102ea1e1c359804502ca008443080150093128424f880b0ada1ff200ac05d02e205bc00b800f0246059402686b3023a05d43c381730f9609c40108861002603cc23580450aa2141c18480151016158c2b48807041615e447686a880430aa410286de802b013402e8017001e04740b7817302e2048c3e5827108d605d43c386b3008a15440b282ad0cfe1b7c3b7820d040a1d0c403886107a215ac3fe4013809a017400b800f023a05bc0b9817102461f2c138846b02ea1e1c35980450aa2059432784c5059e004c40584a1055a19fc3b787710e861b7c1e883d7040a1ff4403856b10c1004e00782cf002e1314327804d00ba04740b7817302e2048c3e5827102ea1e1c35980450aa2144c0b285170026127c3fe85670ada201c430820d0552076c36f851f0a421dfc3fd869b0d3215ec2fe83630ffe0cfc4014013808a017400b800f023a048c00882cf098a193c026816f02e605c43e5827108d605d43c381250d660c540b283090e3213f43b986e10d3217ec2ff87f7050a042c06e825a802305c40ba816f0f0e0f441eb87fd0ace201a007c01702de05c402e8045001e189c008811701f603cc26281750f32128c02686db08d61acc2a88165051e005c02e8011022e05bc0b88045001e189c07d80f3098a05d43cc811b0946013436d827108d61acc4418013009605bc0ba879902ca22341eb835a802705bc0ba82850f31004600b805d02de05c43fc81750f1a1b6c00980110242000a009c16f02e20174022800f0c4e03ec07980170ff2131c0ba878d0baa013436d827108d61acc2a881650026005441d802105f20814409856b0ad220c41658370804305c40b286db02ea1e340b787f9098e005441d82db00ea0f4403982b11061005610683d700e9004e02e8045001e189c00b84830902018c59a400f809a017400b86db04e211ac359804502ea05940b88051098e045c3c6800f107608341eb80131026005403a84a1093e0dc42b68830802b05c400b805d00a2045c0ba878d02420a1436d4013802e017402881170db6004c24f802100ba005c028811702e205d43c6800f10760f5c1068121009a1b6c138846b002a04fc08586dd0da202a40248002804305c40ba81d90f1900560ba81710f1a0f5c1068020802705d40b8801700ba014408b878d001e20ec1eb820d098e048402686db04e211ac359816509fa0784142809f014d003e0ba8171002e017402881170f1a131c02686db04e211ac35980450a0e05bc0b283090126004c407807709fa1d0c0f0876f002a204c102800f1062159c03c83711c32191c324871b01e60b5c35485911039005604981710aa215a41b887470829003e0ba81710f1a144c28b8205009e02a40078015105e14d41b64079812615440b8856b0ace386433f837080ef005c02e8051022e05c4009880f02ea1e3402686db04e21acc022816f07a20f2c1ea8831106620bc2b58535102601dc10280f305b602840394013808a017400b8117012605d40b8878d098e013436d827108d61acc283816f02ca0c2403c83d1079620c4419856706e2004c3238649010d004e08b817102ea1e340b286db098e024c03c83d11062159c1b8856b1c32004c104855100e619fc0a0876b1bba042a049c1710942127c1b88567106101e6009820900eb027c27e81e1014d01ce0ba81710f1a15440b284f107a220c42b585671c320dc436f87710cfd0146026805d002e1b6c138846b008a05d40b781710f321fe4251807510b6004c039805107a20f5c441888d009715ac43082b30096080a039c16f00ea216c0ba8799009a005c02e80450a0e0c2403983d107ae1b94441888d0d561aa42af8567018501ce36d816f02ea1e6400981710ff2128c138846b0d6615440b283110a1a18b43b884fd090e01ca03ac16f02ea1e6402e804502e2145c18c80750de60814100886110ca15ac44183d100a2024c2c885c280eb005c0b781710ff2128c0ba8799009a017436d827108d61acc022855102ca01d407984c500f2220404d80a100a20f441eb83cb11062234442856b0ace0c5c430837110ca0acc33f82d9142d014602e801702de05c407980a1098a1fe4251804d0db611ac35980450aa2144c283831502ca0c44286830902e61d0c3b7814b06e21a1c2a386310cd2) (ReplayFast.packedGroup 6 0x8d45048cc484b700141f5827101ba0c0466485a9015a0e7c1db8587183502b61a18347069210a419382a707e9026618d80dd015a0bbc4c081a306120c6418a804d031a096c0fc83b50a9a02641a340ad841e0fac0568ac9171a0a14005831d183902b6148820f07d600140568cfb15aa0a14611803b128206fc0e2817f02f62f54062819d00d10a1600283b7050a0d0c288854f0a12140c1ef8324851700141a183470a2210a41ef82f2815b0a4410780ad172a16a41528191128a0d241a1839f076e161c5b940ad9b960a44107800b06ae0a3c56e80210656105c1c68d0517ae27ac0e4828b076e02b4295432589320dfa18dc31b0346063411b89c505010c6e107831705020a440f2828f03c10c5e05c8b7e851f0d5c14782a4841f0c7c107427582860fac0c08275062e0c6c05c8005060231da18dc31706360c9405c854d0a9e0cd2192c3170636147405c8324866f105c0e7432587d60c940c0800506020cd665e8c15053236a2192c0050b9a02e40c08301192e366c65d431b800a0edc0268343068e03b421480a70a9e02e43ca8cbc862f0ba418b831b0a3a153c14081df06490c6e14081df06361734192caa902fa05ec11381bf044605ac14a8c2c8637060c0c38191048605ec0df816b18550c5e00283b706860d1c1a4842903be0fd423f837f070e0cac00089e085fb02e464e42a788fe0e1c1bf42758302050c1f5800501ba0a9c13a82fd06030ed42a680ed068e147418483190a0e144c02681f308aa18642d242fd85b2336213ac27502850bee2a78dd6814f01341db80a70a3109d61f580dd000a051c15382d904ea0bea0a3c3b50a9a03b41a3851d028e141c289890685f730fc17bc16b03ba277a13ac005076e01341a1834701da10a41f88653081a105c19282751aa10a9e17482d903be060c0c8817d02f606fc0b582a685e70fd423f837e854f307411a83b719b6105c3484275846a27ac0be81bf0aba19ac2fb85f90b8e14dc4fb4257828e0d1a0a1c0bb054e050c12b82f704d5099e13a826684af050c05d82a704ae0304179800b05f60bf417fc09b1a190bf64c082ef06120c6402681f884af026c12b427584ea0bbc05c8aaa828702ec0a1825f05b2334a0a1c0bb054e050c13382fd000a0ed407682fb0ae20bfa17ec2fd017232a217ec2ad04c9050e17e80c106020ba40a14301800a03b417d82ff801628d20a1cba90016194a060c1af02fa03040a142fd85b2095a17dc005076a15341a1809d07010be631f817f0bea005e00b85f285ef2b441778cc285e728d41778b9a841f0ffc4fd81a113de06340be820f05c609e402c42f1863a306a177c981034605f4271817a85db068c15242db9302068c0ea89a4803b09e400e42898c4a18841448346854f02ec176851f05b606440d082a717220d5c4a2829119e50a9e05d82ed05b606840c8851f05de0a446a182a7173d0bbe05d828d05db0bb412f8cd305b209ba176c005013634341748d43160603b2174c03d05cf077c4ef8a9485c30b843554291800a03b41da829085b705f40bd818d03160a9413c82e31606007216cc24113910b5e2a7814481db153407642a582fa0a940c642d598f6090466642d38a9e25b2167c24104490b36005841085970a4c10142c983c610d2158c44b077e0d1a056c0ad0a210a8e00282a28293078c6fc4145828a12542488148855f0e1c4888382855b0a4c6b84145870a05141c142ab887a0d7c1a242a98c5610bc30442a786ae2512152c23712d10a8e02682848523145c18f8510851f06444a2428d852607dc0d98d7685170c74613428985ce0f72142c519076e0d0c0538346850302e463642658176099213ec0bb19a509d605c80bb190109c605c8c6a84df02ec66142678176099a0fbc03d03ed097e05d825e84db02ec678426b817633ba134c1c5037503a609f80e884cf02e465242658172324212fc0b918e1095e05d8d3e8493105c0cb422d801a08ae01b800284330e341974213871a0caa106c38d14d500d601a8002841710c433840ab800a02ac1c242098672033c535420783ba3882074c43101d1080e0f1898a84030a6433040e181c21d320fdc0b9196507d600081f483ef0a4c0dd41f5885a24a2086c0b918f1039e07380e904ca04320f3c0b918e9079605c8c7283c302e463b41db8172324a0ecc0b9190906de05c8c94834f02e45c2419981722e1a0cbc0b9193105a6216879482a30d3c19c40ab800a02ac0a884db011d055e109805882a300140a840a181420fca0a8c0ab1afe023c174815e829f10b419d414b888e0d120a4c041019201841d68380828f0e141c084d5113105161d980c880d301a447e806e82870d84016414184f611cc6e3412b82e205d4034410b8256049a058c34d021501b61cd80b100d904de09b806e825f30e420b8c4081930e4c0644125876637ea091c1a7031904864718224823f0e141ec82a4823b136c0ae411b8176108409b80d8823305cc0b880d2822b0bac354410b869e2de2050c0a1065d04260ef893a820f0a646b8410186ba10fc1a240fb895e12dc1c140f3876a0d1a077c0bd0876107c20340ed876a03ae1c284530701039602083af07260e02070c39f12220e1206fc0bb0761024624b805101220e1206dc42d0ce103261cb80608187126400740b7852e088a053c3750709028e23983408143)) (q (ReplayFast.packedGroup 6 0x2fc6688e0319d5049e037807d071606cc67440eb843a1702060c0bf19a201b42a68ce6817f02e463740a985de083c5d6407d815201f404d82fc8153194c0fa807d00de026c69e407d80fa026c0b480a90ca6002c10780b9170102a6244845d05d236643ca80ad032e10ac04180c4814315241c540838b8e075a03ec06f0912026c6cc8d3913d606fc100406f87d6008405080eb017e030403481270ca60034005806f027e078c01e807d010606f40dc8205079602a41438a1b038d01be2a482a30a3a00840978bb500de2dd2093c0050ca600340118bf4818300f40348d4f11fe2e8410782e91a2102fe0758021017e03042a4803b05463072060ccd90a920a8c60e81e3063a06e406081bf13ba32fa075c14701410306005820f171902fe0348cd6814302fc06080210a921474056828103f202841f9800d001611fc174813308ba083c5b440bf800a03ac05f82908183008403481b680cb16dc29e402383a215cc1cc85288043008416c80648043026c010806904de09b4107854905462e440118c20816b0a4c167409983c6095a045c0b918f901ce12189308043019416c806500e600841498e0280430194039842f048a03740108069013202d42a482a3011628ec0608b8b00160bc2045c225052a236404540b5998e28ec67c4099885e091450582a91c060884556860908260a0c31983f50c1608bc262819b0e0901ce032802101360374666820f14760a940ce828b075a0edc05a8c2b063a0034005812700e62dba032c0650132026c121806903ce1524151893102850266010806502be15241518079013206661498da882bf01a40af406580ca026c138406583b21524151828d00c9057e05c8cb6828b075402e408b99fe288c67e40658472050c011c00b06390086011802101ba00140328301013609bc036815e80cb026c032854905460bec01181a718420a5401d8a07034606f414881e302bd01960348023000a2cac0768d6504da0084036828d1a41008e04d819900160034011851d0b9a008409382a3028a022c155806505b2083c5e6408b81162d920ccc0230a3a000c15185c7014200ec4bd408b800a0e64045414983c606f2011c0210046002c2a4812780d2049c5c940238a92052417d80691a06340428d802101ba01b4556831d198e08dc0118c24829300840a3c0dd000a051a093c20f05b2331a036c24102c50086010809b04bd008605c806d0042003400581fb0a3a17342e38149024e14742e68069179632e45c4806f85560192036c021001a002c18b82ab017201a40f38bc300cb001429281d100da04cc1cc806500dd052611c8149082e073c05c825a82930524107819884730c5c1078270824f0a5c244800d000208946cc83f30472104c09387750445096e646820f171107ee04d8274804302e4010806903f6329c0968caf04b607941518c1084b701a42a48ca683f7194c13a851d0b8e04320f2c2951b5104360d9810c804302e40f28021050a01a46428c81191a320c13881fb066e32220fdc38b0b8e08d44f5863f0ac617ca0f2c021050a02e40f2826700d202e4158825b0a920e2c05f81fa81870c242868311053e030a0fdc33703f50ac61588cb083cb00840f2425b957e096a0f2caa103c9096e1778cb483cb0bbc0f240218592096c01042c9851a008613a82710a3a171c05c8c7118f2083c20b8021062d0b06160817e84eb152413a42b195620bba142c5cd0a3a151c0ecc06904ea0a340ec427580d2079a12bc03d1409092612282d4842709041228d22825f310c5058951025e12242e48c4483f302b412485c70b92031417e8489053221620d9c4170141069e05d8cf682bf02ec6794149817232220a2c00504ad050e05c8c0881f300e409f8128818b02e464d40a1800a0282056c0b9192d029e0068034813302e460b4079817231ea011c18f031a0edc15881ed0686057c35480790c46008c29b80c480d3050c1f5827500d202640d38551014e02b44ae80f9000a0bcc1cf809b185e052468740f982860fac13a80690132069c0d940ad814e0fac0348099034e06cc056839f01f2026c1648c2e81f3117414980b901f102b60348099015a0a141a1834706920d74214800501362bb45cb800b03f2084c2a7814517bd03e607c8c0a815b01a404c83eb034e06cc05380050b5202b41cf809b0b0e30ba12dc09b08b9029e0348099000a0edc1a18347014e153c12d42f3815a0a1604d8d0e815b16a4056425b868e10a40fcc09b0f2a34620d9c09b1a25069e00280eb81720c0204cc20f07d602fc1488099018a03ac1cf81a703660e7c164809b187506ce04d8d4c834f083c0d38df903aa062c0c8894506920d5c1a2842907e20c8c1908463148a06cc5ba41a79b96083c329800d00162db45d18a3f16f60a4c5038e03131606745d781d5031e094c02c81c911f502fe00282ef1302068c1848319009a06340fc83b5017e051a075c0eb0136076a07cc1e31aed03ae107851f052203141cf80eb0ca6002c0d340eb841e37e40ea818f031606444a2834906ae0d1407c809b1701031600283430a221424281851707be03ac1bf854f09310266026828480d3026413880dd07d600141808cc904b60bcc6628c1b018200ec4a081bf038a05fc0bd8bcd018a06a403442f3876e0d1c21483f1000a0edc1a18347014e146c20684171996) (ReplayFast.packedGroup 6 0xa4019802f07322954006809c8013013c0f68035009a29dc019802f073229540068a13070e0594004809700a60acc195832f06920d4c1aa84a7026236f439d814d00ab015403f402f806600bc28985070a2e143402f4035806600bc28985070a2e143401a805f81920e7201ac0330732013c01a800300a300cc017800d001604d4510403583da00cc1cc802f00a200340058a21063e297401a8a5880a300cc1c3832b0a2e144c1b185e503e9013e01e805f006e295201ac241024d00ce04680c30066003418a831106320c24082816f03f100ce0f68311061200d4019804f0536003c23f80f903f20464047404f81860232019c08d018600d4035831506220c6418489e9006608140284033806607b4214842d159a03cc1a2834715ba0d241cf81e312820cac027808080a30c24188831506320fd44f44035811a07b418a831106320c2401a8a77008601341508051159a11fc06089e8806b00d4035c08d020a07b418a831106320c240358a4f0086013410e805114be0e7c3a689ec80d701ac0f7847f03f9087e021850a843b010c2f1416f80de27b2046c16f06220c2414e821d020a29c452a8295001e35dc0ea808c843b05bc1888309053a07b400785c5043a0b3c0538ac511fe0c7c514416f86220c2414e800f0b8a029410f408d88fe07b40ba816f01f2293c021808c843f017c52e421d85260a545744211817600820f6c06b154a026c550412b801a118a047c06f160501ae047805f808205d40b8812b00be01aa047c08f1592029c52e40c386220c2424b81ec811f07bc06180bd02de05c40b9808e823301bc1498ad08187046419880b904220bec06142118a26141c0b7817313b1046608c817102e602e406a840d02de05cc4c380fc82332c5c0b881730042275c06a81190bce14742a780c38a0e030a106c1e30b110826315823e840b11fc0f741fb8ba2374a047c0fd07ee0352017c311061200bc1b781ec805f00bc188831900be074c2b281bf070e0c540ba816f061207ec002806f070a023c1028497146a2a1400489ec840b141c28680bb093107f652e8a5314aa0a4c07c41fb86220c24003837703d900be1c3802e830707740c1402f805e144c0ba851702e608d408c89c7005201bc05d836300422c0a017c51302ea05c42868173005e02ec01384271bb500be0ba817102e6046406a8177081a250c017405f80be07440fd8dc303f2144c0ba851702e601bc0148027165606bc034836283f70e1c02f81d11b8607e40378b2b00d228d41e78b1683f3144c0b8850d02e6046406a8235084d07d62bb8a39069e2c6a0f7c311061207b614d800e83d309fc0f3c217036107860c68211031d076e2398477080d07660bb85f681ff0b9407f815c838f1cec39b848a82af0b8c0ab40b387d202ca09bc21714a10326020812b00c2032409b41b983d223a20dbc1ef04a106d608783668367034c06b84bb0275069e34983c28337043c07e40b3843e02ca0cbc5cb0811061e1de88ea82d312bc23684d500c1059e23e85f482bf08dc423415580de373c0a1800d0136090405f804312622eca0a9c00d041902462a7809081cb153407240a388f6028a0a7c35d00cd051e018800282671c7406c409f8062027a097c04101d9049e4b4817e81e3087428a40e7842e0b140e940c58d06197a05fc06f000d022e1da834280fb0f944e9407b855a30d203cc5c70b6501be037807b01160a02037c07d0a9e022c03d806f017e03146eb8079047210ac47240c5811601ec03e82fb139e01e2056c34d0411022e01e80e700fa02b42a78dd7013601ec06280f101160b6c0ed40ad80fa039c04d807b08ba194c17480ad01e2024c0624023800a008a045c07d0a9e375c04d807b018a10ac002808a81cf01bc03d809b0172323a045c2af14d501ee03d806f011604cc03d81f5024d01ee097842d011601f432383f10006104c207816707ea1d340a784c3078e0d3c24587390e6a1b84194871901ce0bd403d8154828709040018225036a061a097c08b00de3344093c07d0a9e022c0378dd719d610bc122807d00de236467485c919d62314097408b80fa153c0458005024e11fc1c2839f0e99049e04580c1885a0fd2045c07d00de026c04584171c1234e2045c07d1bae026c0378a0b1a7501f603e80c1011601f40608cdf024e10b4060807d0ce233fc16c82ed199d02a61078a4b0151049e03780c100fa33b2060c07d00de03040938281026707d4668412781820004086c29511a903c6215833b06460fc2070c17d02fe067c0e440cd84a607b40c740c180fa03841408295155a08dc1118227018203c4138818f03aa0332078c281052a088c113854d03c203ae0ef8ac10305030603e80c101c20a0414a8005021a0e2c03c842b026607f2070c0c100fa0014216867101c2050c66a854d19b2049c1f88cdd082e1d340a783f50a92336c1cf834908fe18fc1bf80f10a7e0f840754143818210b403e8295155a0fc411e831d0826103c0a7816707ea0d3c1a58485028613f4370832902aa039a0a1c6af0d621942070c0c1085a0014070410d80fa0432099c47f13fa0e12093c42d02a6282c42a867112a208ec20b8413081e1acc31e84850ec20cec0b3834b0e850306037807d024e030466085490a9a33941078b8f19a2339c1478ce3159a0bba093c06f00fa334414a8127025f)))) (q (q (q (ReplayFast.packedGroup 6 0x15342ce85af003a0ed42a685a10b3a09b408f4025804a0ed41a38343086e04140624025804a0ed42a6801d00a6180c1be824b00820e1c1a18349009a021403f8e3917b5021671c8bce80ff09145568e3917b901861228aac809b08bc00e854d076a00940308053032e387c202831306fa0e1c21b8441010e0d0c1a48105006a12f425f849b0852092c1988e390c0601042a6837d070e013400f80c300fe301c6028bc100e609141958beb0a4e002c054407f81ea1534301804100fe03043368bbe80ff15e409f87f91122221444582b7010a192426186e311261c9408f83a50b420f2c0598798809b007c71c80c317e62ed45fb81df17f1009603083b51c3e153400e8053009a01041a38343088210dc1a48105018a00d41be84bf070e0cac006800b17962f145b180d5004a072a026c061076a153400e80530c060e04249848d009a143c051808b02de01fc0988117042904c62a6811f0d4e16841838dff022f1494098404d876a180c249854d07020074062804d07c208f40a641058a0600741da854d07ca16842ce8347088a047a07ac891107e045c4d840c589260942046c20f06d9021e1ca826680c30ed42a6834301e611041fb811306f9007600e8053800a015200ec3b50a9a00741be849509220d0c079846f00c100766e78053010e00741da80f3018a05040b0813080a7021c00e83b50a9a08bc1a18347087e041402c805307be03141ca84bf097a035407a808d0cc616940f08170811b035413d8343068e10fc1b686a304660a740d48032810f00741da854d0ae201641a180f300a611bc1ef80c5025e023401a8395097e021c07dc0d5021e1152046c4ff030e09c426f8131073a16e42b3866304f603ea00ec3b50276007406b80d901460aec1638139011a0d0c02983df0cc61a8401a410586860d1c2268104811b0ed4051854d06fa12541a18061806a0f942ce865b0521007618683b50a9a2924030834301e60984062823906fa0234257801d084e230c147413b82760ed4524806101e61534062823906fa12bc6f040c5868629241ef8053022612dc22084df073a03142134261876a153414f8261011a12dc1ce413b876a153406b80d90146018409d88bd097e0df214fc3b50a9a017407085b704da0a7c08f8dc10cae15bc1c8839506860d7401a429f876a038407986190ecd09b62a6826d01e50a7670381d3043616820cfc19d033e00ca14dc56711750a4632e851c851f172434285f2839705ec0df81ca8517109c09842218442089c6e48178850f00c4003402d81de00b2142c6b10d66177a141c62b0c0d0a061dc803480a301440c64251891a00d207bc2e501ed022604489fe810302f40404167884a059a10cc00d043109261248250824f11e409340ff84fe03fa124c0dd049104be2e8812e84eb00ec4a041878a96061a089c475022509c626e84df0b4909b626e84df0b39099e1c880348193130c064849f1259096e69d842d1a8d094e656824319210946635824318f505c616f81710535093e630838d177908fe26f82e0841b0e84106423d888a0d0211dc253049e00ca11cc54f092e0df2117c04300a9087601d81e3038107260f181c8841301040118006840b31fc0fec09b18d507e611a80d883eb173c3b340c58b92151c062408d86fa02341a341e9846a27ac4aa81e90be9078615c82dd03c207d202fc04300bd077e33681de83eb09e401941f3857a074a0f7c44f01e506ce0d9800b001a2da40f6c00b001a0a345b241b3808206ca0efc13f112106ce6e18007001601bc5cf8b91052606ca0e5c001052a06ea0e4c3a11bf106ce00088d4835306a40bd418983120af2081c13d0852040a0d3c4450816066e20383470c6a135c25781cd00690186020806082eb11e432041738082017a0b8c303061e07ca0b7c5cf0812101c2468439006905a61c683ce82cb077c53a4051849e094c02840878d3e152c04382150b7a276a0b0c4bf01a9055e0208bd0805b043c016802707ce0d8a0a7c357041105362d0811f0b39033e19c80cf065504c615f80d4825f125c20441278a1e11c41a283c2823f0bac35341198b96108c7064113896e04161ef803481ff19140d8821713d503ee15c82df006503b60c5818d02fa05ec004c2e3001103862db8e3281030f642238055076e0ecc20280fb0101034e07f816081930f141d440c381862fe41498bdc81870a6414a8bce80af043c0da8057004d016e002810f01a6016c16181b28183010c0208bba812f02e40cd401d87b60f94043400980120072048c00902ad023e004811e811b00240b440818012069a03fc009029d01ae00480e080cf0024177406180120b5a02fc00901210166004812e80ab002407640538012114a028c0090391013e00481ca809b0024033403580120182019c00900b100be00483b3076a018425c856f0aea086c20140298086044a007c54f0762125c00283848013002401a803306220c2414d834306de003a004c033005e0e64004805101390026019802f073200a4533800d001201341a485e4809b00cc1c3832a8013013c0f68009006a01340148a89006600bc1cc8a67027e144c28b836d1472025c02a402980520d242f28033070e0b340178399006a05c40b98a21001a0cbc20680d5042228b2014c009006600bc1cc83870656003404d8a5c801305d40b980091452) (ReplayFast.packedGroup 6 0x4ae4728ba68253373c5de40f9863a000c01e80f8824f146c083404780de356200dc3570036011c1664103852e12243ca8103044901b601d806c824b01bc61c4119806e06ea060c0c119a903de0558bee812b390c0f883ef0776153404a833301ed045e08b892b125e15ec233411783aa119c2c0857f13a903a612280e882130d34082410780160d3c082c33b14020cb207ec34f019d034e087844901fa025c24980d28207040c094410187420cf2029c34f00a503f62248db681bb240455640d9852a035601b8268817b11fc3d740b5869e002c06740af848224c45568c58815308d406c408d871a2912044c2351881016e02d8d9c810f084c1298c8081030a541498c7c805f00bc03dc0bb1c8501d601b88fe80db0a4c0904039841e065a017c01d007201b422380bd076202bc0828075005e308c6158c2d18363074613868f04860a0c614837908fe0a5442c402f803a00e403680bd015e041422383b1005e318c6188c3f16423192017c03900da02f403a8105088e0ec4017808680eb111c0808635024a031401a8421015100be01c806d017a02bc08284470762373c01e8075052e089411b808d044604f4113812908fe387c04088b3015202241b981cd02960c0c183817f005e074a03acc351b3631a2036c039003a01d403d8c1b183a30240368c2680f701d401c801d00f630c460a80b5187d029e05d8dce80f701ec17d80750072026c043cc2f020e311203dc07b00720074613807b0072307403d80750072306c124816280f700e403a801d021200e403a801d00f630c405a8c1480f700e403a807b052e021c60b8d891815021e14b8e0300da30ca03dc03900ea0b4c03d407580720b4c0538075183a30ac6168061181101d601c820f051a0594329404b801a2f2a01cc01d05a6012c01c80870b9e01d406e40878072035416983310076021c65f82e701f9021e00e808700e6341c10e8d08810f333c10e8cc8810322cc0404039803a035402582d30072173c03a808718fe325c0838c9c810f173c03a801d0332323404c8c8680730b4c06a81170072007408c81dd140a045c1698087017a373c5fc811d801a08a208ccd130132346208bc08705a6007406a811703320a4c1018d2c822f0a4c05e8dcf007200740398117013204ac5f34117803a0524697408785a600e400e80d50096045c63f80871939045e01c8293022e322c6b78cba822f01cc10240d580960b4c06a8105003a037663e8c6d043a31da06ac2d30096007406a80dd020b111c31a8e1f0296083c03383b306da11ec05e806881bb00e464b81711939035605d82d30096007406a8039052605240788cbc81ab111c31a8e1f0296083c033836d0766049a025c0d50095029e2e78445003a019c30e8345051218d4107811706d9012e00e81a90096029c6668d0700da3372053c0bb05a606a4025801d014e354c68b81071aa9029e231800d040e373c5f4404b81760cc416981a90096029c65f813101f9029e1038061199d012e231813f014e0b4c0d4800d0096373c0828bde8097037412e801f048a04740e580c3009605740ad895f12ce140418285fd023219044b1411d80820a4c43b815d023a0ecc1858384814f03746e782d30352097418980a7007602945e68207179d029e09f80a70397007c0618e0110ed06a605d8dcf0302083c09d819a834f002c0a141a583660c720cdc2870005065e0d98002830f0904556417183c628120b7c5cf0a3904266068c43187e0424617416580162dd20b0c00b001a2da20a6c5cb084607a209dc00b027505060068be8827700340d98b668273305c5908c18826f05f40f3817e81b303640be813702fd04ce118817c8263091c6c9412788f601a202bc05702f503261e280c8823f171c17c40818102387a08bc501024d00be1ed802e807f00fc6ce410b8cbe08fc3334105848e24c2081c237020503f6668801d19b103ee0e2816481f300dc5d940f58086367202cc40d07da0162055c0ab1af502fe02180be81e702ec0b9407f8176017a038c07f00e103c614a88e31559035605d80ae818333441058c6c80eb111c03a80bd033502ce1218184815f173c0d34027815e069401340a9888e02f4202406981a603f2010c06f00d200846a040a38a9a0df404ec3af0501023605e8da68117314c2d48c50810b021414982991a790216668829519d901fe1ef836280b3042c06c40558ba2123c4bb405387420ce2026c00d00162d8a00ec05900390096006800b16c1007601280f308520fd41da854d08fe0df41da8343070e095400e854d076a0094079842900a6003446c83f507e22f6423f840d13d608d4099837c803b007401280f3085201343ca800d01362fe2026c025076a0134079854d11920df2026c3b500fd00961da804d0c0601040188025003a08bc02a8085001a30045dc8bd317c6021e14c8d94810b0ed42a6804d06fa01fe04e834280ab0ed4026834301e611bc2a6837d07be019c046404d804a007402983b5068603cc26a846f0932142425a84af009a0a7c1b680fb009a153400e8055004a03cc26a849909660ddc2ba81bf0a120ed41a1846f053e0db4107847f045e07bc03f8085053207dc61c80f9192102166108cd303ca330a03fcd4919ee32bc05a8d24809b01541da834300821534026807f0a6a03c203fc17b057a0a72026c0f3076a)) (q (ReplayFast.packedGroup 6 0x176043805d0105021e00b808100ce021c05d8c5d02a604a2043c2d3010e026c6224087802e0204043808900ce30ea044c66d069a0a6412b86510b020ce2043c0b7044e2344100405d85a60172041cc2901363102040cc2f0136306a027c0bb025d00ce0db8033061a013c15e403383d606dc019824d036e067c0c64079833a05ea00ac1a30029013e0cf804f11f5005600a827701b501ce0fb8cc880c7105c03140698b96075a031c3f3065e000c23f809e80bf19b42f0405b835e07cc09a40298076307a00bc017014e005c03d8175002e02ec721802901a20b6404d82f7181100a600b802900b602ec721806300be01a41208143155a00345e08073180d01a602f82f70271018e00b80bb1c86017c0fa806301860b640e58d6f1791018e02f800d006e050c040809b1ade31da02dc0170176390c014805f05b20bdc6098bb101b23062014c017005202ec72181710322034c04d818505ee090c6154029802e02ec7218029002e00bc02f805b010a36a461b405b8302005c02d814d005202ec17b8c3b16ea270c6208195154e041c2e78c4280b700a400b802f0296017c00b805d00520bdc5ba8c1d02ca31144e1803d0532016a02ec42313d6255403180bf0b96076416188bd0412138202dcc4514fa29fc620832d037a05446b7841903aa0e7c61f832b00ba03243d78c3c8053005c017816b0052005c0c0814d017603ec04d82f716e630a40a781070b9e30aa014c029002e00bc0b540298052005c05d809b05ee2dcc026c0410097049c05a402980be026c17b8bb3185a2dcc0a88169030600dc0e0839f184a0514613401980b605fa00bc04b002e007400c8096802f012c02f8017003234c402680431b3a390c13e803d05ce350c2a6821f00520eec1c384b1113202ac28184d917de0e740708a8f1a7d013602581490033012c0d6804b00be00640578c1103ca32ba00cc04b00be03441168bb9018636a200bc04b00be06040268d491a622e7c17b8c390086367464880191a8a27ac4aa81bf03220804501827d1a8e005c0e88078803330e4021834f00162c140a8832d01fa106c20c854d0a920cac4728d431a820e242648a3302c6060c0c980e3027a0062026c04b00d2010c6ce804d174a069c64f404d8086367402f81810112255411a8191010608240268086810707340c080eb0142020c043c087030902860a18ca88113010c6ce805f01120824050800b1756061c5c140a18166050c14a8b831956329c05081508113010c6ce81cd011102ce0a18cae8113050c1168bc680d3012c02f80691ab2079462340698096017c0c0806913d6255411a81bf03220224104804d027e02cc62b4089827e2ee40738c5880d3012c02f8089008208240348c5516ee31646298151052a02861e7839f054e1eba034c03b11fe01a2044c04b039a02241158bb88113012c0e6831c80d307945d5404d846a25544f585c7023e0222025c069009601bc72189eb037e08d402f813f188a080460e404b80de01a411a89eb00be0554026805b1c86012a026c15500de01a411a805f030202840268573027e005c72189cf182d005e11a895513d6171c08f8167002e07a2026c15500de013472181cb0005028603480d10141005e07f8016814301bc7218235027e00940cd4079846a25544f580a100f1039e14a811880d301bc0348dcf00de390c0ba406980de390c02f815500d2012e6e781cb009602945d8404b83ca012c18e406980de039c721805f01a23674087803101ee2364214806909fe140414540f780de03dc6338103185103de0f2822d1809039e073806f1b9e01bc721816105ee2dd45da8c411272060c1a78c3f003a30da073c06f1b9e01bc721805f05ee026c01280e7082e366446c8939050a0cbc23f84c1093e116c1c383cd02160a5411180f7044e15240bf8383037e00c40dd410b9536071a07bc3870446089c0be817f032206fc51981bb049e00c42a6838281cf2efc03a8b7c811304dc0f4827f002d01e610b81d301ce0c3403c81b080bf022405d805f005e05b407b808901760ec4214805f0ce203ee17b8c3b0136308a07bc0890176017c017816d0266022424b8063017604bc20f854f1bae19041d885d113ea042c214840d00be05cc19d833d06920e7c11c8387065e00340ae819102fa0a6c2a040bf8176108c0fc40898112066405f8d31003a025e6a1809705cd02fe0cc854f0112025c1738d430126351c05f804307763674648843111ca08b407b8b9e817f02240cc8148812f00c401e827d000d02260448199017e03ec0968a2303ba01bc0c0803d11fe0bdc6208c4316ea105c46c8a0b035610a46068847021e025c12c815900d1077617b8c1c81f701bc721806f05ee30f46e7801d176a03ec61f408980de390c0448199041205d617b822d1769036e03281750029022605f819901120bdc61d8c37187a036c0a98c0d01a22ed2044c19905ee30dc2a78dd7188610ac4ce89c3138e236404441cd801a002c5b541cb807600dc5d841b580de097a0aeca3302b906660cc80bf035b026c16c825f1c8506662a78dd705ee026c4e78c2a80fb14ec03e853e830700dc1734171836a05ea0b6c14b02d7026c17b8c1e82bb060c5de415b9a62026c670414b85ee30da0a4c2f7187104fe0bf81bf02d500860178020826706b4099413d82da36d2098c54d02dd) (ReplayFast.packedGroup 6 0x9d404c4009801e002400a802f1a6e03cc00d809d005e021410140158012003c009802f1a6a2fb469b808d1a65002600482d3001e00bc00a8d5d189a00ec078801f802e347200ac00f002a004c017821d189603640238bb6802b0004009802f1ab6313c13a81c501a22ff2007c047001e08b45f8809b17a9003e007822d002600bc1a680470046174400a8181041e04ec15a8a6b004a007c2ab85a917ea07dc5eb401f8186007c4c740258b7e086c03c4015802e2f7c5f380150071008e023800f045a0094011801717bd008e011801717cd008e0e4801700450096023800f045a00945fa81c9009a2ed2012c001011606cc0d0802c8043005c689400f802e08b4009800f1a96300c693801b18b601b467c400f801e08b4055804d00260c740238bba801f005c0098d110042003c01c402380120202010c017002634a400ac0090111004e0fd802f002a008404f80170026347a010c015005e0084668803d041202945f640218012005401780ab0051005600a8019841e001c0d98146802b005400b8209001200040fd8039010200ec2cc8003044e006409d401583f6005c00a8039004a345c011851b0b960134040820d1a2632fc10081bf02f60b040c885a70b6e00846874023802e00540128d17004e07ec01c8209009a2f7c040800d041a022c0378d131a1e0d240114025802e00540fd803903ea344c026805d197d005600a820f0366194a010c34d0a590056010802f004a172c2e78cd919ba005401980c0804b00841078767015100861078021036608241158b688043014c01280430041009e5cb806b013d004e009810c8017005c0338001001600c401380f5010200ac079821d007100c65ce8135037e01ca015c0570275002e005802780ce020a009c03b006e00f4040801b1799002607a800180fe019c03f80130b9e000401780310366068402889fb031a09e4004823304760244013802b00c2032c0384031863a00c4000801b005e012405680af002500c61048000802702d404a807f015a00040188087041e006c009403180fe019c03f80ad0002083c058801b016a317c0598003069a146c01880ce816b01fc10780b1063902ce0458c5e816306cc03f4087848a068c4e2400180fe021c00080b113f607540d0818d046e0882058c08703da01fa043c087000502be2e7808a815b0134017822d008e2edc017822d008e2f44149803b00fe080c5fd89f5015900a63298029000502b60178085024102360e2808c80ff005c0238095015a02bc0588549016601fc01b810c80ff01fc01c808101be10a40808cc9025a03a469640b397ce02d403f80b3010102d614a8e0302de2fa2058c0af008e02b411680b1052a2f9c101804d010102c603f80390102013c06f840d085202c45f380b385962f32058c219020234a2057c047012a02bc09880b103f600e2058caad048a2fa40a0822a815f15344fa803902de011c04a8aad048a2fa406c8d2a815b00bc0534095812a02bc02680b101662dc40568025182603640258bb0816702bc0d280b1802e081204ac02f012a0b4c6514095805e02546508295040601346074095805e005c1028095181e00ec0cb80af841e02c2041c04d010501fe03f8038815b0b4c60c40ab841e06ca04fc02f013d02a60358ba2813b00bc61b409397be34446858169172d023e07780c5011e25ba002c0050151022e002810880df0014082406b800a041a02cc00500b101960028db680c300140ed405b800a035a024cc4918b601246114057835e015c6ce40398072333a026c0051c85012e002804c808f00146e7402d805e00b201cc09b1a31008e0d780650a7a16ec02d4021800a012a003c005000d006e0028d7a80230274301400580de02ec002400f8ce229e4214839f001d00160088005002e026c1374011800a005c686400580ce00140088d6100ce34fc0558e03052609aa008c023000a02ac00d86710862096c04d8cf4800b0084011801b00ce001410782b5036600e401d803d05f6011c1a6867114f229ac0568429073e0e1c28d854906fe00440928b7718b2022c05740118af2019c06681b90b7e00443148117031208ea023c06704d5008e00d815a8043006c0ad802100ce02ac1078023008e06cc03380ab000a152c03080ad1ac1018621886710255008e010820f0366019c0c080ab008e008c6b080b300c234fa023cd5f0416359a010c01b00ce083c0d980211a6234fc0118d428043006c0108d570126011c086803b012a311a010c2fb041e06cc0c08021016635a4011c0050a9a02b2010c10d0076019c0108c51012a357a010c20f0366043401b8295000a19c40568599044a10a428d854d044e08dc3148bff00d6063c35281148037084410780b500ce34fc01081b3004603b45f781910036000a05ac211173d00260bb818d0012062a059cd2500ce358a055c0b9015502c600b81fc815f0d4406e852c815706d400b8205051a01bc13240a79982026c685406380c600345e6809b17bd018e2a380631446025a050c13b0005027e00b8d0a807f00fc040409980f6020204bcd150136332a044c21d0101021e0188dc281070c74040405d81320202028c1a100a205e2012c20f0412009407c40138162004a024c01701020a341698c450532012402080d51769012600b808100ba083c0b2854d015a30ec02480fd16e9))) (q (q (ReplayFast.packedGroup 4 0x2f32004c037052a166455681c10376098c0ff82d103863792003c00b00122e3c03a8157000d002e0048017007a23fc0cb8b988013005c10780a68003005c0048001008e002a004c1a9002e005401c800f044e004c004859900150026004854d0082031c1cb8010802706a400b801b001201a404b80bd0025006e14a8299197d003e004854d001e0104072811b011e004406283fb0222016a008c00900ee0042007c017001e026c0054015802e06a4004807b010200ec2e880f3092e013c06f805501de028c221803502260f8c4d080a0802706a400b80131a2206a403d80170102004c01d8001000600340688be4801f06a41168bcc801706a40124009802e006c004800b001e048c6898135037e08b40118bde801f003c00b801b0012002c4bc8b96801f005c004800f0016004c01780150096024a00dc009003e00540058017003600961168bde803700240d780170036020400b8009001e002c5cb80530041008e00d82750101007e0be8235001200540bd81bf02fa09cc15e800b002e004c010801f04b209741838275007e074a00fc009002a05f400580170026344404b817b044e173c03e80451c1a0194206805f092e00e200ac0670011003e0048067005e007c00780f3002e00e404f8001043a00fa007c017002600bc68d8be1038a) (ReplayFast.packedGroup 2 0x141463580f5010200ec65f83f111fe2ab4214815f1715002600b8417012e27ac0df820115862b1c65f8009008e2f32005c017003a0134040803b00160a542cc821d044e33240e780590f29002e00b804d010200740078097082e073c00880470015004600b804d023a0202007c9eb037e09d4010400b802e)) (q (ReplayFast.packedGroup 1 0x105c04b80470009000e00b8cbf007a000c00b800d008e2f7a004c017007200041048062800f001c000c001002e0bfc6614007802e002c0038009039e) (ReplayFast.packedGroup 0 0xc80070012000400180050136005c0238cc704322f32002c017081a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27917 : (runProg 6 (evenMask 217) (s27917,get4 s27917 0) p27917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h101 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s27917 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5066,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1209 32),Z5864,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2125,Z7021,Z2125,Z2125⟩,Z3009⟩,⟨⟨(R (R Z323 u3 3) u135 135),Z5258,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨Z1466,(R Z6128 u89 89),Z1466,Z1466⟩,⟨Z2302,Z7325,Z2302,Z2302⟩,Z3184⟩,⟨⟨(R Z563 u67 67),Z5502,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1642 32),(R Z6500 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7479 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3540⟩,⟨⟨Z936,Z5702,Z936,Z936⟩,⟨(R u101 (R Z1920 u97 97) 101),(R Z6768 u89 89),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,Z2807,Z4733⟩⟩,⟨⟨⟨Z185,Z5111,Z185,Z185⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5954,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u74 Z2169 74),(R Z7075 u77 77),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3046 u115 115)⟩,⟨⟨Z372,Z5290,Z372,Z372⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6234 u77 77),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2351 48),Z7366,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3251⟩,⟨⟨Z633,Z5538,Z633,Z633⟩,⟨(R u34 Z1723 34),Z6584,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2645,Z7613,Z2645,Z2645⟩,Z3672⟩,⟨⟨(R u82 Z1018 82),Z5728,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1996,(R Z6834 u89 89),Z1996,Z1996⟩,(R Z2836 u115 115),Z4781⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5147,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1374,Z6016,Z1374,Z1374⟩,⟨Z2226,(R Z7125 u89 89),Z2226,Z2226⟩,Z3101⟩,⟨⟨(R u74 Z488 74),Z5359,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1558 96),Z6292,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),(R Z7414 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3333⟩,⟨⟨Z736,Z5574,Z736,Z736⟩,⟨(R (R Z1812 u97 97) u115 115),Z6670,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R Z2679 u115 115),(R Z7713 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3761⟩,⟨⟨(R u21 Z1099 21),Z5757,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2022,Z6900,Z2022,Z2022⟩,Z2890,Z4863⟩⟩,⟨⟨⟨Z287,Z5217,Z287,Z287⟩,⟨(R Z1412 u89 89),Z6068,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2253 48),Z7163,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3153⟩,⟨⟨Z519,Z5414,Z519,Z519⟩,⟨(R u96 Z1602 96),(R Z6338 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2434 112),(R Z7454 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3439⟩,⟨⟨(R Z774 u77 77),Z5658,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1854,Z6713,Z1854,Z1854⟩,⟨Z2764,Z7821,Z2764,Z2764⟩,Z3863⟩,⟨⟨(R u21 Z1163 21),Z5816,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2070 112),Z6962,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5070,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1218 32),Z5870,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2134 u97 97),(R Z7053 u77 77),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z341,Z5262,Z341,Z341⟩,⟨(R u21 Z1475 21),Z6146,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2314,Z7329,Z2314,Z2314⟩,Z3208⟩,⟨⟨(R Z588 u10 10),Z5517,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1646 96),(R Z6510 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),(R Z7488 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3566⟩,⟨⟨Z967,Z5707,Z967,Z967⟩,⟨(R u34 Z1936 34),Z6778,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z4753⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5127,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1311,(R Z5970 u77 77),Z1311,Z1311⟩,⟨Z2189,(R Z7079 u77 77),Z2189,Z2189⟩,(R Z3051 u115 115)⟩,⟨⟨Z379,Z5304,Z379,Z379⟩,⟨(R u32 Z1521 32),Z6260,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),Z7379,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3261⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5543,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u162 162),Z6632,(R (R u34 (R Z1734 u33 33) 34) u162 162),(R (R u34 (R Z1734 u33 33) 34) u162 162)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7623,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3688⟩,⟨⟨(R u82 Z1028 82),Z5738,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2001 u37 37),Z6865,(R Z2001 u37 37),(R Z2001 u37 37)⟩,Z2841,Z4811⟩⟩,⟨⟨⟨Z259,Z5167,Z259,Z259⟩,⟨Z1383,Z6024,Z1383,Z1383⟩,⟨Z2231,Z7139,Z2231,Z2231⟩,Z3108⟩,⟨⟨(R u74 Z495 74),Z5371,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1573 32),(R (R Z6306 u77 77) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R Z7419 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3341⟩,⟨⟨Z740,Z5580,Z740,Z740⟩,⟨Z1818,Z6682,Z1818,Z1818⟩,⟨(R u113 (R u101 Z2713 101) 113),(R Z7717 u89 89),(R u113 (R u101 Z2713 101) 113),(R u113 (R u101 Z2713 101) 113)⟩,Z3826⟩,⟨⟨(R u82 Z1133 82),Z5767,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2038 48),Z6928,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2924 113),Z4903⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5230,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1425 32),Z6080,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),Z7172,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3157⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5429,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1606 96),(R Z6346 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R Z7458 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3455⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5666,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1868 u98 98),(R Z6720 u89 89),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2775,Z7829,Z2775,Z2775⟩,Z3875⟩,⟨⟨Z1180,Z5832,Z1180,Z1180⟩,⟨(R u112 Z2076 112),Z6969,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2984,Z5028⟩⟩⟩,⟨⟨⟨⟨Z152,Z5083,Z152,Z152⟩,⟨(R u96 Z1232 96),Z5883,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2139,Z7061,Z2139,Z2139⟩,Z3029⟩,⟨⟨(R Z349 u67 67),Z5266,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1482,Z6156,Z1482,Z1482⟩,⟨(R u101 Z2329 101),(R Z7346 u89 89),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3225⟩,⟨⟨(R u74 Z595 74),Z5526,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1650 96),(R Z6524 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),(R Z7583 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3614⟩,⟨⟨Z989,Z5714,Z989,Z989⟩,⟨(R u101 Z1953 101),(R Z6786 u77 77),(R u101 Z1953 101),(R u101 Z1953 101)⟩,Z2822,Z4763⟩⟩,⟨⟨⟨Z194,Z5139,Z194,Z194⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5994,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2209,Z7103,Z2209,Z2209⟩,Z3060⟩,⟨⟨Z392,Z5308,Z392,Z392⟩,⟨(R u32 Z1532 32),Z6274,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),Z7383,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z694 u10 10),Z5557,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1765,Z6644,Z1765,Z1765⟩,⟨Z2671,(R Z7698 u89 89),Z2671,Z2671⟩,Z3719⟩,⟨⟨Z1040,Z5745,Z1040,Z1040⟩,⟨Z2009,Z6885,Z2009,Z2009⟩,Z2864,Z4827⟩⟩,⟨⟨⟨Z267,Z5184,Z267,Z267⟩,⟨Z1403,Z6032,Z1403,Z1403⟩,⟨Z2236,Z7152,Z2236,Z2236⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨(R u74 Z504 74),Z5381,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1577 32),(R Z6322 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),(R (R Z7435 u77 77) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3395⟩,⟨⟨Z744,Z5585,Z744,Z744⟩,⟨Z1828,Z6692,Z1828,Z1828⟩,⟨Z2734,(R Z7727 u89 89),Z2734,Z2734⟩,Z3830⟩,⟨⟨(R u82 Z1140 82),Z5776,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u48 Z2045 48),(R Z6937 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u113 Z2936 113),Z4923⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5236,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),Z6098,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R Z7300 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3166⟩,⟨⟨Z544,Z5459,Z544,Z544⟩,⟨(R u32 Z1628 32),Z6416,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2462 48),(R Z7469 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5679,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u101 Z1900 101),Z6732,(R u101 Z1900 101),(R u101 Z1900 101)⟩,(R Z2782 u114 114),Z3879⟩,⟨⟨Z1193,Z5837,Z1193,Z1193⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6986 u89 89),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R Z2993 u114 114),Z5058⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u132 132),Z5100,(R (R Z163 u3 3) u132 132),(R (R Z163 u3 3) u132 132)⟩,⟨(R u96 Z1241 96),Z5938,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u34 Z2150 34),Z7067,(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3037⟩,⟨⟨Z357,Z5284,Z357,Z357⟩,⟨(R u21 Z1486 21),Z6164,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2344 u77 77),(R Z7350 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3234⟩,⟨⟨Z626,Z5532,Z626,Z626⟩,⟨(R u96 Z1655 96),Z6576,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z7587 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3618⟩,⟨⟨Z1014,Z5721,Z1014,Z1014⟩,⟨(R u101 Z1960 101),Z6809,(R u101 Z1960 101),(R u101 Z1960 101)⟩,Z2829,Z4773⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5143,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1362,Z6006,Z1362,Z1362⟩,⟨Z2218,(R Z7121 u89 89),Z2218,Z2218⟩,Z3075⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5330,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1546 96),Z6282,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),Z7391,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 Z716 74),Z5564,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6656,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7702 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3741⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5749,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R u101 Z2017 101),Z6894,(R u101 Z2017 101),(R u101 Z2017 101)⟩,Z2870,Z4853⟩⟩,⟨⟨⟨Z277,Z5192,Z277,Z277⟩,⟨(R Z1408 u89 89),Z6050,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2243 48),Z7157,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3133⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5404,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1581 32),(R Z6330 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),(R (R Z7440 u77 77) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3433⟩,⟨⟨Z769,Z5606,Z769,Z769⟩,⟨Z1843,Z6704,Z1843,Z1843⟩,⟨Z2754,Z7781,Z2754,Z2754⟩,Z3859⟩,⟨⟨(R u21 Z1151 21),Z5788,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2058 112),(R Z6943 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2959,Z4933⟩⟩,⟨⟨⟨Z310,Z5253,Z310,Z310⟩,⟨(R u96 Z1450 96),(R Z6112 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R Z7304 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3179⟩,⟨⟨Z554,Z5479,Z554,Z554⟩,⟨(R u32 Z1633 32),Z6436,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2468 48),(R Z7474 u77 77),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3514⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5692,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u101 Z1907 101),Z6742,(R u101 Z1907 101),(R u101 Z1907 101)⟩,Z2787,Z3883⟩,⟨⟨(R Z1198 u85 85),Z5857,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2112,(R Z6991 u89 89),Z2112,Z2112⟩,(R Z2998 u114 114),Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z5067,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u32 Z1212 32),Z5865,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2128,Z7022,Z2128,Z2128⟩,Z3018⟩,⟨⟨(R (R Z326 u3 3) u135 135),Z5259,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨(R u21 Z1471 21),Z6136,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2305,Z7326,Z2305,Z2305⟩,Z3189⟩,⟨⟨(R Z564 u67 67),Z5505,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1643 96),(R Z6506 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7482 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3542⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5704,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z6772,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z4734⟩⟩,⟨⟨⟨Z186,Z5114,Z186,Z186⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5956,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u74 Z2172 74),(R Z7076 u77 77),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3047 u115 115)⟩,⟨⟨Z374,Z5293,Z374,Z374⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z6244,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2352 48),Z7369,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3252⟩,⟨⟨Z634,Z5539,Z634,Z634⟩,⟨(R u34 Z1727 34),Z6588,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨Z2646,Z7616,Z2646,Z2646⟩,Z3675⟩,⟨⟨(R u82 Z1019 82),Z5730,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1997,(R Z6835 u89 89),Z1997,Z1997⟩,(R Z2838 u115 115),Z4782⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5152,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1375,Z6018,Z1375,Z1375⟩,⟨Z2228,(R Z7126 u89 89),Z2228,Z2228⟩,Z3103⟩,⟨⟨(R u74 Z489 74),Z5360,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1559 96),(R Z6297 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),(R Z7416 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3335⟩,⟨⟨Z737,Z5576,Z737,Z737⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6672,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2680 u114 114),(R Z7714 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3762⟩,⟨⟨(R u21 Z1103 21),Z5760,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2028,(R Z6917 u77 77),Z2028,Z2028⟩,Z2891,Z4875⟩⟩,⟨⟨⟨Z288,Z5221,Z288,Z288⟩,⟨(R u32 Z1414 32),Z6074,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2254 48),Z7168,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3154⟩,⟨⟨Z522,Z5416,Z522,Z522⟩,⟨(R u96 Z1603 96),(R Z6340 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),(R Z7455 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3451⟩,⟨⟨Z775,Z5660,Z775,Z775⟩,⟨(R Z1865 u98 98),Z6715,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2769,Z7822,Z2769,Z2769⟩,Z3864⟩,⟨⟨(R u21 Z1164 21),Z5820,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2071 112),Z6964,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2978,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5071,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u32 Z1219 32),Z5871,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2135 u97 97),Z7055,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z346,Z5263,Z346,Z346⟩,⟨Z1476,Z6148,Z1476,Z1476⟩,⟨(R Z2319 u37 37),Z7330,(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3210⟩,⟨⟨Z590,Z5520,Z590,Z590⟩,⟨(R u96 Z1647 96),(R Z6512 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R Z7579 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3572⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5708,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1937 34),(R Z6780 u77 77),(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2815,Z4756⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5133,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1314,Z5980,Z1314,Z1314⟩,⟨Z2203,(R Z7080 u77 77),Z2203,Z2203⟩,Z3054⟩,⟨⟨Z380,Z5305,Z380,Z380⟩,⟨(R u32 Z1522 32),Z6266,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),Z7380,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3262⟩,⟨⟨Z671,Z5547,Z671,Z671⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162),Z6634,(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7625,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3708⟩,⟨⟨(R u82 Z1029 82),Z5741,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2002,Z6868,Z2002,Z2002⟩,Z2852,Z4812⟩⟩,⟨⟨⟨Z261,Z5173,Z261,Z261⟩,⟨Z1385,Z6026,Z1385,Z1385⟩,⟨Z2232,Z7140,Z2232,Z2232⟩,Z3109⟩,⟨⟨(R u74 Z497 74),Z5372,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1574 32),(R (R Z6308 u77 77) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R Z7420 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3392⟩,⟨⟨Z741,Z5581,Z741,Z741⟩,⟨(R u34 Z1819 34),Z6684,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2718 113),(R Z7718 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3827⟩,⟨⟨(R u82 Z1134 82),Z5770,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u48 Z2039 48),Z6931,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u113 Z2927 113),Z4904⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5231,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1426 32),Z6084,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),(R Z7294 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3158⟩,⟨⟨Z539,Z5430,Z539,Z539⟩,⟨(R u96 Z1607 96),(R Z6348 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),(R Z7459 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5668,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1869,Z6724,Z1869,Z1869⟩,Z2776,Z3876⟩,⟨⟨Z1181,Z5833,Z1181,Z1181⟩,⟨Z2083,Z6970,Z2083,Z2083⟩,Z2985,Z5053⟩⟩⟩,⟨⟨⟨⟨Z158,Z5091,Z158,Z158⟩,⟨(R u96 Z1235 96),(R Z5895 u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u34 Z2141 34),Z7063,(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3031⟩,⟨⟨(R Z351 u67 67),Z5267,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1483 21),Z6158,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u101 Z2332 101),(R Z7347 u89 89),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3226⟩,⟨⟨Z616,Z5529,Z616,Z616⟩,⟨(R u96 Z1651 96),(R Z6528 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),(R Z7584 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3615⟩,⟨⟨Z995,Z5715,Z995,Z995⟩,⟨(R u101 Z1954 101),(R Z6788 u77 77),(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z2823,Z4766⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5140,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5996,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2212,Z7105,Z2212,Z2212⟩,Z3061⟩,⟨⟨Z403,Z5309,Z403,Z403⟩,⟨(R u32 Z1533 32),Z6276,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),Z7385,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z695,Z5558,Z695,Z695⟩,⟨Z1770,Z6648,Z1770,Z1770⟩,⟨Z2672,(R Z7699 u89 89),Z2672,Z2672⟩,Z3724⟩,⟨⟨(R u21 Z1044 21),Z5746,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z2014 101),(R Z6886 u77 77),(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z2865,Z4838⟩⟩,⟨⟨⟨(R Z269 u134 134),Z5185,(R Z269 u134 134),(R Z269 u134 134)⟩,⟨Z1404,Z6038,Z1404,Z1404⟩,⟨Z2237,Z7153,Z2237,Z2237⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5389,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1578 32),(R Z6324 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R (R Z7437 u77 77) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3397⟩,⟨⟨Z747,Z5586,Z747,Z747⟩,⟨(R u34 Z1831 34),Z6696,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2748,(R Z7728 u89 89),Z2748,Z2748⟩,Z3831⟩,⟨⟨(R Z1145 u85 85),Z5778,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2047 48),(R Z6939 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2942 u89 89),Z4926⟩⟩,⟨⟨⟨Z300,Z5240,Z300,Z300⟩,⟨(R u96 Z1440 96),Z6100,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),(R Z7301 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3167⟩,⟨⟨Z545,Z5462,Z545,Z545⟩,⟨(R u32 Z1629 32),Z6424,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2465 48),(R Z7470 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5683,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 Z1901 101),(R Z6733 u77 77),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2783 u114 114),Z3880⟩,⟨⟨(R Z1195 u85 85),Z5848,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6987 u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R Z2994 u114 114),Z5059⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u132 132),Z5101,(R (R Z164 u3 3) u132 132),(R (R Z164 u3 3) u132 132)⟩,⟨(R u96 Z1242 96),Z5942,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u34 Z2153 34),(R Z7069 u77 77),(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3038⟩,⟨⟨Z359,Z5287,Z359,Z359⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6165,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2348,(R Z7351 u89 89),Z2348,Z2348⟩,Z3235⟩,⟨⟨Z627,Z5534,Z627,Z627⟩,⟨(R u96 Z1656 96),Z6578,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2515 113),Z7600,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩,⟨⟨(R Z1015 u18 18),Z5723,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1966,Z6811,Z1966,Z1966⟩,Z2833,Z4776⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5144,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1370,Z6008,Z1370,Z1370⟩,⟨Z2219,(R Z7122 u89 89),Z2219,Z2219⟩,Z3077⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5336,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1548 96),Z6284,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),Z7393,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z721 u77 77),Z5565,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6660,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7703 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3758⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5750,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨(R u101 Z2019 101),Z6896,(R u101 Z2019 101),(R u101 Z2019 101)⟩,Z2873,Z4854⟩⟩,⟨⟨⟨Z281,Z5197,Z281,Z281⟩,⟨(R Z1409 u89 89),Z6052,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2247 48),Z7158,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3143⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5405,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1582 32),(R Z6332 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),(R (R Z7441 u77 77) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3434⟩,⟨⟨(R Z771 u77 77),Z5624,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1850,Z6708,Z1850,Z1850⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7790,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z3860⟩,⟨⟨(R u21 Z1159 21),Z5801,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2061 112),(R Z6944 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2962,Z4934⟩⟩,⟨⟨⟨Z315,Z5254,Z315,Z315⟩,⟨(R u96 Z1451 96),Z6120,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),(R Z7305 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3180⟩,⟨⟨(R Z559 u67 67),Z5480,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1636 32),Z6440,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2469 48),(R Z7475 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3515⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5694,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 Z1911 101),Z6744,(R u101 Z1911 101),(R u101 Z1911 101)⟩,Z2795,Z3884⟩,⟨⟨Z1199,Z5859,Z1199,Z1199⟩,⟨Z2115,Z7005,Z2115,Z2115⟩,Z2999,Z5063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5068,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1215 32),Z5866,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2131 u97 97),Z7035,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨Z336,Z5260,Z336,Z336⟩,⟨Z1472,Z6142,Z1472,Z1472⟩,⟨Z2307,Z7327,Z2307,Z2307⟩,Z3191⟩,⟨⟨Z565,Z5508,Z565,Z565⟩,⟨(R u96 Z1644 96),(R Z6507 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R Z7483 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3563⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5705,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z6775,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z4740⟩⟩,⟨⟨⟨Z187,Z5116,Z187,Z187⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5960,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u74 Z2178 74),(R Z7077 u77 77),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3049 u115 115)⟩,⟨⟨Z377,Z5298,Z377,Z377⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6250 u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2360 48),Z7377,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3256⟩,⟨⟨Z638,Z5540,Z638,Z638⟩,⟨(R u34 Z1730 34),Z6596,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨Z2647,Z7617,Z2647,Z2647⟩,Z3680⟩,⟨⟨Z1021,Z5731,Z1021,Z1021⟩,⟨(R Z1998 u37 37),Z6849,(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R Z2839 u115 115),Z4802⟩⟩,⟨⟨⟨Z247,Z5160,Z247,Z247⟩,⟨Z1376,Z6020,Z1376,Z1376⟩,⟨Z2229,(R Z7127 u89 89),Z2229,Z2229⟩,Z3104⟩,⟨⟨(R u74 Z491 74),Z5362,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1560 96),(R Z6298 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),(R Z7417 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3337⟩,⟨⟨Z738,Z5577,Z738,Z738⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6676,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2708 113),(R Z7715 u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3763⟩,⟨⟨(R u21 Z1105 21),Z5764,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2032 48),(R Z6921 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2892,Z4889⟩⟩,⟨⟨⟨Z289,Z5224,Z289,Z289⟩,⟨(R u32 Z1419 32),Z6076,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z7169,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3155⟩,⟨⟨Z531,Z5417,Z531,Z531⟩,⟨(R u96 Z1604 96),(R Z6342 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R Z7456 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3452⟩,⟨⟨Z777,Z5661,Z777,Z777⟩,⟨(R Z1866 u98 98),(R Z6716 u77 77),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2770,Z7823,Z2770,Z2770⟩,Z3873⟩,⟨⟨Z1167,Z5830,Z1167,Z1167⟩,⟨(R u112 Z2073 112),Z6966,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2979,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5072,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u32 Z1221 32),Z5872,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,(R Z7057 u89 89),Z2136,Z2136⟩,Z3026⟩,⟨⟨(R Z347 u67 67),Z5264,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 Z1480 21),Z6150,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u101 Z2326 101),Z7331,(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3211⟩,⟨⟨(R Z591 u10 10),Z5521,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1648 96),(R Z6516 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R Z7581 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3578⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5712,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1943 34),(R (R Z6782 u77 77) u89 89),(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2817,Z4757⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5137,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1330 u10 10),(R Z5986 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2204,(R Z7081 u77 77),Z2204,Z2204⟩,Z3055⟩,⟨⟨Z383,Z5306,Z383,Z383⟩,⟨(R u32 Z1523 32),Z6270,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z7381,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3264⟩,⟨⟨Z679,Z5548,Z679,Z679⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162),Z6636,(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7628,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3710⟩,⟨⟨(R u82 Z1030 82),Z5743,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z2004 101),Z6873,(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z2853,Z4822⟩⟩,⟨⟨⟨Z262,Z5178,Z262,Z262⟩,⟨Z1394,Z6028,Z1394,Z1394⟩,⟨Z2233,Z7141,Z2233,Z2233⟩,Z3115⟩,⟨⟨(R u74 Z498 74),Z5374,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1575 32),(R Z6314 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R Z7421 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3393⟩,⟨⟨Z742,Z5582,Z742,Z742⟩,⟨(R u34 Z1821 34),Z6686,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 (R u101 Z2719 101) 113),(R Z7719 u89 89),(R u113 (R u101 Z2719 101) 113),(R u113 (R u101 Z2719 101) 113)⟩,Z3828⟩,⟨⟨(R u82 Z1138 82),Z5772,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2041 48),(R Z6933 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u113 Z2930 113),Z4910⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5232,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1430 32),Z6088,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),(R (R Z7296 u77 77) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3163⟩,⟨⟨Z541,Z5453,Z541,Z541⟩,⟨(R u96 Z1608 96),(R Z6406 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),(R Z7460 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5669,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1870 u98 98),Z6727,(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2780,Z3877⟩,⟨⟨Z1191,Z5834,Z1191,Z1191⟩,⟨Z2084,(R Z6983 u89 89),Z2084,Z2084⟩,Z2988,Z5056⟩⟩⟩,⟨⟨⟨⟨Z159,Z5093,Z159,Z159⟩,⟨(R u96 Z1236 96),Z5930,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2142,Z7064,Z2142,Z2142⟩,Z3032⟩,⟨⟨(R Z352 u67 67),Z5272,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 Z1484 21),Z6160,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u101 Z2335 101),(R Z7348 u89 89),(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3228⟩,⟨⟨Z621,Z5530,Z621,Z621⟩,⟨(R u96 Z1653 96),(R Z6532 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R Z7585 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3616⟩,⟨⟨Z999,Z5716,Z999,Z999⟩,⟨(R u101 Z1958 101),(R Z6789 u77 77),(R u101 Z1958 101),(R u101 Z1958 101)⟩,Z2827,Z4767⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5141,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z6002,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2214,Z7106,Z2214,Z2214⟩,Z3066⟩,⟨⟨Z404,Z5310,Z404,Z404⟩,⟨(R u32 Z1534 32),Z6278,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),Z7387,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z697 u10 10),Z5559,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6650,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2673,(R Z7700 u89 89),Z2673,Z2673⟩,Z3733⟩,⟨⟨(R u21 Z1056 21),Z5747,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u101 Z2015 101),(R Z6890 u89 89),(R u101 Z2015 101),(R u101 Z2015 101)⟩,Z2866,Z4848⟩⟩,⟨⟨⟨(R Z270 u134 134),Z5186,(R Z270 u134 134),(R Z270 u134 134)⟩,⟨Z1406,(R Z6042 u77 77),Z1406,Z1406⟩,⟨Z2238,Z7155,Z2238,Z2238⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5393,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1579 32),(R Z6326 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),(R (R Z7438 u77 77) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3399⟩,⟨⟨Z748,Z5597,Z748,Z748⟩,⟨(R u34 Z1833 34),Z6698,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2749,(R Z7732 u89 89),Z2749,Z2749⟩,Z3832⟩,⟨⟨Z1148,Z5785,Z1148,Z1148⟩,⟨(R u48 Z2048 48),(R Z6940 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2946,Z4929⟩⟩,⟨⟨⟨Z308,Z5242,Z308,Z308⟩,⟨(R u96 Z1444 96),Z6108,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),(R Z7302 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3175⟩,⟨⟨Z548,Z5463,Z548,Z548⟩,⟨(R u32 Z1631 32),Z6428,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2466 48),(R Z7472 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5684,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z1905 101),(R Z6737 u89 89),(R u101 Z1905 101),(R u101 Z1905 101)⟩,(R Z2785 u114 114),Z3881⟩,⟨⟨(R Z1196 u85 85),Z5849,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6988 u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R Z2996 u114 114),Z5060⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u3 3) u132 132),Z5104,(R (R Z165 u3 3) u132 132),(R (R Z165 u3 3) u132 132)⟩,⟨(R u96 Z1245 96),Z5943,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2159 u10 10),(R (R Z7071 u77 77) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3041⟩,⟨⟨Z360,Z5288,Z360,Z360⟩,⟨(R (R Z1514 u85 85) u89 89),Z6166,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),(R Z7352 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3236⟩,⟨⟨Z628,Z5535,Z628,Z628⟩,⟨(R u96 Z1657 96),Z6580,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z7601,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3620⟩,⟨⟨(R u82 Z1016 82),Z5726,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1976 u98 98),Z6814,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R Z2834 u115 115),Z4779⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5145,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1372,Z6012,Z1372,Z1372⟩,⟨Z2223,(R Z7123 u89 89),Z2223,Z2223⟩,Z3078⟩,⟨⟨(R u65 Z447 65),Z5337,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1556 96),Z6288,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),Z7394,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z724,Z5568,Z724,Z724⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6664,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7704 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3759⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5751,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨Z2020,Z6897,Z2020,Z2020⟩,Z2876,Z4857⟩⟩,⟨⟨⟨Z282,Z5203,Z282,Z282⟩,⟨(R Z1410 u89 89),(R Z6058 u89 89),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2248 48),Z7159,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3145⟩,⟨⟨Z512,Z5410,Z512,Z512⟩,⟨(R u96 Z1599 96),(R Z6334 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R (R Z7442 u77 77) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3436⟩,⟨⟨(R Z772 u77 77),Z5649,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1852,Z6710,Z1852,Z1852⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7793,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z3861⟩,⟨⟨(R u21 Z1160 21),Z5813,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2064 112),(R Z6945 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2965,Z4935⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u135 135),Z5256,(R (R Z321 u3 3) u135 135),(R (R Z321 u3 3) u135 135)⟩,⟨(R u96 Z1452 96),(R Z6125 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),(R Z7306 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3181⟩,⟨⟨(R Z560 u67 67),Z5487,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1638 32),Z6444,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2471 48),(R Z7476 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3528⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5697,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z6745,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,Z2796,Z3885⟩,⟨⟨(R Z1200 u85 85),Z5860,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2116,Z7008,Z2116,Z2116⟩,Z3005,Z5064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5069,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1216 32),Z5867,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2133 u97 97),Z7036,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z340,Z5261,Z340,Z340⟩,⟨(R u21 Z1474 21),Z6144,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2311,Z7328,Z2311,Z2311⟩,Z3207⟩,⟨⟨(R Z586 u10 10),Z5510,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1645 96),(R Z6508 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z7484 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3564⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5706,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1924,Z6776,Z1924,Z1924⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4751⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5122,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1307,Z5966,Z1307,Z1307⟩,⟨(R Z2183 u98 98),(R Z7078 u77 77),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3050 u115 115)⟩,⟨⟨Z378,Z5303,Z378,Z378⟩,⟨(R u32 Z1520 32),(R Z6252 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),Z7378,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3260⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5541,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z6600,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨Z2648,Z7618,Z2648,Z2648⟩,Z3684⟩,⟨⟨Z1025,Z5733,Z1025,Z1025⟩,⟨(R Z1999 u37 37),Z6863,(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z2840,Z4808⟩⟩,⟨⟨⟨Z251,Z5164,Z251,Z251⟩,⟨Z1380,Z6022,Z1380,Z1380⟩,⟨Z2230,Z7138,Z2230,Z2230⟩,Z3105⟩,⟨⟨(R u74 Z492 74),Z5368,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1561 96),(R Z6299 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),(R Z7418 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3339⟩,⟨⟨Z739,Z5579,Z739,Z739⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6680,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2712 113),(R Z7716 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3764⟩,⟨⟨(R Z1121 u18 18),Z5765,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u48 Z2035 48),Z6925,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 Z2921 113),Z4900⟩⟩,⟨⟨⟨Z293,Z5227,Z293,Z293⟩,⟨(R u32 Z1420 32),Z6078,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),Z7171,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3156⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5427,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1605 96),(R Z6344 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),(R Z7457 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3454⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5662,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1867 u98 98),Z6718,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2774,Z7828,Z2774,Z2774⟩,Z3874⟩,⟨⟨Z1173,Z5831,Z1173,Z1173⟩,⟨(R u112 Z2074 112),Z6967,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2982,Z5011⟩⟩⟩,⟨⟨⟨⟨Z141,Z5077,Z141,Z141⟩,⟨(R u96 Z1229 96),Z5879,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u34 Z2138 34),Z7059,(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3028⟩,⟨⟨(R Z348 u67 67),Z5265,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1481 21),Z6152,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2327,(R Z7344 u89 89),Z2327,Z2327⟩,Z3222⟩,⟨⟨(R u74 Z593 74),Z5524,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1649 96),(R Z6520 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R Z7582 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3579⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5713,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1948 u37 37),(R Z6784 u77 77),(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2821,Z4762⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5138,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1333 u10 10) u18 18),(R Z5988 u89 89),(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2205,(R Z7096 u89 89),Z2205,Z2205⟩,Z3056⟩,⟨⟨Z391,Z5307,Z391,Z391⟩,⟨(R u32 Z1531 32),Z6272,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),Z7382,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z680,Z5550,Z680,Z680⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162),Z6640,(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7629,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3716⟩,⟨⟨(R u82 Z1031 82),Z5744,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z2006 101),Z6879,(R u101 Z2006 101),(R u101 Z2006 101)⟩,Z2862,Z4825⟩⟩,⟨⟨⟨Z263,Z5183,Z263,Z263⟩,⟨Z1395,Z6030,Z1395,Z1395⟩,⟨Z2235,Z7144,Z2235,Z2235⟩,Z3121⟩,⟨⟨(R u74 Z501 74),Z5376,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1576 32),(R Z6316 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),(R Z7422 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3394⟩,⟨⟨Z743,Z5583,Z743,Z743⟩,⟨(R u34 Z1822 34),Z6688,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z7723 u89 89),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3829⟩,⟨⟨(R u82 Z1139 82),Z5775,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u48 Z2044 48),(R (R Z6935 u77 77) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u113 Z2933 113),Z4916⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5233,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1431 32),Z6090,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),(R Z7298 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3165⟩,⟨⟨Z542,Z5455,Z542,Z542⟩,⟨(R u32 Z1627 32),(R Z6408 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2461 48),(R Z7468 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3462⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5671,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u101 Z1899 101),Z6729,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2781 u114 114),Z3878⟩,⟨⟨Z1192,Z5836,Z1192,Z1192⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6985 u89 89),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z2991,Z5057⟩⟩⟩,⟨⟨⟨⟨Z161,Z5097,Z161,Z161⟩,⟨(R u96 Z1238 96),Z5934,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u34 Z2144 34),Z7066,(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3035⟩,⟨⟨Z354,Z5280,Z354,Z354⟩,⟨Z1485,Z6162,Z1485,Z1485⟩,⟨(R u101 Z2338 101),(R Z7349 u89 89),(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3233⟩,⟨⟨Z622,Z5531,Z622,Z622⟩,⟨(R u96 Z1654 96),Z6574,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R Z7586 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3617⟩,⟨⟨(R Z1010 u18 18),Z5720,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1959 101),(R Z6807 u89 89),(R u101 Z1959 101),(R u101 Z1959 101)⟩,Z2828,Z4770⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5142,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1360,Z6004,Z1360,Z1360⟩,⟨Z2217,(R Z7119 u89 89),Z2217,Z2217⟩,Z3067⟩,⟨⟨Z405,Z5312,Z405,Z405⟩,⟨(R u32 Z1535 32),Z6280,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),Z7390,(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z715 74),Z5563,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6652,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨Z2674,(R Z7701 u89 89),Z2674,Z2674⟩,Z3735⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5748,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u101 Z2016 101),Z6892,(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z2867,Z4849⟩⟩,⟨⟨⟨Z276,Z5189,Z276,Z276⟩,⟨(R Z1407 u89 89),(R Z6044 u77 77),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2240,Z7156,Z2240,Z2240⟩,Z3132⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5394,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1580 32),(R Z6328 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),(R (R Z7439 u77 77) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3432⟩,⟨⟨Z749,Z5603,Z749,Z749⟩,⟨(R u34 Z1834 34),Z6700,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2750,Z7778,Z2750,Z2750⟩,Z3858⟩,⟨⟨(R u21 Z1149 21),Z5787,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2050 48),(R Z6942 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2958,Z4932⟩⟩,⟨⟨⟨Z309,Z5247,Z309,Z309⟩,⟨(R u96 Z1446 96),(R Z6110 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R Z7303 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3176⟩,⟨⟨Z550,Z5476,Z550,Z550⟩,⟨(R u32 Z1632 32),Z6432,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2467 48),(R Z7473 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3512⟩,⟨⟨(R u82 Z920 82),Z5686,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1906 101),Z6741,(R u101 Z1906 101),(R u101 Z1906 101)⟩,(R Z2786 u114 114),Z3882⟩,⟨⟨(R Z1197 u85 85),Z5852,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2110,(R Z6989 u89 89),Z2110,Z2110⟩,(R Z2997 u114 114),Z5061⟩⟩⟩,⟨⟨⟨⟨Z184,Z5110,Z184,Z184⟩,⟨(R u96 Z1247 96),Z5951,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2166 74),(R Z7073 u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3044⟩,⟨⟨Z365,Z5289,Z365,Z365⟩,⟨(R (R Z1515 u77 77) u89 89),Z6168,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2350 48),Z7363,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3248⟩,⟨⟨Z632,Z5537,Z632,Z632⟩,⟨(R u96 Z1658 96),Z6582,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2628,Z7604,Z2628,Z2628⟩,Z3658⟩,⟨⟨(R u82 Z1017 82),Z5727,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1977,(R Z6832 u89 89),Z1977,Z1977⟩,(R Z2835 u115 115),Z4780⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5146,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1373,Z6014,Z1373,Z1373⟩,⟨Z2224,(R Z7124 u89 89),Z2224,Z2224⟩,Z3080⟩,⟨⟨(R u74 Z486 74),Z5353,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1557 96),Z6290,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),(R (R Z7412 u77 77) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3331⟩,⟨⟨Z735,Z5571,Z735,Z735⟩,⟨Z1796,Z6668,Z1796,Z1796⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7712 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3760⟩,⟨⟨Z1095,Z5752,Z1095,Z1095⟩,⟨Z2021,Z6898,Z2021,Z2021⟩,Z2888,Z4858⟩⟩,⟨⟨⟨Z283,Z5211,Z283,Z283⟩,⟨Z1411,Z6066,Z1411,Z1411⟩,⟨(R u48 Z2249 48),Z7161,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3152⟩,⟨⟨Z518,Z5411,Z518,Z518⟩,⟨(R u96 Z1600 96),(R Z6336 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),(R (R Z7443 u77 77) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3437⟩,⟨⟨(R Z773 u77 77),Z5657,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1853,Z6712,Z1853,Z1853⟩,⟨Z2763,Z7819,Z2763,Z2763⟩,Z3862⟩,⟨⟨(R u21 Z1161 21),Z5815,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2067 112),(R Z6960 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4968⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u135 135),Z5257,(R (R Z322 u3 3) u135 135),(R (R Z322 u3 3) u135 135)⟩,⟨(R u96 Z1457 96),(R Z6127 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R Z7321 u89 89),Z2295,Z2295⟩,Z3182⟩,⟨⟨(R Z562 u67 67),Z5501,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1640 32),Z6448,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2472 112),(R Z7478 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3536⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5700,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R Z6764 u77 77),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,Z2797,Z3886⟩,⟨⟨(R u32 Z1203 32),Z5862,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2121,Z7018,Z2121,Z2121⟩,Z3006,Z5065⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27917 ok27917)
