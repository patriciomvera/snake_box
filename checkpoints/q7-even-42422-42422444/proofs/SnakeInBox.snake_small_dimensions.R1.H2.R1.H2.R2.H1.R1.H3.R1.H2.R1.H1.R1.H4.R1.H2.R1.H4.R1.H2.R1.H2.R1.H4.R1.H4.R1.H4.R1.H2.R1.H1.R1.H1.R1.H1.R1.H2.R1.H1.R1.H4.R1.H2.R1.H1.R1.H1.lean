import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s36836 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3440943) (lf 747682203089190932) (lf 286731)) (node (lf 101716168319113) (lf 109959619084355) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638143177) (lf 7896161325630509187124) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 111063962533921) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 25840603750411) (lf 3539297) (lf 127556905664534) (lf 25840603750411)) (node (lf 7583703057) (lf 9150548910053085855760) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1117002667207360584) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 945830694041583624) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 48929945329673) (lf 684626312694005776) (lf 8560181053094384680996) (lf 48929945329673)) (node (lf 12416639157) (lf 7527109337371195686940) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 1157559253780561928) (lf 8120901705) (lf 8120901705)) (node (lf 13946297033705294348346) (lf 945832893064839180) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 999903581619609754) (lf 85770363232284) (lf 9224480031222948347974) (lf 999903581619609754)) (node (lf 499769) (lf 8043735266125826129950) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 129753177489428) (lf 6376087583) (lf 6376087583)) (node (lf 3260685) (lf 945833992576483342) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 1044926379994693652) (lf 40134926082057)) (node (lf 1417261) (lf 1117009263874179139) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 9150512902146787754038) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 115462277963858) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198828687) (lf 3260781) (lf 8560027925209495666714) (lf 113811198828687)) (node (lf 16308936851) (lf 7822230218754297856024) (lf 16308936851) (lf 16308936851)) (node (lf 1089990970954121427) (lf 1135023662786642004) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827109511255) (lf 7305658325498614562824) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 32437673615371) (lf 963849490866135056) (lf 9076861023945032040484) (lf 32437673615371)) (node (lf 16845873339) (lf 9298113862040845713436) (lf 16845873339) (lf 16845873339)) (node (lf 12765696389844770185298) (lf 1157516373094875148) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 114852675792889672658288700) (lf 8707556834106585333772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315075283132653602) (lf 86869874597918) (lf 9076843034835289964626) (lf 1315075283132653602)) (node (lf 1515681) (lf 9150404808059149271080) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 115459526115350) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 909817294212071438) (lf 3293461) (lf 3293461)))) (node (node (node (lf 900803498022609030) (lf 3391821) (lf 135253487173652) (lf 900803498022609030)) (node (lf 15906218125) (lf 119855223881763) (lf 15906218125) (lf 15906218125)) (node (lf 1504253957957607494) (lf 8855337977568157040698) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16174932143) (lf 1157560359734657128) (lf 16174932143) (lf 16174932143))) (node (node (lf 82209907429036952849072136) (lf 3211639) (lf 8707755000186771390490) (lf 82209907429036952849072136)) (node (lf 11363716797751741415444) (lf 6420178592157042720796) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1098999269854716114) (lf 1135039055949430896) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117028513516011702) (lf 1062960571861532680) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 981886983818403986) (lf 810731500307120152) (lf 1126010968658100262) (lf 981886983818403986)) (node (lf 4094009373) (lf 756691607272882206) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 141296773791758) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889002893308837950) (lf 9002758782482003574796) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 127005875314855) (lf 981879282806915107) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027664488512367419458) (lf 9150548923247225389096) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1777825) (lf 111061480194074) (lf 1777825) (lf 1777825)) (node (lf 3293467) (lf 7748524301755060109326) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9887797121270329483274) (lf 3539285) (lf 1062939679260966934) (lf 9887797121270329483274)) (node (lf 1433767) (lf 7895918111459421437968) (lf 1433767) (lf 1433767)) (node (lf 13893165199) (lf 9150666026733141884986) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 8707493781512778776584) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 3277179) (lf 9003056027753991962650) (lf 46732801155093)) (node (lf 16577405111) (lf 6862963500321660567580) (lf 16577405111) (lf 16577405111)) (node (lf 135804116164807) (lf 141296371154952) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 639588114242846732) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990895282853224588) (lf 819740898585133084) (lf 1044946177512767558) (lf 990895282853224588)) (node (lf 8523341883) (lf 7379535385880762466334) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 1107974028549603342) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 9076842996352382992396) (lf 3326211) (lf 3326211))) (node (node (lf 89462576903014139050622984) (lf 1116992771199516707) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1646665) (lf 1135001672554086444) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1157533966891794468) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 9224317870850037137422) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1196166) (lf 3391797) (lf 1044919782924828692) (lf 1196166)) (node (lf 6789194545579406164104) (lf 1135019264605519907) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 954862085505450036) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465768) (lf 1157540566243360838) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9961448981879765196810) (lf 3260771) (lf 137452510461974) (lf 9961448981879765196810)) (node (lf 16174686383) (lf 5829873772398985314328) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 1080976069211586636) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576181) (lf 891787497707847688) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107194376) (lf 711647910458277904) (lf 945866983428735012) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 8855274910680699322396) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 1125974682291355656) (lf 14564384981) (lf 14564384981)) (node (lf 138555311407290) (lf 1125976880844013580) (lf 138555311407290) (lf 138555311407290))) (node (node (lf 270367) (lf 819741997224189982) (lf 1108000970611015762) (lf 270367)) (node (lf 1056817) (lf 8855419026968287068190) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 141303753916436) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 1125977980355657742) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188989886728962057) (lf 3547567) (lf 1125991174495322132) (lf 1188989886728962057)) (node (lf 11068532865974057410596) (lf 116556688949315) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13758980237) (lf 8043744286519220420662) (lf 13758980237) (lf 13758980237)) (node (lf 13429788191944845393964) (lf 141303620386932) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 927837191354318991) (lf 3408241) (lf 9224110711864247484442) (lf 927837191354318991)) (node (lf 16308986003) (lf 8043618169236979400728) (lf 16308986003) (lf 16308986003)) (node (lf 1089990970954113170) (lf 9150666042126304673878) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1684415537923154006) (lf 9002758780282980319240) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10404368998033204142090) (lf 1080943082922598416) (lf 909835987520634918) (lf 10404368998033204142090)) (node (lf 16845889723) (lf 8855419025868775440412) (lf 16845889723) (lf 16845889723)) (node (lf 121510733439179) (lf 945844441829752844) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 7305649320498383061004) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 98967590600869) (lf 819747495654899752) (lf 9224471030620763357266) (lf 98967590600869)) (node (lf 2105505) (lf 8855274917277769089064) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 129753177489430) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277079) (lf 9002749776382260445198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1006739467) (lf 3359055) (lf 1126015363751493652) (lf 1006739467)) (node (lf 1433647) (lf 1135043453861691459) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 8043699252721969889338) (lf 114912858300615) (lf 114912858300615)) (node (lf 131956832059566) (lf 1126029660020228204) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 114908697059465) (lf 3309943) (lf 945866982757646362) (lf 114908697059465)) (node (lf 12685058213) (lf 7526983236581629083676) (lf 12685058213) (lf 12685058213)) (node (lf 65426781003847) (lf 141302814277665) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 8560235080896750436360) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 927825091357073432) (lf 9224317884044176670758) (lf 33537051025429)) (node (lf 12685107373) (lf 6862972508620426952734) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 1157509776159227918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 7748524300655548481548) (lf 1056889) (lf 1056889))) (node (node (lf 1035927981531660455) (lf 1135001672419401772) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762757849154) (lf 9298239969427482083368) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 876611) (lf 1062938033081122842) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 9076689875064563744782) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112711552868493) (lf 3211609) (lf 891803990382395414) (lf 112711552868493)) (node (lf 12819226791) (lf 9150341744470226436112) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 1116994970625966138) (lf 5436465225) (lf 5436465225)) (node (lf 16846348531) (lf 6124958618387998687240) (lf 16846348531) (lf 16846348531))) (node (node (lf 1243039680132481045) (lf 3441021) (lf 9076861018447473901594) (lf 1243039680132481045)) (node (lf 1107989974287311014) (lf 6862972507520915324956) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101266) (lf 1157516372826439688) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854496202495295672) (lf 7748272099076415275020) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52228882915351) (lf 918820090991370268) (lf 1126010970805583942) (lf 52228882915351)) (node (lf 4228243487) (lf 7896044219945569435678) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 10804707348) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 9224479999337111142412) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678565896) (lf 927843783054671907) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12101532535098593321030) (lf 8043618181331607306286) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642313) (lf 1098968479837356068) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 9076861011850404134926) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 11208351879) (lf 3424567) (lf 747687700647411732) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 954876376337989667) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14631420107) (lf 1135006070600597556) (lf 14631420107) (lf 14631420107)) (node (lf 8255283307) (lf 1098987171535028294) (lf 8255283307) (lf 8255283307))) (node (node (lf 96216999387271) (lf 3211625) (lf 1126027458379579414) (lf 96216999387271)) (node (lf 11879653521) (lf 8043483061248158040088) (lf 11879653521) (lf 11879653521)) (node (lf 1522263958689046594) (lf 9150548944137946316878) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905641074869) (lf 8707556831907562078216) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972878685320454280) (lf 819734300642795536) (lf 1107996570014367780) (lf 972878685320454280)) (node (lf 16711622825) (lf 7822320292945868685340) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 141296639574028) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 111060069826572) (lf 2072701) (lf 2072701))) (node (node (lf 1319071) (lf 927828389891956766) (lf 1108013065238921320) (lf 1319071)) (node (lf 1564849) (lf 1080950780444147742) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 90170758299670) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 909811796653850638) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92919001325703) (lf 3293511) (lf 1062958370958917652) (lf 92919001325703)) (node (lf 11879686309) (lf 1135024762163740707) (lf 11879686309) (lf 11879686309)) (node (lf 15906513101) (lf 963870384271835190) (lf 15906513101) (lf 15906513101)) (node (lf 139104127393965) (lf 141304023040122) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854093) (lf 3506545) (lf 8560036932408750424090) (lf 26939175854093)) (node (lf 133053390684306) (lf 7896161310237346398232) (lf 133053390684306) (lf 133053390684306)) (node (lf 12544200349672429731860) (lf 1135024762298269782) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775538391) (lf 7748524298456525225992) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 102814874558611) (lf 1134986279256350736) (lf 9002902911963730853926) (lf 102814874558611)) (node (lf 16845856923) (lf 1080949680932519964) (lf 16845856923) (lf 16845856923)) (node (lf 122610245066955) (lf 1157554856002420748) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345131196) (lf 9002749775282748817420) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 963862685005930536) (lf 9224480049914646020200) (lf 1368103)) (node (lf 14295867593) (lf 7896107275837910876200) (lf 14295867593) (lf 14295867593)) (node (lf 2105567) (lf 141303753916438) (lf 2105567) (lf 2105567)) (node (lf 3408153) (lf 909818393723715598) (lf 3408153) (lf 3408153)))) (node (node (node (lf 15944059559947) (lf 3162451) (lf 945840589646282774) (lf 15944059559947)) (node (lf 1360121175547961358) (lf 138546921832515) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 114912858267791) (lf 8043735281518988918842) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 1157562559697469558) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 1107996569343279130) (lf 7674638256168252850316)) (node (lf 1098981675520925860) (lf 8043492070646436053020) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426780905495) (lf 137449759055994) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077753) (lf 8707908112678497615880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569877) (lf 1116976278525206552) (lf 9224416963235979001894) (lf 51131384569877)) (node (lf 12685058205) (lf 6862999530218191224862) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 1157516373229092878) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 1044946173620453388) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 1135002771931029550) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 1134999473530830888) (lf 118210990497927) (lf 118210990497927)) (node (lf 1982694) (lf 1107974029354909722) (lf 1982694) (lf 1982694)) (node (lf 3490079) (lf 1062960572264185870) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112161729937549) (lf 3539291) (lf 1098969576328445974) (lf 112161729937549)) (node (lf 3288719401) (lf 810727106220032016) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 9150512912042392404040) (lf 5436448785) (lf 5436448785)) (node (lf 2056435) (lf 8559928836122088685576) (lf 2056435) (lf 2056435))) (node (node (lf 47832447000599) (lf 3359103) (lf 7748380198661611896868) (lf 47832447000599)) (node (lf 3825655833) (lf 8043591149838238384156) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 111059802267656) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 9076437672385918910476) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696838159) (lf 963856087936163868) (lf 9076743949046417866822) (lf 34636696838159)) (node (lf 12819325103) (lf 9297996769550045495326) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 90170758299668) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 891790796242714638) (lf 3178761) (lf 3178761))) (node (node (lf 128104447402149) (lf 981886979388497978) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399367) (lf 963865986225324078) (lf 14027399367) (lf 14027399367)) (node (lf 1621361844068098120) (lf 111061815795750) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506473) (lf 91262015422484) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1122313) (lf 3506491) (lf 1125990074983677972) (lf 1122313)) (node (lf 12483674284) (lf 1135020364117164099) (lf 12483674284) (lf 12483674284)) (node (lf 1495245659191222284) (lf 9150485880549023481910) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 68726792478765) (lf 1126008769299300422) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 113811198713999) (lf 3457387) (lf 6125057707475405668378) (lf 113811198713999)) (node (lf 12282405011) (lf 8043492068447412797464) (lf 12282405011) (lf 12282405011)) (node (lf 133605092925651) (lf 1080977168723214414) (lf 133605092925651) (lf 133605092925651)) (node (lf 1117027414004367540) (lf 7748371176069194350600) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 32437673631771) (lf 918813493921603600) (lf 9076743930354720194596) (lf 32437673631771)) (node (lf 1414197357364871227) (lf 8043708243428550230044) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564270233) (lf 1157509776025010188) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 7305604284502109274124) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 1116979577059827742) (lf 1126029662771691628) (lf 303139)) (node (lf 1548465) (lf 7822230227550390878248) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 108862456250390) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 9076491716680959082510) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110511187435657) (lf 3424585) (lf 115462277578772) (lf 110511187435657)) (node (lf 11611185293) (lf 1117012562409111587) (lf 11611185293) (lf 11611185293)) (node (lf 15906480269) (lf 9298276005921082507318) (lf 15906480269) (lf 15906480269)) (node (lf 1135039063399170220) (lf 1157560358258262098) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 44533509398537) (lf 3277173) (lf 9224119719063502241818) (lf 44533509398537)) (node (lf 64324987297813) (lf 1080947481909264408) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804051) (lf 1117012562812010586) (lf 14832804051) (lf 14832804051)) (node (lf 135805995245751) (lf 9076689871766028861448) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120409073901723) (lf 702645109250031640) (lf 1044946175365283878) (lf 120409073901723)) (node (lf 8389107771) (lf 6862945487022662680606) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 1157560353560641548) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093889002893577470046) (lf 909818393589497868) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1324087979945549858) (lf 1116985074618228776) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1736904) (lf 8855364989270316662824) (lf 1736904) (lf 1736904)) (node (lf 2105565) (lf 747686059164614682) (lf 2105565) (lf 2105565)) (node (lf 3522841) (lf 9002758783581515202574) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217707533) (lf 3293523) (lf 747687700647411734) (lf 42334217707533)) (node (lf 1450159) (lf 6862891436130552741904) (lf 1450159) (lf 1450159)) (node (lf 122609439694991) (lf 8855419042361449857082) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177961) (lf 7305541231908302716936) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161240211) (lf 3539321) (lf 9002956948562189631514) (lf 14161240211)) (node (lf 65424633159703) (lf 711654511487467548) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 1157503178686709768) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 9003074032256896827400) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 846764701413228684) (lf 711654507528044572) (lf 9076897053841562697766) (lf 846764701413228684)) (node (lf 16980091037) (lf 7896026205547059920926) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 141300801323022) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 8560235083095773691916) (lf 3227907) (lf 3227907))) (node (node (lf 57727649128487) (lf 98964502765620) (lf 57727649128487) (lf 57727649128487)) (node (lf 963883583378350214) (lf 8043618180232095678508) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15638257831) (lf 747687700647411745) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 8560235084195285319694) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171471) (lf 3440993) (lf 945864778902454294) (lf 1171471)) (node (lf 3288702993) (lf 8043618164838932889616) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 9298140907827865796680) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 738665108095533064) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033116695) (lf 3473791) (lf 9076545771971115532324) (lf 1252047979033116695)) (node (lf 8120639541) (lf 7896026204447548293148) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 1157552656710696968) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630683) (lf 738667307118788620) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 86441664369572614550798350) (lf 1116978477548462108) (lf 9003074066341757288518) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 8043699237328807100446) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 141300532297748) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 1125977980355641358) (lf 3326217) (lf 3326217))) (node (node (lf 128105521160359) (lf 981894675969933379) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 819754096684089396) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 1157559255793827878) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506477) (lf 129749620015124) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 548875) (lf 3457327) (lf 891797393312530452) (lf 548875)) (node (lf 128105521160357) (lf 981896874993221667) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270217) (lf 8855392017465150701620) (lf 14564270217) (lf 14564270217)) (node (lf 132506789159081) (lf 111063963279430) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789794827) (lf 3162467) (lf 129755928952854) (lf 43432789794827)) (node (lf 11879702701) (lf 1080943083862753296) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 1135017065716875336) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 1044909887320129544) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 84626873552489231146975240) (lf 702640709056036880) (lf 8707755005684329529380) (lf 84626873552489231146975240)) (node (lf 12416639145) (lf 7600896313666168111132) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 1107974028146950152) (lf 5973286937) (lf 5973286937)) (node (lf 139105067229371) (lf 1044912086343385100) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 8191210140627843104910) (lf 756691603313459230) (lf 1044950575827714130) (lf 8191210140627843104910)) (node (lf 499761) (lf 8043744273325080887326) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 141303082745876) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 1062927584632946702) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972293469110281) (lf 3473729) (lf 1062940778772611092) (lf 1188972293469110281)) (node (lf 59927477723173) (lf 1135023662652096547) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 927841587252805686) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788193594314408012) (lf 141301338685522) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 783713206245908614) (lf 3309933) (lf 8707601877799440515098) (lf 783713206245908614)) (node (lf 12550856851) (lf 9150395792063801491480) (lf 12550856851) (lf 12550856851)) (node (lf 981902380739747986) (lf 9150566962934502342742) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827109511223) (lf 909818393321062408) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859659787) (lf 963849490866397200) (lf 9076897052742051069988) (lf 50029859659787)) (node (lf 1564859) (lf 8043744272225569259548) (lf 1564859) (lf 1564859)) (node (lf 12765570287955625000986) (lf 891801246301208588) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 114852675792889672121417788) (lf 9076491715581447454732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1315079681179164706) (lf 86869874860062) (lf 9224416987425234813010) (lf 1315079681179164706)) (node (lf 2105529) (lf 819747499614322728) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 141301337702422) (lf 761937) (lf 761937)) (node (lf 3326229) (lf 7748371179367729233934) (lf 3326229) (lf 3326229)))) (node (node (node (lf 900812294115631238) (lf 3440973) (lf 137452510461972) (lf 900812294115631238)) (node (lf 130304007577765) (lf 1117024657037197379) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322848423588720590862) (lf 9150485882748046737466) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 15503843503) (lf 1157562558757945448) (lf 15503843503) (lf 15503843503))) (node (node (lf 82209907429036952849055752) (lf 3228023) (lf 9002902905366661087258) (lf 82209907429036952849055752)) (node (lf 93091568025198314593222676) (lf 6641539521041959993372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1135043453995942008) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 1098989368880562184) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 981886983952621714) (lf 837753098071392280) (lf 8707809049979369701414) (lf 981886983952621714)) (node (lf 8389107757) (lf 6862963501421172195358) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 88520215674894) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 9076545758776975998988) (lf 2105473) (lf 2105473))) (node (node (lf 127004935774343) (lf 1080958476085461027) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027664488512367419458) (lf 963862687690440744) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105553) (lf 141300801421338) (lf 2105553) (lf 2105553)) (node (lf 3391773) (lf 8560181040999756775438) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9887797121271134789642) (lf 3359063) (lf 1098968476816801814) (lf 9887797121271134789642)) (node (lf 12819226767) (lf 8043492064049366286352) (lf 12819226767) (lf 12819226767)) (node (lf 8191291231262545068174) (lf 9298239979323086733370) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 9224002615577585745928) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801187861) (lf 3375485) (lf 9076843004048964386842) (lf 46732801187861)) (node (lf 12819292327) (lf 8043555121041219354652) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068487) (lf 725164211529007112) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360888) (lf 6124958620587021942796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 837755296490479644) (lf 1062960576022282310) (lf 1302559)) (node (lf 4228309039) (lf 7527109338470707314718) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1157560353694859278) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 9003074034455920082956) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678582308) (lf 1116992771199623222) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729796874311) (lf 810743598894448686) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 111061681578020) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 9076842997451894620174) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 9597689991) (lf 3424565) (lf 1098962979258581012) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 1135019264605519939) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119860593524939) (lf 8043744285419708792884) (lf 119860593524939) (lf 119860593524939)) (node (lf 1080992019110232232) (lf 1157552660871446598) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9961593097067841052682) (lf 3309923) (lf 1044950569250865174) (lf 9961593097067841052682)) (node (lf 11879686313) (lf 6198808653873847435288) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 1117004866230616140) (lf 16174948497) (lf 16174948497)) (node (lf 134706483601589) (lf 6125012661583527231496) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101165808427144) (lf 756683906732064784) (lf 1044946175231066148) (lf 101165808427144)) (node (lf 12416622745) (lf 9150422815860589019164) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 725157614727577612) (lf 14564384969) (lf 14564384969)) (node (lf 138555311210682) (lf 693631310174011404) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 270365) (lf 837756396002107422) (lf 1126015369120530514) (lf 270365)) (node (lf 96718788214909369626001440) (lf 9150566932148176764958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 137449758998548) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 6051225688587089690638) (lf 3244303) (lf 3244303)))) (node (node (node (lf 84122371432583) (lf 3162439) (lf 111063962533908) (lf 84122371432583)) (node (lf 11068532865974057410572) (lf 981902372551442467) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629963) (lf 8855401025763917086774) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091597) (lf 135253487526006) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927837191354310790) (lf 3441009) (lf 7305658335394219212826) (lf 927837191354310790)) (node (lf 102266796671122) (lf 7822320290746845429784) (lf 102266796671122) (lf 102266796671122)) (node (lf 1744981) (lf 1080981566769725526) (lf 1744981) (lf 1744981)) (node (lf 1684415537923153974) (lf 9076545756577952743432) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10404369013426366930954) (lf 1080943082922860560) (lf 7748524314949199642662) (lf 10404369013426366930954)) (node (lf 1532059) (lf 9150566931048665137180) (lf 1532059) (lf 1532059)) (node (lf 138003542139091) (lf 1157540562351046668) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 909817294077853708) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11544101029) (lf 900812289283219496) (lf 9224480037820018114642) (lf 11544101029)) (node (lf 9445588753034933305504) (lf 9150422822457658785832) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 141303082745878) (lf 1827037) (lf 1827037)) (node (lf 3293463) (lf 9076536752677232869390) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1812045835) (lf 3457359) (lf 738675003700232214) (lf 1812045835)) (node (lf 11142112670088899641358) (lf 136347898544163) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448523) (lf 918836587021303866) (lf 14027448523) (lf 14027448523)) (node (lf 16107815086) (lf 1157562559026380908) (lf 16107815086) (lf 16107815086))) (node (node (lf 114908697043081) (lf 3342711) (lf 1044946174559977498) (lf 114908697043081)) (node (lf 16443220149) (lf 7600770212876601507868) (lf 16443220149) (lf 16443220149)) (node (lf 47834326425623) (lf 141303082745889) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 8707809033486695284744) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129237069845) (lf 954846689523949592) (lf 8707908129171172032550) (lf 51129237069845)) (node (lf 12685107357) (lf 7895990176750040891422) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 738678859104550926) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 8560181039900245147660) (lf 1056881) (lf 1056881))) (node (node (lf 1035923583082487942) (lf 927837185984806947) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393167559) (lf 1080956278002286632) (lf 118211393167559) (lf 118211393167559)) (node (lf 876579) (lf 1157554856941944858) (lf 876579) (lf 876579)) (node (lf 3522845) (lf 9224263827654508593166) (lf 3522845) (lf 3522845)))) (node (node (node (lf 112711552966797) (lf 3359067) (lf 111061814788118) (lf 112711552966797)) (node (lf 11745419407) (lf 756683910691487760) (lf 11745419407) (lf 11745419407)) (node (lf 7583965263) (lf 1135009369135480890) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 7305550239107557474312) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243039680132513813) (lf 3473789) (lf 9076897047244492931098) (lf 1243039680132513813)) (node (lf 1515577) (lf 8043564128240474112028) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 1157533965012746248) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056315) (lf 8559928838321111941132) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870927) (lf 927827290380328988) (lf 8560235114981610897478) (lf 34636696870927)) (node (lf 8523341871) (lf 8043618172535514284062) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 17247158292) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 693632409685622798) (lf 3514795) (lf 3514795))) (node (node (lf 97318121824421) (lf 954865381221548067) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095304) (lf 9297996778346138517550) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 66528037642281) (lf 1157560355171254308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 9224470993237368012814) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 13355835527) (lf 3473719) (lf 111061680554004) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 981897974504865827) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 8043618185729653817398) (lf 1679437) (lf 1679437)) (node (lf 199019792793707) (lf 1157559257941311558) (lf 199019792793707) (lf 199019792793707))) (node (node (lf 113809185431687) (lf 3260777) (lf 1108015258624950294) (lf 113809185431687)) (node (lf 16174686377) (lf 6198817661073102192664) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157712302146) (lf 9298122896727891165262) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104664330421) (lf 9002704737087451774984) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454280) (lf 837748699420712976) (lf 1126010968523882532) (lf 972878685320454280)) (node (lf 16711622809) (lf 8043681221830785957916) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 88520081457164) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084845) (lf 945832893064855564) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319069) (lf 954849988058570782) (lf 1126027463748436072) (lf 1319069)) (node (lf 1564833) (lf 1116979577463177246) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 141298250317846) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 7748326143371455447054) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110511187370119) (lf 3342663) (lf 1098987168514752532) (lf 110511187370119)) (node (lf 11879686285) (lf 1135024762163740739) (lf 11879686285) (lf 11879686285)) (node (lf 14027432077) (lf 9298140897932261146678) (lf 14027432077) (lf 14027432077)) (node (lf 138554573168844) (lf 1157552661676752978) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 26939175854089) (lf 3539313) (lf 8707610884998695272474) (lf 26939175854089)) (node (lf 133053390700690) (lf 9150539907251877609496) (lf 133053390700690) (lf 133053390700690)) (node (lf 102762974726248130400632852) (lf 9298239996915272777818) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775538359) (lf 8560181037701221892104) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 120407060603027) (lf 1134986279256612880) (lf 9076689888258703278118) (lf 120407060603027)) (node (lf 4094124085) (lf 9298275991627431346204) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 1098966829160628236) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345000124) (lf 9076536751577721241612) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724216359) (lf 981877083783626787) (lf 9076897092324469669996) (lf 30239724216359)) (node (lf 14228750536) (lf 9298059825442386935848) (lf 14228750536) (lf 14228750536)) (node (lf 1826977) (lf 137449758998550) (lf 1826977) (lf 1826977)) (node (lf 3424537) (lf 7748380186566983991310) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42333143932939) (lf 3195219) (lf 1062934181702746134) (lf 42333143932939)) (node (lf 1360121175480778766) (lf 7822104113566684741648) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 13893198023) (lf 8043744288718243676218) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132188794928) (lf 5239505895649074839560) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 1126010967852793882) (lf 7674638256168252850312)) (node (lf 1499191) (lf 8855148809891132719132) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 725156514947497992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950943288) (lf 9003056017858387312648) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280084) (lf 1134990677303123992) (lf 9003074048749571244070) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 7822230222052832739358) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 891801246435426318) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 1062960572129968140) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663461) (lf 981883680853491747) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023109831) (lf 783720901618548780) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908967) (lf 1157560354500165658) (lf 1908967) (lf 1908967)) (node (lf 3522847) (lf 1098989369283215374) (lf 3522847) (lf 3522847)))) (node (node (node (lf 918828892453732493) (lf 3318163) (lf 1107976775717404694) (lf 918828892453732493)) (node (lf 3288719377) (lf 7896026197850478526480) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 8855401035659521736776) (lf 7583965257) (lf 7583965257)) (node (lf 1990867) (lf 8707502788712033533960) (lf 1990867) (lf 1990867))) (node (node (lf 47832447049751) (lf 3383707) (lf 8560036937906308562980) (lf 47832447049751)) (node (lf 8120639543) (lf 9150395794262824747036) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 141300801273864) (lf 5973401685) (lf 5973401685)) (node (lf 68727732002907) (lf 9224011624975863758860) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 52228882882575) (lf 981870486713819164) (lf 9224317901636362715206) (lf 52228882882575)) (node (lf 12819325087) (lf 837756400565698590) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 91270269943828) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 111060204027918) (lf 3211529) (lf 3211529))) (node (node (lf 97318121824393) (lf 102263037575203) (lf 97318121824393) (lf 97318121824393)) (node (lf 14564270279) (lf 1080959576537169966) (lf 14564270279) (lf 14564270279)) (node (lf 1621361844068098088) (lf 1157540564095877158) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522857) (lf 108856348950548) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 22541666230281) (lf 3350935) (lf 891803990382395412) (lf 22541666230281)) (node (lf 1425580) (lf 981901273039798307) (lf 1425580) (lf 1425580)) (node (lf 12249124504285802504204) (lf 900819989488533558) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727060930637) (lf 1157562556476244038) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911367) (lf 3539307) (lf 7305649328194964455450) (lf 96217938911367)) (node (lf 16308953269) (lf 6641584554839210524696) (lf 16308953269) (lf 16308953269)) (node (lf 118211795902611) (lf 1117005965742243918) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135041812513849524) (lf 8707601867903835865096) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 50029859676187) (lf 927820693310300176) (lf 9224317882944665042980) (lf 50029859676187)) (node (lf 1548475) (lf 7896161312436369653788) (lf 1548475) (lf 1548475)) (node (lf 16711884953) (lf 738678858970333196) (lf 16711884953) (lf 16711884953)) (node (lf 68727329235005) (lf 909811796519632908) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 319523) (lf 1116979577060089886) (lf 1108019662308687988) (lf 319523)) (node (lf 1548449) (lf 7379517376979811090472) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 141300532297750) (lf 778333) (lf 778333)) (node (lf 3178773) (lf 9224065669270903930894) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 127556905664532) (lf 110512261177481)) (node (lf 15906218149) (lf 1117012562409111619) (lf 15906218149) (lf 15906218149)) (node (lf 130306960629901) (lf 1116992771602710582) (lf 130306960629901) (lf 130306960629901)) (node (lf 138554371571884) (lf 1157562557281550418) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 909835986715328538) (lf 82208726765350394861289480)) (node (lf 11363464596172608667668) (lf 1134990677437808664) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16443416787) (lf 1135026961321525338) (lf 16443416787) (lf 16443416787)) (node (lf 135805189939383) (lf 9224263824355973709832) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 837756402579759250) (lf 711652306357305368) (lf 1062960573874798630) (lf 837756402579759250)) (node (lf 4094074925) (lf 7895963155152276619294) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356763) (lf 1125988426924900364) (lf 138003676356763) (lf 138003676356763)) (node (lf 14093889002893577470014) (lf 7748380185467472363532) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1324087980348203042) (lf 1134999473396146216) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1736908) (lf 9150512894450206359592) (lf 1736908) (lf 1736908)) (node (lf 1810593) (lf 1157516374034399258) (lf 1810593) (lf 1810593)) (node (lf 3195163) (lf 9076545759876487626766) (lf 3195163) (lf 3195163)))) (node (node (node (lf 42334217805837) (lf 3342675) (lf 891802890870751254) (lf 42334217805837)) (node (lf 11879702695) (lf 7822122127965194256400) (lf 11879702695) (lf 11879702695)) (node (lf 13893197967) (lf 9150566947541339553850) (lf 13893197967) (lf 13893197967)) (node (lf 16175177937) (lf 909804099669688328) (lf 16175177937) (lf 16175177937))) (node (node (lf 1728659) (lf 3187075) (lf 9076743924857162055706) (lf 1728659)) (node (lf 11437260579666835849238) (lf 6641584557038233780252) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804250415303) (lf 88519813005320) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 9076861008551869251592) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990879889489084556) (lf 774704902311346204) (lf 9224471006431507546150) (lf 990879889489084556)) (node (lf 1564735) (lf 8043600158137004769310) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 945844441963970574) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 8707809035685718540300) (lf 3260675) (lf 3260675))) (node (node (lf 57728185999399) (lf 900819985864613942) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035941177416278150) (lf 918828890439909420) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023655) (lf 747687708901818404) (lf 2023655) (lf 2023655)) (node (lf 3260709) (lf 8707809036785230168078) (lf 3260709) (lf 3260709)))) (node (node (node (lf 25840603766799) (lf 3473761) (lf 1044943972181000214) (lf 25840603766799)) (node (lf 7583703085) (lf 9150485859658302554128) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 981894678385999944) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 747672307484491784) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 3506559) (lf 9224119724561060380708) (lf 1253401)) (node (lf 3825541145) (lf 8043600157037493141532) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 1062924286098153480) (lf 5973385289) (lf 5973385289)) (node (lf 69827243630651) (lf 747674506507747340) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 86441664369572614550765582) (lf 1134992876326117404) (lf 9076861042636729712710) (lf 86441664369572614550765582)) (node (lf 516157) (lf 918821193858514974) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 13557309460) (lf 6376087639) (lf 6376087639)) (node (lf 3178765) (lf 747675606019391502) (lf 3178765) (lf 3178765))) (node (node (lf 128104447402121) (lf 1080973869248479299) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 8043618184630142189620) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 1107976778603741222) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522861) (lf 135247849242644) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 141841429446666) (lf 3506479) (lf 111061009383444) (lf 141841429446666)) (node (lf 128104447385737) (lf 1080976068271767587) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 9150539922645040398388) (lf 15638012041) (lf 15638012041)) (node (lf 136904835670185) (lf 111063963017286) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43433863536651) (lf 3195235) (lf 134153975529494) (lf 43433863536651)) (node (lf 11879702697) (lf 1116971880881782800) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 954875279644983372) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 1062924286098046984) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84628054252200188107210772) (lf 702640711203520528) (lf 9076689887159191650340) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 7822257242551085383708) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 1125974681820864520) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 1062926485121302540) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 999903581619609742) (lf 783713199668355102) (lf 1062964974337228882) (lf 999903581619609742)) (node (lf 466993) (lf 9150548917749667250206) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 141303619682324) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 1098956382188781582) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188989885655154697) (lf 3506497) (lf 1098969576328445972) (lf 1188989885655154697)) (node (lf 59926403915789) (lf 1135023662652096579) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738507) (lf 7896161326730020814902) (lf 14832738507) (lf 14832738507)) (node (lf 13429788193594314407980) (lf 141302815080552) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927828394321764486) (lf 3285391) (lf 9002749782979330211866) (lf 927828394321764486)) (node (lf 16308986039) (lf 9297969744653746339864) (lf 16308986039) (lf 16308986039)) (node (lf 1089988771796639890) (lf 9298140915524447191126) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 66528440148023) (lf 7748380183268449107976) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738740763) (lf 981863889644052496) (lf 9224471005331995918372) (lf 50031738740763)) (node (lf 16845889723) (lf 9298122869240100470812) (lf 16845889723) (lf 16845889723)) (node (lf 104576584825608357357961242) (lf 1157533965281181708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 9224065668171392303116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681447600162) (lf 774711499381112872) (lf 9003074072938827055186) (lf 1315079681447600162)) (node (lf 1450145) (lf 7379535391378320605224) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 127554154201110) (lf 1056857) (lf 1056857)) (node (lf 3162391) (lf 8560027918612425900046) (lf 3162391) (lf 3162391)))) (node (node (node (lf 900812294652502150) (lf 3457357) (lf 1062964968028782612) (lf 900812294652502150)) (node (lf 130303739076749) (lf 1135039055815114787) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504253957957607438) (lf 9298059835337991585850) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16108011726) (lf 1157559260491448428) (lf 16108011726) (lf 16108011726))) (node (node (lf 79724190736521) (lf 3252619) (lf 9076689881661633511450) (lf 79724190736521)) (node (lf 12416622757) (lf 6862900449926877265948) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587159) (lf 88520082333708) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117028512710705334) (lf 1107996568135319560) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1286173) (lf 900803493190197272) (lf 9002956955159259398182) (lf 1286173)) (node (lf 8389107741) (lf 8043555122140730982430) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 141296773808142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 9224119711366920847372) (lf 1056895) (lf 1056895))) (node (node (lf 127005875364007) (lf 1116987273641484332) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468216364308684866) (lf 9298140890235679752232) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1712289) (lf 945844442769276954) (lf 1712289) (lf 1712289)) (node (lf 3440925) (lf 8707754993589701623822) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95118293082253) (lf 3424599) (lf 1107975676205760534) (lf 95118293082253)) (node (lf 1564847) (lf 711647914417700880) (lf 1564847) (lf 1564847)) (node (lf 1712209) (lf 1080966173606936634) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 5682236760618164142088) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243022086335823893) (lf 3391869) (lf 9224416956638909235226) (lf 1243022086335823893)) (node (lf 16577454263) (lf 8855211860285916020764) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002144061571270) (lf 738678858701897736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 7305550241306580729868) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 17044242358287) (lf 837755297094647836) (lf 1098989373041311814) (lf 17044242358287)) (node (lf 4228309023) (lf 7600896314765679738910) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 1125988427059118094) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 9076861010750892507148) (lf 3416479) (lf 3416479))) (node (node (lf 89464347790445215167578120) (lf 1135007169977434147) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1044925284308811812) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 9224416950041839468558) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 11208302727) (lf 3359031) (lf 1107970178647539732) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 112158642372643) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13826097355) (lf 9298122882434240004148) (lf 13826097355) (lf 13826097355)) (node (lf 1117020816129196200) (lf 1062958374515998790) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9961593105863934074890) (lf 3342691) (lf 1098993765584617494) (lf 9961593105863934074890)) (node (lf 11879686289) (lf 6862891440528599253016) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1135019264740130892) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 909811796251197448) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118757994471560) (lf 783705503086960656) (lf 1062960573740580900) (lf 118757994471560)) (node (lf 16711622837) (lf 9297996768450533867548) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1157503178955145228) (lf 16711885015) (lf 16711885015)) (node (lf 1135045111048782010) (lf 747674506507763724) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 270361) (lf 837756396606275614) (lf 1062977068965134440) (lf 270361)) (node (lf 1564861) (lf 9298140884738121613342) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 88521021014038) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 6125012664882062114830) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92918464454791) (lf 3211591) (lf 945864778902454292) (lf 92918464454791)) (node (lf 11068532865973856010252) (lf 1117010363385823267) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121509793849485) (lf 9150548930943806783542) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091565) (lf 141303754604662) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1187857) (lf 3457393) (lf 909818394529021978) (lf 1187857)) (node (lf 133053390700724) (lf 918817895323631640) (lf 133053390700724) (lf 133053390700724)) (node (lf 64327135158293) (lf 9298276023513268551766) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684412239320891446) (lf 9224119709167897591816) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10404369013426501148682) (lf 1116971880478433296) (lf 8560181054193896308774) (lf 10404369013426501148682)) (node (lf 2056379) (lf 9298140883638609985564) (lf 2056379) (lf 2056379)) (node (lf 138003542139083) (lf 1157552656979132428) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 7748371178268217606156) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12080971941) (lf 918826688061136936) (lf 9003074085033454960744) (lf 12080971941)) (node (lf 581699) (lf 9297996775047603634216) (lf 581699) (lf 581699)) (node (lf 1827033) (lf 134151224066070) (lf 1827033) (lf 1827033)) (node (lf 3326231) (lf 9224110705267177717774) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1812062219) (lf 3490127) (lf 747682203089190934) (lf 1812062219)) (node (lf 1360121175547961382) (lf 136347898544195) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 114912858300559) (lf 8043708259921224646714) (lf 114912858300559) (lf 114912858300559)) (node (lf 15436726446) (lf 1157560360539963508) (lf 15436726446) (lf 15436726446))) (node (node (lf 6493974569610265067656) (lf 3375481) (lf 1062960573069492250) (lf 6493974569610265067656)) (node (lf 16443154597) (lf 7822131141761518780444) (lf 16443154597) (lf 16443154597)) (node (lf 65426781003799) (lf 141303619682337) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393817) (lf 9002956938666584981512) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 33537051025421) (lf 981868287690563608) (lf 9003056034351061729318) (lf 33537051025421)) (node (lf 16980091067) (lf 8043564129339985739806) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 747686058359308302) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105597) (lf 9224263826554996965388) (lf 2105597) (lf 2105597))) (node (node (lf 1035927981128999046) (lf 981880382318559267) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 113812943986823) (lf 9298275998224501112872) (lf 113812943986823) (lf 113812943986823)) (node (lf 194620672196642) (lf 1098966830100152346) (lf 194620672196642) (lf 194620672196642)) (node (lf 3359007) (lf 945866981952339982) (lf 3359007) (lf 3359007)))) (node (node (node (lf 94568470151309) (lf 3440987) (lf 945847186716147734) (lf 94568470151309)) (node (lf 1450033) (lf 774698309201002512) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 918844283602698312) (lf 5436465169) (lf 5436465169)) (node (lf 2023667) (lf 909805199181332488) (lf 2023667) (lf 2023667))) (node (node (lf 30238650343447) (lf 3506557) (lf 7305658340891777351716) (lf 30238650343447)) (node (lf 3825655861) (lf 6862999529118679597084) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101254) (lf 111059801481224) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979499) (lf 8707502790911056789516) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 52228882915343) (lf 954848888546943004) (lf 8707809067571555745862) (lf 52228882915343)) (node (lf 8523341855) (lf 8855274911780210950174) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 88521021014036) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 738668406630416398) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 963872580610506787) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101532535098123534344) (lf 837765196658720814) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129453998121) (lf 1157562554194542628) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424553) (lf 84664140349460) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 13356032135) (lf 3359035) (lf 1044925280483049492) (lf 13356032135)) (node (lf 12550791341) (lf 1117005965339246659) (lf 12550791341) (lf 12550791341)) (node (lf 59928820162573) (lf 9297996782744185028662) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1107994370789785670) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 3309929) (lf 1108019656671526934) (lf 96217938927759)) (node (lf 16174686353) (lf 6862900447727854010392) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846519874) (lf 963883578411368526) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1135043461982863572) (lf 6125057697579801018376) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269787) (lf 900799095143424016) (lf 8560235096289913225252) (lf 1269787)) (node (lf 1531963) (lf 8043699236229295472668) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 141296639590412) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084797) (lf 6051225687487578062860) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319065) (lf 963857187447529502) (lf 1099008065007419500) (lf 1319065)) (node (lf 2105535) (lf 1134993975972691998) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 91270269943830) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 8559982882616152113166) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261111943) (lf 3375433) (lf 1107994367903711252) (lf 110512261111943)) (node (lf 15906250925) (lf 117656200593443) (lf 15906250925) (lf 15906250925)) (node (lf 15906611405) (lf 9150666024534118629430) (lf 15906611405) (lf 15906611405)) (node (lf 138554573168812) (lf 1157554860700041298) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 26939175837705) (lf 3178869) (lf 9002758790178584969242) (lf 26939175837705)) (node (lf 1482805) (lf 9298113859841822457880) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230484) (lf 1080983765792981082) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775440055) (lf 8707754990291166740488) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 120409073885339) (lf 79173293465616) (lf 9224263840848648126502) (lf 120409073885339)) (node (lf 4094124077) (lf 1134992876461064220) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 1157559254048997388) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513899808129212) (lf 9224110704167666089996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10846928735012546469922) (lf 1080956277062393896) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14228750536) (lf 900812292907139112) (lf 14228750536) (lf 14228750536)) (node (lf 1810649) (lf 141304022384662) (lf 1810649) (lf 1810649)) (node (lf 3473689) (lf 8560036925811680657422) (lf 3473689) (lf 3473689)))) (node (node (node (lf 24740957921293) (lf 3227987) (lf 1098962979258581014) (lf 24740957921293)) (node (lf 11879702695) (lf 7895891089861657165840) (lf 11879702695) (lf 11879702695)) (node (lf 113813078204559) (lf 9298122885732774887482) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161131920359472) (lf 5682227753418909384712) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 8560235090792355086362) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 9150296715071022415900) (lf 34638307581975) (lf 34638307581975)) (node (lf 103366625961301253300994070) (lf 1157502079175065608) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950812216) (lf 9076842994153359736840) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 83571339976728) (lf 9076861025044543668262) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 8043591150937750011934) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 1157533965415399438) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 1098989369148997644) (lf 3195139) (lf 3195139))) (node (node (lf 22542605918217) (lf 1116991671687995444) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393151111) (lf 7896026213243641315372) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 1125988427864424474) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 1107996568537972750) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112161730035853) (lf 3375457) (lf 1125991174495322134) (lf 112161730035853)) (node (lf 7583703087) (lf 9150404794865009737744) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 9150548940839411433544) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 9224011622776840503304) (lf 2007157) (lf 2007157))) (node (node (lf 1252047977422454807) (lf 3408255) (lf 8707610890496253411364) (lf 1252047977422454807)) (node (lf 3825639465) (lf 9297969746852769595420) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 1157540562082611208) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002875) (lf 76967290503180) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 52231030431767) (lf 981870486714081308) (lf 8707908146763358076998) (lf 52231030431767)) (node (lf 12819292335) (lf 8043681222930297585694) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 141298384551956) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 1044913185855012878) (lf 3227913) (lf 3227913))) (node (node (lf 128104984289447) (lf 954873077803057219) (lf 128104984289447) (lf 128104984289447)) (node (lf 15638012103) (lf 1116988373556199470) (lf 15638012103) (lf 15638012103)) (node (lf 1621357445551554600) (lf 1044926383820439590) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391789) (lf 13556170772) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 40133852274697) (lf 3375425) (lf 111061814788116) (lf 40133852274697)) (node (lf 1523884) (lf 981901273039798339) (lf 1523884) (lf 1523884)) (node (lf 12249124504285802504204) (lf 918834387998048310) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727060930605) (lf 115462277578785) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124955783) (lf 3178861) (lf 909817295017377818) (lf 113810124955783)) (node (lf 12550840467) (lf 6715371531134182948888) (lf 12550840467) (lf 12550840467)) (node (lf 133605361361107) (lf 1135020364251758670) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982617780) (lf 9002749773083725561864) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50029725442059) (lf 954842291477176336) (lf 9224416962136467374116) (lf 50029725442059)) (node (lf 16845873339) (lf 8043735265026314502172) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 1157515273583230988) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 7748326142271943819276) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1351717) (lf 1134993975837745182) (lf 1126034060818202740) (lf 1351717)) (node (lf 2105533) (lf 7896026211044618059816) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 13557309462) (lf 778329) (lf 778329)) (node (lf 3195157) (lf 6125057700878335901710) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110512261243017) (lf 3539273) (lf 129755928952852) (lf 110512261243017)) (node (lf 12684992653) (lf 1135026961187029027) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898132620) (lf 1135007170112225334) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175128783) (lf 1157554862176436328) (lf 16175128783) (lf 16175128783))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 7748524308352129875994) (lf 82209907356971112272592904)) (node (lf 11363716799950966136868) (lf 6198817663272125448220) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443449557) (lf 9298276037806919712880) (lf 16443449557) (lf 16443449557)) (node (lf 1117028513516142806) (lf 945866981549686792) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 981871590655615122) (lf 711652308504789016) (lf 1098989370893828134) (lf 981871590655615122)) (node (lf 4094074909) (lf 8043537107742221467678) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 1157562552583929868) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634616894) (lf 8560036924712169029644) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100617059377319) (lf 900814488306475052) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 8043744278822639026216) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 891801247240732698) (lf 1777873) (lf 1777873)) (node (lf 3244315) (lf 9224119712466432475150) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9887652997286160605194) (lf 3391829) (lf 111061680554006) (lf 9887652997286160605194)) (node (lf 12819226791) (lf 8043483056850111528976) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 9298140900131284402234) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 7748263089678137262088) (lf 16175177905) (lf 16175177905))) (node (node (lf 29139004497941) (lf 3219847) (lf 9224317877447106904090) (lf 29139004497941)) (node (lf 11437512784544570728486) (lf 6862945485923151052828) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 122609976631495) (lf 141296371138568) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456441) (lf 9224470989938833129480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990895282853224602) (lf 783712101566103580) (lf 9224480013630762303526) (lf 990895282853224602)) (node (lf 4228341815) (lf 9150404802561591132190) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 1157540562485264398) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 9076743917160580661260) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 981884780365135907) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789254) (lf 7896134299634698403884) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892551) (lf 747687706754334756) (lf 1892551) (lf 1892551)) (node (lf 3309861) (lf 9002956941965119864846) (lf 3309861) (lf 3309861)))) (node (node (node (lf 43432789811215) (lf 3490145) (lf 1107994367903711254) (lf 43432789811215)) (node (lf 3288670225) (lf 918813497277120528) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 9298239987019668127816) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 891787497707831304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 3539327) (lf 909835987386417188) (lf 13745439023113)) (node (lf 8120639529) (lf 819740902544556060) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 1157554855733985288) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 891789696731086860) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 855771900802187406) (lf 1134992876326379548) (lf 9224434995226674561094) (lf 855771900802187406)) (node (lf 516153) (lf 8043708244528061857822) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 141301337702420) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 891790796242731022) (lf 3195149) (lf 3195149))) (node (node (lf 97318121808009) (lf 1117002666804314179) (lf 97318121808009) (lf 97318121808009)) (node (lf 15638077641) (lf 7822320306140008218676) (lf 15638077641) (lf 15638077641)) (node (lf 128108608430249) (lf 1157560355305472038) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359023) (lf 137447140933652) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1204359) (lf 3522863) (lf 945840589646282772) (lf 1204359)) (node (lf 128105521160329) (lf 1117004865827602499) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 9298113875234985246772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621465800) (lf 141300801781830) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 43433863667727) (lf 3228003) (lf 135253487173654) (lf 43433863667727)) (node (lf 11879702673) (lf 1134986279391297552) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 963882478899740748) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576213) (lf 1125974681820758024) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210760) (lf 711647908310794256) (lf 9224263839749136498724) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 8043618171436002656284) (lf 16711622839) (lf 16711622839)) (node (lf 103972048106303450790821912) (lf 1125988426656464904) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 138555311407322) (lf 1107962482066096140) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 1318945) (lf 783713201077731358) (lf 1098993771356258386) (lf 1318945)) (node (lf 1056825) (lf 963857190132301854) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 135250735710228) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 1107963581577740302) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188989886728896521) (lf 3522881) (lf 1107976775717404692) (lf 1188989886728896521)) (node (lf 11068316686594672459788) (lf 116556688949283) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15906480331) (lf 954863185017077814) (lf 15906480331) (lf 15906480331)) (node (lf 13429734148749316948012) (lf 141303083516012) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927837190414786694) (lf 3375473) (lf 9076536759274302636058) (lf 927837190414786694)) (node (lf 16308953235) (lf 819738703521300504) (lf 16308953235) (lf 16308953235)) (node (lf 1089990970819895442) (lf 981902374967394390) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69826975031351) (lf 8707610875103090622472) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10404224882845128286218) (lf 981863889644314640) (lf 9224480012531250675748) (lf 10404224882845128286218)) (node (lf 12819325083) (lf 963856090620674076) (lf 12819325083) (lf 12819325083)) (node (lf 12765696389844770185242) (lf 111061480079372) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139105067245805) (lf 6125057699778824273932) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99517413531813) (lf 783718698635870248) (lf 9076897078030818508882) (lf 99517413531813)) (node (lf 2105521) (lf 8043618178033072422952) (lf 2105521) (lf 2105521)) (node (lf 1056849) (lf 141302814277654) (lf 1056849) (lf 1056849)) (node (lf 3211543) (lf 8707601871202370748430) (lf 3211543) (lf 3211543)))) (node (node (node (lf 900812294652559497) (lf 3490125) (lf 1108000964973576212) (lf 900812294652559497)) (node (lf 8707709976289488437388) (lf 1135039055815114819) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322848423588720590862) (lf 900822188511789114) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16108011694) (lf 1157560360003092588) (lf 16108011694) (lf 16108011694))) (node (node (lf 97316511015049) (lf 3277175) (lf 9224263834251578359834) (lf 97316511015049)) (node (lf 16443187381) (lf 7379409283991684235292) (lf 16443187381) (lf 16443187381)) (node (lf 52232641470487) (lf 10805583894) (lf 52232641470487) (lf 52232641470487)) (node (lf 1112522164304265398) (lf 1126010966644834312) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15944730714125) (lf 918817891968114712) (lf 9076743931454231822374) (lf 15944730714125)) (node (lf 12685107381) (lf 774706005782396958) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 725164211931660302) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 909835985775804428) (lf 1056893) (lf 1056893))) (node (node (lf 819750800968704134) (lf 1135001672419213347) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468220762355195970) (lf 981877086199955496) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9445732885817342951584) (lf 1157552657918656538) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473693) (lf 9002902898769591320590) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112710479126669) (lf 3473751) (lf 1125990074983677974) (lf 112710479126669)) (node (lf 1433743) (lf 8043537100045640073232) (lf 1433743) (lf 1433743)) (node (lf 5436465229) (lf 9298276008120105762874) (lf 5436465229) (lf 5436465229)) (node (lf 2007283) (lf 6051171642093026263048) (lf 2007283) (lf 2007283))) (node (node (lf 1243039678521868309) (lf 3416479) (lf 9003074042152501477402) (lf 1243039678521868309)) (node (lf 16577388711) (lf 9297933718055750565916) (lf 16577388711) (lf 16577388711)) (node (lf 999917878962176198) (lf 747686057956655112) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302006923448) (lf 909805199449767948) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636696870935) (lf 900805692213452828) (lf 1107996572296069190) (lf 34636696870935)) (node (lf 8523341879) (lf 7822257243650597011486) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 1157562552718147598) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 9224470992137856385036) (lf 3449251) (lf 3449251))) (node (node (lf 89464347826477860678582280) (lf 1135007169977540662) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 9150404811357684154414) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1157552658589745188) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 9003074035555431710734) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 13355786375) (lf 3408183) (lf 1125984577425457172) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 112158642372675) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14631403723) (lf 1080962875072053300) (lf 14631403723) (lf 14631403723)) (node (lf 1117024664621220008) (lf 1157554859894734918) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 9961593105864873598986) (lf 3178857) (lf 1126015363751493654) (lf 9961593105864873598986)) (node (lf 16174686381) (lf 7895909108658213191704) (lf 16174686381) (lf 16174686381)) (node (lf 12470404365078758056002) (lf 8855401038958056620110) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139104933028021) (lf 8559982879317617229832) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118759605141657) (lf 810727102260609040) (lf 1098989370759610404) (lf 118759605141657)) (node (lf 12416524441) (lf 837755301054070812) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 88520081440780) (lf 14564384921) (lf 14564384921)) (node (lf 138004951417018) (lf 891789696731103244) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 270353) (lf 927828389891694622) (lf 1099005865984163944) (lf 270353)) (node (lf 1564857) (lf 981871588641816606) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 141297579147286) (lf 14967070935) (lf 14967070935)) (node (lf 3375377) (lf 7305604285601620901902) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110510650499207) (lf 3260743) (lf 1044943972181000212) (lf 110510650499207)) (node (lf 90673421238059478307602444) (lf 1117010363385823299) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871693) (lf 9298122883533751631926) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 137452510781562) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9346855575561) (lf 3482023) (lf 7748380193164053757978) (lf 9346855575561)) (node (lf 133053122248850) (lf 7896134288639582126104) (lf 133053122248850) (lf 133053122248850)) (node (lf 12544308438262711230546) (lf 1117010363788755030) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684415537855774774) (lf 909835985507368968) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 102815008792731) (lf 1116971880478695440) (lf 8707755006783841157158) (lf 102815008792731)) (node (lf 16845856923) (lf 981870489130188828) (lf 16845856923) (lf 16845856923)) (node (lf 121510733373595) (lf 1062938032141598732) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345131228) (lf 8707601870102859120652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12081004709) (lf 927833887450095656) (lf 9076861061328427384936) (lf 12081004709)) (node (lf 680003) (lf 7600959370658021179432) (lf 680003) (lf 680003)) (node (lf 1827025) (lf 135250735710230) (lf 1827025) (lf 1827025)) (node (lf 3375385) (lf 7305658328797149446158) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1155085) (lf 3539279) (lf 111061009383446) (lf 1155085)) (node (lf 1360113478899384334) (lf 138546921832483) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 14027448519) (lf 7896161328929044070458) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 1126035157578367094) (lf 1974385) (lf 1974385))) (node (node (lf 7674566190327676371080) (lf 3408249) (lf 1098989370088521754) (lf 7674566190327676371080)) (node (lf 134702591025317) (lf 7895918118056491204636) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317907479) (lf 134151224172660) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528306077785) (lf 9224317867551502254088) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 51129237069837) (lf 981868287690825752) (lf 9076843010646034153510) (lf 51129237069837)) (node (lf 12685058221) (lf 783713205037154334) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 747675612126429198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105593) (lf 945866981818122252) (lf 2105593) (lf 2105593))) (node (node (lf 1035927981531652230) (lf 1116988373153112110) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023060679) (lf 1116985075021316136) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 1157559254988521498) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 1044946173754671118) (lf 3440927) (lf 3440927)))) (node (node (node (lf 112160656195725) (lf 3473755) (lf 1062940778772611094) (lf 112160656195725)) (node (lf 3288719405) (lf 7822230214356251344912) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 8855365006862502707272) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 7748272096877392019464) (lf 16846315731) (lf 16846315731))) (node (node (lf 47830836387863) (lf 3539325) (lf 909818395200110628) (lf 47830836387863)) (node (lf 3825655849) (lf 7822230220953321111580) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951430) (lf 111061480046600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827377979483) (lf 9002650696090946486284) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52231030431771) (lf 963856087935901724) (lf 9002956972751445442630) (lf 52231030431771)) (node (lf 12819325111) (lf 9150422816960100646942) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 141297579147284) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 747675606019375118) (lf 3383707) (lf 3383707))) (node (node (lf 92919941079177) (lf 981886979388424227) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532535098593320968) (lf 9150548926545760272430) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 1157533967026012198) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457321) (lf 90162369576980) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 891803995215036551) (lf 3391803) (lf 1062939679260966932) (lf 891803995215036551)) (node (lf 12483674284) (lf 1135020364117164067) (lf 12483674284) (lf 12483674284)) (node (lf 1495254456089575501) (lf 8855337975369133785142) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 68727060930667) (lf 1157560357452955718) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113810124972175) (lf 3342697) (lf 1126035154961088534) (lf 113810124972175)) (node (lf 12550856885) (lf 7895918115857467949080) (lf 12550856885) (lf 12550856885)) (node (lf 120410953392339) (lf 9150666037728258162766) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863540) (lf 909817293809418248) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 17044376608779) (lf 900799095143686160) (lf 8707809048879858073636) (lf 17044376608779)) (node (lf 1414164371881811994) (lf 918820094346887196) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16711885001) (lf 725164211797442572) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 6125012663782550487052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319057) (lf 981871586225446942) (lf 1108015264262176876) (lf 1319057)) (node (lf 1548473) (lf 783718702595293224) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 141298384551958) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 8707556835206096961550) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92919001391241) (lf 3408201) (lf 1126008766681628692) (lf 92919001391241)) (node (lf 12684992677) (lf 1080983764853276707) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 1080963974583681078) (lf 14832738445) (lf 14832738445)) (node (lf 131957301805228) (lf 1108000967859552338) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 44531361882121) (lf 3195253) (lf 9076545766473557393434) (lf 44531361882121)) (node (lf 33538661720085) (lf 8043744270026546003992) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368595) (lf 9298276025712291807322) (lf 14564368595) (lf 14564368595)) (node (lf 136905775308983) (lf 9002902895471056437256) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008776339) (lf 702645107102547992) (lf 945866983562952742) (lf 102815008776339)) (node (lf 4094124061) (lf 6715371534432717832222) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 1107974028415385612) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872510601273245884) (lf 7305658327697637818380) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1324083581899038754) (lf 1116985074618007587) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1671368) (lf 918826691416653864) (lf 1671368) (lf 1671368)) (node (lf 1810641) (lf 738678859909857306) (lf 1810641) (lf 1810641)) (node (lf 3490073) (lf 8707610878401625505806) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42333143965709) (lf 3277139) (lf 1125984577425457174) (lf 42333143965709)) (node (lf 11879702671) (lf 5829873768000938803216) (lf 11879702671) (lf 11879702671)) (node (lf 14966972619) (lf 963872583295090746) (lf 14966972619) (lf 14966972619)) (node (lf 111225898279994892218925104) (lf 6124949611188743929864) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1269907) (lf 3506553) (lf 8707809043382299934746) (lf 1269907)) (node (lf 65425170161687) (lf 9297870667660967264284) (lf 65425170161687) (lf 65425170161687)) (node (lf 119311441748167) (lf 725157614459142152) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 9224416946743304585224) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736230924) (lf 711654505380560924) (lf 9224434977634488516646) (lf 85837127663781805736230924)) (node (lf 16980091053) (lf 6863008537417445982238) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 111061480095758) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 1126010966913269772) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 1135006070465912884) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575865450695) (lf 819749698637578284) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638257863) (lf 1157562553523453978) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 1126010967047487502) (lf 3195173) (lf 3195173)))) (node (node (node (lf 918828892453732493) (lf 3408225) (lf 111063962533910) (lf 918828892453732493)) (node (lf 3288703017) (lf 819734305474789392) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 963880279876485192) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 74768267247624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047979033067543) (lf 3441023) (lf 9002758795676143108132) (lf 1252047979033067543)) (node (lf 3825639449) (lf 6863008536317934354460) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 1044923633363648520) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 693631310173995020) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798358) (lf 1080949679992627228) (lf 9224416980828165046342) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 9150485867354883948574) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 108862456250388) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 1062927584632930318) (lf 3293449) (lf 3293449))) (node (node (lf 101716168335497) (lf 981894675969933347) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512009) (lf 1135002772065714222) (lf 13490512009) (lf 13490512009)) (node (lf 1621361843598065704) (lf 1157552658723962918) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457325) (lf 115454224023572) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 40134926016521) (lf 3408193) (lf 945847186716147732) (lf 40134926016521)) (node (lf 1523886) (lf 1080980466318344259) (lf 1523886) (lf 1523886)) (node (lf 14027432139) (lf 7896134305132256542774) (lf 14027432139) (lf 14027432139)) (node (lf 62129722466349) (lf 115462278226002) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113811198697607) (lf 3244397) (lf 7748371185964799000602) (lf 113811198697607)) (node (lf 16308986037) (lf 7895963151853741735960) (lf 16308986037) (lf 16308986037)) (node (lf 120410819158163) (lf 1080980467258097748) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 9224110701968642834440) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 954842291477438480) (lf 9003074047650059616292) (lf 50031738724379)) (node (lf 12685107355) (lf 9150539909450900865052) (lf 12685107355) (lf 12685107355)) (node (lf 67626072694811) (lf 747686058225090572) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419772) (lf 8559982881516640485388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10773132750418941878306) (lf 1134993975838007326) (lf 1126035160329830518) (lf 10773132750418941878306)) (node (lf 1515697) (lf 8855256902879259574312) (lf 1515697) (lf 1515697)) (node (lf 778321) (lf 17248632854) (lf 778321) (lf 778321)) (node (lf 3277077) (lf 7305649321597894688782) (lf 3277077) (lf 3277077)))) (node (node (node (lf 756688309946753158) (lf 3375437) (lf 134153975529492) (lf 756688309946753158)) (node (lf 15906349229) (lf 1135026961187029059) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 8043681238323460374586) (lf 1695823) (lf 1695823)) (node (lf 16175128751) (lf 1157559260223012968) (lf 16175128751) (lf 16175128751))) (node (node (lf 82209907429036952849072140) (lf 3162487) (lf 8560181047596826542106) (lf 82209907429036952849072140)) (node (lf 11363716799950966136852) (lf 6346391615862070296604) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16443482325) (lf 1117024657439916144) (lf 16443482325) (lf 16443482325)) (node (lf 1117028513516142774) (lf 1044946173352017928) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 981886983952629915) (lf 783709902542848024) (lf 1107996570148585510) (lf 981886983952629915)) (node (lf 8389107765) (lf 9150341752166807830558) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 88520215658510) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889002893577273406) (lf 8707610877302113878028) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 96218610196615) (lf 918828887084204067) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 8855401018067335692328) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 1157533966220705818) (lf 2105561) (lf 2105561)) (node (lf 3277083) (lf 909835985910022158) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9887797112474236461066) (lf 3424597) (lf 945846087204503574) (lf 9887797112474236461066)) (node (lf 11745419407) (lf 6862900443329807499280) (lf 11745419407) (lf 11745419407)) (node (lf 122609439662223) (lf 981886981804605498) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818463007429755056) (lf 8559919828922833928200) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46731190542357) (lf 3244411) (lf 8707908122574102265882) (lf 46731190542357)) (node (lf 12416639143) (lf 8043537106642709839900) (lf 12416639143) (lf 12416639143)) (node (lf 135804653068499) (lf 88519813021704) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238713) (lf 9224479997138087886856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939724) (lf 810733699330375708) (lf 945866985710436422) (lf 8117414157133615939724)) (node (lf 4228341791) (lf 819742002056183838) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 1157552657113350158) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 9224317869750525509644) (lf 3318163) (lf 3318163))) (node (node (lf 57727112224777) (lf 1080963973643788342) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575865442438) (lf 1080958477025542188) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892519) (lf 891802896977936420) (lf 1892519) (lf 1892519)) (node (lf 3326245) (lf 9076743918260092289038) (lf 3326245) (lf 3326245)))) (node (node (node (lf 43433863553039) (lf 3514795) (lf 115462277578774) (lf 43433863553039)) (node (lf 7583703081) (lf 8043744265628499492880) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 1080973870188331080) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768852) (lf 111059801374728) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 48929945346069) (lf 684626310546522128) (lf 7748524313849688014884) (lf 48929945346069)) (node (lf 8120639513) (lf 7379535384781250838556) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 1098966828892192776) (lf 5973385241) (lf 5973385241)) (node (lf 67627146502203) (lf 111060069810188) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 999887088878043278) (lf 85770362970140) (lf 9224471024023693590598) (lf 999887088878043278)) (node (lf 516145) (lf 7896161313535881281566) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 141302814277652) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 111060204044302) (lf 3244301) (lf 3244301))) (node (node (lf 128104984289445) (lf 1135017065582231619) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027399305) (lf 918833288486420532) (lf 14027399305) (lf 14027399305)) (node (lf 136905372803273) (lf 1157562554328760358) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408175) (lf 738675003700232212) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p36836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d443a68633240a13f42808c270762306a968c28108ee195a965c33f0e49481696587510e9a18cc31a85b907520e7490292d125e32bf40358160a5a34b4430a874f18761d4461b874d187a1d0c2df83a90746158c1a2872525de23941c282fd05fe1d945d18aa71152044c32b803d08e6306a902c74f18761d3461e85bf0b7219d433b9204a5df0d142b186d90e4a4bae46792db91ce2392965c7510e9a18cc31a92d10c2a1d3c61d8c37187a1d0c2dc83a9073a4b6c5d182fd04fe4bac97786d9119e23443b2876711ca22ac32b85a308ee1c9453b834500d24b2a977c74f18761414976d2cf154d4bae3a6874f187630f41d1839d0cea19e45fc91f505a14ba69728a7700364b9e0898aa6a5cb170c1d483a700d2035296dc74d0e9e4b6c970c66523c54b6e96d87510e9a18d41d1839d25c24b8e96e8bf8a5c31d3c61d87510e9a4b4461e8679242638fa96dd2db0bfa4b7e33985d0a5b71d443a6863325be4b443a78c3b187a38fc33c8bf901b64b6a96fc74f0e9a19941d88694a5b71d443a683a7074618d40d38213006a0022968c751186e1d3c61d85e918361d3496d863308720ec4964c74d187a1d3c61d8c270cee4b2496852dd834e0b423dcc76d0f714b6e3a8874d0c6630dc3a78c3b0bd2306c1d892d98cce1a5296bcd890d9635fa611cc230b162d7a96ac8db11054b4e3a8874d0c694b461ce85b90752058457e8d351b0a051c6e785bf259e2a9c06f8c2709820cac33982b2a59f16fc1d483a3021d4b2669a92cd25922bf2966c5b907520e740b052cb82c22bf2964c0d71b9e051c6c252c786560aaa197c671065e035c15952c583ae2f2a8ebc66723ad4b0e2ed8644a5831d443a686450b9e1c2295fc5dd07bd1dc646d8770a57b47bc0dd521d8fd648741e352bb81b2002295cc2b903494ade3a8874d0c654ad630086e8a5230a2c0d39290a5670a2c0d38208a5634ac419c833515cd4ac65708343161913de3a484f70af616a2957c4f70e920bcc1b186a507161b5c9428820a55b0e542d88182826304c400452ab83260572954c5a90e7a23c443a52a786ea06f494552a58cc61742951c51109814a8623d859125324a342e38409253f14441dd465f8ea2121c32f529d8b6216cc1d5529b8ea2197a94cc5650ace0eea94bc40908c5207e40f838aa52b0ac4339866709814a3623d928d0b8d4a4e25184a50cde152a948c209042617640e7527ba4f60e2a947c1a704254a361f984628d8b0f3400446c18d82173c362528b85d24a2633682b0a50f1db444052858ece2342941c8e70fe90aee1ae82baa503064c2ba806b02bd49fe473885c90fb1dac43e85a8a4fb0d0c423c55f0c4208bc20e87f910fe211a3fbc7f7115e23aa93dc81d11e323cc47852758f761e9e46e87a685770ccc176838b24ea0aea93cc8e7101149de1088015080d49d640488e7103d49ce28b86e6a4e304b442a87bd918a1ef2937c6050dd13476145834f034e346e68e8d1b075549b60ca92590b7e0eaa935c15705861f14405c8d3101549a633485d0a4cf17642e85265869e0a2c1d5410b832a042a0bec19102f9498e2b98736a4c306440ca8a92a40f481c3d3525f8bbe174292ec6710ba1496e0ca8519022149660ca8110a4af06441b9817ca4ab481c3f152538bba1742928c5db0ba11f963f2924f918a1e2a263c2492495131626384c50b5149364798814a4970cb410f47418e8a16243a052498e8a1d02923c7470ac60e2c0ab881f248b239c3e15243871622b44578822a483239c45448df918a237a91fc3f507ad48f611c806ca47719b42e8486391e6218a361c66d0d8548e6453884991e6212244ec8db113948de8f781b6a46b22142e652338bb61b0a918c7e70f5322943d4522f8b7216c406d80d70a912eae28f920c9753170c1d483a700d203425d2c7510e9e2eac5d285e9175148b69168c5f18d71bcc635522d8df21bb462e52038e9a480a915d215078948a64398830a44f002c0525225a3be1f82911c00524431d643de520f8ea21d3c90747638ec61faa90fc7eb079248763b18832a4371d5c1d6882d0791482e1d7920a8f1323743c4521983a2075c0d58deaa42f0eb40cd87510e9e181c30483e103a20f140db9215906221cc3f452138ba6181a908c3e1076d1d6e3ad8004986b1d443a785ed0bde30d2906c3af2419483e2f685ef19514836264920b87921254904c82d240f237442947538ea60012902c4c1184d1f7e3b187dea40719c4900c32d0e1147fe3a8874d23d947f621483ba89270ebc24951fb809647328fac7510e9a47d28e7c005239e06923cdc8db0f3547e60258147025547de439885891131734249888910af229442b51f5847618d28f9c4c1077147c61fa8606a3df17343f188dd110947b62138632a3d7075c0dc51e981c236128f3c035042147960a380eaa3c712ec34a51e1911217328efc8db0fa91dee46d877a8eb323143ac51dd805e034a8edc0c50016029a8ecc6a717e9326e3528c9aa3af1d3c3a682cd0d2d47560098008a3a71d6400251d181b60aca3afc5cd11161d763af875d0009473e3ea88db0ea547360a38062a397002c00451c98792471e41687570eab1d5400251c5910a470e46e882c910f221c2e651c189ce1af28dfc8dd0fc546f63a891bb84c2191a8dcc3ad1c0d46de0cd81baa36b11cc13f85ed0ca9) (ReplayFast.packedGroup 6 0x14962d883a9072a1c5429281848e2b1d443a7874317222e4c2f483ef0cae20e446988aa8a4b01e424682f1031a1d443a7874d0e8616c41d483950302045406c8a7707de20d441c883b0ede1d9c3b4886b0f2622ac46a80c10cae2a0c6608cbf19561fbc04b86d9092e1c5438d8c99196a15f42924a778ea2179c55385e90bde29dc5e54aa78bce1d443a78cbf0bda2f3c53bc8a900220022454c3a70746472c10847ef80f20bc40c687510e861e4c41080c107162a0c1b1809517e505d63a8874f0e9a1d0c61e8c3718762d7c60d84730a0217a40ba8bd704f6187432b88ab0ece20e41f787ef009e4b3c5538b5f1836170c1d483a70032007406a8a768fdf1d4461b8b5f183611cc3a78c3b0bd21d3461e817517ae18743a1827b0cae22a43b287f50fde4814722867917f20d0c1d1839d045e2bf60ce82d082eb1fbc3a88c370e9e30ec5af8c1b0bd248143a68c3d07460e74618867917f205d460e861b1c7a0b443a8874f034e183a0bac74f18764b3c55382ff031a2d7c60d85010ea230dc2398c271746013c035806915fa29dc14092f30f221e4c3ca87650ece1da43e187b3104621ec0ba81069747309c3a78c3b0e9a30f4618867917f24b3c55382ff0ea230dc5af8c1b0bd214042399205074e0e74123819d034e0fbc5d1883d04fe07a4665c76d0fe530c63a78c3b259e2a9c17f87ef0ea230dc5af8c1b0bd2140423992050e9a30f43a18e450db2186c46a8c1d0ed220ec1f78c27a59e2a9c5af8c1b003200749728a76984708140d547ef8ea230dc3a78c3b16be306c2f4850108e61d3461e87430b7e0ea41d186750fde2f5c13d861d0cae22ac3b388d118461b623f7c7ef0e9e1d343a88b5f0c0e173c34b85d90c1e19d490283a707460e7495981a70032091c976804f0ea230dc3a78c3b16be306c2f4850108e61d0c17f86d911a21d9c613818d0f262bf40328a770502030a613c04f0ea230dc3a78c3b16be306c2f485010e9a30f43a192ef25f6186c53b806918391fbe3a88c370e9a30f4902874f18762d7c60d85e91c7a186c60e861d17ae19d428085bf07520e8c3f7804f00d201ac53b8afd25f6308e17f8c228fdf1d4461b874f18762d7c60d85e91afe1d3461e92051c7a18745eb85bf0b720ea41d383a3073a091c0b08afd0fde308e0878aa68fdf06743a88c370e9e30ec5af8c1b0bd214043a182ff01ba1b645fc88d5034e1da45d187ef04fe00840f44b5f8b864b2400c85bf16be101c2f38751186e309c60e846f0e9a30f430d855f0e9e30ec3a183a3073a30c4027841d108221143b28769115223ac32b838304f609fc3928bd7174619d433c92e296bf48143a88c370e9a30f46138c1d0c36332c237855f259200643a78c3b0e860e9c1d183f516be38f42f58ba3042608442f281cf1862013c20e92e710821d9443b85a918464ba611c80709847170c1d483a701a6026404a8c229863309c60e92c90032170c1d483a701aa4bdc53b4b5f8ea230dc3a68c3d184e307430d92c9003248142d883a9074e0e8c1ce839500260f440c2926d1b5630c45af80ef154d309e1d88751186e4bc45d192c900321d3461e85bf07520e8c613861d25d22f5a613c74d187a1d3c61d8c270cee481496c8e44a5e34bc490292fd1c8a0ec496cc74f0e9a4b6297ec74f18761d3461e86770762309a973d2c900321d3c61d85bf07520e8c28292e6a5f71d3461e83450ac61d4461b84770502063c3a78c3b0e860ea436c88cf11a21d943b387c30f2621e40aa80bf0b5204540b68079255a2d7a978c751186e1d3461e861d17ae4bf496480190e9e30ec3a185bf0b720ea41d1839d0762309c33b84fd0ab64bec2f386d9119e1d9442e84b502262a9c06f92f0a5f74b2400c85c30b7e0e9c1d1840704224be600a85e525eb09840e752c9a40a1d3c61d8751186e1d3461e83a707464bd42f385eb17464b2467e82130c3a186c5eb8c1d034e0ec45fc869d0cf23402964c751186e1d3c61d92f50bd62e8c3a68c3d0e864be401e803b154e29dc0c684772592307430d92f7009e030c3cb876b1162194a97bc751186e1d3461e861b240a34c402b9300a5931d4461b874f18764bd42f58ba3007629dc01e8aa725f64be497b83b125fe4b245eb805526034b3457e52c98ea230dc3a78c3b0bd62e8c902874d074e0e7412392c9034e1a7297fc74d187a1d3c61d8c270cee48143a88c37074e0e746988d350c3a1a745eb81a7048d4bde3a88c3708ee1d3c61d8505031a1d3461e804f01861e443c987950eca1d9c3b487c30fea1ecc411887b020e05d457e806b17ae18741a1822a82eb1d3461e87430b620ea41ca8563068a16a40aa838b02ea04540c08b5ea5eb4bf497b92f4a5fb1d3c61d85bf07520e8c17f92fb25cd4bd63a78c3b184e13f43a68c3d0cee1d4461b92f50c36307430e8bd7240a1d0c1d3839d0db223443b3879325fa33e49728d0114ee0a0434e869525e6173c12381a70c114bf63a78c3b184e13f43a68c3d0cee1d0c36c88d50ed21fbc46887670f261d4461b92f50c36307430e8bd7240a0e9c1ce92f925e6091c202819d1c7e07a434e81a717454bce027806914ee063c97952f5a40a4bd297dc2fd05fe2e8c01e8aa6a5f309fc1408ba3007629da97bd2050ea230dc3a68c3d0762307430d92f599fa101471e52f388ee030a902c74f1876)) (q (ReplayFast.packedGroup 6 0x32243a18b7b259e2ab428286d911a21d9c4558a0d14ca29f45fcc28117b711dc32a4a0d941e1d445064b7b941e0afc3a8874d0e9e322c2df85b107520e540048bdb0c12173c2eb85d50d2e0a6496780d701b605d4556818109ce2dec64380ed0d4a36c25edc7570ea232243a68c8d17f218745ed8009141e0afc1ce83a70d161d3c2e185b907520e8c33380d70d2e057414c806f076e1014069820904be4a425dbc74f19160bf417c82f3176e2ffc0ba8c27162f0a6400442bf857e1d5c3a68c8d0e9e322c2df85b907460e7416892cf09822ffc5568c850cf247a215fc7570e9a32341ce8a0f0bce1d3c64587430b720ea41d1867301b64b3c1688aad17fe0ac428282ff06560afc0ae80dd162d29962e183a9074e0e8c0168a6504110afe33c833f057e202636c880911ce233a613c74f191616fc1d182ff155a00c492c4bf9941e2fe460ec405076d306e06d800897f34adc67e83a707460e741ca8dab24da2ab407e8d828d171d5c95b875119121d34646839d074e091c5ed8bf914fa1a2c9668b1697f30e9c2e183a901aa03440058009259a2c5c95b875119121d34646839d074e1d5c1238bdb0c3a34c46c1814701ae372a5e9c76d0f312e5e33385d0941f1d3c645875119122f4c5db85eb1afe283c00492cf155a369c5cb80fd001633e25cbc74d191a1d5c3a78c8b0ea232245e98bb70bd6283c0048bf91b8e0cac6258339259e2ab428282fd0e8616c41d48395030a2dec5cb835f0db20c5c92688cc97f31d5c3a78c8b0ea232245e98bb70bd6379c2d883a9072a045460d8df703aa33e40058bf898371d3c645875119122f4c5db85eb1b8e16c41d4839500222fe66d381811abe05945bd4bf5803633e2507c74f19161d446448bd3176e17ac3ab92b7141e0e741d382470b7216c41d4839501ae4b3c6bf815d1b8e369c0c08aad00de03f45bd8bf919f12f4e3ab92b7141e0e741d382470e9e322c3a88c890b620ea41d183950426082c0068bd318da17a45fa8dc7259e369c0c0804116f62fe606281651abd2fd63ab83a70746084c105800d17c7035c0044bd3a56e0e741d38757048e00242dc83a9007601bc5d1c0d702b9283e3ab92b70e9e322c3a68c8d0ea232241d383a317b6187471e85e90bd631b45db8213007629f43458b1700e24b323abca0f035608e43ab43c187822d3e8e285cc941f1d5c027819d0e9e322c3a68c8d0ea232243a18a0f18da140423985e9169e2f6c0d38bff0cf20cfc17c86d9119e0af63b2880905792d3e13d861d068608bc32b92410fe9283e5a7803b141d2d3e95b874f19161d346468751191216fc1d483a3169e19e45ff81a717a52d3e3ab804f033a1d3c645874d191a16fc1d483a3174629f45f18b1700ea158c1a281a717fe0be45fa80dd169d2fd60c5926a97c70ea43ab92b70e9a32343a88c890b7e0e8c0328bd397b6187467e81131b062ab407e8daa974702b4507d2e90eaf06743a78c8b0e9a32343a88c890b8616fc2dc83a9074e0e8c1ce87570bce17a42f58c6d176e2e8c53e8bd3031e283c0d38bff067e058458b8be3080e08442f291bc97c70be400c803d155a141406e8109058649e43d84bd78b8616fc1d383a3006a49da507c74f19161d4464487570bd231b42f58bb7174629f495b874d191a16e41d4839d17b618746988055141d2f4e3a78c8b0ea232243ab85e918da17ac5db8ba314fa4adc3a68c8d0b720ea41ce867917fe069c5ed868b141d2e8e2e183a9074e00ec06a4a0f82c22c5a506c74f14191d5e5d1874f0ea216e41d4839d02c22c5c3ab8a0d8ba618223abc75717fe2e8c95b874d191a1d4464485c307520e9c0d3820517b603543458a7c8eaf4adc3a78c8b0e9a323433c875723ae39123abd1d70ea232243a68c8d0c2e1d3c64582f9067e19e415a8ba3033a28345078743057a20243b288cf0db2140463685cd035a17f44428757105a1f8c3a78c8b0e9a323433c8ccd067e2e8c5068a0f0ea232242e183a9074e182430381d1040a07c41f080d51bf229f40db81b905024abc1e383f51c252e8e95b874d191a38f48eb8e3f0e26480c7214883910617325cbc74f19161d3464683a3073a19d433c82d117fd2e4e3e188e70f612e1e3b488ac969f044c5564b4187460e74535c67505a1299600880d28d170514110861d00aa01dc698452582ea03b438a82f10ea21d3c3a687430b720ea41ce85250cea1a2c5ca8b91172617a497786d915b223440b087671156195c13d8281168e0194532468b8a4a16c41d4839503024b64535868b154f035c542c32b056529c636c8a6d87de235441dc8af107529ae3a7874d106b199c34b452582ea03b407887150a4a1fbe1f083b88e3722ac3b3883907dd1c563a885b107520e54239847508d22e445418c99012e0612292c5bf0b72130417887510b8616c41d483a7072a149438a8185170e2e4424d827f05022d0453280d3005a002238ac5bf0b7213043a88715170e2e4424d827505022d3c532809100111c562df85b909821d443a785b107520e540c080d914ee0fbc41d876911aa1c5465f827505022fd404a8a848e2b16fc2dc84c1072a16c41d4818101b21d443a186d90dae1a7c38a8cab23aa13b238ac74d04ea09ec13f82810e2a19e4543809517ed1c561d1839d0e2a02545388a6d25ba29aa38ac3a3073a2f8c5e992dd172d) (ReplayFast.packedGroup 6 0x41240ac82107151da668080fd1b0902ee3a892cf157202ec04f80090e9a33043a78cbf0b720ea41ce83e3181e19e43b48d8501ba035c0ae8b308ed34b3c05d87511572027c00483e30e9e1d3434b87510b7e16c41d183950cc2199417484e91bf10f8e3a885b107520e5414c80d702ea06040768b90817702ec3a885dd0c8a114c6cf42a1854206ba116c75103cf177432341c388c2192a05dc09f0e9e1d4465f92cf15720bfc282818d0e9a33043a185bf0b72070c00c810700121edc3b588d70176179c36c86750cee327c0ecc0db098102ee3a78751197e4b3c55c82ff0a0a06340e18019020e1ecc3b388790f621d943fa87c30b620e541d480bb030a2e446a28d9b1b2e0e9c1d18da703b2082c9628d9283b31d3c3a88cbf259e2ae4282818d009e1d346608743033a08e45ef8343044e08b413c81d90eae2a0c5e582bf0076019c63f8b3107c6158c0aa816d0b51070e3a885b1072a0ea405d8185172235146cd8d97259e170c1d380d31c6a070c541824900fa174c90b40bb84ce1d445f981c300f21d3c3a88cbf259e2ae417f8505031a013c00c80c5020e2a0c3d982730ece1e4c05d41c3838608e410d41c399c2365c3a883a7074608246c981d51795027e3a892cf1572027c507874f0ea232fc17f85050e86170c2d883a9074e0e54069800f001a00bc0168185176a183c5c88da71abe383c0b881650d3e371c36b88cd0ede20543a6875119820cac6328339062d027e3a8874f03ce027c01a92130ea22a0c0f3809f006a31fc23a800d00320e9c1d1820b033a1d449678ab9031a013c3a68cc104722f7c1a18279044e030c3fa88e70f21027e0f38751074e0e8c04f812f042206fc0e18646825f1d443a79212813f079c097875115061d3c65f92cf15720bfc282818d0e9a33043a185b907520e8c1ce8bd70bce33f403c8011013e32642368dcb17e6026c5c8858b0ed20dfc13c8bdf2566303c33c80dd0db22cc4466815d0ede045461847698e9e1d4465f92cf15720bfc282818d009e1d0c1d18395017e1e4c3b4876706ca360a6e5c74f0ea232fc9678ab905fe14140c6804f0e860e8c1ca8273017e1e4c3b4876706c6360e46881750dae1a7c174409f99fa004403c81e717ae179c3a892cf15722a0c097874f197e0bfc282818d009e1d346608743013a027c5c88bf306d209cc3b480bf0176167c23880fd057e05ec1d887cd193e1dbc33b88cd0db11da63a78751197e0bfc282818d0e9a33043a183a30f261e543b3876911a2208c36c838b0cf20d0c60792b317bd33f63a892cf15722a0c0f382c30b862f5c2fe85b1074e0e8c40484630c8e10a40df807104720822404c7510c890b0e00387510e9e16c41d483a707460e540098015030a08445c885d71b96181c65586c501de326403e8d4483cf1d445418007259e2ae40c6804f1796006c13e82c3141a079c3b38793018602ec236807919321b146c141e784fa006c3a78751197e0bfc282818d0e86170c2df87b30fda23440838809080e179c0f386d703621a7c7074809800e1d442d883a9072a1b140098c9919b2061403e8b9085871d445418bcb04fa4b3c55c801b000e1d3c65f82ff0a0a0634027874d19821d0c2df85b90b620ea41ce83950016003c0068047030a2e4416180c30f261d9c3d988d1020e383c07780ed0d3e32ac0ba86d509ce19dc33c8c9f181e0ec424b829700de050c0ae42c38ea2170c67e412f8ea22a0c00392cf1572170c2d8812f058611c42368475057e326463f86c510122f2c00d8cdd00163332404c751000e1b1401a8bd71b0617f404f8646825f1d3c3a88cbf259e2ae417f8505031a1d0c1d383a304e609f413c8bf317962f7c0df812f021233743db800f0ed635ac46b82391c1e082c34f85e70dad0b0e3a88a830e9e32fc9678ab905fe1414027874d19820e9c1d191c50032007400d8c7f17962f5c2f391e9041204bc5ef8071058619dc1d88c9e85871d343a88cc1068606743a78cbf259e2ae417f8505009e1d0c36c88cf0eca1fd4113412f80320e8c1d3875100362f2c8f48209033a007463f8bd70bce1d3c65f82ff0a0a1d346608743025e4acc607867910120b0a8f4c7510b620ea41ca8011037e35040c28bf300f62e42097c74d0ea233042dc83a907460e741a2833f06722cc46078c6502ba4acc0978011037e2e446a0807b17e547160c68109018639163d988d30f2538d62e185bf074e0e8c10884071419383e3a885bf0b620e8c1ca84ed05d237e665580f102e9372e3a885c307520e9c1ea800f07a232640698c7f1506007403e8cd89b071d442e183a70752034c5418cfd8b6211b42388c99057e33362148462901b23cc4064c8b899632aa644c87f0f6d2dee2f68b7a990f0d140ab4bb78cf24b2a5dac751176a17a45db4bb58ea22ed463f4c85874e0e8c9474bf58bd62fd2636c5a918971ecc469887898771da43ca4c378b7e16c41d483a3072a4964005818498631f340bc4c2782122e4c0ab48c191ba2302532ce0f1c6a132472347578ea21d343ab8a6519812ffe06a8a82976f17bc5e54bb58bd62ed25bdc01f19f12ab63528caa94fb1d3c3a68cc30d4a32c2532c61f17c1283e04880930c951d5e3a88756941b1d443a7860f197e2ae45e58c7f0bde008467c47578c3618845ef42bf976e0afc33a8a0f0bce1d5c3a78c8b0ea2))) (q (q (ReplayFast.packedGroup 6 0x4b3c55c850501761d34660856303161d0c2df85b1082a211c2d480d9099e13a465541538316054a151c7510b7e16c41d483a3072a04540c08b910232046c632885d196905de098874d0ea233041a285630e9e32fc3a185bf0b7216c41d483a3072a19dc27e8177022a06045c8811b196a152c2a386eb091a1c84474876710be1f3425941778e9e1d4465f874d19820d142b185bf07520e8c0bb84fd03160bfc06f815382122e4c0a94131854604c43a883e3196a14fc05d82c30ea216fc2d883a907460e54004800b001e06142738b91195603bc0bb42c38a8648ba151c1310ea20f8c65a8543245e1d4409880bb07c632d429f82a314d60022151c751026204541618c9f16821d4409881150586327c151874f197e0e9c1ca839d074602ec9368ab905fe14142e183a9013e035454183e3196a14fc3a68cc1068a158c0c587430b7e16c407e801b02a62f2c3e18765119e2fcc2f386d90dae19e434f8c0f09d20a6c6fc4bf397ae0022161c74f0ea232fc1d38395073a0e8c9368ab90a0a1d3466083450ac6062c33b80df02a61f143b3885f09690a8e3a883a7072a0e741d180bb24da2ae42e183a9013e0354541813107c632d429f85bf0b6200245358b4100362f2c5eb82c30bfa139c1518cab01de2e425a0c7510b860e9c1d4809f01aa2a0c66a805707621a2a535c751074e0e541ce83a324da2ae42e183a9013e035454185bf0b6231fc506801d058633d42738c8b19d50f8e28e8131028a0f8c35cc0d702810f8e1958130854716c41ca83a9030a1d443a785bf186e004c0088ab909ce1af470741318176027c3a8874d0b620ea41ca8181172204c465a811b0b0234649678ab901da05d415180dd181e0f8c6eb82970e150f8e3a6875119821bdc14b8c6485471d3c3a88cbf05fe14143a68cc1068a158c0c5809f0e86170c1d483a702a61f0c3b287b110ee04242d48019016e2ffa098c7510b7e0ea41d1817702621d441ca85b101760ea40c08b910e9a16fc2dc80ef01da32ac0ba82a307c6327c24b854909d21ae438442a38ea204c41518c9f07c7037c6b7413182620f8a42ec2a302ed0f8e1f1800885471d441ca85b101760ea40c08b910e9a33043a78cbf0e8616fc2dc850505fe03bc0768cab02ea125c27485490d3e1bac1518679052e303a151c3450ac61c8497586d482631d441ca85b101760ea40c08b91023231943a885bf07520e8c1518175021e04c21f1c751072a16c41d48181172202ec0b2809f07c634340a38d4087c71d441d383a3073a0e540058013002249b455c8e3501de03b47078cab02ea175435c85d0826303b455c40bb8e9a1d4466083450ac61d3c65f874307460e7405d876511ca04c41f18615176e1c945358c0e87c7027c68a83e30ea2027c1ce83a70262091c5ef82251b250f8e3a8813101761d94472874d19820d142b1874f197e1d0c5db87251682303a098c3e301761d9442e874d0ea233042b1874f197e16fc1d483a302620ec464f867709fa12d43e6c0df02ef043c55c413181761d940bb83e302620afc04f85bf0b721f3433a84c101b63454423c75100ae2a0c01780088f9b1f3442348cd8a92103a423c09f0feb475c69a47cd8ea20afc04f85c307520e9c02b8a8301a2367c3b7c45b081904c63a6875119821d3c65f8c9f0cee13f4098885d0ac612d2098c75101be04c21f1c3b90ea235ac3b783e3181e0374098476f8ea21d3c65f8bb50c1e369a1f1c177033a02ec3b287f50ea2069c0f7820517be0f8c8eb85bf0b72130406d88a887c71d343a88cc1068a027c2e183a9074e0344541805504f2089a17cc751015a01545ef81a7259e011a0bbc75101761d9417c8c9f0f861dbc0bb875107520e8c2df81131572037460785c3074e027c06a8a8318fe28341f181a700aa2f7a3b7c7510b860e9c1d4809f01aa2a0c3a68cc10ac6062c64380570d160ec463f87510b860e9c1d4809f01aa2a0c2df83a30226337400e8ab885f31d4442e874d1982158c3a78cbf0cee13f425a87510b7e0ea41d180df05f10f8e3a885c3074e0ea404f80d5150616fc1d18cd5003a0be60898ab882ef1d442e183a70752027c06a8a8301761d94420874d1982158c1d882bf00ae11c420c40bb8e9a1d4466083450316027c3a78cbf0b860ea41d387b1119e02ec60792cf1572141417f8107020a006406f80d5193e2a0c00d801d179631fc0bb819d034e2f7c02a827907620afc238884682ef1d0c1d383a3073a0b4410986750bce1b6205dc74f0ea232fc3d880bb02634b3c55c40bb85f2062c28280dd0209027e3a6875119821d3c65f804f259e2ae40c6850505fe0f8c60780bb119a02ec3a88bf31722027c9678ab9031a16e41d4839d02ba04540988dc700123194471813306be1dbc65a87cd0b0205da6e3c74d0ea233043a78cbf07c6303c33c833f013e1d0c098800918ca04cc65a85570dee1c82556c18d0ac6037464340bb8ea24b3c55c8bf3172203bc65580bb013e16fc2d88ce1183613a21f1c751013e4b3c55c80bb19c2002406d829907c62ab40ba4d8398361302680cdc70d96374a67ed2d71b0933863a785e305ce19b435f4c27831a309a556c74f0ea232fc2df85b11b6213a45564c998e9e1d349704c318716041c41087b391a61eca5f9c09f0012283e2d883a9072a035c0c048cd9662158c06e8c871726) (ReplayFast.packedGroup 6 0x485c6a844158ba61912049c74d193a024c01c8a87075216fc2d883a3072a04440c28abb172a01f466c801b17a22f5c2fe88088127027c235874d00722a1c140818f0e9e330c3a183a90b620e5400c8035030a2f445ca85eb00fa195406088b1012321fc3cb40398752170c1d391dc805f1d343a78cc3013e1d0c33a80390bce10549678abb05fe141436c88d111a622ac048802f17f22a1a017c7510e9e0ea42e183a701a600bc016860e81231f34027874d0e9e330c33a8415259e2aec17f80390bce1d0c28286d911a2234c4558793031a027c03c8837150e02440498bf7193a09d42358654906f0a0423b80be8f9b027c3a684150f9a2a1c14087430e9e330c33a92cf15760bfc01c85e70a0a1b6446888d311562f6a3e6c3a90b860e9c06a800b01a1105601c8415080a1f3241ac0ef0feb13b465847cd8e9a1f349678aba8f9b10543a7874d1906006433a8cc3013e1d0c17f87d2882b00e420a87c38bae2e5a20ac74d0e9e0ea41d185bf02262aec01c85b11932139c3338697099e105458b8c3c899f1d3c2ea86bc80730ea4267839d0b721f2401c46d38aaa1062267c6750e9a1d3c661809f0e864b3c55d82ff099e006436984cf001e1d343a78cc3013e16fc2d8803519322f4427385eb0f85133e3a692cf15761d3c661809f0752170c2df83a7099e320c5eb840717a2004c5fa80d3150d1b565fa8bd08da71f4c64144cf8e9a4b3c55d874f19860bfc33a809f0e8617a43e98d7f098b03f46d340398e9a1f3460886750e9e330c04f8743075216fc1d180391906131400c87d305fe043c55d44c5813e1d343a78cc30bd20ea42e185bf074e0e8c0898cf91576008400e8bd1150e321406a80750852389201cc74d166a170c2df803907c6101a01cc74d0e9e330c01c82fd05fe2f4401e8aba80730fdc00c8c990cea1d343a78cc3013e1d0c2df85b100722aec28284c50bd62f4401d8a87050211dc36986d50d3e139465884cf191a0ec465080df1afa1fd46bc44cf8316158402b80c30f321e5441488af11021ed42d484cf020d1b4e04f847705021d343a78cc30a0a062c46888d711a621fc3c987b70186042402b80df191a0ec465044c58e9a1d3c6618039157614141fb80191932062c33a809f0e8616fc2d88d7f1c661b6406f88d111ae3284469887f076221e43db8c8d020e11bc2b084c509ce32c201cc3f7003232640c586750e9a1d3c661809f0e8600e401e8a8717a20a0423b85eb1c66382c3fa8e410da61984468869511a60ec43c98c8d00ae030a3fac74d0b7e16c434f84c909ca32c23e9c4730bd2140453847cd8e9e1d3415a88348f932f8c0ae47c39c1638cc6d384cb19611db636084148ed719843b4c5d50ba11d9e2fe85d08e2b2dec64142bf8ac6321c38a872482ef1d443a68177057d1d9604f874d0c3a015459a475787ee0eda20ac74d14fa1054658471591da1a2e43f87c88a4b1d443a785d70c1110560788db087c7199c929413182622cbc587812515b104c60988b730236317a17cc45308190b0e3b687d28547490c32b415387ee010a098c11f02322e3a05dc5dd0c89027e3a885b907520e7404f80bb02c22cc205dc09f0ea2170c1d483a707460e741ca80bb02a603549368a83157204c415f805719aa03f468841778c721d5c69841318e9e1d4465f83a7072a0e741d1815324da2ae42e183a9013e0354541874d198204c40bb86770cf2327c60783b118fe283400e8cd500aa4b745ef417782621d441d38395073a0e8c05d815324da1da455c41318b86027c09885b9087a18543a78751197e0e9c1ca839d074602ec0a9926d15720bfc28283a901aa2a0c3a68cc1068a158c0c587430b7e16c433a8c990e4a23943b28877119e1b5434f84e9195613342678d2b19ea02dc2d44153826202ec3a6875119820d142b1809f0e9e32fc3a185c30b7e16e42d883a3072a00640bb8c9f259e2ae428282ff02a619d4151868b076210f463f86150976149439292ef11ca2ed43b288cf0daa1a7c27482e9195600340e084cd09a20f7470442a382a6062c3a687511982158c1a2801902ee327c15182c302aa027c1d3839d00b62f7c17c91d7048d0be620992b682a7062c3a687511982158c1a2801902ee327c15182c302aa16fc2dc84c101b6054c15f8847076d054e3a687511982158c1a2801902ee327c15192cf15721d3c65f850505fe054c2df85b90982037460783a3073a036c168818b0586055404f85c307520e9c1d882f91506472c06842c38ea200640bb8c9f259e2ae43a68cc10ac60d14151874f197e141417f815301ba303c09880bb013e1d0c2e185bf0b7216c41d483950f861f243b2876b106e23b416186750982036c1f1868b076210f463f86150a4a1c8c14b8c650dee32d424b8cab01de2e4438a818514ee0fba1f1c751003205dc64f85bf0b720b0c33a84c101b6027c20983b707c6211c20992b71a610f8e3a8874d198200640bb8c9f054616fc2dc867508260edc26080db0262027c3898dc3108e34f419585410e150b0e3e4876b11da1f0c3b288cf10ee1d4400c8177193e4b3c55c874d1982158c1a282a30e9e32fc28282ff02a603746078131013e1d0c2e185b9074e0e7436c86d50e4a185421e82bf0eae091c0d38bb50fea027c0988751003205dc64f82a30b72170c30a843d057e370c34f874f197e)) (q (ReplayFast.packedGroup 6 0x3f467541719aea35e40a8d21d0371044e3a683a9074600ac2df800b02222aec04980330e9e30f43b6874f0b7e16c427384ed0ce6175435f402f82a2024c017874d0e9e330c1d485bf07460f346c2840502262aec0ec8ca10cf6304414c8a0f187a35ac0768b9482a3001c049874d075216fc1d183cd080a044c55d81d91942037c0a88b34812700ac03c874d0e9e330c04f83a90b8616fc2dc839d02e605c465084fd098a17a42f58c8317a2101c01a803b007a00640498009150e2aec0c7847701820bfc3ca88af0f6a042406f8ba3166913166bf874d02e232840178e3f02e600ac2e185bf095a38cc1dc80db093f0024005840682e300ac3a6849f03b235fc004800b259e05c467c41d9805e16fc2dc81d8893f05cc0158079005e1d343a78cc3013e170c2df85b90bd217ac6418bd1080e0ec401a803b0032024c6468009150e11bc0c780c10f3220a444084c10936127c6588cbb0aaa13da0b9c02b002600240b983cd805e16fc2dc80db23e505de12f821e82e71d343a78cc3013e05cc2f58bd107ee00bc1d485bf0b720e741e680db01ae4b3c260817702ba2aec65080df16690f368ea802a82e70fdc67c874d075216fc1d18d7f022605c62628aba80671d443a785d723e100ae019817107ea05c401580330e9a1d3c661809f074e0e8c0b985eb17a20fdc109417180561d343a78cc3013e320c2f4817102e700bc71f8de70e9a0e8c1ce83cc82e31d3c01987510bae181a03bc2fd03d100ae019802b005e1d341d485c30b7e16e41d38077150e034c1fb8d83077101de019807707ee0ea403b80ad005616fc1d1810f008101de019874d075216fc1d18113157605c40278173190601dc66e801b17a20fd40bbc02f0e9a1d3c66183a7074633f4670821080ef1d34027817319060ea41d185bf02262aec056803300561d3c661809f02a20fd403b86d482e71d341d483a30b7e044c55d874f198605cc04f41718e9a0ea41d185bf02262aec0ce8033013e16e41ce81610dae2cd406f80dd194230440b8805500ae2f8464681a707622f44292871482e31d343a78cc3013e0e8c1ca8cd502e6006c6418bd1076234740bb4033805600bc3a683a90b8616fc2dc83a707460e7401980d3150e05c4089816115762cd436b80df1b06328236bcd1119ba02bc6a041718e9a0ea42d8839502e206145ca41bf885201ba0b8c74d02e2013c2e183a7075200cc0698a870e9e330c04f85bf0746044c55d81731906101c0df801b17a217f403b8d411af201ec03e9217237a35d20dfc0330e9a170c1d383a901a62a1c0b885bf013e1d3c661804f0746044c55d81731906101c3a88cd919ba01ec03e807717ee3274321860882e7141423b8281031e17a400e80c307de1e64414883c82e300ac0a8c3a90b720e743e4403380561d343a78cc3013e0ea42df85b90b620e741ca8019006617a42f58c8317a2024c01e803b15762a1c0c682ff0a0a11dc0df80c3238a1e5c3cc879510fe20a4457882511021ed40838185172a03bc65884e702a201dc95d815c80ef00bc3a683a3073a2cd406f80dd194230441d882d1034e01da0a8c74d0b620e541d48185172a1d0c2dc839d1a1a05840b88173166a0e2c0a885a8837f1d3404f874f198600cc2f48c830bd62f4401d8a87007a2aec0498019075216e41ce804f037e1b5c0b08b3500aa03745f081a718211b5e027809f08ee1d343a78cc31576141417f818d005e1d0c08487b710fe22c432992cd166a1d9402b8be1191a069c1d88c11194219ec6c241bf809e027c3a6874f198600cc2f48c830bd62f4401e8abb0bce0e9c1d1820b037e00bc3a6874f1986338467e41bf805e1d341d485b907460e740b082d1166a03746084033806610140198093013e1d343a183a90b8616c41d381bf0caa11dc235846f150e32746468ccd01a106fe019802f1c7e024c00c874d0e9e330c1d1839d115a22cc45788290fe606fc55d803d17a20bf40f4819d079b35fc16882b9182106fe3da88d51992382c3a6874f19861d0c2df85b105fe141436b83cd020d024e04f874d04fe0a045e8803b150d00ce3a68c8300320ea42d88395030a2e549678abb00661f346d340338e9a4b3c55d8c8300321d443a7860f040a024c3a6874f19860bfc017809f0e860e8c1ce82d1182200cc3e940938e9a4b3c55d85b1072a0ea40c28b95190600643e68d9280671d342d88395075206145ca82b90f9a35aa015c74d0e9e330c04f8743075216fc2d883950066320c23985e90a02024c00c800f030a2e540df8e0b1b4e1f3455d802b00622a1c5e8828105fa195445688af11aa0f3436b47cd8e9a1d3c6618501013e17a423987430b7e16c417f80ef196213b434f8a6d0dad0f3634f84d10fe9024e04f874d0e9e330c0198c830bd206fc0498e24837f00cc09740938e9a170c1d383a901a62a1c04f874f198600cc64185e91abe33e405783b7085234b2019c7510e9a170c2df85b100722a1c049843f079a118c01984070ba606fc323403381260f3404f874d00722a1c23b8281031e1d3c6618743075216fc2d88395003200d4019818517a22aec5ca85eb05fa141432a88ad115e23543da86d7020e1a7c41a41bf849200e43a8874f0b8616fc1d383a3080e18240df82090f9a2024423921719d202bc690484799d602bc6924809847210a403847cd9aaa) (q (ReplayFast.packedGroup 6 0x20f2463c8a5118d20f66fb8def107a13446cb483d8d3e16fc2d884ed107923460cc81a4907b127c3a788d1107a1a8c6cb8165170900e63a8864b033600e455848e1914a2382558ce0b075a2174721843f156229a444288dd105a0f242688da69563170c24f80790b6247fc2314a69915238f201cc3a9093e01e410f832b255a027c06d869f07460e5455882e900721fd4455c6a7115500e624f80790e9e002401c8a690d421a945af4a6994d206cc5ae807b14e929a659f807b14d12ac62d8869f0b7e13b434f874f07460e5446882e9107a06cc3518bc0813f177404f4a858a3e2e0a04fc5df013d28363a78c951922307c50686a31c8d29de03f808714c120263a8874f101120f63a8874f107929ce3a78ab117491e5e70d87971ca120d641a8dfc94db06dc30891ee941b1d443a68c8f192618745ee409f8bb6027c70b8a0d013e16fc2d884e514da21742e785b90b620e8c1ca82e914e6190c7168411245e2a142a44a739b62127c03c85b107520e540c2821f16960cac0b28dd294db21747288e390b7e16c4272849f00f21d441d485c30b72092410d821f0c960cac2318549255a374c207851f17522e0c03d8a7e906b37bc2648df28fe71d3c3f98b90813f29b432185d310ba20d42df85b109ca0e8c1ca82e914ee47d42e78a73043a0ab40d3809e94e71d443a685b90b620cac10a8549082229cc5ea8c2b185e30a430e8b7b1c9529ce2d885b90a9223945cf8b7b194d29b63a883a3072a192c21f82e90752127c03c821f06560e9c2e18835043608e4068924b23ae47d42df85b109ca1c541d4849f00f24ab42df85b109ca1d3c3a68b9b02ea29cc3508a6d14ca30e470d87131c252e6e4728a83161e2e5616c8da31756363a541cdef05b2366a539ca7300f62d6241ac5b10b720e8c1ca8b950c862e6c10e832d0656152420882e90b620e9c1d185d3041616fc2728a771c4a1d3c4688a83106a2e7e2d885b90a921d3c47286a316f6328a5cdc3a707460e545ca85d30416190c2df85b109ca085496082e9013d1e5e2648e3a813f173c15980d7245e104404f87971c61027e4728b7b0f6e29b4353809f1c1523966ff82d91b691fce3a788e5241e1fca5cad24b043e0cac10d85b1093e01e43a885c30c96118c2d885b90a92103c1ce9281093e01e45d483a7073a47fc0df8246893f177c24f4b93875a0f125c8c8e518ea17ac5d847d5834a173496a87d4893f177424f4b7b9c46147c6e1409f8e9e027c65c85eb178d2d062dc85b10a9603642a247978f2e1e2c3a681750f2e1bc46194b318ea21d3404f8cb30de2316224fc49f10bb173c3a69200893f21742ed849e9577085431a48a98c2217323e9c3ad243e46da3e4c3ad245646da3dbc74d0fa61e2c62b86ef18a9127e1d18395093e0ba450780d71576173c3a8874f0e9a099c325821f087e116c14e869714fa381c7188dc31756388a24fc2671576087c19585b10b7e13943a885d30c96127c21f845b2372381c2d885b90a9238c43db87c91c591ede454874f0f6e37dc6f98dbb11ca147c65185eb17792c3e6f98bab1b752aee2e780db15762c3c2544b179ba634e458b804b24452cbe0a38af8962f374c69c91f91b112c3e3a885b90b62099c325821f08b60cac2a547b783360f2441688dd110a38943fa87b70df217323dbce250fea066c2e6874d0dda1edc5e2485d8bb621723e9c74d0fa6314a42ecd5107460e542e98d5f05d2066c42e4ad985d20aca55dc5bf0b6213b255cc3ad03364af2558c5eb188529c65068a711c2d28365368a0c950f1d3c04f8caf0bd231da541c7510e9e32a43518c2a94fb16fc2dc84c107520e8c08785b109ca385c71c8d891b62393425684cb16fe30940768ab094ef29b4538ce09099a366a536c4c909a2368a472c75111c929ae3fa87510e9e1e643788ba518c217bc62047998ea21d3c3a68798941b38e42658db091cb2efc9078c728feb1d3c04f8bb50fea17b464048d591ba214c24a48d18e9e027c65785eb178522b61d691c880571bd437d802a91571d443a788ab186a305c2f58c1891571d443a78b9f174217a45cd485d9aaa0eb46b187510e9e16fc2d88d4509da0b642688c2d185617ac2f48150908f47bc0dc483d985620d65ce85eb185920265dc8bbb0bd22eba3fac74f176a2f3a38ac74f0e2a1fd435186a117c91fd63a7871502ea1a945f847f38bd22f023e9cca50de2329a3e6c88d0b991f262e784c3099212a471147b79c4a07748e58cf28f3332f45e485ef18f9127e2e185bf093d1e5e3a6817518261bbc60a478b8dfa1bdc0154759833648da047c165011e00143ac878a8f2b062c06f82fb02111db600e827900aa4712343c6870ba11d961aa81608e870a34068471597ce47645f74111828612a42cb8184806300c408846d789160a5406946d586b21cd2349c479252d195624085670b8d14963a5865489fb122406844f78d2615bc39944cf8e9a0c3434786e482c3064c0b044c581b612a21e6c3450e450a66334876883b316ac2d7843c82e7142c2ca847b0b8d05c60c5834100aa055a089c0052442049a049c2ff0a0a16a46258104805f143c087402b805e00243a683a9074600ac2df800b02222aec00880930066293c52887510e9e0e5408982d305d2175433686090c0e133c0e883e1098605c40b981511b2e03f467441739b36) (ReplayFast.packedGroup 6 0x23143bf450791ba141a43cc8dd11211dce46e877290ef236c45a487591b6223a309c89b0c2521a644c86128b9b222c2e645a9910216a242ec87b0b51216643c85a8904b21dc2d4482390ea16a2283c8690a0d0e2e412838a8ec3208c1c540058ec2001241ec75100721912248c3af092112561d7849482f306240bc40c1831e03020dcc19b037106d60cd81b4836f066c0db43c9875a0f220bdc18902f51a4e2c8869289ef1d3427b48378e9e49ca36ac74d0da91d0e0cb874289fb065c27e402f832a00ba41ac18f106d20c63a592d0905b066495c482786124aca410c74d24c503560cb80d4819f065c06740cd832e0332069c19701a503460cb80d082b7064c0ad4159832605620afc19302bd06160c88184830306440c0481d8e9646d2086c1950219043e0ca810e8e6f1d3439b46e98e9e1ba2373c74f0dcd1b963a786e48dc71d3c37146e18e9e1b820bfc19102fd060e0c881828e6b1d3439a47338e9a1cca398c74d0e611cbe3a6872e8daf065c36b422d845a00aa404c35525011ff62ef91bc8fe70e2c41087ed91a61fb23f5c38b0b524a1c41347e3903a0e2a3eac38b1052209a3e9c5dd08c2004c1ef47bb818a01c23dbc19b23d51e5e47987fc8b8710a412345bfa3861f5a0aec15d043d123e18a822104390ea6096882d11ba1eea1cec32b043d06ee2088139015505d6120821c82bb0cac2a441118662087a04fc5ed174900ae01c87510b8616c4322864704ce118c0ae802b013e0ea41ca866b01b214fc1958110813f00ac01c874f0b7e16c40ba402b80721d443238267237a00ac0ae85c30c8a16c4231843f07520e54901832b01ae37fc04f86730a7e044204fcdef075a16fc2d884e51be620d41e487b7105a147446a402b80721d44323819b02ba19142d88249087e1d3c2df92030656035c10e8221005618242e8921703a2199c3398e171c36384c704809f09ca06dc3f487eb0fc621cc40d88dd10b2223446587d703760aac169839d115229948fa81a11bc10e763a687b70d5a1474247867b0cee30320ddc1d104420ad40d3819f1bc100ae01c87510c8e05741959203033609248de874f0e9a1f543338673013e0e7470b8e0b1c36384c365879705a606ec3f5881b111a232c2e686ab00561bb463347979c2e16fc2d884e50e9e29c45418c2c873b00e43a88645087e191c12485c30b62099c23192030faa19cc04f819b073a0b4c3e991b70f2e1fac40d91ff111a22a4532439d82ba0cac06b8039237a1d44322843f0c8e09242d8826724061f54339809f0cce066c1d48395030a29c40a183c90d2620b495b88dd110a0e745348e42873b066c04f8a71079220c443987e9036e16fc2d884e5241e0e7453e43c5a38e0f123c6c8730f1905760ae86730fab00e42e847c983321f5224fc4d107910e760cd83c50f9220b447282d911ba36ac44288a882bb00e43a785bf0b6205740bac66d2381057601c87510c8a191c133920307524ab4124843f237a05d42df85b109ca16e42a48a7102ba38e47288db11ba6059454241759aaa35246ae8d671756358a0aeca7107460e5417485bf0b62139c0ba815d161e37fa0bacdbf1b362a0c0b28b5882bb1f4c5ca88e4813f0eb41d78e08811f0aa42e84039813e036c01c849f00f2173c3a8874d0b7e16e42d883a707460e542e985df0bb61774105821105d213b48eb82af056612a400481a7062a147401680350c6a0edc349864b10ba0cac124854b0852023c0ba815d1bee2b6470541759bfa385c0cd83ad162d05762d885bf09da01e41d48395030a0e8c174874f02ba05d45438a830d4a0efc640415d873a0ea42dc815d0e9e1fcc53a86cb0d4233f46e78b2f1a691fce35186a7170a01f4540408f8b6216fc27683a3072a0ba450687f31bfa385c6e98db103360eb4026808e8fe71d3c3f98c9b02e91fce35086a7184100e62ef8038834b003400440398072174c0d28df70bb637f42ee864310ba20f43f941a5813e480c24f80790072176c0d28e510bba385c2e98e410336190c12485cf0e9e1d341d480db107a1fd44048e2d081a1c549568a6d044208545d482b3056229ac16982b503761fac3f1881b11ba22343eb8ab1115629cc2f586f117652ac61d685ed156129b61d692031ca2066c3a8874d0c6a48645368e4694eb2d7403e8a74834b027c901819b007217742e982490b9e036c59f8e0b1c860eb456c821d05660ac411082d3056a06ec3f587e31036237444687d714d247d40d28de695b3480c72183ad033609243a8874d042a18d4534888511ba1f8c0dd82d91b4d20f604f80db0bb6173c1d1839515b220f259fc09f01b60e542ed85cf07462cfc56cc32b15b12cfe90180390bba176c321883d0fe529ee36586ac91572ddc03e8a7a90131d4440488ab0bde17ac63748ab8ea21d3c64b85ed18e11fce3fa85bf0b620e8c1ca84ed05d222ac3f9483d813e036c2ee85db0b9e16fc2dc85b109da12a4252854b0762103201cc5dd007220f42ed8dfc907b00e43a885bf0b62176c32584ed10792ac60cf85cd1bd618448fa8e46907b385c1d6843f013e480c72880db093e066c03c85cf0b6212a434992b72422391c1e28611169d00e62ee80388e2b14fc208403980721a7c1d1839505d21a7c2df85b109da1c5201cc5d30bba1a7c10f849f00f20ea41d1839506564ab401c8dbb05d2))))) (q (q (q (ReplayFast.packedGroup 6 0x22ea5a1c8b5092500ce64a8032966f10fc5c94ae588523072567c58d06da4aa2547cacf01da2a3a55fc8f10e7d2a7658a8b7902323122423cabf168a047c5a14751892e151a3a6c0c5008116e630d8ae48b63066c42341c383ba06da0a8c19b09a20b640a84039966e2e740778a9c806700e41338032807300ac0198751038500ce01c92df00650e5662e8119165900ce2dc92030b6215147188d590066389c01c874d072a06146cf8c450656370c5bd8165171a1c4c5cb8e28988b16e490185b10a8a38c43a68c451b862dec0b28b8f171a1bc45b54c4581ae050a5e6c32b04392f1600a81cc936f26dc6414bad8492086a4eac6cb13a92dce0b2804d025a49d407c4b4181ae0cac0a14b3180164aea55dc53f081d29ae5b48b5701e22a5244ec6ef16e51ff6214840c87831a841e047f5802a0f723a7c23903550e8e1b6873e845b1a7c39e412f8cde174204fc89d0c5100ce3a8874d045a326401983e1025e38949018e310c6a08541d187f50e9e29ac378809e82a7003c0a9479983ae06da3a7c3e10e9e1d343cc85ed0bd22f321d3c1ef035504be01983e1025d00ce1d380330055127615c81a2874f0e9c64c8e24874f127401c923a874747d41d383a316611276901849d25a60884116824923ea1ff46f68dff141f075c0d09225036d20f63b188968f170b4c362c2b5055d127624e802b0f161b1441e478b845a1d443a68abb19321bac5a091f50056179c1d383a302ea4b345078c450f162cc63fe820a8f171d443a7874d16621e2c3778c6318ce17ac5d64b318e9a2cc462385eb178a1bc45d34c478e9e1d3465b86f118b531161f18c45027e04c46808dce988b1d3c65c878b18d1127611687510e9a127431a8215188912763758c99045a00e43a8874d0b7216c42e88635042a311c2a2849d077131163c5874d1889311e3a68c3f18f61bc463c4c45988e1bbc6224c99992a00aa63ecc7d0ca5325e53983c8965f2cbc20846a98d961aa264ac0390ea2114c3224c93a4522e4a648c04d0eb9323e00783dc991b090410d4c8ba5b6209261cc3af1871237602488dc915701244554c87834232163eb91bf0371320e91a8c8190f217da63fc779106531f65c388f898ef07bc6384c73885e1032638c00d039531be18386e698cb063c42e885918761ecc0608385021131862b2854a98bf00540e74c5786f2060a62ac66f0a8203642534c4b8d9617ca621c28701a931068fb8494987b369c6d283aa987313345384c378a1e496261ac4cd092130ce16c81b8985f174c2e84c2d8a8203645d94c2b830202aa612c34f05060eaa610c5dd07b5307e38787090ad22f3a60ccd2b1a520eaa60bc6cb0bed206640d8818982b1b2c3404c1197ce0a4c1db8c0f89064a6a606c515021d2ffe46387e697f3193c2fa4ba3899a2e8a5fbc4c9078d2fd623e83da97e749ec39f4bf1861208425f7c2cd055d2f9e32f8293051e06aa5f2c295014d2f861018bdf859e06b25eec4850e852f6e00a80131f392f5e2eb83da97ab10141dc444f889e2e7a5e8c70f0e0e0d3439b4bcf86a61cda5e5c3070dc92f2606d82b0978f128426188da978712ec1dc4bc187ea0eda5dfc3110dc92ef61f7883b10b92eee28584ec977314ac29985c6913b22744414bb7a3be2e525dac4bb07752ece33784a897630f841d94bafa4520f1a5d4c4ad09212e9600a8b5c97470b6407c4ba187ee0ee25cfc3f107b52e6e2eb83f507b52e560ea81a0972312ac42b8490970b11e41db4b5d8bae2d725bbc2d9236d232644c88c896bf212c42e4b5d87ea0f725a7c4ab07752cfe1dc83b70a1215b42e34b2f8a3a125258bc3e109560ee2587c1d50eb129a61f08a6907712b6644f873e95630f9c1e34a87856a2a163658682950722642e64a81876e0eec1f08a7d895629d61e38a73a4121242538c0fd01ee1ea43ad4a6d8e2218a2534c4ab0921299616781ed0359283624280d291e715dc1ac816091cf10dc1dd48e586ee061246ec0af00c1236e1dc83e1078d235615a869891a71324266905a918b11f4149929a9173077c0d048b5a3ee1f72457c3570e6d22ae05791d30efe0182454c8c10d5922965c38652913f21f447d489b81ae0ac244cd1f7092122461fb800f0081223e3298b8710b91db623a876c8127063404942bf83160afa446c303254d222e0c592468f2b13fc3ca4031861e00c21e6c747079922163a48bb690ff062c64348738e9e4ad2426c30924c920a63a7926e8db31d2436c4155831605520abc18b02ad1cf63a2873c8e7f1d1439f47398e8a1ce239dc7450e7502f60c780bc8e3f1d1c38f41a1833206821e1c3ad07850f1e1d683c6834706640d1419f8332067a061c18f018502fe0c780be8caf1d2c32b4109831a0422082c18d0209040e0c68102820f063408347218e8e1c82392c7470e491c763a3871c8e471d1c39146538e96194a403c829100d1fee41487fa8f9720a43e5481b90fe21323e8c87f0fa1001640d80048f5b206c3d647a390361e8a3c2c81b0f091de640d87788f8321cc3e047ab90e61eaa3d0c8730f411e0e43987828eef21cc3bb4869915e21a2425c8af109521164578844900722bc401486591a6219242fc8d310bd20e646988389023234c408484191ce210240bc8e7102d21ae479886a9103229445c47bf914a1efa3cfc8a50f3d21ee462889e8eff) (ReplayFast.packedGroup 6 0x38b63d988149c530d143904e278b8216cc2f185e509d9334e0cb819503a2006c0238cd29c4b19c418e87089c470c2418081cc9c37080470bc3ab138f08dc4e347518aca163c3a84e138a3e1252707c13b0ad60582705c3fb001e0f6a704c03f008a12243a14e079eda05947ff4a5594c203b452a4dff850211dc29244ef85fe14140838e45018113ae27785ad09d537f628584e49bf301ec1b4817a9bef0c0c14281bd04210dde06d867306ee495c15943778ce6036c1bb8d1f0306164c2544df38a3e124a6f7c429076d37b616583aa993f13a43398c9e89ef0d4c27b4deb8796366c1db856d07712fd632f8bf52535379e2f1926893971434370498f8ee2009a496c4cb092124a624480d2924315dc955491b848a01c248ac3010055244611c821c921b15a439a48c58bbe2312483c90d131e2614483490d92222434043891a922301ec4c289ca920724a4486891112062454498892d124209d40c583450bd24aba6f0c7350d35374e1188dd29baf09741d54dd3846e17640f8821503920dbc0d683010755363e11c8d8e9b9f11f4320821b046208ec94d4d8f9b1e086a502c5731409372e33092509b8f1bc437e8a3c9b87145c28983b893cb28c435289e49b7f1c2c6ddc70f0cc61cda502cc99140a1cd26dac86b0a4536c66b6840c9b5719143268da785124a6a6d1c58f0b8e367e28585090771366e0b98595077214242e34d97881a10441ed83df1a7b163c69e4d93847618ea4c2c07f00fa26126c7c265043a35f611c874f1ade35f40d74d8999161c826c2c6590c6935fe10e821b035606bc6b983471afd35f61a38d7c9b07087410d8d7f86e235f614283aa9af315d40b04d758ae205826b9c1af061206aa5a2cb45150935c610081ac9adf08e43a78309035d35b61db845b188e103a66cc01519b129160f78a449ad700442ef826b039d292e36589e0948b06ac1a781ac945b00541ef4a09846e0872502c34d0439271e4df81ae938709846ae49bf868e0872310c621140a26fc30e8a088c43188430f861b138d18864e186211489170e21385c293c3278451686a71495317e2f28c5e9acf03f40144d638d9633742fb4d2b84be00442ef8d2b02ed357e1ab83aa9abb087c1a4821a9ab30954147821a9aab098410d4d51863e353609d8d4986aa08726a2c6d7052a0344646929b0bbe35123f9c1990336006c17d87f303c135160fd8c709a83177c3264d3d8a16195269ccc6f0d66174269ac321043934c64ce86f1134134b6120817500e60d2c09a92aa9a43179400a8d209a57072c10d836f1a4b0c0c67a4d2183960c0c10f836f19fb33f410f4d1f86ee34762cb81849a3309842ef8d1919aa346e1b981849a3316643264d1584ba087a67ec21b19eb0a2c1a483aa99b7177c0e54cd789261e8e3d1885a92af08c410d493b802233d249bc3cb08c523fe2e085b3032e06440c981950332066c66d800701ae036c47f8db91ae6376c6ca923d1a3e051c49b895701fa03bc0b28ce712de353402084e70796029247fc3a1032e06440c9839b074a0e4c0ca819919fa335c68888ff1ae236dc6a58ce502ca01044ab893b028e037c68d8993076201ba688cd911a02337a66bccfd032e064c0cc8d111b2236346b48d43247a335c6894d1199fa06440ca819911fe35c46db8d111a9534060cb8195001a340267ccd69028e363266dcd0d1a2a064c0cb923d19b6002247fc193032e48f40ca8cfd1a0223fa66dc191032606540cd8cdb1b7235cc68f8147126e255c6ca80fd02ca339c0058d4c99b7065c0c98011001a23fc6a18d691b1a344c66f8cd7828e02bc48148ff832e065466b8d6d19c6351c68b80fd015e23fa66bc193032a336c6858cd71a7e051c07e893699b706440c9816512ae33e4669814719b533e60c8819502ca24ec67c80fd1a1d34566868191032a06640cd8ddb1ae236dc0048011001a352c6c88ce51a23059407e893a9a1b06440c9832b027534060f7803e99fb065c0c88cf499f3065c0c88165015e241a67ac25f014533ce1f08046976f07540db8bb70fc12a4e0c88195238646fc1e481b901e203cc5494aaf832e06440ca8aaf14aa01f454b4ceb8ce612920a8c3ad02a133a631a863706a633862b9873299bb48a444a4cd98bca0f6a66ac261043d172e2e585c90ea933362cb817e999303e41e487ad1065330e2848cc18b2a171a462c6470c9a23140e54cbf80c2009c3b9877c997b19c41584cb986e6164c09c8180996f46fc8e183c70d4a06e265ac2cd05591eee06287bb00de32ce1aa92aa99630354657c287043532ae5e586b3194f1ad42e84ca58d6e2f2a651c50d0dcd32862e992a4993f0d3c1a48bc909d120a61888828993b4a0c1154c9b884e103264cc3570c621cd264ac51b06264962641c29501a920f60ee85f7107a06e25ccc51b021d2b6e94d87350bf24a9439b4a9b95362e6406f8ada98f714f42074c798cd24942634c2611919319e21c83b698c7159c2b684a6887710ec612c6590c6d00ae0158c24967f00ac59f4bb980562ee232ac02b0ca905ce0158172988f00ac950484d80562132622c02b2519171e01585c6875700ac1d543c389920f0a019c235043500ae019802a980f0e545c64aa5980e2a9406f8af4961b046c5864bed80921d725f5cbeb17da1bbc5f44b9d888a05e4161884e96f71a142498b45a3ee)) (q (ReplayFast.packedGroup 6 0x29e40c88b6b0b82061c1c5881f19124b6c5c58c3f10522cf4628855d09fe037c3f5816902092e2e64480910a06341a59ec6750d1a0e542b187208e77065c53c827d05022e9c9358c588e1b02f40cb8191030e064c1e0870d02320cdc531873b0b3a16942d084ff0a0614145c08b751716227c0988b2b169a1f5413e8281167a36ec5c44b4d8b82064417d82f7167a2d543488828965717041d0819111fa23bc39e869f0dca19d43469272913f06440c98b4c8e7706443868119017a064c44f8b3d02620f0417d819703220464531827d00360cdc0c3874506c21cec3ea838b028e23f404880c30b3e1cfa44fc1910e1a04640cb8a63078202f40c38193073616ec595889f06fa0bc417f82f716b62e2c5aa926b171211dc0988b7d0d3e1adc5c185850e7a23ec43e8a9917971a3c39b4b7d832204640cb8a63066e17041d084cf0dce2f2c54c8b8d0bce19d439088eb170e37fa44fc1910326227c5a6c3610261227e38681191656065c0c88a63017a061c0c9839b0b7638b41398281169a2e246dd864116ea2df40988dbf08ea162439a873f1532227a939c721171938b63868119030e2cac19b87e3249a38b2938c0df096938b63868337017a0c626ddc5c5074a180c94d4d07803a11d4596c109028e030a595c1910e961d245c4926b17151cee00d827d1c5a0422386c1930e1a2cb42dd839b1b761cd2386c19103262b441af83c106721cec59582ff0a0a341c38886710e19341e3a38193032e29740c88ad1017a061c2e283a51c9204c42c68d070bce4a6c594828117e5341e0c8819315a216343a3819714ba061c6838b29050211dc3ea87eb11b21c5c36c4d078322064c568858d0e8e065c52e81870e7e23dc47d88fd250a1f5436c82730e2e2bac43e864108da2c6239dc3390e8e1c440c8819315a20d7c0cb8a5d078202f42e083a1030e17141d2870b0262341c94d86e70dd22ca434f867505021cec47a88fd25b61f5439082f70ab62bc46b2c6911639341e05e8193032e29740c88ad11aca341c00e801b1626181456f4d659aca10140cb8195008135960058d6502ca36ca937c0470036341a936c1970322297c1408b6c98cb06440c98b6f02362c2a586c19103262c32546c19103260654546811b1529314e41a814702092fae595811917152a6608c856317190f060c88193032a2a6408c8a90817b16ec1cd86eb0e6a065c0c88187032617141d2819502621d14932926316d629e462e8b07155216342b183c1050209f41398c59174e2fac94d86010c06190462d8c3f189a141400e847500fa21746328c3b028e02f21e0c193160e16ec1cd86eb0e6a31742b1834503222dac2c6836d032a2aa40cb8a790e8a061c2e283a524da0e2c3ea88fd11b2492434f926f18b24a6c2f383c118b617fc61f84750a061faa1e0c193160e16ec1cd86eb0e6a31742b186ed03222dac2c681951552065c53c89f10e8a23fc0c386a10a0a314c43e86d908ea11b43898c3f078231341e58e0ca4df061c3ea88b3032a2aa40cb8a790b820e8423b8dff0fd6179c28286e718b549b60c88b6b0b1a0db40ca8aa9032e29e43a285c10742061c17d82f105fe0bdc5d38c1318b62fec9358c5908ee49b437392210d3e1adc628924918a613cc44f526d8bce18142928c3f1162140c43e526b8b8a0e94300929aa4cb06440c986fd0de2301a931c19103261bbc586cb0d16e1491e336925ea4870c04174524189922ea291fd21510662e4a7f7c283048d381e7038fee996715ac659523786360872917c7bd025148ae185851524b1489e2b5815ea44b165c0c0522380d635e2910c30d0d221ba290fc28d01a948760268004a43712f425f85c6a433109c2075217a57e34f4610521583360012909c199105a0ae42e686190d094846334870ea41f384c28f9270a40b103c23c8410a407198c393870ca4031ccc1a682c91791323e1fb8c8ea3ff159c1dc84811b4547d616686670d3547ce1318257075547be06b82b106020aca8f5c429081535b62048d6c9a4b0dbc0d78d25035947a61f983b8998711e43378c630cde2ecc66184a6a3bb12dc1dc51d98f3e1f6a8ebc40d0c86087a8e4cc9b0b22103a8e0c7270e1146f617091b9858e0ab2444c3af1111390e2eb83f50c152a4e72185bb0b662a4c2468d0d0a8d46d690d8852a0b708940d04d47832e064449d4d179a8e01240268d169a8f342c0258d469c8739047214e4b859a06b2721c197032606fc7218197032606fc7254fff8bbe09843244e518bba0f5a726c667185d392e0248e4a9c87342c0258e429c9701346868d169c8f175c91f4e439a1a351a71ec4c9099636ba71dc5d5247538d60cb8191244d2a4e71d8a931c8638d40248e411c7939160db92151725390e71d8a93009a012c7208d0a807f065c0ca803e9c83065c0c8826708b602a271fc1970322004c22a80a49c7b356c29f8d469c772a4c71cc197032606fa686c0d71a1938d61d0839b074a0e4c60c853f1a2d2a4e5498e1f1aae01346e080d91a192a4e0cb8191152638ce13380a29c63337c0ea8d909527004400580131c662a4c693c267043d2a4e0cb8191032637040258d2700da48f41108215015210fc5494de38bb619ac2e84a9387420e941048df119de380c6ce8de3152638c2719c0071a192a4e0ea8a930fad027e389809e9c6337c46778b951bc5) (q (ReplayFast.packedGroup 6 0x464578488f8322064c5f5487f827e06440c98c1316ae046c57b46f590ee1a1209fc191032604fc6e0840f00ee1bd410e86310e151ce611d82d08deb06440c9813f19aa36e40c88193027e37040c88193027e375403b8411043e0874207843f049208ec31884531b6e36f439c8859245a1bd437d8cba90b31bfc37c8c6a8e77176c91d4739875a23fc0cb8195246a1d648e181d103aa2e4c6798ce28e4319642e986468def116c208459f850211dc447452581b6174471384a8872b10bc207437b8db6181a03bc191032604fc03b8dc1081e104c10e8221043e10440c88193027e01dc6e4864308a62b3c6de8dd506f6174204fc611013d0dee30883ad11fe199c04f8dcc817b02f437b86f1171d02f644e8b6a80ef17041d081970322061c0c9839b0b76065405e839506f6049408f8a8914ae01dc569874b050211dc2cf8131159e0d8439a873f15ae23d447c88f10aae0ce496d8b8710461c8429285050cea179c3748ad48e1b1ac42e8459f83260e540c88b6880ef0e540c8819316d20e541bd8125023e1c342cf8191032617141d2929b17962b5c19c85570e8e179c0cb8a57032a2a2405e818710fa216447687f110721c8403b8ac7003a0fba03bc6750322064c2e283a525362f2c56b85e7032e295c0ca8a8907420e6c43f8dbb15aa2af433c801b04fa01dc57e8ac28e1b06440ca81931512140c2828ac710fe2b522cfc37b03220e54092811f032617141d2929b17962b5c19c8747032e295c0ca8a89017a061c2cf846d08ea2b2c563864110fe04c45608ad506c209cc17f8bf286f70e5405e81970322061c0c9839b0b8a16ec1d28a8d0e1a2b1452f8e2d0e76319417f837b0b3e11dc236847516da2d945b0864115b604c45a48b0d06d609cc1a28bf286f70e54546873b18ca141417f8e2d0322064c3868ac50ab2065c52f80bd030e04c42bf887d0b5223ec5e987b906f61cfc1bf8d0711162d8400d8dbb16710dee1ca8a8d0e76319428281870322064c3868ac50ab238b4098857f10fa22c447688fb032e297c05e839b0b762db46ff8acf0e7e1ce439a837b0d961c84586488b8f722f4c596473b9c5a0644386839503262c0c445873b16d315fc098488b83221c340c98ac5072a2a342e083a109fe13e42818b6716d22d84098887f24da2dc462986e70dd2488435b868d16a22d5c586833f01ba0bdc1b3888a98a721fc936819116da2c0c0cb8a5f0bce181459c801b01860244458852496e306440cb8a5f03262b1402b83b116c521fe2e283a510fd2c0e0c8819714be17141d2847708ea2db45b0887f8bfe4a6a39dc3950322064c3868ac50ab2065c52f8a8d030e17141d2887d104a16a447687f1248a49fc5e987b90e762db494d926b0bfe2ce45b0827d05f6341a39dc3950322064c3868ac50ab2065c52f8a8d017a17041d0839b0b76193c140873b0cea1cdc37486e5161a179c2ea83cd0c3618745b1884710fe2d9c5818b5105ee341c1d88b60960706440cb8a5f07420e6c581804f0186006c16881a716712c0e1cd83a5048e069c1d8860a90ff06440cb8a5f03262b141cd83a501be19f443f8b51009e091c0ce81a71672006c17d81e88e7706440c98ac5073616ec7148b710e6e1a3438cd27116cd1c360cb8193072a046c52c8719161211dc140819102621d143868581151a02f42e083a1030e0e6c2dd873f11f223ec5c385250bce2b3c39a8b0d0aae21f42828c650e761ba2567c39b0b7636fa39dc67511ea4b6c47d81870326155c390887d067e13fc576869116091c660c8819302621d143868197072a046c52c8581151a02f42e283a5032a4a6c2f38bcb0e7e2c3438588f711f623f42ab8e49250a1c64632926b0bfe49bc56e4719832e064c52c818705fe141436c887d0e3211b43ea8b0304e61904574470d8326064493943958322064c3868b6b24e6064c3868b0703222dac2e283a5159e316494d8bcb072a0d142b1819515521cec62d850505fe38b40cb8a79017a061c098858d0e7e23ec47e887d0faa11b41398be9989a19045f443a38b1a0e8a5e5c39b0b761cd46508736959f06543868aa90e76316c28282ff1c5a064c583819714f206445b583a1030e0e6c2dd83a5050211dc04983950e6a1cdc331927502de0cf41a08149029a2fec5ec91c50032006c5d381a7104e499c109416f82de11dc14087eb0716052c0a78091191220d40b2810482df0a040b740938502141417f8345012605be0b7816d02d20e2c0488c8918a5024e1a2856308ee0a0428282ff0fd616a40b5816717a620d40a380928e7738b438681951552064c583819714f206445b580bd0b820e840c3839b0b762f2c39d82fb05ee2e9c5fd926b18b204c423b858d1b121cdc3728829072a1a7c61f85630a062b3a6c4c1951552064c583819116d6061c33a86910d1e31441ca855d09fe3622716c19103262cf63a281308e771c3493a8bcb0e7606545548193160e065c53c819116d602f42e083a1030e0e6c2dd83a50716207c40a809119122e2c96d87ed187e38b45d3801b0f2a314459e87370dd20e542f385ff0ac60f340f48c59033a11dc30e80c317b2013c1234e2d8e1a49d45e5873b032e29e405e926b1c5a11dc62c527583222dac0c9927386da04c25e5c1930e1a2c1c0c88b6b073616ec19e834517f62f2c1ca4e2d832a2aa40c98b07032e) (ReplayFast.packedGroup 6 0x65c0c8813f01260464531807703261d2c3a38adb171a18ac3168b7900e6015c662414f832e064409f80930232298c1408adb00ee064c13c88470c5e2de402b862d157a1c2c05e81751a7504160c8813f0126046419b83c1030e064c1cd85bb020a16742d084ff0a0a140c5c0888f16ea2d3409887d516561bac932868d0e6504160c8813f012604641e080770c2a064c08282f105fe0bdc5ad888f16aa04c40a68abd153249941e688ed11c623c40a7858517061adc5608b7d15b5053e0cb8191027e024c08c8a63030e21f423b873d15b61a7c560414d8b820e6c2dd84cf0d1e48443994105832e064409f80930232298c19b83c1030e064c3b087d5103e0e2c4228b8711de2e2c5ba8105029a1fac2b0855d153a0ec45c0414d827e024c08c8191066e01dc30a859b0ca62b6c0a68abd017a1c8a0a6c197032204fc049811914c601dc30a81930c5a18ac4238b7900aa1072082c197032204fc049811914c60cdc03b8615032611c423b8a9d15b618bc42380551939024e09f81970322061c0c9819516d62aa453c814d020a05c444787490a0a055c098836d02de31640498c4d0c7a2e5a049c187027e06445b5819714f206545548171111e1d242828105029a064c03b813106da05bc62c858d01261854236807d029e09e45ec862d157a158c43e88ed0e49053e3b087eb1876053c05f4157832a2aa40b8888f0a0a1d24082814d032e29e40c88b6b027e061c0c9815718b249cc0b7415783222dac09f819324e605c44478749020a024c0a6819714f201dc30a81870326055c3ea819f11de2f6402a8d3300e618ac55e85630e49055e0ca8aa902e2223c2828749012605340cb8a7903222dac09f80770c2a061c0c9827917b2055c3178abd189204c42b1872508e216346454171820a024c0a6819714f20654554813f00ee18542e083a1030e49d40b88ccf0dd2179c1518c5910e617fc5d38047003633fa0b8c13f24ea0414049814d032e29e40ca8aa903222dac03b8615030e064c0988745159e3164140816f0faa168427f88ef18a21c943468c5c820b024c0a6819714f20654554819116d604fc03b8615030e064c1c382ff05ee223c5fd81310b1a04143478691157a31442b184ff01be1c9415f88ed00aa015c43e8bd9153a11dc3178c58820b065455482ff111e0bc443f85c11955024e0ca8aa90b8219d404982f105fe21fc655888e81270e6c2dd86750126317439981951552170408280df18a21304337870e820b065c53c868917b209e40a6813f030e04142d285a102e21a2c93a838a820b065c53c868917b20654554813f0322064c3b68c3f020a15842ae8a9d07623142082c19714f20654554868917b21db461f805504f219d40a6819116d604fc2e0818702e2309c3e2868b00361ecc5d381051052059c44787490715024e049888f0cee314433c8bfb032a2aa417f8739032e29e43448bd900aa09e433a814d027e01dc30a83a107360b440ce83b1045e30fc5c587f8812719d40cb8a790d122f6413c809318b21d1c0a68195155204fc2e083a1030e1ba493a88730bfe2e9c61f82fb17160e2a39cc675032e29e43448bd904f2024c62c8055032a2aa42e083a1032631240398739111e1ba443985ff19a62e9a39cc19714f211c43448bd900aa09e433a83a1073619e45fd82d1033a49f2344c675032e29e42e083a10736055c55e819f04fa0a045d38c5910e6223c33c92dd17f5067e0ab8abd032e29e40c88b6b00ee024c62c862f189211c402b819f187602fc03d807d17d1067e0cb8a7900ee055c55e809318b218bc6248057032a2aa41d0839b0f8e2ab439c8bfa8127158c3a3819714f20654554819116d604fc03b86150b820e840c38193012611dc44786e924ea179c41888b111662e1c0488acb174e20a461f81310a06163442e4157829a065c53c8195155201dc316863118b2312402b8561033e1f1c0ab868901ba2fea344c07707420e6c39c419f832e29e423b828100ee1854452414d827e06445b58117032e29e40ca8aa900ee0e841cd85bb074a0e041c18341029a0cf40a4834517b22fec62e862d18b21a2400c801b003a067c5d38c3f0cea069c39982130ce21d9a344c19714f211dc0ca8aa900ee18542e080c3238a024427f85051162314444786570bce48820cfcbd917f6065c53c8195155227c447f83a1074a006400d801d174e30fc3ae81a70fba084c0cf87670d1237a2581c72508e2322a151c28108ee0a8a430c193032e2974583813f00ee09e41408ae30c5a2b6a3dcc62b24c5106e2388057104a210420d44b38322064c09f807724062bf438e811b026215fc3a2819714be15645468675030e1a343478b6716a213fc06f82f709651c7609f8afd151a01dc90186750c2a065c0c8818703262964562858102621d1438e868d0d1e2c14576855309fe0bdc07084b39b16147c6bd84b3072a218493f8d0f0f72209405b81088e3b06440c98ac506da160458692630aae2c0c38e4afd80ee480c33a813f0c2a06440c9811f024a04c437e857f06c22bf456b83390e3e2c0e55f88e295fb06440ca819315121a343478acd15862bde0708d8a95b706440c98b2902322e22567cdcb15812b2e00d82fb018605343ea4ac18b820e84373865900ed223e09f888f18b52af609f81910326301a47dc3610e7923d611d8218913b)))) (q (q (ReplayFast.packedGroup 6 0x4c4931857f017a065c52f85c10742030c1be873d0d3e1b9c2f386010166195c5b640c38cea024c09f8073023e046c0c88b6f09662c341a2855900ee185439288ef11da064c0988745017a061c3ea80c306ce21fa061c191032a2a540cb8a5f0b820e845c58b610c0a1b9c35a8d38817b01cc09f80930236064408f8b6f032a2a540cb8a5f0ab201dc30a81931672006c05e8675240612cc0988b0d24c60d1439288e90f661e545b3869116a203746c540bd827e01cc049811f032a064408d8a95032e297c00d827d16de01dc30a85c10742064c37286e90baa02cc08180c300aa015c4238b630c62174458686b30d6219a405e8a6b1b65040e0c8819714be0e842e086e90166179c0ca8a95003609f43c98091107222c432b8b6d0bfe04845b040b388ee11d45b685ff16c1024e039813f00ee18542e083a1032e064c082871d0dd2024c0598a8d14b2040c0a6847708ea2c242ff8afe829b065c0c98a5915ba006c13e814d0181040e0cb819314b22b7400d827d05f6064456283a10b821ba42f38615030e0e6c0b2816b0cb22c243a58831054622c44598c891996040c0f4819d056e0b44576414d832e064c52c8add003609f41d085c10dd2179c3c98091107222c432b8b090bfe2bfc090c50307dd02ce1d085c100e61c7437485e701661a7c09f80770322064c0928121029a1964569414d8322064c09f8073024a065c52b80770c2a20c445388f102621bf447d4093827e01cc08283a10b821c7437485e700ee18540498829029e065c0c98a8d14b22c240a68afe829f0e842e080730e3a1ba42f3813f00ee18540cb8191032606540928a5715122b4c563814d88ee20c4281801d0e350486039813f0322064c5b441058322064c632812515a902ce03985c107421c74372409380e617041d0819301262c2c38e8872812701cc09f85c1074206440c9812515aa2bf44394073827e17041d08197032601cc5838a5d012609f41408adf15b602cc44788730c02372c37340b380ee01cc049813f03262c1c0cb8a5d05022b6c0598861157a09e4571862f162a157c238827d15be09cc5758385071206445688195152218541d0818707261414082810701da03bc0b48afb164621f40de88ed05d22214578829b0d761742082c0730126218455e8193032e297413c8ae300ee04fc583828115b618bc58a855f070618543d892db02ae1c8a05ac16502da31b408340b38326065c52e827d15be09cc575827915c6065454883a1074a006400e80b501662c4c3018213042209141358d0a812706440c9807315a20654548819714ba2c1c09f83a107360e94049810502ca053c1c0833506662b8c578814d111e141409081070032006c00e8adf1626069c10982d10cce1d9a090c19300e604140c88ad1160e04fc098812102da0d7c55f87ae829f06440c9813f00e6024c0828ad102621d14090816d02ca2c1c1af8195152217041d08187029e05c4447816f0fc6205447887b30e7a041c34f84ff0dca1a3458e41718a0a0bfc618414f8242064c039819115a2065c52e8093160e0d7c0ca8a91030e006c00e8adf1626053c447874905fe05c2090c19300e60644568813f160e04844ba88ff02ed04160c98073160e04fc0c88ad1024225d447f810502ef04c437d875e820b064c0398b07027e06445688121032a2a440cb8a5d12ea23fc082801900362b7c3ae87dd045a0cd41998ae303422bc441381a702ee352a116c195032601cc5488093032e2974082801b15be0074589814f111e0bfc3a48b0703222b441af818702e31f8c4788170833f19c43874171832601cc583819115a20d7c09f81310b1a1cfa0a7c195032601cc54880770b8220a4901868f0d1a2bc457b8b1c820b024c082819300e62c1c0c88ad106be065c52e80770b820e840c380c10122053c0b8888f0dca05bc267920315e23344199838a82e3064c0cb807314ba04140608091160e0644568835f032a2a442e085b30742061c1c9874905fe13bc1c580ed01de0ccc57d8b2315e20ba4274829b0a49053e0c9819700e6297408280c10f1e23c40488b0703222b441af8195152204fc34f814f111e13bc0b4873d0261053e049819300e62c1c0c88ad106be061c0b7817107160ccc0a74171832604fc0c88b3c82df06540c9807315220bdc0a7c14d15e1024e082819300e62c1c09f819115a20d7c0cb8a5d157a024c2cd855f0ab62a7458e8157026205bc0a780c10f1e05c4478822c829f06540c98a91032e053c52e417182ae064c0398b07157a0ce43a3819115a20d7c0ca8a9100ee18542e083a1030e1e4404892db07161c7c17f86750dca223a0b7c07303260644568819714ba01f458c807b15d604fc0988157020a2c1c03b86150c820e8c63e8ada829f00741d88b128127064c0398b07157a064409f8093029d055e0c88193027e2af40398093160d053e0c98073160e0ce43a3810503222b441af8195152204fc03b86150b820e840c3872311c623b447788f10faa0bfc17b888f15e204c42c6873d10fa1a7c27f8d650dc904160c98073160e0644568835f032a2a440cb8a5d027e01dc30a85c1030e169c2d1847108ee11b454e8adb163218bc3158abd2562041439188ef0faa0bec17882ff15be2bec44786010c7a34e2082c13f0322064c049c6f1026101ce09f8093029e01cc44f810480e7) (ReplayFast.packedGroup 6 0x226a2d2c5a10d09168e23887cc8b4322043ed459f865a05d22cecfd70c223f422cdcfcb0c223f122afcfe10c223f6a2abc23d1a69153e124864c8a9b216c6f94525846613fe12c821a89df26e44db44cf875e2a0a262c18f0fe512d6339920089670dc46be449f83321d720b3c5d302cd053e23c814e88e30eb490a441d884e472220dc0490b950fbe90f8cb0879b348462f43c184aa255a1d1c48b1a890e2e23386d287130eb424f437b8baa0dea107c67309890836107839f04190e1e20091dc870b08ec6bf43838cce46f21c0cd2b1ad50dfe3338cb486fb09846a04031832a00c21b0c56307990cd61aa922285f7144c91042f78bca28b215fc5d71c150ade2f287f48547145c414429b8a1a3292135c48b1905091606d8cea845f0c4c5cc422d8ae632620f4c67323a107063398bc8830f15dc36a4177996e17da0b8cbf7099229ca0b7c23b035d05b60e681cf03da07ac6eb416b86360b24156416986ae15bc39a41678cb218220abc2b3068e0b420a7c47b076d053618d91f2827f153c2d5854c824312b4444410389a20f1a061c6670d3102f62b4873281730d343818732816b063417b881e8167107c1db809388f6103203bc3a1074a17f40e0821080e706440c9813f0262024c09f80730166047c0c881950326049454482ff0a0a065c52b874900ee18540c386fd0afe0d8405a8ad70aae0ce439188ed11de21f43ea847108ee09e45648ad30c5e211a05ac0b306c201cc2bf86fd012604fc08f8191032a064c0928a8905fe065c52b874900ee061c05a8555159218ac3188ad3108e0a0419a8bf2816b01dc09f80730166047c09280b506c215fc37e8093032206540c98a890a0a1d240c38ad8816b064c0cb819114ae11c423b8ac90c562b4a059c0930e9201cc09f80770c2a065c0c8818703262a3428282ff016619d405a811b0ab2297c098857f0172007423a80c3017a21f41c1827911da1c94423862d161902e60398191032604fc03b80b5023604c42bf819714be15640498a8d0a0a1d2430a8187083601cc09f80b5023606445b0819300ee02cc098857f023a156433a8093151a18545b180b9020502f60c8819714be061c5b6926d08ee02f2081c191027e02cc03980b50236156433a8093151a0bfc282810307622d9a081c0df021212d493f87b0817306445b18b61131a065c52f850511fe006c3ae8103119e0ec493f8718816b04fc0398a8d032e064c52c80b5003a2bfc05c85550aa62c041d88b04817301cc09f819103262b1447f819714b22a3405a812312ca1d7400e801b00ee02cc098836d0b0219d404982ff0a0a1d2430a81870172040c46b88d910fa1f54238847716022c24317862b2561040e44a82ff0a0a1d240c386d90b3e17d205cc193032e296409f8073151a02d400e8aff00362b740c88ac502620db42c080930a0a1d240c3828104e602e45848ae91046180c406814c816b06440c9813f00ee02cc0988073158a16040cb8a590cea024c54682ff0a0a1d2430a81870206041458480b5070609e4570862f0c5a2c045818b0c816b064c0c38a8d032e29640c88ac50b020414584836d016a11c409087b91601041614084770169040e0c9813f00ee01cc2ab8555161a2c04318821c8167064c039813f020a046c54680b30aaa154c582815700ee04fc03980b3020a046c0c985551602154c582819714b2040c58484770502024c54682ff0a0a18540a78165020e22943da41578326055c580414f832e064c52c84770502030404888b1106217a40a74157832e064c52c801d029f0ec457f40b3832e064c039813f020a046c52c8103161216040498a8d0a0a1d240598076829b01cc09f8093151a0bfc1d083a5003208446fb81b110fe03b416d4103832601cc09f8105023616040498a8d0a0a1d2403b86150322061c0a7814d15ba040c42e887d108a23b40b58ae102d22c04315815702ce2c320b5c14f032618541d0839b0c5a2c3444292dd15d905a60cb819314b2016420e4157829e18540c9862f0c564ac43918b0c820701cc09f81050236064c0cb8a5901262a3417f874900ee06442388b010c5e2b8413c813106da040c090414d80ee04fc039811b029e065c0c98a590b02024c54682ff0a0a1d240c88187029a11c4580862b161a055c0b3c6ef0261055e08d8193032e29640c38a8d0b02053c0a68471160218ac586862f2562006c13e861502421c8c0b388e90f66041a0a7c1930aae1554586862b1601053600d827d016b02d42d48bd3018104860cb819314b218540c385a308e22c04317862b25622c343ea88ef0e45041609f807300ee065c0c8819314be2b140988105020611c423b8b6316da18bc31588470e16015421c8d3a820b04fc0398191032604c4081857f158a15640498a8d0a0a1d2403b8615030e0e6c2dd887d11da0f34586819f0e65040e1cd85bb0dd61ccc93140c3803a11d405ec88b0b5102ce30a81870b3d024e039813f00ee18542e083a1032e06440c38193032a024c08d8559023e297c54a8b6f017a030c41486e910e62d842f380b316da140c3a5883111622da443e40c380e604fc049811b0322047c5b7855900ee18540c98675096604c4586857f24c60d1439288e311e2030c1bf873e818719d4049813f00e6047c08d819116de12cc58683450ab201dc30a872511d62e1c47188f10326)) (q (ReplayFast.packedGroup 6 0x31f61d6923e898b09f42624283801a0a0a391c00d0e4531ee8ff83ba98ef177c97a474d80161d321fdc5d707f50e066a3838098db03140058042820b063c0824c6b9176484a381c42f0e050fe61fc865498cb098466d4c5d8c9a316e6e7864698b309641d54c538e4e1c1a628c2391aa911562ee8454989f075c6434c4d88a64afa624c51f11151db62ec81fb0ed930fe10281ac88ab004c22a4c3b8cb2181a618c2410c752dfe6278b1b02322dfa613d1d923c9304e63c9110980f10fc64b4bfb8e22088431d4bf381ae43125f5c5d324b92fa6364860c96b71eb43b18b5a97b313242484bd3856a03aa5b1cb6321f11b6e33086db0d291f1e30887c6979716bc2a44bc98a3e45a220ac65908292eb60248f0a8bfb46fc8ef85fc974f1334358412382461d725ccc19b033243d25c7c37f1c960dd418182e8971b066c0cc9098863f08fc18f821c97170b941bf4b8982ca483a5c3c29101a52e069038490824713343d591f702452df6393869a96f303f407b4b75847635525b8c1d11acd10ee120843a96df01347e64b6d8ad218ca096c165025914be215852f081d28b62f09268834328b40d04b6b81ae41325b4c7630fbe17f25b3c0d71ed52d9606b90088247048c5d14b51809a05945a8875a95ff01340b28aff0eb516a65bb84cd0b512d8e6fd8d8f1e852d8606b90b696b72e8c5bb808100092d5e06b900096ab035c80648d58d9223525a8c7a901f12d366f88d8e850734041414b4981ae42e259ec0d721592ce606b9098965b31e48434a6d81ae432a522c2cd23ea29b40d74899899a22621d3c239035d05a634c81690d2d0a0e5228c7703de0e9c0e681ad05060dd471183aa9657388c0154b299b1e20a611c8828963b1a6c34a8a91861a328a153c19b152105b600382a7054208dc0b6429d847235bc0d7829d059247cc10b4b1981ae3fb257dc0d7209d04de09b8afa962b03f40744b1381b242ea22fc22100aa086c124808888a3117c22885c6961b165c0524b0b8a86103a2fec1d70bf92c260258ee6960f2e5475f4b038f462c0c9254b058f46492c7e78b03844209245074b01833606648764a6d844229b257fc7bf025904de0038d2704ce118409b80aa9193232453d445588aa38fc6cb4afd899a133a091c12309292bee00384611a4e1f4c13380ab06e6489257bc3e701fa07740144af181b6417a576c4ad09252bae18386e895a7036c5694ae981ae4012571c0db01ae4322570c2150c8d2116194821e9087211442e45f38e961d242f948399072210a56fc26719192b761d691c711612b6e308904295af3d8c02590e691af235c0534aa982ca2aa256ac04d1e392b4e06b905095a3477c5644acf8b320602565c42517a125b60a384ad12d904ce099815a959308944164ac7916248244964ac582b20d2c6a441bb9a4e099c22d81ba9587012c2384ac1851e4a6a55fc4ad12592af61458246955b1e240454a8d83362a3229ec53d08212aa626880f8953b1fa48db4a998f12022254acc8503452a46026875e94bb150c52e4a8d95062a261d68c909507075c3ee87e90bfb06842fe879894b3001c22d8a59082129e69188ba294e70eb490e4a6b887e23b2531c43f11b1042607a80f905e2042252fc83310b619a252ec3310e1d222e265888b116129666938267197202aa0e7c1cb039e0c0c1094a5783ae1272516c7b90c4d227644e8f82941b0d5c39a488ba412125243dc07100de0d54445462390f6188a4c6c2b9095a26324f8c40307691b5624f86d4937f22d424e49b781fa0ae425681df131b03a48ec849c91f71f7c24e47a3865a08722abc0fd095a0ae449687a301d110b606b80db000e116c208840d0aae10b42a4859304ce02aa478c1d703be3a922abc40d0aae1042477c3e703be359a476c4cb0791155e29b855691d3099c10d48e3823a03aa46cc4cb236a24b22abc0d7000e0cb49258263043a060403480a48707155c196924b070647ca46bc0a506f20602467c45b0ff922ce133924a9163132c1e348a585be073a44fc265075522763088f8891373edc3088fbc91174aac035888a911f0c8c1d5488b8ad6103a444c06d00e215d495548858b2a104243fc3ab253a1704273487d87c2130c15b487383ae07547384861882210342c785670a91211e0368a0d00e920c618686e89053064c0cb806c902b10342c885488ff307e40e447f58f3603a23f9c21d069e0b423ecc34f137d1f1e38987008f8b234431487b990f61f623dac2d1065a0c040f447b186ea00aa3cac833078d1e4e1b78792824b1e540928ac3023e2d52092c12511391e565768bfb02362d423c9c37118bd1e461a592aa8f1f1c141a687328ef310449028cc08edb00340e64767860a043a3b0c37903091cfe14380d28e7b15a4397473991021a0a1e6c261079918e632086388e4b0984925472383f6011238fc4530822485c206471d86221ba238dc1990f9a1f7c0ea8b950bfa1d6238cc0db055d1c0e696840e8dfb132426746d98a5a103a36ac7dd03451b4e2b2856d081d1aee0eb86b08d6f144c37046b38b422a12358c2d903722ffc53d468b8ef2225a211c44b08461032344d22923ee19a61e48657887e2cba304c32d0381180e10d8249036d180619682b08bff07545ca81b70bfb08845d645cb8a7a31ec66184108b53495424843fb801e0fec1ee45a78656) (q (ReplayFast.packedGroup 6 0xde032805b11fe00dc4cb81bd03ca0eac113823d0656161211ec9dd0332066c15982ab0cda0c3430d90f8844f035c0be41e5863606f46a48973043a0c6c4f7839713ba06640cd8ddd1bb20194016818f11fe00ac11e89d305563c9c15d8147167106f6032805b11fe06640cd8d1f041e28ac87881e507560c6c6a481bc83cb06640cd82e120b2133487c41bd8d7205f201bc1990336058c5a08036816315dc3994065831e06640cd837904ba2d044cb8f9d006f2e340b29058805b063c132802d124a09f44d9818f04f2270410a803700ca27bc02d88ff0332066c42683ab06aa08f44b981e5055606f47ce80b11e4d07960cc80d702fa265c08c8f8b01623c52032c199071e0e5c1878309060625344e982ab01ae05f44cb8e0701ba03844b98a1b0ae24aaa01bc18f005a249413c89c1042a0a0451b827d1366016c0d3823b0472070401b83030622080c4ee8a3925361cec2d785bd148213a4351835a806f00b44928279138208dc0c7805b11fe227a016c18f00b623fc0cd81e5146e09ec13f89c11366019411b81a70472274c06880cd0b6e16bc0168037040207bc5f1894d02fe0eac0af899706ea25cc4ee80dd01da3fc2032c18f042a016c47f8199044e06f412e81e9109a274c15582ad01ae199c0be89971c0e019401b81f7129a0eac06e835512e5019606680d300ca16dc2de89730982038c50d422780b606640cd8227019a08244138065061e274c4b9894d01ba4042113c19903363e740c7802d17c641645c68165132e0de40be41e5831e016c0cc819b091603440f282610c82244420890ee83cb1b5c02d818f11fe06640cd832b06360c8c10a9257075627044cb8277136600dc18181f7040225344ee80ed20b1063e4e6818f04ea09cc51b82271249063e4e6824d00b623fc0cc819b03ca249417e899700f6092c40087ed1022063c18d832307560bac34789dd06060c144d9894d00360782347c2eb03360b6c16e80ed129a194e189861b94721a8c5204229830e15dc646815e831f27340cd824d03ca249417e899700f6092c3ff88170f2e2d040c7805b249623fc4f7823312e6194c30d8a3d0e8e0ce43f182eb04520eaa329c355043108a64e6824d05fa265c0cd81e5124a01ec12587ff102e27bc11989730f2e2d040c7924b071a08a44ee89ef0c3628f43a383390fc60bcc1788621947208bc4a6461b830e15dc0ba815e845327bc4e6824d03ca249417e899700f62d04925819903360b8c5208f9d1f1a3ef447a81190452371a17ec2fd043d16161c7817c85fb0cac92b424d86d629020f2c9cd03360794126422780b6492c0cc819b09160e8c0688c8d2536174c6ae821b172e08e487b873121f62e643898a3c83cb492c3cb88a700b6086c0f280d1191a01a40328239047a280c207897305fa28dc113844786561ae217ec19903360e8c87742278f2e229c3ff881711fe1d2c23786530c3628f439887350b5605fc4cb8227111e27bc119c119066e0c5a113c18b05d60b1c3f1833d13a507962db8465090a122c5018a370ca6185430d8a0d1479016e136839904b207944928295051a0a444d9805b132e1f442cc864a80b716144e089cd0332066c0c48369049a1ffc02d9283009e323411387a306860d0451e8229830e25ca02dca370e9627040cc87ff0f2e4a0c119897306821f8c113822905ea0bf402d86150c3a274c51c8a03147a1a3c4104233938206640af85750aee28f431083430451079612c89cd073209b40cd81e513660a2c14989c10b0a28dc223899700f60da41258805012220d4027805500b225cc501857502bd079612c839103ca05f40c28585148208cc3a041e5873e23e40e88259139a09b40cc819b132e01ec1b4824b100a200404887ed100e3e7473380c103ca078463884750bce0bf42f189f7106e28e247cc01b11fa2532403c259139a066c136899700f60da412587971682063c1cc823113820f046a7880713ba0bbc47c87e2900f270412c89cd033609b44cb807b06d2092c3cb818f1a9e201c14b89d306760bd43f1480784b2085a223c259139a0e441bb8183148215e42cc8597100e284c515844712e523f600c801f24b627da47cc3430682206e51e892112e5201e2d5839925551d061cc85ab0af216642cb8a13041e28ac403815f12e6111c12c89cc888f11b41368199033601fc1b5824d100a200c048881b11f202fc223874100aa13244e082311f45201e1cc832b01ae05840a047d187220a1c14681830b0b0cac10b435b9456066c3e889851f763d0c0588ccf0b321d841ce89cd030629041ad85852492093440388fc999f066c5a08997216e059483949858336098468c89cd132e09cc1b4807b0b0e093c40188f9249229023e8ca2b041e066c2088a130b0644fc1308d1905ee27344c2899704e63f247ef824f099620143e88df8920f0a3c0cc819b1f3a241c24580d100d210348774ccb9a4a0ac2662c665000e32642524cc38cca129a660c5170dc132ee331869b0d2a145c18686e6996f196465ac6370c660d5c2b787329963199425d84a49957103c25384a90ada32962848778878b0f9c1e24ca18aca14242c785c6993332641dc4c9d9a7a10940b9841099330eec69e84a6992f147c57f4c9186562f34645c335027502260b2808899133dc40248efc990b07f470d416d8b9e05b2641c3ad0eb9) (ReplayFast.packedGroup 6 0x8a60f492430381060647f866d03024a22113c19b033243c482c88ff21f213344ca84eb10c20f5438f41e58332066c82c88ff000e036c06b8b3921e204fc0b2871f1602132c39d84eb1329078e016821f014e349c0c581990336335487d8671005a087c0538d27031606640cd8cd51f3a23fc0f190f704b209940f282b3197a0c046f641e58332066c82c80db167243c40b292a50e76177487c84eb099a26520f1ccd5005a087c0538d27031606640cd8f9d0332066c82c867111fe096413281e3056632f418083ab06a638920f1c6750332066c00380db01ae404487884ad033606648788b8d02ca264c2b284c10b5a14242a38c4d132a132c58041e18cce46e20e3cd31131506f61ab9236831f428c38990a4831723fc0c5825d04aa385c0b6c2c505be05b20c5c8ff031e06f41c28a09121a062c33382cd06fe2e3c65386968317282406b80db027e2444913821d046223fc1c2890d0336071c25583b91ada13f40c581e1131626743789029229212b48ad41e181ae066c0f081e313d2244c4b1807d1f1a3dbc0a38ee283c7066c378897b1262285c08c807d1f1907860cd8fbd20ea05945a441c79412035c06d813f1222087411888ff070a24340cd8d6d1b62107c06892990a9216b42608a27132627ac5118a11123a1bc403e8fbc837b06f4155888d035906f647f82c5043a0994015418f8ce223fc1c28a090f4608c40c782cd183d063e33888ff055a0dd41d5818d860606b20c5c0d7033626844f98a4f12fe04645a490b50e2642ca0c4d2990a91060648a82b282d712b45bf40c189d606640cd8b6320e6409c8a39133028e132c4b740a79a4e029a05ac0d7030102c62a485670819029e10f8379005a164c0c24095851e164432540658c9a192c2e9929a806f16d4276402d805a00dc693405b81462b3c053403786460c6c01b802d11fe016c8f989570755016e04a89cd049a016c18189b3012a27341388305129a06341838a390e920bac14b89d3065a0c6c195802d00f2066c12580650f2e28f43f18229067a25ca01bc02d04ce016c01b829713a60c8c18d802d00f223fc05882e10756086c13688ff0332066c67a828d051e26cc4928a3705ea23e423b81e1018202443f840b1939a016c01b829713a60c8c058802d00f206640cd90f905d206640cd82eb060e0c141819059147225344d98271049e20043f6880b03c2078c07e86cb058102c61c0802c80b700b41c0805b029a277404a89cd06c600b492589d305da05ac0cc819b21f643c4058866d073a087c87c8b8d062a06244008811016a0b6a058c19b02d6066402d814d21e200b404a924b21f6169c1568b8d20b20c54058869f016b133405a8a2a829b19cc38c40b580f20664000819b091a483c275816317b6118405540b193ba02544e6836300b6274c176819b03160b7204ac2670059016e0b589dd005a06640cd818f04be37646ee805b13de07a41ae90f101620c2404a89b28163063c01688ff0fb247ca04ac199033600b412f8ddd056a0c2c163894d21ee40442568b7b09260ce442884c50f36249407580951682265c08c8b8c80b700b447f831b065a02d40a6821505d60c2c1638309138225344d9805b04ee20343f18343068228f40588972834f0c8c10f418f82d600b40c7830911fe087c1918cfc831f27744e6836300f206640cd89b304e20bbc12588010fda20440f082db031e06f418581a6837b00640cc819b0216069e80880fd1299063e00881c682d72774016807911fe06640cd816b05920b1416691f3139a0d8c0c7824b10021fb440881a713660bbc0f182dd0bce1a7c371861a834f00b447f82c9058a47cc0d3821a831f09c413789b3034e27020b5c9dd016a05ac400818882d7063c4a689dd016a274c176819b10220b743298037031e2534191816b11fe0eac11881a903fa042a0c7c9dd006e02d419189d305da05ac016807911fe066c0c6818f23e60eac4e6826d0462092c4e081a90f2e0cec14987e30e9628da0c7c9dd006e02d44e982ed00b6062e4098803031300b403c819b04ce094c4e640b5805a0d8c13389cc80b70c8c195819b0d1e0b6c4cb80f10302165c51540379a4e00b601b80b5005a0b240b5402d816a277401b802d031e016c47f819b037a27bc1ae818b058a0eac1bc8b41132e29040c48745044e253417880ed03ca0b6a113c745031227744f7835d033608bc51c82f30d460b740f2c80f101a205c3f182330672206a0c5c0b513ba06f44f7835d006e0dfc01688ff0332274c15682ab05da19c41c280d712221cc40ac8a3d12e61d1c0c582bb00ca037431041bd806e063c02d88ff064608541d582c5035207b4187894d00b623fc19183ab006e063c10a82c5035208044e989c10656066c25980cd124a05644b9805501ba3bea05ac037031e016c47f8375138e0eac1628303016a089c4f740b580b6063c1ba88ff006e271c1d5830714721d240de8997058a0c144a689d3005a0ccc1af80b503ca205c18b416b863608dc0b582a1055505b647f82ad02da0aaa0f2c9970312063c1ba8037005a016c47f83ab05d60b14183830313a628e40328a3d03ca089e10a81a883cb265c5a089ef122204644b9857702bd06f61ba8227030a05f42d5832b028208744888764806f063c0cc819b006e09847ce406583320cfc33c82bd103d00de01b8261031d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6e6e182a307ea20c40d642c18cce2fba017c30f005d0af628a810c857715b426042a1835a06bc0f58d5e851b12b446442898b2a13a2140cdc30dcd09fe1f385f719ba0f1a13ec5e30d85030e16680c283db07f40f6804684f3097c0874277835a33d40d742758e621cdc295856f031509be440889284db0c2c0a6425f8a1e1454252425b8a2a1d9a129c29101a9093e284856f0b8d09361a9873284970c7465e423da1762f248af42338bbe31c2033c48500ce15d421e42278aee1cda0fcc23103fa06aa0fac667059a332a0f6c28d0355078e2f2828283930d440b0419f860a49620ccc3af0eb906362568cd723c9057e18087a30f62492a09bc4ad093a20b48f280eb0d0a09dc1a1822b0fee0d82096c137001103062eb85d0816b096c0fa81c8812b0134096402d84ca3162000c001005a1474196819e800300b447f8199000202d404a818d0352078c0a681e9064607b40af80c083db177c04a41e3833200b400080b5031a06a4339851d01b612a404a82e705c60b7c0c5850911fe057c1be816d0b2a0eac18d8c9f043105b62ef816c83534274889851f2211063604a85df0319066e46984cb2209063604a8125005a1474902840f11fe06340cd83ab05be0984323821b039218bc0fc929a8337270c04a418d84aa05b66ac864682bf098404a412586463452060c1c9109a086a04ac0b5000200b428e88ff0332066c5c690fb0a3e43bc04a90f0816b035c195802d0a3a050400081990336087419a840f19aa43ba000c233058a0004053c32b01ae0634155400184660b140d480010cce1a5c1888bde8003089c119816d03da029c0d482c5072e0e3c016851d11fe066c110823902be06b46b8820306220c0c0a681e50822103c20f8d9b082600041d8823d042a0ab415585cf0cda001c1ee84c103c616b406080b513c2049433c89e4800305340d681d103360ee41f08001217245247a2896d205100060cd81e5000209341298cbf015e116c127423d84660b146b88239073e00b428e819b02da06b4181814d03ca103c20f80d503da23fc2088d9b0476080c6088311072e057c0d4838f0762240c11e8007098216b405a80a30496093412780af04a73c5c28f8f3a849f3e3428f8fb2849b3a9428f8e8a84973d1475680af1f7908f611982c5035a0c0c10182af0b9e31720f1c19b216e292c858416d83c605b20f6c02d0a3a08bc016851d03360794212840e835308cc162839704961cc4399823b047a07b40d4424b84660e5c125873514ca08f2125c2c502dd08f6016851d033615cc2b7840f03160792119c8ff044e08c411b83ab04ca069a117c4b90315079689b91410a3e42b20c5c67301b6129a053c02d0a3a23fc0cd915b216a147c8a2913d012b19cc06d8caa806f1b4c652402d805a029c195832d012a00dc0c581e518c20eea0f2c0a711fe00b4195832d012a00dc6d8818b8ace10242a54037814e0c8c18d88ff03160eac016832b065a02540588037058a06340a6418b806e08c427f4189858a0606170814c806f00b4053832b065a02540c080b101b619cc1918037030606240cc819b1f3a2e3418d83150316066c0cc90f920b205944d081e505a60ba4183823283cb0abc4c486a70d4626544cc830d0a1a328c72686e48317036c33988ff0bb64b0c326828907560b840f282ae830306240cc819b014e0c541958b8d006e3e740c581810e7643e20c5c199033643ba0c0c43f033200040cd8453160241640b283a9071100de133822f03120254053832d065600b40c580ab002602c40c0864d18c2152c2ed8037048902c6058813e831706640cd818a845f029c65c802c83cb0c3435f418b88b643ba0c4c261012a029c196832306360cac01688ff0bbe191c6ac83ab05be0724184814d03110256016859106fa02540538323063623fc10d8c59014e00b42c885930316079404a821b06562e34117814d05a60c540cc819b05c20c1c82c90f90466099c7ce423396e605944d086a1133102560c580a7005a16442c981e50b5e085404a864b051e241c05580a90016487c6468064812b029c10a818b045e05340168323063623fc16f8095075508be053802d0b22163c0c581e506460c6c14b822f042a0df433988ff0332066c325828f07560c3416386c1046508be016858f014e08bc0c586730b2207941be8297061a1b041638199033608ce87b90f913c21b2c61790f2845f029c191831b11fe13fc1d541e586460c6c47f81e5058a0eac118822f03550796191831b11fe05340f281a906060eac117c2850526192a0f2c5af042a08c4119418b805a16442d780a7031607941cf822f042a08ce11d8064845f062c113c8ff1afd0796053818b06460c6c47f83ab046235fa0f1c323063623fc1e083ab038f07b416281ac831700b40c5859106f9062e0cd8199014e0cb41958b8d005a04fc2c9859120b206047ce81650e76089a0c0c40d04ce02ac054864b0436002c034826a814f00b410f80a71a4e33540f1826504b21bac0c5819903363e7447f905903ca071c0b290991a9a04ec10e83ab0ad606048f790f90452199c87880bd099a08cc2a2822f09d6114c648840c8467163c117ca31146a1bc44f641c78332066c82c826504b21bac10e818121f208a487884cd132a071c2c784e90b6a15120e3c2290dd623fc1138d4d075647bc0e386670179) (ReplayFast.packedGroup 6 0x337c4488d99075a11c41c4883310b61dec03184b51b4220445348bf6896b006c6d680551a26367433284bb178e14fc67c43c5803636b402a8d131b3a065c05782f311ba17241d789190f06368421388a3097629146d442ff80aa344c00d8dad0bbe34442e882f30cca0ebc6d04105832e064449d8d9d1c7e36646ca8197032a04140058e350d4e0102082c1051b2a006c6d681970322337c17f843f015209243f181d11c9638c217fc01b1b5a31f418e83c507c236943b58bc3102105ee7208d42820f19942e8403f859a06ba00dc3a1032e064c1cd8675003600fc689923d05a100fe01f8d43020a006c15a8d691b3a041c03b80d70eca06d428e8a930e8a368203bcd8d009601da083ce3f0b8216cc25584ad1b42036c3398245077213b48e5881a807f00fc0248197032635a417f84ab095a36840bd83bb1b1a104c0a38905020e017a17fc01b007e0ad4686804905fd05ee06d817b1b390bfe6b481970326363403b81471209041e3bf837c807f02bc66f804900360ad40cb8195007e12ac4488d99075a343403bc2ff1ad100fe0578cdf1ad201240cb819511222f541dc8d9907c20eb401f84ad1b421b8c122403f9b3236741d2839307420e6c61e83ad00360eec1dc83e1056a17140028427106622f494d8b93150a10fc9618dae8037065c0c98741007e368400d804b1b3a06d46c6401b9a1a041c6b480771a86041400d84ab05ff1f946c641b581b205ee29f8764820f01dc6a1803f1b4235a415c8d910ce6053406d81ad0742065c0c883a5072624ec8e582e90ed20842082c3ad1b3238fc6ce4077807e36846b481970326065403c8077020a0ae46c881c1029a06b40d78829062a0b4c0e882211a2634346c68147020e0eb44828d99015e224466f4107828e0bb41c481130fd21dec02e80af00f634440da8d94820b01e403b801b095635a40c980551a2634346c691e5028e1e7c4af835c80ab064c0cb8586803700fc6d08d6900aa006a03bcd43032e064c024874080ab19d40c981c1029a09140c5829b00aa01dc33d80e30cfa2cca03bc193032a2a9433b86fc80ab0e6c2dd87050e65006e6b48193096a0654550819116a60154082803f1b4219d4339814d048a0a6c6048c050b1a0db417f850502f61f3c3d981070032006c00e8a9b17fa01dc2e844b5807e36846b48675032616ec0ca82b91b2207040a6824503160a6c25a882701ba2acc33c8ab4904f2c7c33c8b20896b1c1425a40559b3a00fc6d08d69032e06440c981bf1a2601540a38d8d01b214fc09e4055832a065c6b48105015e337c4488d99009200fc6d0819103262b3403e831d0986091201fcd690cea17040cb8191032616ec0ca83af091a12b4260803f020a209c66f88911b3236740df8d13009200141c4883310b6477c249851d00aa2b3403e87ef172501560c98197037e344c0ca8cdf1122366402a882d1a2210441dc8d950d4f10fc3534827832e064c05787419a26161e0df8d9c820b065c0c9819514de296c06e8a52807f16ec33a85c1091a13046b484ad075e06440c98d43007e04146c680d7027a14743a04105891a0ebc1d0819703260e6c1d283931b3a06fc71f8d131b3221fc082804b028e001458d885b1c7a37cc2ea925d1b6504161d2839307420e6c61e8cdf0b82064c2e281951b32101c1f38b1117fa0374555403f9a8616ec33a85c1091a13046b484ad0742065c1cd83a5072606544488bd5001621fc02083e117c63634005803f03a236641d086750b821ba400c8cc7032e064471a80a3087e09243208105057234447228d94820b065c0c88193032a2bbc5a98a6f154230046028c030296161c27c82ff0209207e11d81aa83330664541481b8b8217143b48406902f10fc18e4813865a07a2408ce3d0d823682407cd8d09a23742091c3af024520360cb81911c65202e2658a5e900f477c24e47eb80960bb20a4c14b02921faa401c04d03312006026851f0f611ffe25582448fc70eb43f181b68fef36f43f8cd77028e348a17ac7f105ea37d23f8c1d503ba37923f6c7bf23f11f968f2879b07111f8e17687e88f630ebc3d847d185da2a723e6d1c306651ec638c84948f2f13fc42d4795a3f21ef41be46e389861b8a3b2c191032604f23afc3ad0dc51d7621383b68eb702343f281b68eab0c543e3475383aa1b523a5c61109891d2602581988e8f0fd41dc47458e32124a3a0c49315261c66002885a8dfb2bcc06f8aa28dc700143ca45b98b722b9a360c4cb09a238da35fc6cb10791ae653d88c706a11a9e1f08c7c8d1f177492e4653832e064c0374621875a380a30dc2ed0fb9170e1cd83a50b8500060008bec833300040cc43c580020f122e6c0010df9168e0008b5a8247000409145858002168a2bbc00115f915ae0008b508a8f000490e452b8002473a286c001151113fe0008a7289fb000456e44cf8002320a090c0010241027e000809e898b00043af44b38002133a245c001187111de0008a70875300043aa438980021d4a1bec00123a50d76000875a86b700043e643518002478219fc00111050cf60008886867700042e64333800248d2002c00100090c7600088ac82270004089431780022bfa17ec32d00e50bd60ef81dd1bb50bce00088aa85e3000464b422984520bbe2f0923a85db00043ae42eb8a3a0c5403942df8cda0aba16ec28b0421)) (q (ReplayFast.packedGroup 6 0x2cfa0cbc01b1771065600d865482e7006c0b941938036311a0c8c01b188904ae00d85c6823b006c1d54105803604240828e468213107c20641059942104206ec427077501de3b6825b0e4501ce034921e80c706ac0d683b7077218bc305860f0baa144c348830d0dc901461218293035500fe0688743195d00e61d681048037343401c80511c0601446e085b30b7600fc028854b0e76170401c84ed00e6083c00d86c1062a188403b806300a200e431085b30b7600fc2a5873b0b8213b41c98073041e0c5403b801b0d820e840cb8191032606546ab893b05d203745478af881bb014401c86210b6616ec01f854b0e761704276839300e6083c18a80771aae20340058197032224ec6f883a105d2006c3608195023a046c1048b59152e298400e82d91a05018e1c9803f0b6616ec028854b00e61cec2e0803909da006c1d081970322064c0ca8ab717062c8c0768c2905d20a5c49d8c0b01ba34fa028c73b0326065c0df80631a6e37440288d87028e012c01c8e15075a08a41be87bd0b8216cc27683a103220e4c49d82e9041e07a428e83150255014639d8193032e06fc0318d37007238546e8803f1c9e17042d984ed0b76152471b82ff0822147c02840638326065c0df806302121cec2e085b3007213b400d8191032606543fb893912b203bc4b84109821200e40c98197037e018c691804b05da071401f8e1905ae1d2c70642d7807e16cc2dd842724322ed42a441c58fba00e401f80631c320e6c2dd87331c2206d470684270c7608846c98ddf105a35da031c01b021213440e2831d087e0eb41768193032e06fc01f8411081a326c28e841305ae00fc2dd839b0e6a0df43bf82ed0e7617042d9803909da064c17a8d8b1c92051c0318b250c320cea17ac03f0b760e6c39a82ed05ea06d46c042f58b661cec2e0803909da064c0a38795164e1bc459242d79a7606d469741c58326065c0df803f0e7617042d9803909da2a4c0258587041e34a2084c193032e06fc0e2873b007236f440783ad007e3754176831d087e06d464d8dc8807f1cec01c819703260bd40df85c3007e36f44078109102e14f2084c2f50e7600fc01c8dbd101e0eb40c98197037e170c6e28105800a297a01fc8b30326065c17a81bf0b861cec2e085b3007213b400d819105fa05941d28105007e1fc44ac403f8e7617042d9803909da0bd40c98197037e170c17e83a5007e041600d81650dd606440ca83ad09fe134408283a910b60c743af856b152e1e9c21f82d70a7a104428e83170212051c06f84910a09042619b8191032e29840ca8a97003a140c00d81090f5e493418c43a58326065c17a81bf0b861cec01c8e15075a08a217ec01b0326065c17a81bf0b861cec01c8d531ac20eb42688005063a10fc29e8a5f1ab50bd64598d570e7638ac01c86211b8201341d487a70a8e20cc2d985c508c61cec2e084ed1c06006c0cb8191032a2aa4268810305b2295455783e11be20074677800d008108a669b8d611b0e051c082420980361b043af41cf8cde128201fc0391b7a1fdc0828d52807317742e880390b8216ec33386710ce6130401f8747053e0aa40048015096900e60ca819711221cec2e085b307420e941c9822909d2073c174820900720bd417e801a839f16cc2e0873b045213a40ca819711220e942f28015174a073a01cc5b30b8213a40ca819711220e841d2839305d2082401c82f585ea175c1fa8b5d078a183400386670e8e1a4415742f585ea33dc67281d719cd00e600d8191032a00e217ec2fd01e603c493042fd803606440ca8a9f01da2cea114c22901b619cc39d85c10b660e841cd85bb01821b9c17e82d1196212ec2e884a70d2a0f4c2a58c9b12190bf633980c1032a065c448873b07420e941c9814d05d2179400a81cf84c2073a114c2fd0e760e841cd8229254a0b4430442298b820e8433980c10dce0e6c1c985e504520ba4382814d23c60b422e1c8b31a2d16363e688ec8b0f006c2658197032606fc2088d3b087e147c90545058742065c0c9839b074a0e4c70f81bf183112d61d083a5001206b48f383b8878b175c2e085b307420e9437284e90c1a0fec15b820885e3199c92f42eb8ce630ba05cc0b90c6907167208d1680a3006c2658197032610243d88b2300a229fa0dac6110675041600d835d0f7e041209dc04b0f6104160b2812705d6015203bce1f00360bc4717405582ca48bc1be403f80e616cc0c881930b76152406b813a803700fc20981050ca6344c02a801b1b5a199c06b80db1b1a36841d783bb09560bb41ae80770fd2215c15a8df31b664a94196924b055a092416981c5236e3652082cd9d1c72041425a84ab036a36841d78d13007e104c1e28b0b00ee0ad430043c5836a0f1225ac03f08260eea1e2cd0d007e104c17fc5b30b7623320dac01b1b5a00fc2098bb482f7124c5c984ab1761041600d86671b590156549803f0826103c6ce403f9b3a0154689803f009205ea01fc0551a26367401f8105044208946d48427043610343208636820b00fc0ce80551a2636740c981051b1a35a40a380630efe0df44ad85c312d1041600d8dad1b3a06d46e581051a8601546898d9d032e06546d083af000a0bcc66f88911b32204452f403f9b220bfc110801b007e36b217fc01b1b5a36446e58daf020a350c02a8d13032e065417f8d95078a) (q (ReplayFast.packedGroup 6 0x3e407a81170ffa03f48e18ab1203a40ec16c85d324764102012c0250bbe029401241178bbe0292055c853238629aa052c00718ee09846aa81cb114a1c8c10f402590a6470c476843f10b60ebc00284cb10a21e6c42987a7238600941e383e107ca0ee4255817905aa02ac05280fd01ce03d42c58117173902ae8df87a70106021407a8021036d029642984cb23860f1c1f091bf10ae0064003897f0eda02940ea81b7049202ac4814179a37e1e9c07b80210371009621f885b075e00142658857000e009480e87fd1df61db4024900103763dba012c8530f4e1dcc07e80f701ea162c0418179088a0f94236802482f30d94428879b10a6470c42782c302f2045c07384ab11b5029605290131bde3be2052c85b075e001400c897f014a1d0c14e8f72814b0edc0038def1dc20fbc052497f876e001c5b38ae9015602946f7841f18850fbe20f83ee92073dcc6f78ee08427084c106830318bd1d4648187510969248626d812a8ea31d4420f83b69207125c951460f8c1e240c89984cb228d240e26684d12255060e0cb8bb28273164c1b981390305188629b84108c330a2c94743298c322484310423592061e8c33187270d2a0c341a78235023a0ca4384497b8ace163c09549738bc213841eb496f975e11224b6c8c9102714d4095424388060ee428a80408453071420f8425048608a4208474b829a19cc12292330d8e175417d4609805a087a0afc81302be1822165c32b073a1d2c10e42c7858e0b2c08e4969884e4a7c3ae44a98cd612a244fc89f17f6258e5a1882c861730745ea8405184630fc1028069008e0c2c606495b87ce324c224494d81ae19b419583009277004c61049158b5e2452498c00b018a016a494c07304a612241db4607802a17940e54063840a101403145c58bae0fd430385130e8d0cc61fa85c482870eb42624111866204440048143013624961bc8d1c924307540ef902092333fcc48c8ffa923b2124220491989923fda316c28f0c5a4a6a48ac4571b55082e149820a8d6f040c91484488c333a0c30c8e788d1b1a3435b47058e0a2432489c1950a6e076236dc50b0902137c36d85730255139e2d785bd09cd23ee0b983b6917b0ae454281d711f622f2488c41f0255241e66091dd0dc1240e3318b7c91ff075c54a48fd8a260bec63782ae91f30ebc19f48f78cc6314a2c6c3af0b1923362988764919712ec6614449875a0cea084c4490211113620e83a5089a326a464c4a9094e22b626e88ab897204aa453c7b31509227e25682b916f51e56025879480df01bc65980709127120421e488f8b9e1a621bdc3b906f6120c1d245c587ba0f6c2ccc5c510510a261ee828907b502862cc80a10ec122362668b811745221e2b6812a813311fc04c488394f603e43d6c7ad119521fe2c7854a84d309a446248658d9631d213ec2e704f9218616c85c685d3036c00d41eb85d207ac08e484d87220b8c108460180921802015c2c5005520f602480af155a0ea241bc04b075a1e5240bc671102d20d6411886309a916462c8847902551b9628b86e490630ebc1d448298b2a06fa15fc3fb17aa1d5c15f85090ada16542e2812a86df0dbc0d781ad0606096a38cc719092101de202807717a909e613c85150ece09b2413c4391839206e308835111c21f1a40bc32d06030ac418082b2902306bc0d582b503a22c5458b8d66901f050c09e834b1af1026604c873e901b0e546398591085e1d740a783bb0a224a6409545658d96320419943018602087c2b2821c8fef17945e247f185220332137c6cb182a09bc2fb47e590ca23da3e7ccd9056e11e417a402998fe00a20a0c13d1a3605023e6c6111d951ece43b833e8f5f421c3bcc4e120ed016602c88b88edb0ebc025835c8ed71a4c1dd4765841e00dc0c5474b81ae0ac48f7802a865f19c4197815f0b4d0a1e14389288d230c0c08e45638a160f2c34843458ac60d140aa4745850e03420dec1bd0e611d0e0258efe8e83142c095472386de096a00dc01b05810d261a4832902391c7e20083b88dfb0efc22146e3890204aa039c48500e50c4e28d83130dc90dc61a38371023914f600a85e503962f140d681ab06ea14f2360cc9b2432064c3ae46a7896e04aa092c209046e0f0409281c702391a4623d84068cfb10340c9840e8cf310a40e2466f875a1f345fb465585b2134407b45038976140a329c51708f604aa31ac6e1080e138c1ef4621a022077480a461983ae39ea307d06920e61324836460b88720eea2b2c37500550f4e2c88565096e0f4c0958193170918060a380548b9714540cf45c7a36e48c407c41f7a3fa1ff42558c0683e707cc0fb811c8b8b11e42e1c3fd076d170633285bb897607d22d9c3b7086606fa2c3c50909c907d62c384a48037006c0fa45878036326229ec01b165500b600d802c8543006c150424f8036093a01bc01b006d141600d87788a07006c662415f8036057a25ac01b194109de00d827688a3006c64e43f980360fe21e6c01b07990a7600d829c87a7006c22843c58036172a1d5c01b0e3d0e0e00d8382874b006c90d43a18036485a1cdc01b19090e1600d83848727006c8f94337803635b217fc01b1a790bf600d8c7a85eb006c6f542d78036374a14bc01b1b05096e00d8cf48487006c6d142298036366a104c01b1afd071600d8db08057006c01541bf8036) (ReplayFast.packedGroup 6 0xebc1d685c9082a138c22984dd0c6a3d3c8848ebd2306461c0ef86cb0bee281c277889704a61f7c02c892e882b0ebc09584b922123af481c9183230e077c24e87d70ee6359c83f4279a076051c865419f806e0f2c1db410981fa240207ac3af1e9e3af40578fcc81bb037408484b5243100de1d683af006e08a48af4037806e03d2080c6330c7a174201bcd9f084e00dc17c840b0b2a08bc0954037884e024c24b80368127024c1d940f59b3e03d408084310a0e067c1dd922b0299040607a8101093609e2080c3bb01ea143c0c540f5875a40ac20a80f5020210c45da41c99452038406f89d903922602080c4bb1b3e15fa07ac4151b3e03d4080857f825610d41dd410188620eea07ac3ad082a03d46cf84b9092e04ac23284310a0e3abc07e81010f5e1de42e183ad22ca38047028d9f0c2a458436586e11476281c2aa8417108220942bf8a4c8a0f10c4280c3ff076d105607a83ad1b3e0ebc26185ab09be163c2ca859708a641dc0c5849b097612648b2902b01fa3abc20a80ed05b2268c89486a300ee23f44cd4415875a40ac255841522c223f43658a7b13c622fc43b8683056a0ae494a836f21f903d61d680f52055047e4a986ef12a903d61d68d9f075e130c07a86c9023e10d4218812b12f6137c229907701ee0b6489486730316036c93388fc81ef03dc3d686ac823f0eec4a380f50d920eb47008e0509721b342338615075e0eb426184ab0972125c4a785550afa105c41f8841109221ac41284430a4601e408a811f01ce24e43ce815b0a0e0dde1f08c66823f045408d811f127a495c4a140f5875a38047028615075e2544426916511e612e424b894f0a02251c2aa80f50f4a25242be8467082e20fc424886b0886148c03c811502360ddc49e47a5875a367c0b9859518ce04ac7a3847f00af015c48040f5928e125c4a784b909561854073879d0f4e03d4366c8fb129103d62aa83af075a130c2be8467082e20fc420884910d6209422185230d9a1ebc0b280f48a03254442688f3092e253c25583ad22ca380470283af098610c41d881bf105225142bc84df08a6252428089550d9641dc23486a307d203dc41d87a510ba1e6c2ac80e691e70eb48b2894b0cee19ec4a98941077615cc21c824d1e8e23cc62a8939028e42ea426c66509761a541dd83ad1b3e10e42188f4711e625ec49c88cb028e2c4a22ac53f0ec9114e8c484dd22cd10ae25582b501c6038434c869b192a23cc545442189662c5c33743f9899a0ae42568b4517510f5e5bc920717510cd619a821c868f01243d842b385660d1c1574373828a017a17cc531109902ee05d842705f104162158421025502ee0828453081a114c2ee80bb07ae1204208853107f236aa05dc45309ae10444bd848301750416229841105f2041429c837308aa0cac10e821f04ca0614645410585f2159c4d085dd0a92041448a49a186e6205a357c2d918662ffc35747858092013477b46e58f0a216a082c3f50772114c08246dd8dba081c0b3444d884e25a490c83bb25321134260429b85360c1c37283dc90fb159443e86b88e53198c3948696933b0ee415d83b6933316bc2d5843d0e6a14dc387499786460472496c8b1162e24b24cac0db0789264e36985110255236e30888da9317013477140c7823a0e4c00580c700b5262615a82d30299261629885290d4e09122dfc6190b7e2ac23ffc4c30ffd09fe0ef827e86e309641b84275823a00b4019424b81b609d41a9824a92ff0cac6934963899211248fb8e12906b004c95d47d1899212b40e546c58992297a318c2d30d8a068a2ffc7dd0fd217fa30dc61b1729171e21983b48a1f143c4bd437186120dc2034c06917b90efe1ab86311fdd03e62c183bf09ea20d2054c30306120532042c485019d01ce37b876f08b6349c1338cb9043601cc0544083875a020c2e380f919921ea4042835c81070eb44b188330792021c04187d092c71d8c2388081236d11668fe8def0ffa1b4c2888459025524ee1f08b36926f4a64205493188ae04aa481c49d116a2ea2476c43707691b6621286d8844f0d6411348438afa210c1c548db875e1312452c9bf15d90eae25684b286e7001c1d5425d84ba0472051c007018a24c41b980a2909f0d743cf8b14909b14a4095478f8d2e1a6c2898c6e8edb117c36b417787ce077443c81768e4711e438288288e33159c0ec854a8e0b165449b465b825610c432d86328dfb00542f286ed991e0fdc227882907b518660ef81a280ab013402a41118a8204420f5c30303d509e633982788bab160c37e412d802604b214ec29d035d16461d683508b1712b44b14589871e21322c2c3090c31156e06b92c684ab1774227416d84aa05b2273c5d3187502d62ec80b488db0c0c391445f88c224ea222c34d0e090fbe2b3859087cb15a43c743c7870234621b3c04908bd0d963ee8c6a86630eb42c242d5875a29ec54286cb1896305435485f708e6156c1b384fb07920cfc2c486ed15b10b0e244803b170d0a761dd84f70c7500a61f381dd00522ac20e5c3af0e3102ae2eb8330814b470c0bc83c6804b214c8e184cb15621e9c42b848d004a058c07c80f501fa02ac0528117053a3bec78181cb05b21754783429d8eda2d5c16c8b651c762d520e5c2d3077a3bec1e382d907c23c1c33686c709ce165c0df40a590a6132c3d3802502c6)))) (q (q (ReplayFast.packedGroup 6 0x62a065c0ed17860eb48b381d1049e45940fd912920560b6415c8a948077135c26e83f707aa04ac065802f112100d60848399040a07bc07683ad09860a241da850b07ee0ffc01d803502e63efc8b3912902564aec2cb90bb20ee0594229824910c10ed61dc83b70a1212ec24b849b093210cc464824e873303b41d68eaf09ae13741da83da821303b4084839909ae13741e883db87aa04ac21983b687ab12e447643d181da04241cc83b589ba135c1f883a1851204aa1ccc01901da148401b83ad22d2458c8b39161061e142c20385b708662ed44e5838ba2ca1cbc1c5424f875a45848b3803722c614848b489cb049e45921c5c713070f1b2c524430f875a41dc290916901da40ac01780fd061e13b42de81be861f148401b85ab0b1e2f0c4a789550e5e1bbc4a9410981da148401b83ad021245a48b18289061e0ee4815802f097641dc07e872f22ca1c4c4a9430f875a0e1c01b91630a4245a400c83fd0256163c83b818b09760af416dc72f22ca40ac389829181fa254a144c4b911cd042607684dd0211082e00e893482130fd42d940ed875e0eb48af80ed057e3af41fa845f0416138c2d980f50fe20422105c3af075a457c07683f5057e3af40e884c32312082c66c907f226e0b6461987e90f560b6a105c3ad075e457c07683f50b3103b61d78037075a457c07683cf07e20f2c6d540ed875e03b48c49183006e4614290918b0416461c4e5824f8e261b2c524872f0ade0ed2105c0ed0416093c14483af075a457c1ed8cd9000e006c1064289875e0eb48af859507aa0a42127c3af075a17748af420b875e0eb48af800f174214241d783ad22be177414440ed875a0ebc8af85e109c6136c10580ed07ee0a42076c3ad075e457c076918303a23af4127845f075e0eb48af907f09c60f841f883a5082e0eec33085730d2a1b242fb889505eb1ddc6b39038849f0ebc75e83ad22be138c26d820b0bc2093c08480f505220fc41d288e7082d0a4622781be849f0a4422780d282130ebc83f9039005e0422105c3af20fe0eb48af800f07a2004c01881bf076e3af42428433071640e2076c3ad075e457c26d84e30bc200dc8c285212316461c389871d01da082c00a83d5001e004c1088fcd07320a14148873113a224cc03f8a18841700dc29083ad075e457c2f084e309b61c740768255049e15fc608820a849f0eb41d7915f04aa105c26d871d006e4614290918b230e1c4c1278a43149215cc3988a0706ae187c4e2424f875a0ebc8af8255082e00dc29085e109c6136c38e80ed230a462c8c3871320fe460c7108e1d0d9e0c3c17a83cb07ee496c75e83a10956093a1d0c551074215cc1dd43a1875e291c5128a1913ae254c328858501fa2724258861f24fe282c41283a10afa28fa17ac3ad075e457c12a82f518410ed62b983b4861f0eb41d7915f082e00dc8c2852123161c4c33d830f0c5617a4523856f143d18ae4ff856f13e90c3e1d683af22be41fc27183f724b63af4127c62b1296093c4a940ed875e46148c591870e2641fc8c183ad22be0e3c1cf839706060c3c39889e712a62924076899f030a004c5fa8a470bd227fc1fb8ebd0c5703f481c457fa536369c14986068a1f16dc2de850e8a9f2ca421e45218d1e0352287c4c108a113be2778a4313fa17b44dc44ef89de26ac2f489b489df17bc2f589fa88cf119c03e84e5925e19dc4994467933619dc4cf445382ca2644484807f130d11461f883b8882f138c49040d582be03541d683af0db2457a06ac03701aa105c3388bd0882f0eb41d7915f0a8603543a882fc882b0ffc0954373875a42ec8158f4702b609b60a3895881ab057c06a42539fde087a0bccbb511262f0a087cbb508a22f0a06ac0dd01764a946cf85db01aa139206ec3af075a457c2ee92a481ab163c44240b791ae0354621839118550166212891080af1d9c136810e806f00dc6cf83af075a130c06e8057082610d421c843112f604ac2bc84e30b2a165c22984dd1e9e41fc02c918702f20f3c1fa83f70762460c6608ebd0d96285451d899b04a628842a78553139e1484621886f125e212c05b807d088505e61d78f4f0006336489b82d9082a001c00780131d7a033c7e680f51212059448b90c902f204f43be8372882b0ebc66c913705b22f5c8c186cb0d6203dc0e881dd01f6011475e438b81ea042216dcb792071094e51d8a4d0dde29243158644833f1b2c07e895080af015c1dd405987c600da02bc0370eae03746cf83af076e0f3c1f884b5115a3af402b903911ee41fc15e918b01fa253c4aa86ef0d0e254a02bc057009e00dc1db83f1096a0fd41e7819f01ba0ebc8c3805904a61c344e54253809e0eb451d8a15140e15f4233838b123a20fa02cc037076e0fd41d780dd23061d5c75e8e211c3a0fc425a819f1b3e1b3c365918909c641fc095855120720af407e8949128e253c233884280af00dc1db83f1096a0fd41e7819f0eae03746cf8615075e016416d82530256154425c857120723d3c75e9183230e1054365918924d241fc15e829d01fa487c49c8057128d10561d78a3b142a281c4bc857d08ce105c0a38db5107d094e01b8615075e0eb42bc84e308a613747a78ebd2306461c3658a3b142a281c2aa84670a9e105c4e7883f1886212449780af0885016601b83b707e20fd41e783d107c2067c3ab80dd1b3e) (ReplayFast.packedGroup 6 0x10a4213842500b2037c1d783ad1e9245b421f84131d6203cc0b180610dee3f02030c003075e0eb4057808b0f0e1dec030811f8442089410490fe81e70164200817308f2102405d8429084e109406f810b0392203c079410b884a10a408f83b881e70ebc1d68eb1205a03f47a490bd02b6051c4b88959127203cc085830512c1032e7e0902d101e42f40ad80ca83930eb41d78f4909e2179c200902d101e42f40ad814712e225d44b3857b09aa219c41d83ed07d20064239847512ee09ac482411f817605cc06b83ad075e40b428a8f49217a056c0a3893912e22564077907881bf477425b84030ca6146420084a3039e128406c866b0cca1cbc22d80cf02fe047c0ad83ad0392037c4b88959054624e4077907c823f0eb477e90331cfa3dc4057839881bf0eb4184811f01be28943778a1c86133d340a390c683930eb40e48a4d206a40cc365902e823f047c4a741c98392255216dc003015e07743ad42c39256245c2f4892e854725c44c086a112f10a5e1ee8007052305040bf426d82ca267a127c3ad137628644ff8441247220720b9c41f084a00740b982ff082108a621480d9101d04f600e82ff027a10940b98410827b007409e83ad07620bfc1d7818b22bd082e0ef81dd221214f489b413d803a0f2c1e780ff806e36aa00ec0ed006e0ebc1dc85090ada04ac414801d041610a407f88ad19b2105c8c19137231241fc16c813d09de31bc4ef89db0bda26a209ec525181d03fe1d783ad22be2f0c26f824e81ef0eb41d7916b03de13bc56081aa803b0ee42b68509105212d420980ed0a4200dc261813d115a336415f85d71c86105c306864f0eda1b2420883af0b92462c8c291371d7a462483f82d901ee1ab400e80ff11861bbc311413d877215b4284812b0b2e20a425a80ed0a4200dc1d783ad041610a48af916922c62f0c24d80c90e5e459483b8c6d0e263efc50c899f00fa059449990bb00ce04f2105c3b90ada20a425a8037082210f20f7c3af075a45b487f83af075a17247a4916b044a13bc3278ac1034226f42f789c482131424455401d924e00744fc40ff84162802076c229005d02de7a4916d03a243fc82d87d7237e06dc124821b1aba2af201dc4290cfa37ba01ac0db060202a418d832304b60a5a017c3ad007603b401784d71d5e1364285830e805f00d407f845f007600bc2db80ed051200d407f80130b560f2c41a80b681ff03b401784b90b6e16ac01d84ed07420eb401b91630a4245a41dc83bb0546101c38986db22c900be1d680ed007603fc08490771d5e00dc8b1852122d200bc16d82fd03dd042626e8451025503fe01d803501da148401b84bb019222b4009825481930eb408490768077367c01a802f018a03b41e884b9115a04ac26f803a818b002c1ff80c9008100ee1d6803b1e8e00dc2768291007b07641dd403b806a002c01780ed0e9a03fc01d80c50a1613b42ca8b0c806b03b401e84d707a222b40178035112212143ab4035807a03b426b83d1115a0fc401780370a4212ec25c872f093209b401a87f106120b0c1ed83eb08320f5407e80c1139609bc4a886cb233e1c4c8cb441992a600744ff43eb81820e1e2908ec7006e3b043898ec513960e1c75f43db926624041ea80fd1d8e1c4c76043d5a1061c4c84443099fa63b0c7aa8309015e24021e8c0ed07720eec1dac2ff03150e66272891e858740f48218eff1cfe3dcc38982c28717199458e857317690c268428ec301fa40fa137d193231a1c4c8c740e192a6292449989ff148e00742f48ebe807b09b401a80ed03a200dc1d6916707160c245ea916107320ed48b2824f13961b2c1f0803d1442254413780e120550ed65da83b903b22eea1ccc3ad006e458c29091690e221c4c8b2866516390c261c583ad006a3d1c7df803722c614848b4826d01da3abc3f880af061224cc38991650cca1a6c34a8a910c0a0ee2184c91f0a4200dc1d68187120a40ac07180df121e24041848c3687170eb401a8f471f7e00dc8b1852122d209b407684bb09724594397871305223abc3f882c3815e24ca148c3ad006e458c290916901da12ec8b2871309721cbc14881fb875a45948b38405198207ea148c3ad006e458c290916901da12ec8b287132056172412783b7040a104c87e822505721f12136c0ed0a4200dc1d684e109be13643bc916922c63efc13684bb097204248b2812b0e5e1c4c1ff83b70e46121450c893300fa01fc148899e84db0eb401a80ed09c200dc8b1852122d209b48b2871305470eb47a3866b07760ee40fa902b090210f406c85730aea42ec0a3897c84db0eb42708f471f7e1de43358037176a0ee40fa8481087a40ac06c857521763334065c16504d900d60768521006e0eb401a84e109be13643bc916922c63efc06591650e2603fc08483a10b6e1cbc51285c707fa158c16182a3143224cc233807f052324944e84109875a3abc8b1916922ca1c4c25c82bd0e5e0a4481540ff875a00dc07684e122c614848b484df09b2032c8b287130ef2013c00c8109092e12e4095872f205600bc232843307fe28fc4a98a0b13fe03fc2aa83eb10721062084c289082a0ee2065c4bb176a0a2437183b8806b03b41d68109073200d401d80cb21f907ee1c3916081970eb48b3803722c614848b480ed20ee032c285840509da45842d5858f03de33041c541ef8976)) (q (ReplayFast.packedGroup 6 0x7c079872f010e0ec40688479090612147238973016e241c03f40d180ce036407980f6810f036407984a30a6a11448f4812a803f19d403e804109c2021c00e85b70902120c2428ba10e5e27fc7218933003e0e1a00ec13d07ea0072043c07d09ae1384020856d076222b43978483090a390c0a989cb00ff0af4070407d80ce036402083ad00fa232c8b2807f006e1484076816322c645a438986730316318c1d8872f003a28fc50c8465090615f41278a4680ff083c03ec04100860eb47df80670ace1a4c29a854122d2021c8b280d101ee10c424291630e7a1c4c50c893300fe01f44e88761133d034602083ad010e4594033854122d2159c01b80ed05fe125c8b1873d003a1c4c241848513fe291c4dd80e30bda3abc5ea9160810f19cc03380d90b75019e0b980d102e6083c0b98bc302f2035408f85930a6601041d6916900861a4c2b3916521763efc7028e01075e40ac043843922c61cf438989ff146628644cf846900fa059407c89330296019c4be408780820eb481590bb00863efc7a3815b06e6051c4b5807d010e24143a2895c823f047c1dc417981aa01041d684331e8e121423c85af0b6e42ec0218fbf2056056c0a3896b120a01f403f837318ae25720b9c04100860eb406a8fbf006e14840b1916322d205cc00e85b7086612140bc872f22ca1c4c4998a1900fa33344cf417387620ed206ac0d502e612041fa813c82e7010c02080d5199a13840768521006e00742db84831c862f0c4e5872f09de3f3c865908104de09b20b1c043008211e4382801c826b177464740d581a204d2067c16301aa1b2c06740d581aa28ba0b1cebf01fa40ea09ac135008211e42ee845d07ba047c00380f3252504d60688e50819f3b1407e90408197010c4a4893d019e021c48080cb127d04ce02180411ee639b47e78fd51efe067c7e941298902394208cc0cf1201010e08c804308f204a41d884b710520fbc1074129823204a41da83b88253091408c411f8ada1a9a08cc04300820ebc1d6846122bd03be5f881ae81ab03bc4cd404380820ebc1d6804322be004c5cd918301aa0f8424083f7027a3af417b83df226e17840ee918920fe30cc17a87e881ab01041d783ad22be2e6c1ec8041075e0eb406a915e8217173c03486e7072e0c346f040698b9e223c034869481e7159c2b684a281ab095409e4043808620d402180d508622cc406d804101e609146588c2d019103ce02180d500820eb42188b311d5e120408c80db0ce6318c07188cb09760bf2071c3ad0a4245a4076916322ca1cbc389812881ab2cc406d867318c603dc60d88350a06042a021c0431836004c00585030216038c07982448087046406d807908ca10c421984810266010c06a8cb1023d010e08c8133090210cc21885af08ca036c3398c6300f201042a58bc3094e010c00580c8826716bc00988d68087036c3398c6300820eb48b29163023e148407691690e5e010c3898eaf025324cc4ff801f803e26ea08fc041075a458c7a391652176381470080db0ce6318c10787190496056c815814712d625c44b3897d0b0613d42ea871716bd046624280db0ce6318c60d80130016140c085824501c603dc079c4b701e5042e02080370a42007406483b481ef083c12285350d4d03ce02083ad1d5e41dc85d80db0ce6318c1078245032e0324815843901fa3d1c0ad8147127100d6339803481c719cc06d82452456172c15740df8ce6036c18040d187620912067c93d00fa2522065c4850e7d02de00783d881630ebc1d6858309a5010605d8040813b12dc17c4097845a1cd41a981ae80d30d4c39a4041808205cc034841f130a1042034c42708520ebc1d6916d1e92047c1d783ad00d2109c04b8543140a45cc8b6817308261724816809d0656253406b91710602199c8b787130c5228cc528897d11421a84440867f01c61a0204ec1350669025e1d783ad217a01a428e842722da1094214804102e6104c2e480970dd602c45028593013a18a44e4899f11422024470897d02321c0204ec3af075a42f47a48003205a056c0a391cd13021e0437887ec812f0eb41d7851d1e92000c2e49173065a205c83c8133205a051c8e6896b12e225943c087830b061efc45181290c52189c1af8165067211ac18c8819088501a6020841080c312ec33284a08083115c05d840908f205cc20983af075a10a4213842500b2037c8b68f49012e45ac04e806121fe032c758840300d2010428a83b880d3016405d83af075a05cc23c84090852109c21280df082645b47a4809722d6027403090ff01963ac42018225019e44ac0eb80b703de269428d8069008d033e00682690309018606f84f11b86018420183b901ee14540fe804101a20614121838d000e05841484061875e0eb4030916c813b02ec0b98479081210a4213842500b2037c1d783ad22da13c4209809d1b86018637b83af075a3ac47a4843f1f82033c0578061124e248c49a892f0b020db435092490fca134a065c3af075a089445c87dd0f06237422d8fc0813b02ec0b98479081210a4213842500b2037c1d783ad1e92100c04e80090016032c83c409d82e611e420480bb0852109c212805901be042a04bc17308f2102405d8429084e109402c80df080203cc5ea8513075e0eb403b912b0ba6183410280b68083025c04e804081e705cc23c84090176) (q (ReplayFast.packedGroup 6 0x82c00f80308133022c1d783ad22be009c079801d134e190404c82611c86242c89b803101f203d2013c08b075e0eb48af8003004e0fc41db402781160ebc1d6915f000603dc5e080310eae3af400a913703ba177400e8027043619244d3828f0c5a4a6c6c9820c804f007404583af075a457c00187571d7a03cc07b8bc10062005489b81c30fd21ddc0ee825901a603e407a802712160f840768e5081f3022c00e8003075e01c41108239141e442207bc08b075e0eb48af85dd257e09545cd80fe81e7022c1d783ad025a457a077c44d0d81038e1ab890d081d038620580dd889624c206ac47d193502f68f69219017a18da037c4b901aa037404e806f08fe103206ec4b70972141410740d58a7e083c47d91ea81a30d3c16880cf873e091a065c6370c6602f61ab80bc816f027420740438a22010a054c76f0d8102362d585ad0981007600e808b80ce000c3b7867c810b19f41db407b80f6010203ec529045d01ee25b89f080831034207844b05f1007600e824900060ebc1d6915f008230745da916122ca01ac25584b7097201ec87e83b707c20ffc095857900fa07440d682fb011604bc8b4824d010a458c5f38713148e17ac524408b856a09c41d6902b22ca381470083af22be000c2ed85df22ce44a43658a8503b606cc50388b7117621e446087a10be229ec35580e901d611bc261836b09f20524043c0f7217501f600183b707c20eb41d7915f176a459460e916100fa176c2ef916722521b2c2fb88970ec630cc83b407d80060edc1ff812b075a0ebc8af8bb522ca04bc8b4808522c601f4397871309be07ea042c3ad075e457c097800300ff08ec14e407d875a458c1d7915f00062ed48b28c1d22d21cbc38981fb137619ac38e86bc80f70eb41d7915f00d640ac25c84ab00062ed48b28c1d22c20ae403e807b093a1f6c4408a850d06459c364866b0bb61af203dc3ad03a201ea03ec3ad22ca00dc29080ed22c645a43978713137601ee0eb8233225101ae00183ba80830104033c003076d010600e8041075a0ebc175915e808300740208249080e11ec243864a80830ebc1d6915f096e0104021c50b048901061d783ad22be12dc00183b2803b092400e81e680630ebc05d9182803b0074017c67324a50076124801f000602ec017801d001e1b5c10d828f0062197c1db4031875e460c1248031070a084a00ec249005e17741d791830c9e000c12a801d006e197464783dd01a63af41f0803103a2084c033891b01e900c61d78ebd0492082c4858c8d01e9007612a83af049200bc2ee918315822fd42bf8293052a06ac0a9910911e2149400e402f8bba004c23087d3173e00dc5f2929a803f000c5e0401d81ea242a001c3af075a17242098041003e457c00e803100060fd472385d70e8e15b4017824904361174110812b0a26171430684e70c9e07448c2843d03422ca4884402f80820ebc1d6801f22be000c00e87470ada41fc1fd8ebd1c8e00c422e812b0a2a171481c864101fa24fa001c01d00820ebc00f83ad22be04d400f8041075e460c001843700fa00bc0218b290419010e00e8041075e010c00f83ad00d6457a017c01f00820ebc21b801d075a457c021802f226e01ae15b82f708ba0642017c041075e0eb400f915f1d7a082c4da85dd086e00c400e80431f9a1494069802f0e9e442403f89a5141e01ac124807b0c92087c4c1845d0272064414b407f8a4a007c02083af0872461402182210c3a211c4dd822701ba061a03ec003087200c4292929a800701041d7801f1d7a460c00e83ad22be010c04280f5005e0744001864f0526303c317806707c20adc077820c80cf17d43458026805f01041d783ad003e00bc8af40038086021400e801f008203d449180670762247c27983e112560ebc7a78ebd23063f347108e1d075a457c209800303a2009c65f87750eee09ec3bf924f112a017c2fb855d068201f417b843f0326022c04689270b020da408d852310e221b43ea885f0da212ba03ec1d1003e01041d783e11d7a010c07a80270eee1fa400184131e9e32fc1108603226d019e0218085003e010407a892b075e460c00e83ad22be0adc48b82c30bda242c10683110772084417d828b035d00c600e8041075e0eb400f915f08f204a200ec041075e0eb400f915f008603b400e843309061214721815323063af407a802f8416242a00fc06700fa007c24083f5027a01fa00fc01f00fa010c020802f01da138400e8433090612147218153010e3f4c7aa89cb0061021e25d8450805f007c03e806701b2010c0208cb101e6021c7e984b7005e19cc10780f707a610cc24184851c8e02dc7aa88fd0063463c76180af058500be06c866b12e611e44b6401f8cea01f403380d90086010400f802f185a03cc03f82b7010e12dc06885af08f210c424184851c8e0f644b980b70e5e1c7401880e102660f5405482110722061406780ca80ff0364079848107620fcc40984a2803f01fc03380d9003e03cc33a80f700fa01042de8479086212042418e4712e61b84277918c803f19d403e8041006e1484270801d003e12042418e43139613bc137407f8cea01f4020807f01c61484270801d0902120c72189cb01a9038e03e806701b2010461680f3010e0ec410780f707a6120c7238973120e0356277919280ff185433a807d00ce036402086eb0e26) (ReplayFast.packedGroup 6 0x31e4009406383a203dc86980ed0006433403181ab044206b415a80f9219e1ecc07a40f99c96018a07bc013215a077414c90ca81eb000c04f871308262d3c34240f1870a018a076c06303a2207a031c0c3219e42b484e80632196075c022904f200a240c4c682b901e22a52061cdcb002502062f083f7001e0202014c4cb005102061ee844f09c606fa031ce3b0027020400990d1215a0114246904f099a0b6480280632196030c14690ce81870b347258d7103a20a0461980c30fd212ac44c4063987e30745ea806306160b342b682bb0b7a10f2040d09d008a434485680812196075c82784cd18661aec3f490cf23ee0f8c61a90bb09561fbc0a840c992064012052c1a30fae1f6c8ef91c310f2230444082d48103004c02290d1215a10145ea82bf095642ec2648bd910a646fc460904f05b230cc35681d10d92174c3064013a1a2032407690cf1d1a42b40228013219607745d3904e804313241f38d631561004e8568045002642ec2648021209e0b64052815110a629a2010c0132176011426481d1035a401415a84ad248229d442880210fe9004e85680450e8e02ac2558013209e16a44468f91099a02040e540ed9d1a42b4022801b1c96401457d81d1018903268568e8d21a2011484e81d5200a032486780450cce393486583e3217613241f38a7d0235032625682b9093a240c54a87db0d4a1ce2062c4cd05b22de49188c328133132413f4083800616c2022c045018a4324041809903121d2c1728067059207e408e4099808a020c8688099026642b204cc0ed2176413c26880c921960b6407f40838e760314864820f15c6011486880c92196020c8678099025242b204cc0ed21763a341f380f90d7d020e33982cd058207043c7816f0889011639d804521a2427457180f7026a433c86480c5048a12ac80282b90212432c3598618808b427486890ad018a432412284ab026a433c02280992195011684e90d1215a04d486790c9018a09143398ae3023212dc2029005057201140e88207152a0b4c0ab814c808b434408c80ed21764324827805705b21344022808301e904d686480c515c632c208cce8d03aa03e40dc87e123be0314864824509760462099c5df050503160628129a192047e339925e823709fc46a85be82134324339926681ef069474640c581ee032486580ed217642b426190c90ce6036c07f90d109b2137c82781f5200a015c08480291d1a03140418f908233433c24e9004821b140c60d40ffa192036c33980ff213a0ba48678a7b117e21dc0fa806709562a1a07fd0c901b619cc3db87e7118e29ec2dd90ce81ef032486580ed217642b426190c905a62b8c339814d056607a407b82c503ea401425c84b701fe434426f904f00ae00a4746808b03da265a014c0fd005103fe85680f985b2413a07bc0f721a2176c07b923b21a103de26180c9219642b4571909d01ee433c35d904e81ef170486440c98ba6032207ac00b1f2103ce07e865481db1774064d2df219102c611d87a2813322f480240258d3e071c00c8667059a02645718afb099a0a04061869709560a8424882e3004a0dfc3c990ba81330b3433382c10f1e16240f5834d0561022e2018414810f12b42e6407f88f2221a035c2d9010500de2c7874080632b04323402780061d6200fc4390f750076262800380060edc013808b075a00c48b18099003e01ac81584bb0972000c00e80370c761ccc1ac84f7069a0c7c4af81752176051c7a34037804e022c1d680030062458c00e807f21fa007c03584b9097632d424380370132088446880b1010d0076013808b075a00c48b183850116009c1d6801f0062458c01b8c2d217602c4097809900d612ec8b2801d22ce000c87e88d1044218dc31d85f90e5a1a348b087b513a902c6013808b075a00c48b18099003e01ac25d9165205612ac00187dd0fb61e8444091e50d0a3d1c3888c308063009c1d6808b006245a40af801e8133009c1d6808b003e01ac25d916520560ad415c90fd00cf19cc06d814d06de0ac2018c01f00d612e430a84bb0dd61cbc01383ad01164594389801d00060edc0fd80c8803b007c0018bb5003a009c04580370a42007c26f800300d6042428080c8803b007c06d801f0e96022c01383ad003e19ac0018bb5094a12dc254803100ce02642f1912922c212e40958535217612ac815916505a60b94170801d056a0ae4945827721f9007600e91b70fd21e8404583ad11fe479487e8b291e8d026635e8aeb0d8d019e013801f006219ac25284b70306000c5da8c1d0116007c0018cb7019100c600f866b013212940338030813316f42d78027075a022c815801f0006001c1db80d908f612241ff9077021a235c0bf8eaf01fa04647df40678006170a018c4ab0b7a1194001801f176a009c04583ad22c2019c23d83ff1d5e02640188027075a022c001801f20562ed48b2869f1c0a380400e827d225207740e189ad137226c44d787e90fc21b3c2c180b10f42477c431849d104643f42b08bd3035902661f0808b075a45842de902b003a074438e827d2252070c3f487771ace41da018c6e905f60c1c16f4027805e007e04583af075a457c0018757004e10fc1d7808b01e63f341d6915f003a000c75e801f178200c404c9137041a0b6c5948f4e8133022c1d783ad079a457a00fc08b075e3af41d6915f0132))))) (q (q (q (ReplayFast.packedGroup 6 0xde01b8e990cf208b4796403780e6096433980df0eca0c5428e80370cea0f9417b82e70e760bca17bce9f034a0bdc74d42f384b2449c0d286c1224100de3b2852901be0c6c06d867304b21cec17982fb097632c458e8093006e243421383b285f70b9c74e42f7884e040464d42f381b60bca17ac427012600dc1d9429d82ca0a72179c5c122450bc622a894d073a446412481510ec62ddc82f42ed832e1122173c17702710b965589229033d0b861f3875e85bf012411342dda3be23e216dc611232507be04187dd117104a61f081510ec60b64619812903dd0b567bc81b31de50b46025801c8423012410842cba112184484142c788aa3e6a161c31501bd0b06308815085433ec41508fa0857b06b416e81ae856f0cac5a089c71c1d0a4e3bd815a845b012414940e3845a038a05ec427017904662eb81188127107c04940978ae6025a114c53f045104de0ce813684c712b444f4257954e0b2c1ba839c84a7205c09b82592212096409b8c1304b204dc06b801120ba131c07c411181b20442011c0fd004504de12c8817026e2fac58180db230504de581881717d60a8412c86eb207629b4840925d2496092407c9191145a45842658253026e463a129d24b04ae098c3d1832d0ce20e0c8e082c704a60ab435a87288567472c75f420b8992082a09bc2b9095a2ea442891f70f36477c43b817f026d0ac604185fe83d307a44584111822230b2150c25905420cbc00842a1902e036c5f5825905410a9e2ee800e85430a84582804d09fe20cc42d8c79054e062c1139190854f2cb4127907e854729e461942a1960a01340b187a7054205943478c7922be2e8c8b342a18d1e41da07cc12301f109fe365827e83cf079c619429d89a20b64441429b862a14740c94299805a211408e42878e1215a439b4071850e01c214bc5d70cb204620c6c2b903190a560268b088017002c0394293815e0f9c0ee8291931e056a146c1d5190d0a2e8e58072850718dc1f08bf884fb0124002427b8a26130213bc0bb1f3d09c6224826fa3ee48a4264866884b319e412c426d91c62bb20bdc4272432326c28e843f02f509ae90c8c9b0a3a10fc906426989fe1b1212cc67124ba0cb43d1924b23ae0efc38442558a6e0382127cbd9162e2fda126c4ab17a9092e025804d1dd5062e268818a848b0b64554410f87c2305a063c0c707262112030c10f00c106e60f381b88487013404142398096089a0c5c2d9031508ce02682268427176c109422fa17e1784871422781062a0a109c5df216d0846041819e841f07ec24a420b988211220b9c4d102e5081636581df0bed07ee42b814c83e3088409a41ef915204e20f5c2b9030507a663f8d6683cf020c3f441e3844a060a0edc1390bfa052a001c003114d073e001861a839b000c36a41cb80062c3a0e4c003109d06d600186b88367000c3ca41a58006206a0d1c003107906860018600833f000c0da4055800601520cbc0030fd5000600180008327000c18b41918006168a0c5c0030ad5062600182a6830f000c2a34183800614aa04fc003013d05fe001836482f3000c24f4173800611da0b1c0030751056e001838882af000c1be415380060d720a8c00306b5053600183508297000c19f414980060cf209ec003067504e60018332800b000c002413580060bca099c0030f91044e001811281ff036c07f412983a22fa208cce4323e217145df410989921ec207fc4bb1962232c1c5887e81f31fa45bb400f801e1bb2064c0030ea5004e001835b0fbe075431880128187000c38d408380060bb2031c4c307c225ba022c2d9010500960eb80828027075404140118026177c92e80250022004c869861116ea4332012c013008a177c012404580c60b9c0094025804a432c86880f9219e4274022904f07f2401204cc2610e41018e00980ff2196030c6f380630bbe004a031c0f9219e03fc86590d10d964274009804500c642ec26480991d1a003406440ff80261764012d25d004903260e681d10191009600985d9004a004207cc2f1002503de13086fd0c0e05b410940c38022004c02290d30c2243346b58c6904c231dc7c88f1b18be003402490bb1d1a413c1f384fc804b434c30890cd0cb246ea008c013018600942f182831d1a011407c90bb01ee433c00882d3209e132c1eb90048023000c02280f92176004c06180250bc60a0c746801103e2432c1f3833b245222c482740118006011400980c3004a178c1418e8d01f242ec0d581cd0442413c00884cb1f222a0420982f304723c6a07cc013004a0b9c07f40f79b96009686880f70006434406180130a7a07440f890cb004a433c2b283e101e31f3c1db40258026030c0f18e8d0a7a07c401290d08187004c92380c3217603c486840c38006434484e80c3219e03e486580130bca03fc169887d0d72077c2618c8f1d1903fe97c801281f3427406190cf008a434407c90bb089247dc920900481f3004c2ec90cf008a00545d283f50986401448181d10fee0a6c30640c3a1a2030c07bd0bb01e30114076c4c90841030e00985e5172d018e1e680138026018c07890cd0c2231e48694063808a40140098063010242ec06190cf095a12cc265904e80c7000c0229005002642b4746806301e2433407690d311f20d44041887710ae0b4c2ed80c3219e12b43898ba90cfe130c36486c281db) (ReplayFast.packedGroup 6 0xdc01d80bd02ee07bc13881f30c22406417a8f3483e7405c17a8f2e83df0c3c79841778ba6446c88b8f2d0c22067c0a880f7032e1d8c578909f06560e745e6824901a246dc16982aa810f00340b6817702c244248879111010e404a0bbc3bd221200dc887911120260dac0bb40bd8cb202f20cdc0011e5505b60068129805e0bac01b40f789a204a435b40b98cb205d4120843b017101de6178036801b047c39d800c802b09dc7d0400d801a005407b8fa0802b003400a80f722110056006801501ee444200ac07702da177c92e8015001a234c825880120cd05b62ef925d002a00340cd84eb01ee00440d4813f02ca0f1c5c140f78e4a05b200ac01501ed061e54c8162801b047c00640b58eca0a6c06f40a1900604f204cc39d16820284208407784c20e72006c00d00ee07bc130872502da0e740088fcd0e4a1cec2ef80b5172e02640c388971d7a46248c38205230502d60c3918b0582461203bc0b5001b01dc0068c7718ca098417181f30636086411f88c4847b103420f8daa81ff058c8e180ff02a502d639d81ef077a0984392816d073a13ac008823d1faa1c9405a84ff10b620cc762836f1562384c8d8423d8e4a08f405a8fcf1cda3f5c7bf83e7189108f62648261078e0134084831d0a3e10fc8448fff02ca0e8c11e4245899a2e2211eca77169507be0f783cd0e4a05b47df41ef879a1c940f780b58bbe098461789c3043e0c8c15280b506d107be130839d06a600346aa821f04420c540b6823d0022064c026907b03de3a220b6c2611aaa270c1ce803b048a05b41234015802a02aa114c04d1759022e12a808a82c3444c308910c8283036429f87151576115c1148425028206141c6816086ef18444ad43738996384a1b7c4cb0992421a002c005049d0db673086111cc50dae21c8cb7077500e62658038849f20cc12743698ff204721b2ce750c2239ca1afc7cd1d9d0d7676f86111db5078e02481e2840b0f9c102435b932a01821accf9300963ba2136c7a123ee09b21abc7611aa10d4e1308d5518ee3194236821e86a310a455d429183be0a421a7c0011cb50a4602482908683012411281ee852302bc148433f882604d219ec4271615043e0e8810e867701240268f188673012456a412f8bbe04ba19ac51d04c50b7616e8618866710d41d943198b6e16f42604289830e1532095c5cf04ad024e16c848a80fb0cac2d391ef0fe501be1448439048205d43c8807480c301bc25d866500c201f41dc80930ba214c4095851700d10c5e00286c4861f1324024803886170e747f78bcc861309bc0cf43058cce095a038c43918ce09040388c8c834b0694247809e85fb012426742e180960b82179cf9d00923c9a14ec40d082214e402c4253a38603fe42b817a80df109c5da4037806e01bc87e8259220e184488180a9884e02a2037c06f21de00dc07f829d04a6444a14ec06f006e03fc8848611221a1cec888901309920a740088e1310a6215c8e182e717ee0ddc795429d84ae0cac3338d2702ea443c7d0817785ea3caa07fd0ef02be19cc12b80db2216444c308910d0ba21cec88880ff221e05dc7958439191a07d431f8cb482ef004406d804b02c605dc74b91cb1f420a7482e402183ba0082037c03700de0bcc878825921f6184487a921919361cec28e843f241a43e2179c0db0ce6205c87d861121ea09f621385d1176a0bf2037c06f006d05c6179817480df0964037827d223605c433382591b96449c33c84c91e6a095c52f8ac32151093e42d824e82e3096480c8259224a446c0b886791e6905c612c911d02e21cec8934171895a09643e88171009601241f390a91f5a3a7c06b91ca84fb01bc13e86670c2209646e5867904ae0914851911722423cbc180c51f0096042217fc2d30ab50bd602487d084fb01bc12c827d017a326c1228641073909f63089117223e405c30884ad04fa37cc42b82e70cf23cba173c04b02a509f6851894d065609f46938fa680df0bfc037861101b612ec65888cb05ce01f417a4105820a010217fc2ff00df115412c90a901be1d9418a851d00de3cd441b901885ff19cc12c861105ce174417ec427081a18f405e40b7884e141c05b83ba85cf115485180df0eca0c5428e806f1e5e20dc80b406f919e10a43fe806f0ed509162139219083a152436983ba806f00dc87e873b048a43fc09e91f7220a19e479480011f3e1bdc28e88d30929091622a909b21da04f40cb81891e52233c7cf4037806e091488480ed05cd0bee12b8010848b0914173c73b22210916877813d22160b9c74b80db048a472c7d042458f5619cc12b8011048a417201bc0370e760bea13ec27d22410bee09e809504de419217bc51f106d0bce639842f191a0e5412083e50c710bc628f812084fb13240fb8a5f04d609f47974095827a47dc26586570b1900de01b911521e602547d2828b81b60a2a0c7c3150a3a06ca04ac4550312428201bc03721e2115409e818f1d2a036c40b8094831f48a422a909907ce2e4c21f87fd032e3c9a01bc2f104b200dc04a818f1f4608b652c91ca831f0bc412c8095213e417c2c887a9048a1cec88c409581b6037c3b2810d23960c5428e86c1027a05343e088e1031e02547d68fa90f8e3e9a04ac22d012a41840d29066831f42a40c78700845b429404a9062806f01cc01b8fa31cce19cc17392511f55)) (q (ReplayFast.packedGroup 6 0xb343338098814f0b34333816f03f20e2c0d7823702d204741c8832317161b9a04cc1af035a0af41888168812712b41444017870a005a02dc6111de500ae0bb8bcd073a0de4015855b11ca008629c8098802f005c1c58021138e00b2028d0db16ee414201ec203005a00864e3834b0435005e0a78051007a271c10482310346008413280930412008410a8249046208840e28413138e2ca40ac802b023a06b40e88303036e0aac15691bf0b9e19b4116817d017608f400b805b066e029c09886fb02c6012c0268ef2812700841328249041200ac12381ac804308241188221038a104c4e38b29043e0c54191811d058a06b40e8873b012602ec00bc1b1045a005c004805b0386029c025804d04963bbc2cd80211de1029e05381a7026a22740628b66838708b40ff8219000a166c09a8f0f03863d3210cc31d0072020c152819f212d07fe05381a7026a0c5c2cd41a79e323c841848f24814f3c8c09a8f9880b70db402d835d05360d92049c0bb0e762ca4116801d01260cec1718ee48127025407682291f0d016e75b8eb31d122e9c75c40519652271c0bb8bcd073a08c41bc811d0056029a01ec14f165200f40d581af1ae60b2402881ff023a00b4191821880a300f40d781ab03622fc4142834e807b08dc01e8203005a00f410181a6807b08dc028803d070e0df422381b1074206b415e81d1125230441c783030546016c1248215004e06dc15682cb0fd246fc33682670f560a5c14a859d1746024c20d81651ded016e01e805a854700f400882af05961cec02d829704ce0a8c0b2859c855f0bc4008405b855e191c00385dd00b50bc673f8ec305e23b1a0d3c231046e069a0b9cdfd0b0e0ee20a7cb29029e271c104823102e6068e101839882e701440e28413041208841cf81b1057a06b41818173017645cc8b6809f22dd05ce11081a30ab6088439d807305e605cc00e81350abd0e8611889c7058a0e620d1cecd1d96027c767414f829e068c59480510712457a0d1cb2900a2053c0d8839f035a0af460883031d7a457c2ad812d0bba068c3224399823a0c8c304434f873208621a5c231034f069c08e41a3887e0a5400e859d05960d2c193816503450a7e2de83fd1339053e0a7820300a230bc594873b053e06b40d781ff046e04740f783231a4e0d3a14fc2c9053e18221a7c34f052e1674165818b064d053e02881b1073e0e9c0d681af057a00f40e8892918220e3c181855b077a0abc003805b0492099c14a87e280b7192c02d814e855f0abc15585cf15c10e7e16282c9005a0e6410f417382e63c4a1ccc2c5059200b419189570239053e0a78462872b18440764393876e4a8c1dd43918b6a144c39a91f4871b147c008438b858a35c2101c2c5040606b21c4c19b07ea1d1c5e0899d0ada370c273843c82e7397478081731eb90e1e94c8544807b023401e437d9aea35e41dd40518ce6095c028417385b205ca028c0510022027633980db013a07d2028c15f0ce6036c0fa8051013b1d94059809c85d300bc05b80d480a3019c15a82e91652014433980db03ea12ac1c4405180a2019c15a867301b607d42558b2906fa0e1a028c067058a0b2417486730476174467480510c7e047419188f486fb19cc06d81f509560df41c1c7130c220e0a1c4d03f06b23d521c3d04306b23d5a1c1c6f502950df67a9903d06b30d64173436f87760ee4201805886d703642e040d5884e25a405e875d0776101c06a8cb486d310d425f83ba820f174c08343598f3e47921a9c07305050d4620680650906192a1a7c29506610d2e7af86111eb50ce6308918a864f437430890d683df00b40f74217846206ac1428216863b4604308917a852b0a5400841ef83de086a143c2870e1d0c3e016864c85b70b6c8c642f386720d62018c02d0062086a171c04b1f1d0ade0258330854b2274134909285430d3c736429b8092001214bd19f0c22465a141d1630c2245a213bc39d0656092410e8221176d095614183b6848f07440134245827209140a6422d845a01ca122c857238624b20f9c457005a192a07ac1ad03560ad411080f483df087c1188327023905061a8814083870134122419b805e143a006c00d054105de06b82b682db116401d413f885a00ea066d0f100670e040064015806600540b68fa2810f099411f827480eb1d9406f851d0ea900560068033002a09641504015801a01d40f7801480eb00cc7d0800d002a0ef403a8fa7017a00da03ac0331f4200547d48f6d1f5a184409082710a3e3eac4a68f8a802b0054019c00d0066021c87680bb21dd00ce006803302ee0f8c019c08700ea00cc12c90fc80eb177492e803382da07cc0199113221e01d40b0910d02a205343b188e1027e092439d80cd20b904fe1ce821f03521d52066cb77222100ce0f98f2b2226021c87e816d0bba066c3f4819f221a1cec0078e97015e0a5c74b800d221608340e181dd04920e7401981a9027e033453341f38176021c006803700763ca402491070106067c05e910283e3104c0f84087810e00340f7c3bd02ef393401b4087801a021c1de8beb006d01d621c817504820eec03a863b0ae20d2c3994087810e00341de8e3b006d021e0b6800d010e43c487b90f921de00ec17987d12021021e00683bd02da021c01b803b017a05dc88c91271e66448402488da82ef05b400683bd010e) (q (ReplayFast.packedGroup 6 0x440f2813a80cb1324751827f156244f44178b91023500c60c585db0bbe070c0328031227e45041ca8059870a44ea018c0650386062c2ee85db0ba6177c018808d004202cc0e280a902e6016421280971b8601a404c80e10c1e04d40858eab05ca457209ad14d2042454430883aa8217042c75482e522b5042e3658c75195a0f9c3898eac81c33a9c8aa914b22a60f9c26488648133177c04680a90ba6019401080b3038a109402c8dc300d2062c2ed80310cf2070c1f080e10a3a1bdc208843f021613241e18099105e470c4638139026a452c8a991570df21aa209ac6111f7a0124418410ba29e3aac8aa837722b90386032808d004202cc05481c5084a01646e180690826176c2ef80e122aa45640d2915c81c301940c580a903860f8444585df04160356837861120e9026679e8e571e8a0b9479f408d806201942ee85d3011a109c3ae896901aa0da40708bcb080d0236018867900ca070c0c585db0ba6177c04682131d1642c485990b909920b92046c09902163ab48ae9151011a3d12085c2850c220b447a140999d4e45548a58f3f011b1324170403180ca070c0c585db0ba6177c01883b907760dbc2018413084a109c04b845702161b845f3802104120884404808d082214742c9858f0c96085404c813522aa408c8a984c902d504d6142809f22b102668ae915122ae456c26486cb041e32a430b8cac811b42d4859809f217100c62ed808d0bbe01940548030811b0194046842712d232d431e8098811b023409a823902d206ac03281c30956062c2e983191582192c21f88d90bbe08f20b4c135047201940c584ab0386174c2ef8c110c96298c11e4135863219e411681c5007e087c4c9805904ca14541cd80468133130415d893680cb04d40b480990b9e19e404581ad03fa0cdc94c839309824a8c20f851503da01941018709047308540d58371035d080e4578bcf035d07f62e787070ade2f420d6c3b90776100c4898aca82df112c22b816e82d304d40e1818b0bb6174c2ef913f040605a45ec9241095644f41dc83bb046a32ec1ff85730a9d05a62e985db026a177c2e7818b227e44e40e184c9040606b489e816905020b34725872903fa0a620d6c85110ee214c46084ad14f62a1416982b5071606b40d7825b0559080e2ef901c826b070c0c585dd0bb6174c2ef8135227e44e475184c9156220bc42b8bd909560ee41dd8481080e16d480e84c9156220bc42b8bd909560eec1dc8481248244f411a8b4d087904d60e1818b0bb6174c2ef8679026a3cf47a18e5709922ac441788570bb6177c33c8f430992173c5ec8495095614741dd8425084e02645e841a38b9e150c585833d159504d60e1818b0bb6177c2e781c5084e04d40d18fbb14ba00140258f8c826b104c1048a5d044204d4745829b1cf5070e2ee85df225219e479b81c31d42082411681c504420cfc7d741c38bbe177489485db038644d410481c5070a00c41108413225e027c89841c38bbe177489486790b9e022c0e180a68117109c3ae8969011614b439581010815062e2ef818b047203341518385228617748958b290b9e080c0d191368407080c09e8611226e29748a442a38bbe062c857818b0bbe08e4066901f16523cec89b829b841207141108255882602c211cc18b0bbe44dc2ef818b0cf23cec2e7822d203e1b048a18085044a104c12b80b1215d062e0c58017052609520c5c18b04aa08b433c85cf044e095c179418b8b9e174c2ed82550cf208e42ee916b04ae08b486a8fd90316422a11cd1a11eba095c11c90da84ab005c88485d32306173c12b81db04aa2a0c00881971e9d095609b833903ae2da444b91850872090412a40378bba174c2ef803684d308b41348fe484eb0c6c1918274852708b400a428f802e440409b9176850f173c12b8212850b18444b1426da28618448a44045899a064402286af10b61be424a425b864a096a125c2b9168a4902123c21b0c960a3c1a8423d845a3dec83a906d20de184411e904d0a3e02ec0268ff1048e41c46e5860f0f61091e3088120847b02ec836894d060a183c83883ab1fe108c640a840e84530d6479c4219848a41aa10bc4ab046a44f20bcc04902f1080e79d82fd1f6508061008f8d00923c5a100c04b131507fe78c80011f1d07e611280b083e7168441641b983721e2c0e641d9985e3afa0d3cc2f0cce02f2012c1d70c62009203dc42900f505f615c8382819303244c481b8823b0ad408e40998cc6082411b8231038a109420f8299059e2f7c1888699097a0e9406e86208063082411b81c5084a107c0188be1034d00c60e28097041208dc212841f0132173c11e845701ba0e946e1869d059e00c204cc209038a107c560817d046e10942e88099059e0a040f98069874a01a20e1c209046e08c40e2841f02d20d24384899902dd06ee1258f1e834f174c187845701ba0e9438f41a380e6116c13381f906a105f61048237038a107c0b481f302df0e941b7407f965200bc3a383f5178212f40ec837b09d201fc723416984022f7a0accdf30dca47ea0a7c4ad04d9002e00581ba823b12ac1c140b180960a4c8fd4017802e02c408e41319eca0d64874411d802e0cb44e3811d06fe492c1ba82170d22392a08ec017014f0cb433889c7050d005e0d880170cce0b342e8816f059a199c0538e4b035e17ec0b440a7814e) (ReplayFast.packedGroup 6 0x89c070828e8203005c05d80c500d204047e5804900763d32080c0eb016a005c062801500d21cec08086c516d23f940c89090820303ac05a8017018a005403491b116d2202c84b40eb802e02d4246800d018a01a408580eb172e04040248fea81d7033c00b80c5002a12b415c811b0f4247dc0a780eb17522bb42ac857b0a4e21c443787cb10d21854027834502aa1a1411181f28237005c0628015019e0ae425687dd117605fc24e882d0d0a1a0c30981d103a60d0c36487fb02ce013c115410b819e02d400b80c5002a054c041879f1102042c25682b902fe1a14075886911d60d82085c0b50116005c034848d001a013c5cb81018cf23d9a05ac017018a005406780bb00d2040405a800d22e63f8428687dd1506468c5cb91a9093a07445ea84050c1a1b4c13d40b58202005c06280690ce6042c61780b482171d9428e80df062a005c00a8227009a01ec16a40b59fca02d48484101802e031400a80690216040408d90dd0ce630bc11390e48237005c0628015019e01a422a8bcd060a08840f591a882170b1c7f04101817601a4024810121ba01ec792410188aa423c8b9894d235601ae268806a819f01a474380691ffa005c0628f790116033c8248141016a403a067c01700d2013c33c8f08809f031405d8069009e3de481b804900723ff2027c04f091a00340628069002a033c070804900963e6c010839d0616035c1ab40e180d200e41138317212238ec84b40cf818a02ec034801522fa3f2c112804903d62e5c8bf40c5845a0312063cadb2079031604791cb018a18440198ea31d2e3b046938267191a0cac72d80110096089c3908ebe818b01a476380b3811e472a051d219084e0cd2047c0db1a4e0034047409998b6091a04bd153044a3d02045c6c1016e1132034c15f001a4972032c2b9114a127437985a4806f36146708c24803f007c0328036803f007c00b80bb2226075c8c94065817600bc8c582a71d8e422406282ef233d01160eb81d51dad007e3e1801f006f02ec821401f803e0afc05d8ec6803f007c05d919c803f0fd400f81d5006e263407e80bb211100de01782bf07ea007c82491a91d9e423c15c81d5093a1f743d08b1509561d1a00fc01708be0052006c005002e00dc022801f000a062c00685db0ba6173c09b8257002246448c984c917560e343d88495100210fc02588511f9e3d448ef826711d2476c1108b06808b007c0028137031600342ed85cf04ae2da442d824f233e00441b99086803f007c33c818b000a00342ed85cf045a2a0c1378257008a065c0008f98808b3bc42868f22803f174c2ed818b001a19e42e7801f1ec208b412b81bb062d007e0c5801f0ba6176c00685cf008a08b412b8fe321c6023427f82c1235d01160c5800d062e012c02485d30b9e08b412b8f94803f174c2ed818b000a003409b85cf236209a412b90e4801b00140c585dd0bb6003400f91670bba41dc2ee85d305b2019409b916922c23efc0eb804480cb17742e988e90442313c8b0401f803e00360028017052600142ee80170cf209642e9800d22ee3d2c11686c11f8608448ba400d8b9e17740028679045a003200fc5dd000a005c87e400d9506089c0068ee504ae0cea006c19704ae07fa002c5dd0ba6177c006801f000a19e4032912d225e3cdc0348ea1068208b47d740698bba177c032901b003e003489780050cf23cdc112818b0bb601a409e813323ee0ae4898816f0c1e2cba034c5dd0bbe019480d801f001a44bc00286791e6e08942e78611226a08b40428a5d082602c48554065800a08b42ed85df00d2409c0348065000a062c33c85df0b9e022c18b820104e2184404b408b8bbe3dba034c065000a19e400f85df0ba6062c2ed85cf00d2022c18b820104e2184404b8a5d1f79025e0248a5d1e89022e8a78fbb1e860d047554069803e062c032800500d219e42ef831701da080430880b304de00841b784ab074a05fc0d1915a80d319e42ed85df1e860894042841301620a1a032c0050cf2177c006818b0bb6455479f8317006301241168fb6800b177c2ed85dd031600c489485cf227e3ec417d804d000900c62ef85dd2252007c01885df0ba600340c585db0b9e44fc89c806500d244ec00882852282099c69388e90642472c06380a3019d01a608a8b3d2395007e01885df21de00c4149400d8062003403488b3002900362ef85db0316022c034801f001a44fc33c84270ede025a00fc5df203a19e419e8efb2002012c07f400d8bbe062c006808b0ba6007c07084270ede02347da80991f71038689c913d013312b4125401f801a022c034818b0bbe173c00f851d013210e41c9872b0e0d026679c8f41067a1bdc9208f170f2e3b8a00fc01f1e723d042138262803f19e421c82632279003604580690062062c2ed85d30bbe173c11a84bf0e4e12f404c84ab0cb61c2447b83150a3a14dc89f9139203a0044032849310aa216c3de84ff23f2003400f8f38813308d425f8727097a196c29d88f6811701a42cf85df0bba3cdc894803100d2177c2ee90ed0ba644b42e7808b0eba113475083e105223eba034c5dd0bbe01a489484270b9e1034207841d0c8604042b4815c80d3062c2ed85df00d2109c3b7826b0cf2025e7a18fbb011b012407f40698316176c2ef85cf227e01a479c8c6708720f841dd84ab158e41aa034c4c904ae)))) (q (q (ReplayFast.packedGroup 6 0x440268015003e3b1c06382b9039a14340eb817f049a0b6a043c03f00d2008402b86112282005c0628015003e00b412b8bcd060a25343398221233a0a5c8c580c700db20b445a924080af00b401f802100d2466489d8017018a00540638057230a01b45e6832b060a06f411088590b164652036c02d0042015c8c2803f2276005c0628069018e167400f919900220e340268289021212b414b8dcb2329015e010802d007e44ec00b80c5002a01a42ce867304ae0044026804f844e30bc16d401f80d2008401682830bba007c308800f1d81007e034802d00420a0c01f801f228100b61c280c5002a00b401f80211f62013c02b8bcd060a090489e8f39009207ac80e4057804200fc016804f1f62015c79c906b004200fc0348011009a05940c182b500da07040f281a1203901b601f8021062a044c0a3901c80af00b401f80211f6201a4008804f228205d4120831520d6495c0b281930df22d1a027cfb10442086c10e8bcd04920c54008804d20d605940b181130f1205140448367015a01b479c402d8042005c062802d009e0874110821f049205d401b801500d2283c7e791931ea2012404181830fd20ad48db81c105a6460c2ad81e1071a463c2c5903a809f013c10d8249062a00dc1cb802d002e031400a802100d20cac0088057111202b4043908104663dfa043c0170022005404381d70f321fa43f0878d23ee477c0448fd71ee612741138fd30cce494c7df837300de2dba044c04d0111021e7e7804d02ca061a02bc295002e00541138056809f0c54120832b002e03140108295002200b402780579f9e3d4413c811302ca4202027c017018a008414a8227002900de13a804e805b00dc027802d047e0d346c2402d805a1c82027c21d010e087a01bc017018a013c03483970dba081c39081670dbe0c4c1868307006e090410a82ab000e3822027c02100ae00445e68241073a09245e68221009e005c0628015004239b472d82a100921fa40c191b7056a0bfa02bc08b001a1744333804f002e03140108e6d009a005411380571d7e02e472d408b809e005c0628021005e19cc00b80151cda3abc54681d880af01a40108ec70ce6199c75e8ec30a3e063473f404f807e0084751403f824a00ca010c03f00420106628803280430084034804101aa01a40108041009e09b4116889b01be1d9422a83150a3a064c022404f80d2008402080bb008600fc06a84cb03ed011e81186112051011685c861121650106406803f808a010401f8021008e022c7524047808a022c02280410042395c05d822d1d42023473440458042010403480bb008600fc11680450c223ef47a29149009200e483a40459e7e450c018803920dd010e89a8611225d01060198b750066177c6aa8261043e0b5c04c403f8eca147406f831508aa008408f828b006a3a2c72b81b31cf5008600b80c5009e19e40108035919a1d9401a803f0b7a01040ca848500ae011a01fc765007e010c17c4021817a029433c80bb008a1844034800d00420c541958ac50196033c7ad916d064e20dc0a386f90de62e5c0de8b34819f005c06280150176011405286110cf202f400680210656032c5cb873b019e0ae425681310512430417a8f20819f46cc8738f63060245e2065c611206241143c280ca804302f4052867901760114308802120623c148228049019700e47fc4021808a01a410e8679014a005c10f80e310b23fbc11080c5002a1844132800d0042032c7ad8327032e2e5c3ee882d2349032e05d858b0e7617443338ad723660c5c8bc40218042035c0c28d50817b005c0528679018a02ec0228611002a01a42cd8eed1eee02f4006855f0196087410f82211fde0d545cb8fe7057212b42c583590a3a111c7cb40cb862a0cac17b8f96817b037c3b28455062a147441b8f96816b0e7432080ca808719cc01a80db0086097c02340a58116013e0278017018a005403480bd150602941af8e6f101a000472e40a5802e031400a80bd03ae02ec5b488970be601143088069016a33ec75a8de300c23a141ae8ed90572029205ac017119a031400a80bd150648a408280b5193624ec21384b7076502d600b80bd101a031400a80bb016a2a0a05ec04f008a184400b80c5017a108c29280d3019e03841758eca81c310ec38140cf901a3b4205ec04f002e031400a81b1017a3b247388e5f0ce6037c3b280db08aa012418a851d03723a3c0d98328817b013c03482eb034e0d7a05ace59000239aa027c04f002e031405d80450c22005403480b51ce63ad47688a8316d21b14286835d129a3a4205ac04f002e123400680c50176011400a8069101a2e5c05a831f0a5e2f34195839d129a1ccc110824910b2283c76a8eb31ce2397c2648346816b005c062804f101a005405a8e711ca639943a48a82816b005c06280bb009e203405a8015017a395416f8e8e817b013407f40b5802e00547358eb306760662027c069034e013c02286111d09013e00b80c500d2013c0d38364809f013c246800d172e38ec05d80450c2201a405e8eb51db21f4476d404f80d201240d38017018a01a401d836c808b01a400b80bb016a3aec6848d05018a0054067804f1d9e378c0308edf1dba0ae41758ed7008a029645e87ff0149013e0348017017602d475d80c51cea19e4731808d009d02d607580b5002e031400a80bb0202) (ReplayFast.packedGroup 6 0x41aa033c00100ce43bc02c8219226d0166031805880cf02bc1b58066815f44dc04c80a59b9644fa04cc00101d9019e00880632276043433980db203a44f40fa82b900ce12ac4138228812300040a8407f805e0e14594807f071100ee01d8ba88043012c010408d8966132c835408b811a44f4256808a811b0064333804b05f5022e00085cd1c7644fa044c01d00920062033c0012272036c33981f509561cec89f8003056a0ae403390ee810f00042bb406382be450406d80630036021c89e4063a1de000406d802f2252022489e8cb100c62f0a044d01d0572057c8a0867301b60e0c25581f4810f19cc033811d03e901e6025801880eb01e403a913680f33ce4024801d00960044000802f225203648e58ea307ce04448a085c1070a407489e913b20d616440cf88810eee2dc407a407580023ce4024801d20d60914096912880e7000419840278002009a038c24900022ae2036cb6f0031019600086250f722342030c0f1021e14f202ec001027100767d8800101763ebc00e8fb3048a3dea02dc4ad02f9015e8ef80558002052a023c667008b00342e84043800204f201dc00103f500e600080c2806f000415b402d85d60004016811f003a005c00a867301b61704014814b23be12740128f74805b000408f801d002e005433980db03ae21cc2e0807d027a3e540cb8eeb00f63f3a014cfd3004602747ee40239f0a02ec7e38001027a132c3448fd2803f0f9c0f4401d80463edc33980db003e005400e8fbd0b8207d4033811d1f71008e7d8801d00c20ba200fc0011f6200747de801f1f6e052446f802300ea3ee200fc6730046007c7dc40239f62007403040218002050a00fc001005e3ebc6f18fbb029621d47d880b71cd230bc1028fb4803b04bc06d801d078a3ec200ec017026e005200cc01d000301a400c8043000200640068b97084e486401d80b5193500660118001003e008400c8b2904762f340088b7520d6450479c88e905ce012c0a38fb10f7e01540b286ff024d008e00f801900022dd480e401f8032007c019901c803f0064000801f006641ac8778023225200bc2ee812d172e44dc7d8913d095a26dc15c91390392030402480b91e71008e00c906b003e008c89c82eb0ba644dc5cb85572279008e00c906b003e00041f388ef0ee61dc43eb882b0c3222c408182b5006e44dc0c0913e8043008c01980230002071c1968020804700e400c906b003e407407e800121de167c1978f3900220b9c0a3879f01ca039c15c821680430f0447a8a0904b90066011802d00523fd4000801f03aa006402b873b0022410416c81e700421d0c11088e900e100b60148057005a007c2ff9229026e000464d843f17260f8402280438ce60172016c01f003201cc01480430176008c000880d191100a600b802d002e404c011c0170362008c09480170046005400f801900e6442400b8023002a099c096801f003201cc000905d21fa00a4390910a8047007c00c8023017601cc000880d0bfe47dc914804700da010c02d817b1f020124789405b9efa01247874047804601b400f81d5026e015c2ff87771ace0f84022c0012432107421385490da60eca011c06d003e075409b805b004642240068065172e4212011c01f03aa011c03c85ff0eee359c011847511d20884022802106c609cc1288805012202fc0cb8086808f007c00080190086015c023405b80da0004021805b010f015c0084065895a0192036c06d005e007c0ea800100ae0044064804b0bfe1ddc175806f1e8e3d4457b8f1080db19cc09b805d84fa000202dc04b16de2b7c7a7404780e20a52022cbb7003d00ee05d8001003e00642138c9b007608c422586590b6a1b4c203833280870ac400f403b8002103c5b6823080730e140004021851a007a004c209046e4a940e28821083e36ac04c833704721c2a000c06900120004010803f008a02ec021801f003201cc22a8bcd06560c144a6826d007208840de80150076011c2c5806d10b2457201dc03f0002456c308915280732ca401540218002002400f8019017601cc01f803b0086226c308802121ea13fc01c826d06b6378c8a99155112e08143398c2f229500e600f8009007e000400c80731136013405d804300720352010c01f0002002401f803b0c220064039889b038a08240f88020807704540008009003e0064039803f22ae3ef40268047009e3d140ad803b015e051c3bd8015044a017201dc0010012007c00c80731f7a19e40e2820903e23d12000c0170012096400f801900e6000408a803b009a012c027805b1dd9013e03984230a4a10a4069887a8077007c158804e8003002400f801900e6013c02b801f0012013c2ff80870c223e5c000803b1e41021e00b82591f36000401d8f2480af09dc00f404f802e0024016c01f003201cc00a40218cf23cfa004c069007e008400f801702c207542ff80090492099c0db859d0fc2477c5ca8221179a090c0084009807e008400f801702c2086c110839d0022073c026859d005a023c004402d807e008400b80c7003e058410d8221073a00440e7804d0b3a17fc3d587770032001c8ea8353059603cc57b82971c760b6a010d1410c2244ea00fc0570c220084034801f233a199c016803f2282005c062859d010e0044026804f0029007e034802d004200fc02b86112282005c062859d010e)) (q (ReplayFast.packedGroup 6 0x8e0218fc5005a3f0402d80230cf20c1477281971f1d00ce00187d90636357401980248043008486b90d915a2015201ac003016a019c0398039008600d44a68e3b235a437c15c814e806b3b6c0598fe880670b4c03840318166022c016402b8072000a00fc6730025000e00c801f000601041c089c300660a540e381ee803f000c00f400b80ae20b2004c22d0069000e04e8009007e002c33c8f3a8003000c000401d80060aca009c0030025006e001928a801700fc1168088801300fc05d867900163cdc0048293008605e4031400b80120a4c33c848d045a003400e80670ba248ec3338f43204e00ac15c80a303c64552004c48d0016002410482370079002e001801a801302a40158209044207142098b29001a0024005809f003200c479f400b803e19e47a2800b0031009600182aa80170124025801d001642e2003d0ff002e44aa002c80700a9000e012800301b6023c003800515a6022c7c04007800e009409b8003011e035c82b808b1f11001600282a9043e092406d8007004a000c39d800d008a2c6428f809b014239dc0078918808b001433380070006035c06d804500224154077805b20a501160038005055208741108667004a023c28f858b00c10096001811720d6045c001813f1e1a01e45b54007800e005c00181171fe22dac00f813f05363c32003c08f0029000e0298025002e0a4c003802500a6011400180db027e017a003c08f00a60094022800301ae036c003813f01560bcc039808b1f81017e00c80b500963d62012c053027e045c06d800300a600940779142804b000c06d81171e760094066901f008a0894058805f00a5009602980450006045c06d8b291e76009402fc4130389014e08b8053002e007a029c117003e011400180db0e760014047866705522dbc00a821d043e088412480830fd22ddc82381eb234d011606b80110006036c06b8117215e005c84f813721ba401c077813f21ae3c745628225008a43640de82b90e26060c03280810c9e014c2dc80d115e9000e00180458cce001201dd03722fa07e47a6400581b60112001c1170076001402f8075010a000c08b802b010e452c04690f3095a04fc0e28209014e3cf4209822102b24542046c4ad022e0ae400f813f1e7a309c5644087822e036c0778002810b00ec002805f022e00ac03a80db053e001c05584ad022e02140438e3b2265021608b8abf0132215c00f82e71c7605b47a14075822e001c81080ab203638ec04c902680bf01d402f803b01b601a439d800d011e1744154821f049203e48cf919b01263f5203ac05f0076036c39d800d0ba20aa410f824901f2410202fc05f027e001401d80751e0600dc05d902e80eb001c0558e3b00860294091903480bf017c01d822d00c3022c014405f827e001401d805f0cda1da4177807f014a147c147405f802e0964256804300fe01d40cb851f099a3da2002c03b00be029408b800301b600142e882a9043a08840478117017604fc042901b04aa3cda02fc01701b600342e8808f0552005410f81d70492009a01dc0d700be00ec17780a5218500ee01d805f01ae402c87584cd014a0164021807521861ea43bb84ab07722e841f08e931ace2de40e881dd05a61fdc015405f8076035c052873b00be4314046900280bf017c25680d7012201d43ef84cd007e2d8400b8a57214d017e06b900d012e017416c887916ae0184019403b81ae00ec05680b721c619b402f822f0ba1017e06b805f201102de056803b000e02ac71d8b5517e6017e256805e815b00ec06b90eb1c76438201dc0d7000e00ec87080ab0132430a01dc4cd0076035c0039009015602648014097899a025a046c4ad010d017e2658074804b407c0a3804b05ce055c0b180b10f3e1dfc3b9822100be02b40d78811056a3a9407280fb112244ac267808d225500060008024816b00040ed40af800203da050c001041d004e0008012813700040e54097800206d204ac00111f102360008448811700040c4408180021f1203fc001024101d600084b280b300040a6402b803e016487b8b291e82409414d90b5073a05dc015809b17c5018e116801c80b3016405d913080b3000402c9145045a00741389159129a028485a405988aa1d9406f90b50a3a0c54838819300b2233c00e405988aa42d40318f41012e0164812406f80020252033c00104e1018e0b88f4108aa1d9406f9025031e42d202cc0590a3a09542074059858606ca00fc003226e19cc12b8003226e174400f806300de44ea00fc001000644dc01791291e7204ac17680108007000400190ef00b244e409e8b2900ea020a001d01d000644a400f913900ce02040458f3880cf0004001912900ce407200fc001000644a480e801f00cf44f4256808c803f000c894901d00ce3a8c0ef801f20d5000e80e819d00fe44e400182b5057244f404080670cce3ce4751820d0b4e077c008842b028e01543cd80e701fa41aa001c00100fe44e4001913d00ce0b747514003800201fc89c901d095a000c177913e80ff0afc177913f1d4640743a3906b095603f461a88510f36494c0748667057244f202cc059226e2ca479c80af00fe44a2057c08b2039029600082448103393489c83e3000244a4040913700ce3a8c1f3866f0149020603184bb0c1644ea033c00100ce44a40178081174244dc89f84ab0aee) (q (ReplayFast.packedGroup 5 0x2672001c12d07c600241ce8249179a08840018017002a06c404a802b00ba477c8df80270f320ca44168ed2801304b405d80690022002401180188013000c05d838d002204b41f1800b01160022005c07f00c1001e00280030176005c00380110256003c09683e3002a00045e68221005600947404007800a04b4000806c800b006c0018013000a0074003800b001a007c33c803700023c040378ef4801b00cc0018017179a0e7433c80a91fdd002e0028001207202947fa4007800200140018017002a00a415c8007008602440058221179a00440458471029e3f32003c001000a00a40018017002a01a4017800d1cde39d4003805b006900360008003002e00540058221179a02445b4800d0d8200b47ec8f8100421cec57280af1de100be0018017002a001401486c1005a1cec00080030122022c005876304422f3410d824900a100b615c806900ce12b4037873b212e0e0c8494029805200b40008003005e4234035873b234d00be033873b00de4252016c001230e0294842402580163b3200ec003002e0074009c013003625fc0008003045a01a400b802b2212443c80981a900fd004e39d8012804701347eb401f8002401c0378fec803b00ac00a400780b2094c02e40058006005c01e800520560014116867919120062002c01f0166001c00e8004803f001c00180391d5d001e00381c480370004023400780d2104c2138429000e006c01d90c68037109c1168023000e10a419d8018800f10a42138003002e06c41958305179a0e7418580d104ca0e5c00d8024800b000400181b1000e00140e881d703aa45ac7588c1d080a2f54059856d1f82022c85e812b0c1a144c8af80dd0539001600080030362001c816800d000a2e5c8b7401d8006024483b8fbf03221cec8b340138006004c116800101663af2009c22d003a005c0598eaf19e233b474b8043016a004a00ec0b3045a3b12009c4c9245247dc5fb83c917b2125427d84690afa154c5de400981763dca000c003002e0004149800101be0c543b2851d0ce6095c0018c2f003a0024048802b16d2004a00ec07b009d004e72f8e8303663a3a000c003002e06c4017867300ee000c3398013003a000400f81d703b1000600080030ce6005c059802d00fa022c008401f800a39fa00ec01f0005004e3398257000600440008673003a004c761401d8062010c28680b300590006001867301221f7c0008013020e0074016808b05f500c6017803f0006005c87e86730062004c7574031807e000c33982570062004201fc03f0ce6095c0178c2f045a00b4001809116d2022c85f403f8006005c017803d802a000c00b822d21f9) (ReplayFast.packedGroup 1 0xa0a9c000800507c6001c004894d073a066c00183f50232190472381bf0b5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36836 : (runProg 6 (evenMask 217) (s36836,get4 s36836 0) p36836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 44] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 60] [63] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h66 h69 h74 h75 h85 h89 h98 h114 h117 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36836 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3539,(R Z7189 u74 74),(R u1 Z13 1)⟩,⟨Z1029,(R Z4587 u127 127),Z1029,Z1029⟩,⟨(R u98 Z1858 98),Z5632,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2672,(R Z6569 u37 37),Z2672,Z2672⟩⟩,⟨⟨Z314,Z3764,(R (R Z7371 u37 37) u75 75),Z314⟩,⟨(R u32 Z1221 32),Z4891,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R Z5787 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6757 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z580,Z3975,Z7533,Z580⟩,⟨(R u96 Z1440 96),Z5139,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z6020,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3130 u57 57),(R Z6910 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z773 u75 75),(R Z4187 u127 127),Z7796,(R Z773 u75 75)⟩,⟨(R u32 Z1632 32),Z5293,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),(R Z6214 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3376,(R Z7061 u75 75),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z161,Z3616,(R Z7221 u74 74),Z161⟩,⟨Z1095,Z4663,Z1095,Z1095⟩,⟨Z1953,Z5684,Z1953,Z1953⟩,⟨Z2754,(R Z6603 u37 37),Z2754,Z2754⟩⟩,⟨⟨Z346,Z3814,Z7405,Z346⟩,⟨(R u89 Z1290 89),Z4984,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R Z2130 u97 97),(R Z5852 u127 127),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3005,Z6809,Z3005,Z3005⟩⟩,⟨⟨Z632,Z4025,Z7559,Z632⟩,⟨(R u85 Z1501 85),Z5176,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2316 u37 37),Z6052,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3181,Z6941,Z3181,Z3181⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z4249 u127 127),Z7821,(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1653 96),Z5360,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R Z6266 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3418,(R Z7087 u37 37),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3672,(R (R Z7270 u37 37) u74 74),(R Z189 u66 66)⟩,⟨(R u85 Z1131 85),(R Z4705 u127 127),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1998 u37 37) u55 55),Z5713,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u119 Z2823 119),Z6668,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z378,Z3852,Z7456,Z378⟩,⟨(R Z1331 u25 25),Z5059,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2185 u74 74),(R Z5871 u127 127),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3048 u127 127),(R Z6858 u37 37),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z669 u69 69),Z4071,(R Z7611 u37 37),(R Z669 u69 69)⟩,⟨(R u32 Z1533 32),(R Z5207 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,(R Z6104 u74 74),Z2340,Z2340⟩,⟨(R Z3236 u55 55),Z6968,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z971,Z4349,Z971,Z971⟩,⟨(R Z1786 u51 51),Z5405,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2483 112),(R Z6318 u37 37),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3447,Z7138,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3715,(R Z7315 u75 75),(R Z270 u2 2)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4778,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2022 119),Z5747,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2921 113),Z6726,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,Z3870,Z7476,Z475⟩,⟨(R u89 Z1390 89),Z5091,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2229,(R Z5968 u75 75),Z2229,Z2229⟩,⟨Z3099,(R Z6884 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R Z723 u74 74),Z4143,(R Z7770 u37 37),(R Z723 u74 74)⟩,⟨(R u32 Z1576 32),Z5258,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z6162,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,Z7025,Z3327,Z3327⟩⟩,⟨⟨Z1010,Z4501,Z1010,Z1010⟩,⟨Z1818,(R Z5508 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3498,Z7157,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3564,(R Z7196 u74 74),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1036,Z4613,Z1036,Z1036⟩,⟨Z1899,(R Z5637 u127 127),Z1899,Z1899⟩,⟨(R Z2676 u114 114),Z6576,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R Z321 u3 3),Z3771,(R (R Z7376 u37 37) u75 75),(R Z321 u3 3)⟩,⟨(R u96 Z1236 96),Z4904,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R Z5813 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2979,(R Z6770 u75 75),Z2979,Z2979⟩⟩,⟨⟨Z591,Z3983,(R Z7539 u37 37),Z591⟩,⟨(R u96 Z1450 96),Z5144,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z6027,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3153 u117 117) u127 127),(R Z6916 u74 74),(R (R Z3153 u117 117) u127 127),(R (R Z3153 u117 117) u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4205,(R Z7801 u37 37),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1640 32),Z5303,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),(R Z6228 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,(R Z7067 u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3620,(R Z7226 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1117 u21 21),(R Z4671 u127 127),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u98 Z1957 98),Z5693,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2759 u50 50),(R Z6620 u37 37),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z350 u69 69),Z3827,Z7410,(R Z350 u69 69)⟩,⟨(R u89 Z1299 89),Z5007,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R Z2135 u97 97),Z5857,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6815,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4033,(R Z7597 u37 37),(R Z640 u9 9)⟩,⟨(R u85 Z1507 85),Z5183,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2326,Z6074,Z2326,Z2326⟩,⟨Z3191,Z6950,Z3191,Z3191⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4267,Z7831,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z5369,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R Z6274 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3427,Z7092,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3680,(R Z7277 u74 74),(R u1 Z195 1)⟩,⟨Z1148,Z4723,Z1148,Z1148⟩,⟨Z2004,Z5720,Z2004,Z2004⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6686,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z386,Z3856,(R Z7461 u37 37),Z386⟩,⟨(R u89 Z1338 89),Z5064,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2203,Z5930,Z2203,Z2203⟩,⟨Z3052,Z6863,Z3052,Z3052⟩⟩,⟨⟨Z677,Z4091,Z7617,Z677⟩,⟨(R u96 Z1547 96),Z5224,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,Z6112,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7002,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z984 u81 81),Z4363,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5413,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),Z6330,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3456,Z7143,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z289,Z3726,(R Z7323 u75 75),Z289⟩,⟨(R u119 Z1192 119),Z4796,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2035 48),(R Z5751 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2930 113),Z6735,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3876,Z7481,(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1411 u75 75),Z5104,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2238 u75 75),Z5980,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3104,Z6894,Z3104,Z3104⟩⟩,⟨⟨Z737,Z4155,(R Z7775 u37 37),Z737⟩,⟨(R u32 Z1580 32),Z5262,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),(R (R Z6170 u74 74) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,Z7036,Z3335,Z3335⟩⟩,⟨⟨Z1015,Z4521,Z1015,Z1015⟩,⟨(R Z1839 u34 34),Z5537,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2645,Z6390,Z2645,Z2645⟩,⟨Z3505,Z7165,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3575,(R Z7202 u74 74),(R u65 Z126 65)⟩,⟨Z1040,Z4621,Z1040,Z1040⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z5652 u127 127),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2686 49),Z6590,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z332,Z3794,(R Z7387 u75 75),Z332⟩,⟨(R u96 Z1244 96),Z4916,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5825,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2988,Z6788,Z2988,Z2988⟩⟩,⟨⟨(R Z616 u75 75),Z4001,(R Z7544 u37 37),(R Z616 u75 75)⟩,⟨(R u96 Z1457 96),Z5150,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R Z6036 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,(R (R Z6924 u37 37) u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4223,(R Z7806 u37 37),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),(R Z5309 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R Z6238 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R Z7074 u37 37),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z175,Z3649,(R Z7260 u74 74),Z175⟩,⟨(R u85 Z1122 85),Z4685,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z1962 98),(R Z5697 u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2780,(R Z6628 u37 37),Z2780,Z2780⟩⟩,⟨⟨Z356,Z3831,Z7417,Z356⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5036,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R Z2158 u34 34),(R Z5862 u127 127),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3028,Z6849,Z3028,Z3028⟩⟩,⟨⟨Z650,Z4041,Z7602,Z650⟩,⟨(R u85 Z1512 85),(R Z5189 u127 127),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2332,Z6084,Z2332,Z2332⟩,⟨Z3206,Z6956,Z3206,Z3206⟩⟩,⟨⟨Z936,Z4291,Z7842,Z936⟩,⟨(R u98 Z1749 98),Z5376,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2475 112),(R Z6288 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3433,(R Z7099 u37 37),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z249,Z3697,(R Z7300 u75 75),Z249⟩,⟨(R (R Z1172 u21 21) u55 55),(R Z4731 u127 127),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2010,Z5733,Z2010,Z2010⟩,⟨Z2852,Z6712,Z2852,Z2852⟩⟩,⟨⟨Z403,Z3860,(R Z7466 u37 37),Z403⟩,⟨(R Z1359 u74 74),Z5068,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2209,Z5951,Z2209,Z2209⟩,⟨Z3067,Z6869,Z3067,Z3067⟩⟩,⟨⟨Z690,Z4111,Z7622,Z690⟩,⟨(R u96 Z1557 96),Z5236,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7010 u37 37),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z4415,Z989,Z989⟩,⟨Z1800,(R Z5417 u127 127),Z1800,Z1800⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6342,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3465,(R Z7147 u37 37),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3741,(R Z7329 u75 75),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1206 32),(R Z4837 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5765,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6742,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z522,Z3880,Z7494,Z522⟩,⟨(R u32 Z1419 32),Z5122,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,(R Z5999 u37 37),Z2242,Z2242⟩,⟨Z3109,Z6899,Z3109,Z3109⟩⟩,⟨⟨Z741,Z4167,Z7780,Z741⟩,⟨(R u96 Z1600 96),Z5266,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),(R Z6178 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,(R Z7044 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z1019,Z4535,Z1019,Z1019⟩,⟨(R u98 Z1845 98),(R Z5576 u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6418 u37 37),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3514,(R (R Z7175 u74 74) u75 75),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3595,(R Z7214 u74 74),Z141⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4643,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1946 u34 34) u37 37),Z5669,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2743,Z6598,Z2743,Z2743⟩⟩,⟨⟨Z336,Z3806,Z7398,Z336⟩,⟨(R u89 Z1283 89),Z4932,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2112,(R Z5834 u127 127),Z2112,Z2112⟩,⟨(R Z2996 u114 114),Z6799,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z621,Z4015,Z7550,Z621⟩,⟨(R (R Z1488 u21 21) u25 25),Z5167,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2286 112),Z6044,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3176,Z6937,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4241,(R Z7811 u37 37),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1649 96),Z5345,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R Z6258 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,Z7080,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z185,Z3654,(R (R Z7265 u37 37) u74 74),Z185⟩,⟨(R u85 Z1127 85),Z4697,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 Z1969 98),Z5705,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2784 u117 117),Z6648,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z372,Z3847,Z7422,Z372⟩,⟨Z1327,(R Z5053 u127 127),Z1327,Z1327⟩,⟨(R u98 Z2167 98),(R Z5867 u127 127),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3041,Z6854,Z3041,Z3041⟩⟩,⟨⟨Z660,Z4051,(R Z7606 u37 37),Z660⟩,⟨(R u32 Z1523 32),Z5197,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2336,Z6096,Z2336,Z2336⟩,⟨(R Z3232 u55 55),(R Z6963 u37 37),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4303,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5393,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2479 112),Z6298,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3439,Z7104,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z263,Z3704,(R Z7307 u75 75),Z263⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4757,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2018,Z5743,Z2018,Z2018⟩,⟨(R u119 Z2867 119),Z6722,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u65 Z450 65),Z3864,Z7471,(R u65 Z450 65)⟩,⟨Z1380,(R Z5072 u127 127),Z1380,Z1380⟩,⟨Z2218,Z5960,Z2218,Z2218⟩,⟨Z3078,Z6875,Z3078,Z3078⟩⟩,⟨⟨(R Z718 u74 74),Z4123,Z7630,(R Z718 u74 74)⟩,⟨(R u96 Z1561 96),Z5252,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),(R Z6140 u37 37),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,Z7016,Z3321,Z3321⟩⟩,⟨⟨Z996,(R Z4467 u127 127),Z996,Z996⟩,⟨(R Z1813 u97 97),Z5459,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2605 113),Z6349,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,Z7152,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z300,Z3760,(R Z7363 u75 75),Z300⟩,⟨(R u32 Z1215 32),Z4854,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z5781,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,(R Z6750 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3884,Z7499,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5132,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z6008,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3119,(R Z6903 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z748,Z4179,Z7788,Z748⟩,⟨(R u96 Z1606 96),Z5280,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R Z6200 u74 74),Z2401,Z2401⟩,⟨Z3359,(R Z7052 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z1024,Z4571,Z1024,Z1024⟩,⟨Z1852,(R Z5597 u127 127),Z1852,Z1852⟩,⟨Z2660,Z6440,Z2660,Z2660⟩,⟨Z3533,(R (R Z7183 u74 74) u75 75),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R Z7193 u74 74),(R u1 Z14 1)⟩,⟨Z1030,Z4601,Z1030,Z1030⟩,⟨(R u98 Z1859 98),Z5634,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2673,(R Z6570 u37 37),Z2673,Z2673⟩⟩,⟨⟨Z315,Z3765,(R (R Z7372 u37 37) u75 75),Z315⟩,⟨(R u96 Z1229 96),(R Z4900 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z5788 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6758 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z586,Z3977,Z7534,Z586⟩,⟨(R u96 Z1444 96),Z5140,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),Z6022,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3138,(R Z6911 u74 74),Z3138,Z3138⟩⟩,⟨⟨Z774,Z4191,(R Z7797 u37 37),Z774⟩,⟨(R u32 Z1633 32),Z5298,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),(R Z6216 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3378,(R Z7063 u75 75),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3617,(R Z7222 u74 74),(R (R Z162 u2 2) u3 3)⟩,⟨Z1113,Z4665,Z1113,Z1113⟩,⟨Z1954,(R Z5686 u127 127),Z1954,Z1954⟩,⟨(R Z2755 u50 50),(R Z6604 u37 37),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z347 u69 69),Z3816,Z7406,(R Z347 u69 69)⟩,⟨(R u89 Z1292 89),Z4988,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R Z2131 u97 97),Z5854,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3006,(R Z6810 u37 37),Z3006,Z3006⟩⟩,⟨⟨Z633,Z4027,Z7564,Z633⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5178,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R Z2317 u37 37),Z6066,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3182,Z6944,Z3182,Z3182⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z4251 u127 127),Z7822,(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1654 96),(R Z5362 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),(R Z6268 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3420,Z7088,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3674,(R (R Z7271 u37 37) u74 74),(R Z190 u66 66)⟩,⟨Z1134,Z4711,Z1134,Z1134⟩,⟨(R Z1999 u37 37),Z5714,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u119 Z2832 119),Z6672,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z379,Z3853,Z7458,Z379⟩,⟨Z1333,Z5060,Z1333,Z1333⟩,⟨Z2189,(R Z5872 u127 127),Z2189,Z2189⟩,⟨Z3049,(R Z6860 u37 37),Z3049,Z3049⟩⟩,⟨⟨(R Z670 u69 69),Z4079,Z7613,(R Z670 u69 69)⟩,⟨(R u32 Z1534 32),Z5211,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,(R Z6106 u75 75),Z2341,Z2341⟩,⟨Z3264,Z6969,Z3264,Z3264⟩⟩,⟨⟨Z972,Z4353,Z972,Z972⟩,⟨(R Z1787 u3 3),(R Z5407 u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2484 112),(R Z6320 u37 37),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3452,Z7139,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3716,(R Z7317 u75 75),(R Z272 u2 2)⟩,⟨(R u85 Z1188 85),Z4779,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2025,Z5748,Z2025,Z2025⟩,⟨(R u113 Z2924 113),Z6730,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z478,Z3873,Z7477,Z478⟩,⟨(R u89 Z1397 89),Z5097,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2232,Z5970,Z2232,Z2232⟩,⟨Z3100,Z6888,Z3100,Z3100⟩⟩,⟨⟨Z724,Z4145,(R Z7771 u37 37),Z724⟩,⟨(R u32 Z1577 32),Z5259,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z6164,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,Z7028,Z3328,Z3328⟩⟩,⟨⟨Z1011,Z4503,Z1011,Z1011⟩,⟨Z1824,(R Z5520 u127 127),Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6370 u37 37),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,Z7161,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3566,(R Z7199 u74 74),(R u65 Z115 65)⟩,⟨Z1037,Z4615,Z1037,Z1037⟩,⟨(R (R Z1919 u69 69) u97 97),Z5638,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2677 u114 114),Z6580,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R Z322 u3 3),Z3773,(R Z7377 u75 75),(R Z322 u3 3)⟩,⟨(R u96 Z1238 96),Z4905,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z5815 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2982,Z6780,Z2982,Z2982⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z3987,(R Z7540 u37 37),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1451 96),Z5145,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z6030,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3155 u117 117) u127 127),(R Z6917 u75 75),(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4209,(R Z7802 u37 37),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5304,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),(R Z6230 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,Z7068,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z172,Z3642,(R (R Z7257 u37 37) u74 74),Z172⟩,⟨(R Z1119 u21 21),Z4673,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1958,Z5694,Z1958,Z1958⟩,⟨Z2774,(R Z6622 u37 37),Z2774,Z2774⟩⟩,⟨⟨(R Z352 u69 69),Z3828,Z7414,(R Z352 u69 69)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5014,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2136,(R Z5859 u127 127),Z2136,Z2136⟩,⟨(R (R Z3021 u51 51) u57 57),Z6816,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4035,Z7598,(R Z643 u9 9)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5184,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2327,Z6076,Z2327,Z2327⟩,⟨Z3192,(R Z6951 u37 37),Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4275,Z7832,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1658 96),Z5370,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),(R Z6276 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3428,Z7093,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3684,(R Z7293 u75 75),(R u1 Z199 1)⟩,⟨(R Z1169 u21 21),(R Z4725 u127 127),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u119 Z2006 119),(R Z5724 u127 127),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R u119 (R Z2837 u117 117) 119) u127 127),Z6688,(R (R u119 (R Z2837 u117 117) 119) u127 127),(R (R u119 (R Z2837 u117 117) 119) u127 127)⟩⟩,⟨⟨Z392,Z3857,(R Z7462 u37 37),Z392⟩,⟨(R u89 Z1340 89),Z5065,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2204,Z5934,Z2204,Z2204⟩,⟨Z3054,Z6864,Z3054,Z3054⟩⟩,⟨⟨Z678,Z4095,Z7618,Z678⟩,⟨(R u96 Z1548 96),Z5229,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,Z6114,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7003,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z985 u81 81),Z4389,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1796,(R Z5414 u127 127),Z1796,Z1796⟩,⟨(R u49 Z2501 49),Z6332,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3458,Z7144,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z293,Z3733,(R (R Z7324 u37 37) u75 75),Z293⟩,⟨(R u119 Z1193 119),(R Z4798 u127 127),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2038 48),(R Z5752 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2933 113),Z6739,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3877,Z7486,(R (R Z484 u2 2) u9 9)⟩,⟨Z1413,Z5110,Z1413,Z1413⟩,⟨(R Z2239 u75 75),Z5996,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3105,Z6895,Z3105,Z3105⟩⟩,⟨⟨Z738,Z4159,Z7776,Z738⟩,⟨(R u32 Z1581 32),Z5263,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),(R (R Z6172 u74 74) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,(R Z7038 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z1016,Z4525,Z1016,Z1016⟩,⟨(R Z1840 u34 34),Z5540,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2646,Z6396,Z2646,Z2646⟩,⟨Z3506,Z7171,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3577,(R (R Z7207 u37 37) u74 74),(R u65 Z127 65)⟩,⟨Z1041,Z4629,Z1041,Z1041⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),Z6592,(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩⟩,⟨⟨Z333,Z3797,(R Z7390 u75 75),Z333⟩,⟨(R u96 Z1245 96),Z4921,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5826,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2991,Z6790,Z2991,Z2991⟩⟩,⟨⟨(R Z617 u74 74),Z4005,(R Z7545 u37 37),(R Z617 u74 74)⟩,⟨(R u96 Z1458 96),Z5152,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),(R Z6038 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3163,(R Z6925 u75 75),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4225,(R Z7807 u37 37),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),(R Z5311 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R Z6240 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,Z7075,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z176,Z3651,(R Z7262 u74 74),Z176⟩,⟨(R u85 Z1124 85),Z4687,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z1963 98),Z5700,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6632,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z359,Z3832,Z7418,Z359⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5039,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2159,Z5864,Z2159,Z2159⟩,⟨Z3029,Z6850,Z3029,Z3029⟩⟩,⟨⟨Z651,Z4043,Z7603,Z651⟩,⟨(R u32 Z1520 32),Z5190,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,Z6090,Z2333,Z2333⟩,⟨Z3207,Z6957,Z3207,Z3207⟩⟩,⟨⟨Z941,Z4293,Z7846,Z941⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5380,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),(R Z6290 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3434,Z7100,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z256,Z3699,(R Z7302 u75 75),Z256⟩,⟨(R (R Z1174 u21 21) u55 55),Z4744,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u119 Z2015 119),Z5738,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2864 u55 55),Z6713,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z404,Z3861,(R Z7467 u37 37),Z404⟩,⟨Z1360,Z5069,Z1360,Z1360⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨Z3074,Z6871,Z3074,Z3074⟩⟩,⟨⟨Z694,Z4115,Z7624,Z694⟩,⟨(R u96 Z1558 96),Z5240,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z6134,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,(R Z7011 u37 37),Z3317,Z3317⟩⟩,⟨⟨Z990,Z4449,Z990,Z990⟩,⟨Z1808,(R Z5430 u127 127),Z1808,Z1808⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6344,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3467,(R Z7149 u37 37),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3756,(R Z7330 u75 75),(R Z297 u69 69)⟩,⟨(R u32 Z1209 32),Z4843,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5775,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6743,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z531,Z3881,Z7495,Z531⟩,⟨(R u32 Z1420 32),Z5124,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),(R Z6000 u37 37),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3113,Z6900,Z3113,Z3113⟩⟩,⟨⟨Z742,Z4169,Z7781,Z742⟩,⟨(R u96 Z1601 96),(R Z5267 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),(R Z6182 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,(R (R Z7045 u37 37) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z1021,(R Z4549 u127 127),Z1021,Z1021⟩,⟨(R u98 Z1846 98),(R Z5583 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6424,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3515,(R (R Z7179 u74 74) u75 75),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3613,(R Z7218 u74 74),Z158⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4653,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1948 u37 37),(R Z5671 u127 127),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2748,Z6600,Z2748,Z2748⟩⟩,⟨⟨Z343,Z3809,Z7402,Z343⟩,⟨(R u89 Z1284 89),Z4939,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2113,(R Z5836 u127 127),Z2113,Z2113⟩,⟨(R Z2997 u114 114),Z6801,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z622,Z4017,Z7551,Z622⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5172,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2287 112),Z6046,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3177,(R Z6938 u37 37),Z3177,Z3177⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4243,(R Z7815 u37 37),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1650 96),Z5353,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),(R Z6260 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3412,Z7081,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z186,Z3656,(R (R Z7266 u37 37) u74 74),Z186⟩,⟨(R u85 Z1128 85),Z4699,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1970,(R Z5706 u127 127),Z1970,Z1970⟩,⟨(R (R Z2785 u114 114) u117 117),Z6652,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z374,Z3848,(R Z7453 u37 37),Z374⟩,⟨(R Z1328 u25 25),(R Z5056 u127 127),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u98 Z2170 98),(R Z5868 u127 127),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3045,Z6855,Z3045,Z3045⟩⟩,⟨⟨(R Z665 u69 69),Z4053,(R Z7607 u37 37),(R Z665 u69 69)⟩,⟨(R u32 Z1530 32),Z5202,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2337,Z6098,Z2337,Z2337⟩,⟨(R Z3233 u55 55),Z6964,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4307,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5394,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2480 112),Z6300,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3443,Z7105,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z267,Z3706,(R Z7311 u75 75),Z267⟩,⟨(R u119 Z1181 119),Z4761,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2019 119),Z5744,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2869 119),(R Z6723 u37 37),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3866,Z7472,(R u89 (R u65 Z452 65) 89)⟩,⟨(R Z1381 u25 25),Z5075,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2223,(R Z5962 u74 74),Z2223,Z2223⟩,⟨Z3080,Z6876,Z3080,Z3080⟩⟩,⟨⟨(R Z719 u74 74),Z4131,Z7631,(R Z719 u74 74)⟩,⟨Z1572,Z5253,Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z6142,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,Z7017,Z3323,Z3323⟩⟩,⟨⟨Z998,Z4475,Z998,Z998⟩,⟨(R Z1814 u97 97),(R Z5480 u127 127),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6350,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3493,Z7153,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z308,Z3761,(R Z7364 u75 75),Z308⟩,⟨(R u32 Z1216 32),Z4865,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R Z5782 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,(R Z6751 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z565,Z3885,Z7500,Z565⟩,⟨(R u32 Z1430 32),Z5133,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),Z6009,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3120,(R Z6904 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z749,Z4181,Z7789,Z749⟩,⟨(R u32 Z1627 32),(R Z5284 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),(R (R Z6202 u37 37) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3372,(R Z7055 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z1025,Z4575,Z1025,Z1025⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨Z2663,Z6442,Z2663,Z2663⟩,⟨Z3534,(R (R Z7186 u74 74) u75 75),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3542,(R (R Z7194 u37 37) u74 74),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1031,Z4605,Z1031,Z1031⟩,⟨(R u98 Z1860 98),Z5635,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2674,(R Z6571 u37 37),Z2674,Z2674⟩⟩,⟨⟨Z316,Z3767,(R (R Z7374 u37 37) u75 75),Z316⟩,⟨(R u96 Z1232 96),(R Z4902 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z5801 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6759 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z588,Z3979,Z7537,Z588⟩,⟨(R u96 Z1445 96),Z5141,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z6025,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,(R Z6912 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R Z775 u75 75),Z4197,(R Z7798 u37 37),(R Z775 u75 75)⟩,⟨(R u32 Z1636 32),Z5300,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),(R Z6224 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3380,(R Z7065 u75 75),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3618,(R Z7224 u74 74),(R (R Z163 u2 2) u3 3)⟩,⟨Z1114,Z4667,Z1114,Z1114⟩,⟨(R u98 Z1955 98),Z5687,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2756 u50 50),(R Z6608 u37 37),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z348 u69 69),Z3823,Z7408,(R Z348 u69 69)⟩,⟨(R u89 Z1293 89),Z4989,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2133 u97 97),Z5855,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3009,Z6811,Z3009,Z3009⟩⟩,⟨⟨Z634,Z4029,Z7565,Z634⟩,⟨(R u89 Z1505 89),Z5181,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨Z3184,Z6945,Z3184,Z3184⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4255,Z7824,(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),Z5363,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),(R Z6270 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3422,Z7089,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3675,(R Z7273 u74 74),(R Z191 u66 66)⟩,⟨Z1140,Z4713,Z1140,Z1140⟩,⟨(R (R Z2001 u37 37) u55 55),Z5715,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R (R u119 (R Z2834 u117 117) 119) u127 127),Z6680,(R (R u119 (R Z2834 u117 117) 119) u127 127),(R (R u119 (R Z2834 u117 117) 119) u127 127)⟩⟩,⟨⟨Z380,Z3854,Z7459,Z380⟩,⟨(R u89 Z1335 89),Z5062,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2193,Z5879,Z2193,Z2193⟩,⟨(R Z3050 u127 127),(R Z6861 u37 37),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z671,Z4083,Z7615,Z671⟩,⟨(R u32 Z1535 32),Z5217,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,(R Z6108 u75 75),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6970,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z980,Z4359,Z980,Z980⟩,⟨(R (R Z1788 u3 3) u51 51),Z5410,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),Z6322,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3454,Z7140,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z287,Z3719,(R Z7318 u75 75),Z287⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z4783 u127 127),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2030,(R Z5749 u127 127),Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z6733,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3874,Z7478,(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1399 89),Z5098,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2236,Z5974,Z2236,Z2236⟩,⟨Z3101,Z6892,Z3101,Z3101⟩⟩,⟨⟨Z735,Z4147,(R Z7773 u37 37),Z735⟩,⟨(R u32 Z1578 32),Z5260,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z6166,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,Z7029,Z3331,Z3331⟩⟩,⟨⟨Z1012,Z4505,Z1012,Z1012⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,Z7162,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3572,(R Z7200 u74 74),(R u65 Z117 65)⟩,⟨Z1038,(R Z4617 u127 127),Z1038,Z1038⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5641,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2678 u114 114),Z6582,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R Z323 u3 3),Z3774,(R Z7380 u75 75),(R Z323 u3 3)⟩,⟨(R u96 Z1241 96),Z4910,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R Z5816 u127 127),Z2083,Z2083⟩,⟨Z2984,(R Z6785 u37 37),Z2984,Z2984⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z3993,(R Z7541 u37 37),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1452 96),Z5146,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z6032,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3156 u117 117),(R Z6919 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4211,(R Z7803 u37 37),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5305,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),(R Z6234 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,Z7069,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z173,Z3644,(R Z7258 u74 74),Z173⟩,⟨(R Z1120 u21 21),Z4681,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1959,Z5695,Z1959,Z1959⟩,⟨Z2775,(R Z6624 u37 37),Z2775,Z2775⟩⟩,⟨⟨Z353,Z3829,(R Z7415 u37 37),Z353⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z5028 u127 127),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2146,Z5860,Z2146,Z2146⟩,⟨(R (R Z3023 u51 51) u57 57),Z6817,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4037,Z7599,(R Z644 u9 9)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5185,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨Z3193,Z6952,Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4279,Z7834,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5371,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2473 112),(R Z6282 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3430,Z7094,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3686,(R Z7294 u75 75),(R u1 Z205 1)⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z4727 u127 127),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2007,Z5727,Z2007,Z2007⟩,⟨(R (R u119 (R Z2839 u117 117) 119) u127 127),Z6704,(R (R u119 (R Z2839 u117 117) 119) u127 127),(R (R u119 (R Z2839 u117 117) 119) u127 127)⟩⟩,⟨⟨Z400,Z3858,(R Z7463 u37 37),Z400⟩,⟨(R u89 Z1342 89),Z5066,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2205,Z5942,Z2205,Z2205⟩,⟨Z3055,Z6866,Z3055,Z3055⟩⟩,⟨⟨Z679,Z4101,Z7620,Z679⟩,⟨(R u96 Z1549 96),Z5230,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2346,Z6118,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7008,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z986 u81 81),Z4401,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1798,Z5415,Z1798,Z1798⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6338,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3460,(R Z7145 u37 37),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3737,(R Z7325 u75 75),(R (R Z294 u66 66) u69 69)⟩,⟨Z1201,(R Z4812 u127 127),Z1201,Z1201⟩,⟨(R u48 Z2039 48),(R Z5760 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6740 u37 37),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z518,Z3878,Z7492,Z518⟩,⟨(R u32 Z1414 32),Z5116,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2240 u75 75),(R Z5997 u37 37),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3107,Z6896,Z3107,Z3107⟩⟩,⟨⟨Z739,Z4161,Z7777,Z739⟩,⟨(R u32 Z1582 32),Z5264,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),(R Z6174 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,(R Z7039 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z1017,Z4529,Z1017,Z1017⟩,⟨(R Z1842 u34 34),(R Z5541 u127 127),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2647,Z6400,Z2647,Z2647⟩,⟨Z3510,(R (R Z7173 u74 74) u75 75),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3589,(R Z7209 u74 74),(R u65 Z130 65)⟩,⟨(R u85 Z1070 85),Z4639,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1940,Z5661,Z1940,Z1940⟩,⟨Z2734,Z6594,Z2734,Z2734⟩⟩,⟨⟨Z334,Z3799,(R Z7395 u75 75),Z334⟩,⟨(R u96 Z1247 96),Z4926,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z5827 u127 127),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2993 u114 114),Z6793,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z618,Z4009,Z7546,Z618⟩,⟨Z1466,Z5160,Z1466,Z1466⟩,⟨(R u112 Z2281 112),(R Z6040 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3165,Z6932,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4229,(R Z7809 u37 37),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),(R Z5312 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R Z6242 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,Z7076,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z177,Z3652,(R Z7263 u74 74),Z177⟩,⟨(R u85 Z1125 85),(R Z4689 u127 127),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z1967 98),Z5702,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6636,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z365,Z3842,Z7420,Z365⟩,⟨Z1307,Z5040,Z1307,Z1307⟩,⟨(R Z2162 u34 34),(R Z5865 u127 127),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3034,Z6851,Z3034,Z3034⟩⟩,⟨⟨Z654,(R Z4047 u127 127),Z7604,Z654⟩,⟨(R u32 Z1521 32),(R Z5192 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2334,Z6092,Z2334,Z2334⟩,⟨Z3208,Z6958,Z3208,Z3208⟩⟩,⟨⟨(R Z958 u51 51),Z4299,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z5381 u127 127),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2477 112),(R Z6292 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3436,Z7101,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z261,Z3701,(R Z7304 u75 75),Z261⟩,⟨(R u85 Z1175 85),Z4745,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2016,Z5741,Z2016,Z2016⟩,⟨(R Z2865 u55 55),Z6716,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z405,Z3862,Z7468,Z405⟩,⟨Z1377,Z5070,Z1377,Z1377⟩,⟨Z2211,Z5956,Z2211,Z2211⟩,⟨Z3075,Z6872,Z3075,Z3075⟩⟩,⟨⟨Z695,(R Z4119 u127 127),Z7625,Z695⟩,⟨(R u96 Z1559 96),Z5242,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z6136,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,(R Z7013 u37 37),Z3319,Z3319⟩⟩,⟨⟨Z992,Z4459,Z992,Z992⟩,⟨Z1809,Z5448,Z1809,Z1809⟩,⟨(R u113 Z2603 113),Z6346,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R Z7150 u37 37),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3758,(R Z7331 u75 75),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1210 32),Z4846,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z5776,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z6747,Z2946,Z2946⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3882,Z7496,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5125,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),Z6004,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3114,(R (R Z6901 u74 74) u75 75),Z3114,Z3114⟩⟩,⟨⟨Z743,Z4171,Z7782,Z743⟩,⟨(R u96 Z1603 96),Z5272,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R Z6184 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3353,(R Z7047 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z1022,Z4563,Z1022,Z1022⟩,⟨(R u98 Z1847 98),(R Z5585 u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6426,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3528,(R (R (R Z7180 u37 37) u74 74) u75 75),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3614,(R (R Z7219 u37 37) u74 74),Z159⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4655,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1950 u34 34),(R Z5679 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2749,(R Z6601 u37 37),Z2749,Z2749⟩⟩,⟨⟨Z344,Z3810,(R Z7403 u37 37),Z344⟩,⟨(R u89 Z1286 89),Z4940,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2115,(R Z5837 u127 127),Z2115,Z2115⟩,⟨(R Z2998 u114 114),Z6803,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z627,Z4021,Z7556,Z627⟩,⟨(R u89 Z1499 89),Z5173,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨Z3179,Z6939,Z3179,Z3179⟩⟩,⟨⟨Z883,Z4245,(R Z7816 u37 37),Z883⟩,⟨(R u96 Z1651 96),Z5357,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),(R (R Z6262 u37 37) u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z187,Z3660,(R (R Z7267 u37 37) u74 74),Z187⟩,⟨(R u85 Z1129 85),Z4701,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1974,(R Z5707 u127 127),Z1974,Z1974⟩,⟨(R u119 Z2819 119),Z6656,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z375,Z3849,Z7454,Z375⟩,⟨(R Z1329 u25 25),Z5057,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u98 Z2176 98),Z5869,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3046 u127 127),(R Z6856 u37 37),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R Z666 u69 69),Z4055,(R Z7609 u37 37),(R Z666 u69 69)⟩,⟨(R u32 Z1531 32),Z5203,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z6100,Z2338,Z2338⟩,⟨Z3234,Z6965,Z3234,Z3234⟩⟩,⟨⟨Z967,Z4331,Z967,Z967⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨(R u112 Z2481 112),Z6314,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3445,Z7106,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3708,(R (R Z7312 u37 37) u75 75),(R Z268 u2 2)⟩,⟨(R u85 Z1185 85),Z4763,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2020 119),Z5745,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2870 119),Z6724,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z471,Z3868,Z7473,Z471⟩,⟨(R Z1382 u25 25),Z5077,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2226,(R Z5964 u74 74),Z2226,Z2226⟩,⟨Z3087,Z6882,Z3087,Z3087⟩⟩,⟨⟨(R Z720 u74 74),Z4135,Z7632,(R Z720 u74 74)⟩,⟨(R u32 Z1573 32),Z5255,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),Z6144,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,Z7020,Z3325,Z3325⟩⟩,⟨⟨Z999,Z4493,Z999,Z999⟩,⟨(R Z1815 u97 97),Z5482,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6351,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3495,Z7155,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z309,Z3762,(R Z7368 u75 75),Z309⟩,⟨(R u32 Z1218 32),(R Z4875 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z5784,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,(R Z6755 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z567,Z3886,(R Z7531 u37 37),Z567⟩,⟨(R u32 Z1431 32),(R Z5137 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z6012,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R Z6908 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z771 u75 75),Z4183,Z7790,(R Z771 u75 75)⟩,⟨(R u32 Z1628 32),Z5287,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R Z6208 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3373,(R Z7059 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z1027,Z4579,Z1027,Z1027⟩,⟨(R u98 Z1856 98),Z5610,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2664,Z6444,Z2664,Z2664⟩,⟨Z3536,(R (R Z7187 u74 74) u75 75),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R Z7195 u74 74),(R u65 Z25 65)⟩,⟨Z1035,Z4611,Z1035,Z1035⟩,⟨Z1869,Z5636,Z1869,Z1869⟩,⟨(R Z2675 u114 114),(R Z6572 u37 37),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z320,Z3769,(R (R Z7375 u37 37) u75 75),Z320⟩,⟨(R u96 Z1235 96),(R Z4903 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R Z5806 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2978,(R Z6763 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z590,Z3981,Z7538,Z590⟩,⟨(R u96 Z1446 96),Z5143,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2266,Z6026,Z2266,Z2266⟩,⟨(R (R Z3152 u117 117) u127 127),(R Z6915 u74 74),(R (R Z3152 u117 117) u127 127),(R (R Z3152 u117 117) u127 127)⟩⟩,⟨⟨Z777,Z4199,(R Z7800 u37 37),Z777⟩,⟨(R u32 Z1638 32),(R Z5302 u127 127),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),(R Z6226 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3382,(R Z7066 u75 75),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3619,(R Z7225 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1116 u21 21),(R Z4669 u127 127),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u98 Z1956 98),(R Z5692 u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2757 u50 50),(R Z6612 u37 37),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z349 u69 69),Z3826,Z7409,(R Z349 u69 69)⟩,⟨(R u89 Z1296 89),(R Z5001 u127 127),(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2134 u97 97),(R Z5856 u127 127),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3018,Z6813,Z3018,Z3018⟩⟩,⟨⟨(R Z639 u9 9),Z4031,Z7566,(R Z639 u9 9)⟩,⟨(R u85 Z1506 85),(R Z5182 u127 127),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2319 u37 37),(R Z6070 u37 37),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3189,Z6946,Z3189,Z3189⟩⟩,⟨⟨Z920,Z4259,Z7830,Z920⟩,⟨(R u96 Z1656 96),Z5368,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2468 48),(R Z6272 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3424,Z7090,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3677,(R Z7276 u74 74),(R Z193 u66 66)⟩,⟨Z1147,Z4715,Z1147,Z1147⟩,⟨(R Z2002 u55 55),(R Z5716 u127 127),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R u119 (R Z2835 u117 117) 119) u127 127),Z6684,(R (R u119 (R Z2835 u117 117) 119) u127 127),(R (R u119 (R Z2835 u117 117) 119) u127 127)⟩⟩,⟨⟨Z385,Z3855,Z7460,Z385⟩,⟨(R u89 Z1337 89),Z5063,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2202,(R Z5891 u75 75),Z2202,Z2202⟩,⟨(R Z3051 u127 127),(R Z6862 u37 37),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z676,Z4087,Z7616,Z676⟩,⟨(R u96 Z1546 96),(R Z5221 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,Z6110,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7001 u37 37),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z983 u81 81),Z4361,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5411 u127 127),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),Z6328,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3455,Z7142,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z288,Z3721,(R Z7319 u75 75),Z288⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4794,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2032 48),Z5750,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6734,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3875,Z7480,(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1401 89),Z5100,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2237 u75 75),Z5978,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3103,(R Z6893 u37 37),Z3103,Z3103⟩⟩,⟨⟨Z736,Z4151,(R Z7774 u37 37),Z736⟩,⟨(R u32 Z1579 32),Z5261,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),Z6168,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z7035,Z3333,Z3333⟩⟩,⟨⟨Z1014,Z4507,Z1014,Z1014⟩,⟨Z1828,Z5529,Z1828,Z1828⟩,⟨Z2628,Z6380,Z2628,Z2628⟩,⟨Z3503,Z7164,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3574,(R Z7201 u74 74),(R u65 Z118 65)⟩,⟨Z1039,(R Z4619 u127 127),Z1039,Z1039⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z5649 u127 127),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2680 u114 114),Z6584,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z326 u3 3),Z3793,(R Z7382 u75 75),(R Z326 u3 3)⟩,⟨(R u96 Z1242 96),Z4915,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2104 u57 57),Z5824,(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z2985,Z6787,Z2985,Z2985⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z3999,(R Z7543 u37 37),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1456 96),(R Z5147 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R Z6034 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3157 u117 117) u127 127),(R Z6923 u75 75),(R (R Z3157 u117 117) u127 127),(R (R Z3157 u117 117) u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4221,(R Z7805 u37 37),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),(R Z5306 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R Z6236 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3392,Z7073,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z174,Z3647,(R Z7259 u74 74),Z174⟩,⟨Z1121,Z4683,Z1121,Z1121⟩,⟨Z1960,Z5696,Z1960,Z1960⟩,⟨Z2776,(R Z6626 u37 37),Z2776,Z2776⟩⟩,⟨⟨Z354,Z3830,Z7416,Z354⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5030,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R Z2157 u34 34),(R Z5861 u127 127),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6848 u37 37),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z647,Z4039,Z7600,Z647⟩,⟨(R u89 Z1511 89),(R Z5186 u127 127),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2330,Z6082,Z2330,Z2330⟩,⟨Z3205,Z6954,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4283,Z7835,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5374,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2474 112),(R Z6286 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3432,Z7098,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z247,Z3688,(R (R Z7299 u37 37) u75 75),Z247⟩,⟨(R (R Z1171 u21 21) u55 55),(R Z4729 u127 127),(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R u119 Z2009 119),Z5732,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2840,Z6710,Z2840,Z2840⟩⟩,⟨⟨Z401,Z3859,(R Z7465 u37 37),Z401⟩,⟨Z1348,Z5067,Z1348,Z1348⟩,⟨Z2208,Z5943,Z2208,Z2208⟩,⟨Z3066,Z6868,Z3066,Z3066⟩⟩,⟨⟨Z680,Z4103,Z7621,Z680⟩,⟨(R u96 Z1556 96),(R Z5234 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2347,Z6119,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7009 u37 37),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z988 u81 81),Z4411,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1799,(R Z5416 u127 127),Z1799,Z1799⟩,⟨(R u113 Z2512 113),Z6340,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R Z7146 u37 37),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3738,(R Z7327 u75 75),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1203 32),Z4831,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5764,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),Z6741,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z519,Z3879,(R Z7493 u37 37),Z519⟩,⟨(R u32 Z1418 32),Z5120,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2241 u75 75),(R Z5998 u37 37),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3108,Z6898,Z3108,Z3108⟩⟩,⟨⟨Z740,Z4165,Z7779,Z740⟩,⟨(R u96 Z1599 96),Z5265,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),(R Z6176 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,(R Z7040 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z1018,Z4533,Z1018,Z1018⟩,⟨(R Z1844 u34 34),Z5574,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2648,Z6416,Z2648,Z2648⟩,⟨Z3512,(R (R Z7174 u74 74) u75 75),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3591,(R Z7210 u74 74),(R Z139 u75 75)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4641,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1945 u34 34) u37 37),Z5668,(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨Z2736,Z6596,Z2736,Z2736⟩⟩,⟨⟨Z335,Z3800,(R Z7397 u75 75),Z335⟩,⟨(R u89 Z1281 89),Z4931,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2110,Z5832,Z2110,Z2110⟩,⟨(R Z2994 u114 114),(R Z6798 u37 37),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z620,Z4011,Z7547,Z620⟩,⟨(R (R Z1487 u21 21) u25 25),(R Z5164 u127 127),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2285 112),Z6042,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,Z6933,Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4233,(R Z7810 u37 37),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),(R Z5339 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R Z6244 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,Z7077,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z184,Z3653,(R Z7264 u74 74),Z184⟩,⟨(R u85 Z1126 85),Z4693,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 Z1968 98),(R Z5704 u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6646,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z366,Z3843,Z7421,Z366⟩,⟨Z1324,Z5042,Z1324,Z1324⟩,⟨(R u98 Z2164 98),Z5866,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3035,Z6853,Z3035,Z3035⟩⟩,⟨⟨Z656,Z4049,(R Z7605 u37 37),Z656⟩,⟨(R u32 Z1522 32),Z5196,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,Z6094,Z2335,Z2335⟩,⟨Z3210,Z6962,Z3210,Z3210⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4301,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z5389 u127 127),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2478 112),Z6294,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3437,Z7102,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z262,Z3703,(R Z7306 u75 75),Z262⟩,⟨(R u85 Z1177 85),Z4751,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u119 Z2017 119),(R Z5742 u127 127),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2866,Z6718,Z2866,Z2866⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3863,Z7469,(R u89 (R u65 Z449 65) 89)⟩,⟨Z1379,Z5071,Z1379,Z1379⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨Z3077,Z6873,Z3077,Z3077⟩⟩,⟨⟨Z697,Z4121,Z7626,Z697⟩,⟨(R u96 Z1560 96),Z5247,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),(R Z6138 u37 37),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,(R Z7015 u37 37),Z3320,Z3320⟩⟩,⟨⟨Z993,Z4463,Z993,Z993⟩,⟨(R Z1812 u97 97),(R Z5453 u127 127),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2604 113),Z6348,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R Z7151 u37 37),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3759,(R (R Z7362 u37 37) u75 75),(R Z299 u66 66)⟩,⟨(R u32 Z1212 32),(R Z4848 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R Z5778 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R (R Z6748 u74 74) u75 75),Z2958,Z2958⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3883,Z7498,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5127,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),Z6006,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,(R Z6902 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z747,Z4175,Z7786,Z747⟩,⟨(R u96 Z1604 96),Z5274,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R Z6198 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3357,(R Z7048 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z1023,Z4569,Z1023,Z1023⟩,⟨(R u98 Z1848 98),(R Z5586 u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6428,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3531,(R (R Z7181 u74 74) u75 75),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3615,(R Z7220 u74 74),Z160⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4659,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1951 98),Z5681,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2750,(R Z6602 u37 37),Z2750,Z2750⟩⟩,⟨⟨Z345,Z3813,Z7404,Z345⟩,⟨(R u89 Z1287 89),Z4946,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2116,(R Z5849 u127 127),Z2116,Z2116⟩,⟨Z2999,Z6805,Z2999,Z2999⟩⟩,⟨⟨Z628,Z4023,Z7558,Z628⟩,⟨(R u85 Z1500 85),Z5175,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2314,Z6050,Z2314,Z2314⟩,⟨Z3180,Z6940,Z3180,Z3180⟩⟩,⟨⟨(R Z905 u50 50),Z4247,(R Z7817 u37 37),(R Z905 u50 50)⟩,⟨(R u96 Z1652 96),Z5359,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2458 48),(R (R Z6264 u37 37) u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3417,Z7086,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3671,(R (R Z7269 u37 37) u74 74),(R Z188 u66 66)⟩,⟨(R u85 Z1130 85),Z4703,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R u119 Z2820 119),Z6664,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z377,Z3850,Z7455,Z377⟩,⟨(R Z1330 u25 25),Z5058,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u98 Z2179 98),(R Z5870 u127 127),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3047 u127 127),(R Z6857 u37 37),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z668 u69 69),Z4067,(R Z7610 u37 37),(R Z668 u69 69)⟩,⟨(R u32 Z1532 32),Z5205,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,(R Z6102 u74 74),Z2339,Z2339⟩,⟨(R Z3235 u55 55),Z6966,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z968,Z4333,Z968,Z968⟩,⟨Z1770,Z5404,Z1770,Z1770⟩,⟨(R u112 Z2482 112),Z6316,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3446,(R Z7137 u37 37),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3710,(R Z7313 u75 75),(R Z269 u2 2)⟩,⟨(R u85 Z1186 85),Z4773,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2021,(R Z5746 u127 127),Z2021,Z2021⟩,⟨Z2892,Z6725,Z2892,Z2892⟩⟩,⟨⟨Z472,Z3869,Z7474,Z472⟩,⟨(R u89 Z1388 89),Z5083,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2227,(R Z5966 u75 75),Z2227,Z2227⟩,⟨Z3093,Z6883,Z3093,Z3093⟩⟩,⟨⟨Z721,Z4139,(R Z7769 u37 37),Z721⟩,⟨(R u32 Z1575 32),(R Z5257 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z6148,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z7021,Z3326,Z3326⟩⟩,⟨⟨Z1005,Z4499,Z1005,Z1005⟩,⟨(R Z1817 u97 97),(R Z5505 u127 127),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6366,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3496,Z7156,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z310,Z3763,(R (R Z7370 u37 37) u75 75),Z310⟩,⟨(R u32 Z1219 32),Z4889,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z5785 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6756 u37 37) u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z569,Z3973,Z7532,Z569⟩,⟨(R u32 Z1432 32),Z5138,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),Z6018,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3125,(R (R Z6909 u37 37) u74 74),Z3125,Z3125⟩⟩,⟨⟨(R Z772 u75 75),(R Z4185 u127 127),Z7795,(R Z772 u75 75)⟩,⟨(R u32 Z1629 32),Z5292,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R Z6212 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R (R Z7060 u37 37) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z1028,Z4583,Z1028,Z1028⟩,⟨(R u98 Z1857 98),(R Z5624 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2671,Z6448,Z2671,Z2671⟩,⟨Z3538,(R Z7188 u74 74),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36836 ok36836)
