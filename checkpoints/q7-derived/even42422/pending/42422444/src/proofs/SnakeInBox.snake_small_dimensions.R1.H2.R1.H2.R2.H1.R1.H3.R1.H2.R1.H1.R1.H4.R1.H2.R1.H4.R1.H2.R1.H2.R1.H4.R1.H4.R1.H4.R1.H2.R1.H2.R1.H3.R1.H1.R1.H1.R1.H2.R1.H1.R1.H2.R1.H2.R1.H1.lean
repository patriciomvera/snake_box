import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s39531 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3342663) (lf 1098993765584617508) (lf 1138821)) (node (lf 1433647) (lf 1080973872671359048) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 9298059833138968330294) (lf 51132458688581) (lf 51132458688581)) (node (lf 200119438671916) (lf 78074452492296) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 7527046286980976582794) (lf 3277175) (lf 137454523727976) (lf 7527046286980976582794)) (node (lf 135802505322663) (lf 9298275985030361579536) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107619411) (lf 9372063014101892137072) (lf 6107619411) (lf 6107619411)) (node (lf 69827109511255) (lf 9076437672385918910476) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10330573028833030774804) (lf 981874339165716504) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9298010295745849426076) (lf 9150666010240467468316) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901657) (lf 134148203487252) (lf 8120901657) (lf 8120901657)) (node (lf 8389615733) (lf 108861181181966) (lf 8389615733) (lf 8389615733))) (node (node (lf 29140078370853) (lf 900827139401121836) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 9297942734051098345516) (lf 125907571875973) (lf 125907571875973)) (node (lf 2089183) (lf 14094180434) (lf 2089183) (lf 2089183)) (node (lf 3522833) (lf 1071941381091786778) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432581) (lf 3539285) (lf 7748515307749944885286) (lf 84122371432581)) (node (lf 131404458746023) (lf 1117009266760155220) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713499443340) (lf 8855419042361449857082) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943791) (lf 8559982879317617229832) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 3473789) (lf 9003083073541012045894) (lf 11745353871)) (node (lf 12416639145) (lf 9371657641756916432920) (lf 12416639145) (lf 12416639145)) (node (lf 102762089264516544363790356) (lf 1157533965012746248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136356019486902) (lf 891789696731217932) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 6107389979) (lf 954852741669879836) (lf 6107389979) (lf 6107389979)) (node (lf 12819292335) (lf 9150422816960100646942) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 1157555956453589018) (lf 52232909905995) (lf 52232909905995)) (node (lf 69826975227967) (lf 9076743918260092289038) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 26940786663461) (lf 918829992434565166) (lf 26940786663461) (lf 26940786663461)) (node (lf 117661167575234) (lf 7896044227642150830124) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777873) (lf 1157555959272161348) (lf 1777873) (lf 1777873)) (node (lf 3473695) (lf 7748515301152875118618) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10403029131) (lf 3514795) (lf 9076897053841562697766) (lf 10403029131)) (node (lf 7583703081) (lf 1144050655733727352) (lf 7583703081) (lf 7583703081)) (node (lf 16040648847) (lf 9371927884122838220872) (lf 16040648847) (lf 16040648847)) (node (lf 1153054011328954544) (lf 8560036922513145774088) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 114908697043081) (lf 810737552788455440) (lf 114908697043081) (lf 114908697043081)) (node (lf 67624193450011) (lf 6862900449926877265948) (lf 67624193450011) (lf 67624193450011)) (node (lf 65427317907539) (lf 1157540562351046668) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812360920) (lf 130851279847436) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 33537051025421) (lf 918823944785068062) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 8855211866882985787432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410684874907) (lf 141300532297764) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 134148203511828) (lf 1056893) (lf 1056893))) (node (node (lf 101716168335497) (lf 963869287243235380) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 9298077842039919706156) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1157562556744679498) (lf 16443547845) (lf 16443547845)) (node (lf 3506473) (lf 11140382756) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112709673787531) (lf 3211631) (lf 135253218738246) (lf 112709673787531)) (node (lf 11363716799950966136868) (lf 7526983229984559317008) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1712329) (lf 9372026965513663807564) (lf 1712329) (lf 1712329)) (node (lf 139104933028069) (lf 7748542312855034740744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004497941) (lf 878288798956634136) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074925) (lf 9371765730346996776988) (lf 4094074925) (lf 4094074925)) (node (lf 14430134471) (lf 1157559254183215118) (lf 14430134471) (lf 14430134471)) (node (lf 13946297033705831219258) (lf 84671925010446) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 10551960982613844549646) (lf 918826693899681832) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9445588753034933305504) (lf 8043735271623384268840) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 1157532867514368038) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 891820483057057812) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 900827140340645946) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 9298059828740921819182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 1157562559697469558) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375425) (lf 891820483057057828) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3162443) (lf 1108013059601661988) (lf 1597579)) (node (lf 4228243495) (lf 1144024269602144328) (lf 4228243495) (lf 4228243495)) (node (lf 5167996941) (lf 9372026953419035902006) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574767) (lf 7748272096877392019464) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603766799) (lf 3449251) (lf 135256305746036) (lf 25840603766799)) (node (lf 1515577) (lf 6420169582758764707864) (lf 1515577) (lf 1515577)) (node (lf 120410953392339) (lf 141300800765985) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975260727) (lf 882782497342128140) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14564139161) (lf 1135014318682636312) (lf 14564139161) (lf 14564139161)) (node (lf 4228341791) (lf 6420241643651337650206) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 84664811528218) (lf 14564384921) (lf 14564384921)) (node (lf 8389566525) (lf 130851414065166) (lf 8389566525) (lf 8389566525))) (node (node (lf 160532187676709) (lf 954870334929666092) (lf 160532187676709) (lf 160532187676709)) (node (lf 125908377182341) (lf 7527082324569524437036) (lf 125908377182341) (lf 125908377182341)) (node (lf 778273) (lf 17248878696) (lf 778273) (lf 778273)) (node (lf 3473689) (lf 8560036932408750424090) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187370117) (lf 3490135) (lf 9076680881059448520742) (lf 110511187370117)) (node (lf 1071953480082833550) (lf 1117010366271782998) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027415695) (lf 9150666026733141884986) (lf 14027415695) (lf 14027415695)) (node (lf 7584211049) (lf 882780298319003656) (lf 7584211049) (lf 7584211049))) (node (node (lf 44531361882121) (lf 3408255) (lf 9076743951245441122378) (lf 44531361882121)) (node (lf 12416622745) (lf 7822194189957278826520) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771155) (lf 639588115115261964) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440295481) (lf 1071933684510392332) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 102814874558603) (lf 1134996726765027356) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325167) (lf 9298077834343338311710) (lf 17114325167) (lf 17114325167)) (node (lf 50033349713947) (lf 91270269943844) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186097745982) (lf 84664811470868) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 31338833174537) (lf 1080959579020197934) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 9297996777246626889772) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 1157562556342026308) (lf 1712289) (lf 1712289)) (node (lf 3195173) (lf 7748524308352129875994) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624369291) (lf 3228003) (lf 111063828348996) (lf 13624369291)) (node (lf 11879702673) (lf 5829855753602429288464) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074081079438) (lf 9298276015816687157320) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8255365235) (lf 108860778528776) (lf 8255365235) (lf 8255365235))) (node (node (lf 7674638256168252850316) (lf 900827137522073616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001528610971) (lf 8855148809891132719132) (lf 138001528610971) (lf 138001528610971)) (node (lf 12618104422856315822162) (lf 1157562552583929868) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445854496202495295672) (lf 8781532961585907662860) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736230924) (lf 981874339568369694) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 8043618178033072422952) (lf 1564833) (lf 1564833)) (node (lf 999919527894007962) (lf 141303216980004) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105597) (lf 1044926379994693652) (lf 2105597) (lf 2105597))) (node (node (lf 128105521160329) (lf 1135006073083625524) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 8043744281021662281772) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 1157559258746617938) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 1044926379994693668) (lf 3244331) (lf 3244331)))) (node (node (node (lf 86321394720901) (lf 3342703) (lf 130855440597066) (lf 86321394720901)) (node (lf 134153036562613) (lf 6641602564839673528336) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948557) (lf 9298239993616737894484) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 8781695088973470040072) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282224793) (lf 783715955561054232) (lf 12282224793) (lf 12282224793)) (node (lf 8389107757) (lf 9297996768450533867548) (lf 8389107757) (lf 8389107757)) (node (lf 16577650887) (lf 91270269943828) (lf 16577650887) (lf 16577650887)) (node (lf 140204713140411) (lf 747675606019506190) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14966579343) (lf 981877088682983464) (lf 14966579343) (lf 14966579343)) (node (lf 1728707) (lf 9298140890235679752232) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 13153894433) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 1107993268392067092) (lf 3178765) (lf 3178765))) (node (node (lf 368677) (lf 981886984287633466) (lf 368677) (lf 368677)) (node (lf 22146547787) (lf 9298276001523035996206) (lf 22146547787) (lf 22146547787)) (node (lf 1080992018976014504) (lf 76974940848136) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3506497) (lf 1107993268392067108) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 13221601413) (lf 3293515) (lf 111061815083046) (lf 13221601413)) (node (lf 7449600047) (lf 981896882039767116) (lf 7449600047) (lf 7449600047)) (node (lf 100344237589254090412032012) (lf 8855337977568157040698) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 201219084509230) (lf 747672307484491784) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 87420906365067) (lf 3187075) (lf 8560181070686570725444) (lf 87420906365067)) (node (lf 8120639543) (lf 6198817661073102192664) (lf 8120639543) (lf 8120639543)) (node (lf 119861130453186) (lf 1157502079175065608) (lf 119861130453186) (lf 119861130453186)) (node (lf 13798705064518622036022) (lf 6125012663782550487052) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 32437673631771) (lf 756694358065217564) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 8043555122140730982430) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 10805788698) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606975676) (lf 7305793436785970806798) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 161631296618535) (lf 1116987276527599660) (lf 161631296618535) (lf 161631296618535)) (node (lf 8412670170696942895236) (lf 8855247897879028072492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729169) (lf 17248977012) (lf 729169) (lf 729169)) (node (lf 3391773) (lf 111061009776666) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261177481) (lf 3440987) (lf 8560235097389424853030) (lf 110512261177481)) (node (lf 3288719405) (lf 1117012565295038554) (lf 3288719405) (lf 3288719405)) (node (lf 14966939847) (lf 9372062984415078187066) (lf 14966939847) (lf 14966939847)) (node (lf 132507192074449) (lf 1044909887320260616) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907429036952849055752) (lf 734170311808974864) (lf 9076843034835289964626) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 8855274908481676066840) (lf 16711622809) (lf 16711622809)) (node (lf 118761551708356) (lf 88520081571852) (lf 118761551708356) (lf 118761551708356)) (node (lf 113643749955257345633878072) (lf 8560036924712169029644) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 837756402579759242) (lf 878296495940796446) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516129) (lf 9371927861033094037534) (lf 516129) (lf 516129)) (node (lf 104576584825608357357895706) (lf 1056804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578824415) (lf 1107970178647539732) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 31338833158153) (lf 819754099167117364) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 8855337969871575646252) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 1157559257941311558) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 9002956948562189631514) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42333143965709) (lf 3178857) (lf 134153572876356) (lf 42333143965709)) (node (lf 16174686381) (lf 5829873768000938803216) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 9150539935839179931724) (lf 1712209) (lf 1712209)) (node (lf 68727597867123) (lf 130851011411976) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 679957) (lf 963859940119330832) (lf 679957) (lf 679957)) (node (lf 1126004373065261210) (lf 6862963500321660567580) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384979) (lf 9529729038) (lf 14564384979) (lf 14564384979)) (node (lf 69827377979451) (lf 9076870017950147264524) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 846764701413228684) (lf 1144003926154002462) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548449) (lf 9371783751342576058408) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 141303753916452) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 13288128532) (lf 3219847) (lf 3219847))) (node (node (lf 1044936279962468488) (lf 918834390481076278) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502109321) (lf 9298140892434703007788) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098088) (lf 1157559260223012968) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359023) (lf 13288128548) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112711552868493) (lf 3482023) (lf 127557442535506) (lf 112711552868493)) (node (lf 134153036562613) (lf 7895981161854204739600) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948497) (lf 9298239994716249522262) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982748884) (lf 639588114242846732) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12215107736) (lf 837759151089598488) (lf 12215107736) (lf 12215107736)) (node (lf 12685107357) (lf 8855355975473992138780) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 1056788) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 945833992576598030) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270365) (lf 1144006675268616232) (lf 270365) (lf 270365)) (node (lf 178125984563269) (lf 9372026945722454507560) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523603999) (lf 13288128545) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 1071984262045827092) (lf 3211535) (lf 3211535))) (node (node (lf 4094009381) (lf 1135009371618508858) (lf 4094009381) (lf 4094009381)) (node (lf 15772262603) (lf 7822338320538517733428) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 7748263089678137262088) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 1071965570347876388) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 40133852274697) (lf 3293523) (lf 134151559610406) (lf 40133852274697)) (node (lf 97318524477583) (lf 1144026466477916236) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 9298077849736501100602) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735727) (lf 1071931485487005704) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671497359) (lf 3375485) (lf 9076870048736472842308) (lf 10671497359)) (node (lf 3825541145) (lf 6862900447727854010392) (lf 3825541145) (lf 3825541145)) (node (lf 46734814781461) (lf 747686057956655112) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 8559982881516640485388) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738724379) (lf 819744752848519196) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 8043591150937750011934) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 1157536165243994138) (lf 1794139) (lf 1794139)) (node (lf 69827243729007) (lf 8560181040999756775438) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 95668787273890) (lf 810743601377476654) (lf 95668787273890) (lf 95668787273890)) (node (lf 21878079559) (lf 8855256905078282829868) (lf 21878079559) (lf 21878079559)) (node (lf 1827033) (lf 1157536168062566468) (lf 1827033) (lf 1827033)) (node (lf 3522845) (lf 134150754304026) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900812294115631236) (lf 3408225) (lf 9003056034351061729318) (lf 900812294115631236)) (node (lf 3288703017) (lf 1135039058432458864) (lf 3288703017) (lf 3288703017)) (node (lf 14966939791) (lf 9150548940839411433544) (lf 14966939791) (lf 14966939791)) (node (lf 1153054011731804368) (lf 7231871349203642138632) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 97316511015049) (lf 878288798419763216) (lf 9076870068527682142312) (lf 97316511015049)) (node (lf 8254890043) (lf 6198817663272125448220) (lf 8254890043) (lf 8254890043)) (node (lf 1761367) (lf 1157532865769537548) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 108861046964236) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 981886983952621706) (lf 878300893987373086) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 466993) (lf 6641602578033813061672) (lf 466993) (lf 466993)) (node (lf 138003676356811) (lf 107760797122596) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099197104318) (lf 108856349065236) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 89464347826477860678582280) (lf 918833290969448500) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485861384) (lf 7896125292435443646508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1597603) (lf 1157552661139882058) (lf 1597603) (lf 1597603)) (node (lf 3309863) (lf 9076870025646728658970) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1207006484530069517) (lf 3178861) (lf 115462009143366) (lf 1207006484530069517)) (node (lf 8855234388183685070992) (lf 6346391609265000529936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965257) (lf 8855419052257054507084) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 7748515291257270468616) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5704458261) (lf 1144003925214478352) (lf 5704458261) (lf 5704458261)) (node (lf 4094124085) (lf 6862972507520915324956) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631495) (lf 909805195020738574) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243696219) (lf 882783596853755918) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 52231030431771) (lf 819747502097350696) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 7822338313941447966760) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 11141128230) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 15972810772) (lf 3416479) (lf 3416479))) (node (node (lf 163831125229612) (lf 1116992774085738550) (lf 163831125229612) (lf 163831125229612)) (node (lf 8560262142083443769540) (lf 9372026947921477763116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 1157560360137310318) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473723) (lf 15972810788) (lf 3473723) (lf 3473723)))) (node (node (node (lf 112711552966797) (lf 3277173) (lf 137453047332946) (lf 112711552966797)) (node (lf 12416639143) (lf 9371765723749927010320) (lf 12416639143) (lf 12416639143)) (node (lf 63228026200147) (lf 9372026973210245202010) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135041811574325428) (lf 78074720927756) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14362787998) (lf 918823944382414872) (lf 14362787998) (lf 14362787998)) (node (lf 16980091061) (lf 8855419025868775440412) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 115454224113684) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663316666) (lf 7453232281387094294542) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319069) (lf 878300894926897196) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 6641611587432091074604) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 13556596769) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 891797393312612378) (lf 3408145) (lf 3408145))) (node (node (lf 11812577420) (lf 954873083104755784) (lf 11812577420) (lf 11812577420)) (node (lf 14698504331) (lf 9298239976024551850036) (lf 14698504331) (lf 14698504331)) (node (lf 8389533741) (lf 9076428662987640897544) (lf 8389533741) (lf 8389533741)) (node (lf 3162439) (lf 1071967769371164708) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1335429) (lf 3457353) (lf 1126015363751493668) (lf 1335429)) (node (lf 3288719399) (lf 1117002669690388552) (lf 3288719399) (lf 3288719399)) (node (lf 5167996997) (lf 9371846809433940754486) (lf 5167996997) (lf 5167996997)) (node (lf 200118633070636) (lf 7231763262812585050120) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 134156391448686) (lf 7527046286980775231620)) (node (lf 16577454263) (lf 9372080975723843518480) (lf 16577454263) (lf 16577454263)) (node (lf 7718232147) (lf 9372081028500401651824) (lf 7718232147) (lf 7718232147)) (node (lf 69827109511223) (lf 76968230027276) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774792) (lf 1080953530968047640) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564735) (lf 9298239962830412316700) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 141303619682324) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084797) (lf 111060204470286) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1315079681447624741) (lf 918828892922937388) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125908377247941) (lf 6715425585324827770924) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 17248698450) (lf 1826975) (lf 1826975)) (node (lf 3522835) (lf 1107970178647621658) (lf 3522835) (lf 3522835)))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 8560172046994641551398) (lf 92918464454789)) (node (lf 131403384938639) (lf 1135023665269669972) (lf 131403384938639) (lf 131403384938639)) (node (lf 114362968211596) (lf 9150566947541339553850) (lf 114362968211596) (lf 114362968211596)) (node (lf 17114718383) (lf 8781343808202534502408) (lf 17114718383) (lf 17114718383))) (node (node (lf 783713206245908618) (lf 3506557) (lf 9076870049835984470086) (lf 783713206245908618)) (node (lf 12416639129) (lf 7822176175558769311768) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632852) (lf 1157552656710696968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139654554370230) (lf 909804095509135372) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 87421711769739) (lf 981874339434151964) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819292319) (lf 9297996769550045495326) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195851) (lf 1157559254988521498) (lf 67626341195851) (lf 67626341195851)) (node (lf 115457138711704186634747998) (lf 9224317870850037137422) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 31338833174565) (lf 954858789453594670) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 8043618180232095678508) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 1098986069003108385) (lf 2105561) (lf 2105561)) (node (lf 3490079) (lf 8781532969282489057306) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624254603) (lf 3539297) (lf 9224471006431507546150) (lf 13624254603)) (node (lf 7583703057) (lf 1144052854756982908) (lf 7583703057) (lf 7583703057)) (node (lf 16040845455) (lf 9150666034429723279432) (lf 16040845455) (lf 16040845455)) (node (lf 7986913395) (lf 8781397851398063046664) (lf 7986913395) (lf 7986913395))) (node (node (lf 114910844559497) (lf 819744752043212816) (lf 114910844559497) (lf 114910844559497)) (node (lf 8254873627) (lf 7379409283991684235292) (lf 8254873627) (lf 8254873627)) (node (lf 65426781003847) (lf 1157552656979132428) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 134149814779916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85835946946058649289785356) (lf 954852741804097566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564861) (lf 7895990182247599030312) (lf 1564861) (lf 1564861)) (node (lf 138003407855771) (lf 141300800765988) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 11140382740) (lf 1056889) (lf 1056889))) (node (node (lf 128105521160359) (lf 981883685752750132) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 9371864818334892130348) (lf 128107132035271) (lf 128107132035271)) (node (lf 134155989721284) (lf 1157552661676752978) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522857) (lf 882796790993436708) (lf 3522857) (lf 3522857)))) (node (node (node (lf 95118293049483) (lf 3244399) (lf 137452242026566) (lf 95118293049483)) (node (lf 11363716799950966136852) (lf 8043492064049366286352) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1974481) (lf 9298276018015710412876) (lf 1974481) (lf 1974481)) (node (lf 139104933028053) (lf 8560199052099731406856) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46731190542357) (lf 756694357796782104) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 8043618171436002656284) (lf 4094074909) (lf 4094074909)) (node (lf 16577650899) (lf 1157560353694859278) (lf 16577650899) (lf 16577650899)) (node (lf 13946306040905085960250) (lf 7231817309306648477710) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 10671579279) (lf 954855490918711336) (lf 10671579279) (lf 10671579279)) (node (lf 1614019) (lf 8855392010868080934952) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 1157536166049300518) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 1044942872669356052) (lf 3383707) (lf 3383707))) (node (node (lf 3288702989) (lf 918836589504331834) (lf 3288702989) (lf 3288702989)) (node (lf 8560262142083443753096) (lf 9298077843139431333934) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 630578715964833800) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408193) (lf 945863679390810148) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 106663500660868) (lf 3195211) (lf 1108016358136594468) (lf 106663500660868)) (node (lf 3154436111) (lf 954875282128011340) (lf 3154436111) (lf 3154436111)) (node (lf 5436448781) (lf 9372062982216054931510) (lf 5436448781) (lf 5436448781)) (node (lf 201219084517487) (lf 8559928836122088685576) (lf 201219084517487) (lf 201219084517487))) (node (node (lf 148436083146767) (lf 3473785) (lf 137455329034356) (lf 148436083146767)) (node (lf 3825655861) (lf 6862891440528599253016) (lf 3825655861) (lf 3825655861)) (node (lf 981902380739748034) (lf 141302814277665) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69826975031351) (lf 891789696731086860) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878685320454280) (lf 1144003925751349272) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 6641602572536254922782) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 141297579229210) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 134149948997646) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315079681447624741) (lf 963864889196724268) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670172896167502018) (lf 7822230229749414133804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761945) (lf 15972810785) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 9076545766473557393434) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261111941) (lf 3539287) (lf 7748524314949199642662) (lf 110512261111941)) (node (lf 1071961176731410574) (lf 1135024764781297750) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040730823) (lf 9298239979323086733370) (lf 16040730823) (lf 16040730823)) (node (lf 7584211025) (lf 891787497707962376) (lf 7584211025) (lf 7584211025))) (node (node (lf 82208726765350394861289480) (lf 3441023) (lf 9076843030437243453514) (lf 82208726765350394861289480)) (node (lf 16711622837) (lf 8855211858086892765208) (lf 16711622837) (lf 16711622837)) (node (lf 134704470319301) (lf 141296639574028) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950943320) (lf 1107962482066227212) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 120409073885339) (lf 1144003926019784732) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 8855419026968287068190) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694811) (lf 141298384551972) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711701987074490430) (lf 747682203089190932) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112241161) (lf 1116988376039227438) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 7527172396562072010796) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153043564894748832) (lf 1157536168196784198) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3227941) (lf 8560181047596826542106) (lf 3227941) (lf 3227941)))) (node (node (node (lf 909811796654784651) (lf 3260771) (lf 115461874925636) (lf 909811796654784651)) (node (lf 16174686383) (lf 6346364587667236257808) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065159822) (lf 9372062992111659581512) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986896979) (lf 111059801817096) (lf 7986896979) (lf 7986896979))) (node (node (lf 7674638256168252850312) (lf 918823943845543952) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104466222637210) (lf 9297870667660967264284) (lf 104466222637210) (lf 104466222637210)) (node (lf 12618104422856315822150) (lf 141296773791758) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2056315) (lf 9076680866765797359628) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 1080953531370700830) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105535) (lf 8855274917277769089064) (lf 2105535) (lf 2105535)) (node (lf 1126021967331868826) (lf 134148203511841) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105593) (lf 1071947978161569812) (lf 2105593) (lf 2105593))) (node (node (lf 828759099802173576) (lf 1144013272338382900) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128107132035269) (lf 8855401020266358947884) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 1157560358258262098) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260715) (lf 1071947978161569828) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112709673787525) (lf 3408241) (lf 134153975529546) (lf 112709673787525)) (node (lf 134153036562613) (lf 6862963493724590800912) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432081) (lf 9372026969911710318676) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461525) (lf 9076842994153359736840) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429708441) (lf 878297595049787416) (lf 14429708441) (lf 14429708441)) (node (lf 8389107741) (lf 9371783744745506291740) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571270) (lf 141298384551956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067163867) (lf 9529753614) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 8191210140627843104910) (lf 1080956280485314600) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 9371927866530652176424) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 13154656324) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 1071965570347876372) (lf 3244301) (lf 3244301))) (node (node (lf 499757) (lf 981891933633462330) (lf 499757) (lf 499757)) (node (lf 181425459003467) (lf 9371765743541136310324) (lf 181425459003467) (lf 181425459003467)) (node (lf 1117020815994978472) (lf 7231754255613330292744) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3522881) (lf 909835981346619428) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 107761535877253) (lf 3342667) (lf 115459861659686) (lf 107761535877253)) (node (lf 7449468943) (lf 1080976071694614604) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082885) (lf 9298059835337991585850) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735787) (lf 9126969352) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387275) (lf 3219847) (lf 8781596042767016542276) (lf 96216999387275)) (node (lf 3825639465) (lf 6346391613663047041048) (lf 3825639465) (lf 3825639465)) (node (lf 1744981) (lf 74775447896072) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386258998) (lf 84671790792716) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 50029859676187) (lf 774708756574732316) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 8855211861385427648542) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 10335821850) (lf 14564270233) (lf 14564270233)) (node (lf 140754468946108) (lf 7748515294555805351950) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 161631833489447) (lf 1135001675037114412) (lf 161631833489447) (lf 161631833489447)) (node (lf 8412670172895966150788) (lf 9150395803058917769260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 729121) (lf 17248993398) (lf 729121) (lf 729121)) (node (lf 3440925) (lf 115459056353306) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110512261243017) (lf 3539291) (lf 8781596026274342125606) (lf 110512261243017)) (node (lf 3288719401) (lf 1135026963804553306) (lf 3288719401) (lf 3288719401)) (node (lf 16040681671) (lf 8855355999663247949896) (lf 16040681671) (lf 16040681671)) (node (lf 132507192074417) (lf 1071931485487136776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 79724190736521) (lf 878285499884830736) (lf 9224416987425234813010) (lf 79724190736521)) (node (lf 9150418326558640242840) (lf 7822320290746845429784) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134154915848402) (lf 141296639705100) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905775554793) (lf 8781397853597086302220) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 981871590655615114) (lf 783715955963707422) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1056831) (lf 9150666011339979096094) (lf 1056831) (lf 1056831)) (node (lf 122610245066955) (lf 2105380) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578824383) (lf 91262015537172) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112224777) (lf 837768497676632116) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 9150485875051465343020) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876131) (lf 1157560357452955718) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 9076743924857162055706) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42334217707533) (lf 3211625) (lf 135253084520516) (lf 42334217707533)) (node (lf 11879653521) (lf 6862891436130552741904) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 9298113888429124780108) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415253) (lf 134149546344456) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 679963) (lf 1080953530431176720) (lf 679963) (lf 679963)) (node (lf 137451571470490) (lf 7527046286976412385308) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804250415303) (lf 10805690382) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732068443) (lf 693632409685622798) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 103364831715468) (lf 774711505823563816) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105533) (lf 8043681228427855724584) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 137449758998564) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 13556596756) (lf 3252619) (lf 3252619))) (node (node (lf 8560118009301034123400) (lf 954863187500105782) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595131529) (lf 9371927868729675431980) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551554600) (lf 1157560359734657128) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391797) (lf 13556596772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 95118293049477) (lf 3506545) (lf 130855977467986) (lf 95118293049477)) (node (lf 1499191) (lf 8043555114444149587984) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9372026971011221946454) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 5682236762817187397644) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14362591384) (lf 878304192119652376) (lf 14362591384) (lf 14362591384)) (node (lf 16980091067) (lf 9298077833243826683932) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 2105364) (lf 8120901719) (lf 8120901719)) (node (lf 138004481663163) (lf 1044913185855143950) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270361) (lf 1144021519011135528) (lf 270361) (lf 270361)) (node (lf 178126521434181) (lf 9298275998224501112872) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070935) (lf 13288874054) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 1099005860212703252) (lf 3244303) (lf 3244303))) (node (node (lf 3020201997) (lf 1144016570873266234) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 8855355988668131672116) (lf 13758980235) (lf 13758980235)) (node (lf 16846250187) (lf 8559919828922833928200) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 1098987168514752548) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 40134926016521) (lf 3391829) (lf 135251071254566) (lf 40134926016521)) (node (lf 131403519221927) (lf 963886879429279828) (lf 131403519221927) (lf 131403519221927)) (node (lf 114362968260804) (lf 8043735281518988918842) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175194287) (lf 693629111821877256) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3391869) (lf 8781596043866528170054) (lf 11745239183)) (node (lf 8120639529) (lf 8043492068447412797464) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158293) (lf 1157516372826439688) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310192311) (lf 747674506507878412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3959676955) (lf 837759151358033948) (lf 3959676955) (lf 3959676955)) (node (lf 12819325103) (lf 9371765731446508404766) (lf 12819325103) (lf 12819325103)) (node (lf 51133398278219) (lf 945844442769276954) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243728991) (lf 8560235084195285319694) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 100066833784994) (lf 837765199141748782) (lf 100066833784994) (lf 100066833784994)) (node (lf 179226167279687) (lf 9371765739143089799212) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 945863679390810145) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 135250265948186) (lf 3359007) (lf 3359007)))) (node (node (node (lf 900812294652502148) (lf 3440993) (lf 9076843010646034153510) (lf 900812294652502148)) (node (lf 3288702993) (lf 1144046257687216240) (lf 3288702993) (lf 3288702993)) (node (lf 16040681615) (lf 8855419050058031251528) (lf 16040681615) (lf 16040681615)) (node (lf 1153054011731804336) (lf 7305658325498614562824) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 114908697059465) (lf 756694357259911184) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624059232283) (lf 6346391615862070296604) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426915254355) (lf 1157533965281181708) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641238745) (lf 111060070252556) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1286173) (lf 837759151492251678) (lf 1286173) (lf 1286173)) (node (lf 466977) (lf 6862963506918730334248) (lf 466977) (lf 466977)) (node (lf 122610245001371) (lf 141300398063652) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881518900173848766) (lf 115454224138260) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 89464347826477860678565896) (lf 918841538447507508) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455614661) (lf 8043699245025388494892) (lf 114912455614661) (lf 114912455614661)) (node (lf 128658162860194) (lf 1157555959674814538) (lf 128658162860194) (lf 128658162860194)) (node (lf 3326247) (lf 9076897047244492931098) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1207006484530167821) (lf 3244397) (lf 127556637229126) (lf 1207006484530167821)) (node (lf 1482805) (lf 6420178585559972954128) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 9298140910026889052236) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 8560172030501967134728) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3557007381) (lf 734172511369134104) (lf 3557007381) (lf 3557007381)) (node (lf 4094124077) (lf 8043564128240474112028) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068499) (lf 1044913185855119374) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243696187) (lf 945833992576466958) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 10551960966121102983182) (lf 837761900606865448) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1450145) (lf 8043699242826365239336) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 17248337958) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 16375513108) (lf 3449251) (lf 3449251))) (node (node (lf 19998818348) (lf 1144014371850010678) (lf 19998818348) (lf 19998818348)) (node (lf 7969930299079227113608) (lf 9298276000423524368428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 1157562559160598638) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 16375513124) (lf 3506491) (lf 3506491)))) (node (node (node (lf 6346382602072256233604) (lf 3309941) (lf 130857453863016) (lf 6346382602072256233604)) (node (lf 135802102669479) (lf 8043618164838932889616) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107603027) (lf 9298276025712291807322) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7305550241306580729868) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 918841536568459288) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 9150566931048665137180) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 141301337702420) (lf 5973385241) (lf 5973385241)) (node (lf 1135045110511911098) (lf 8560036925811680657422) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319065) (lf 819749701120606252) (lf 1319065) (lf 1319065)) (node (lf 112713432342661) (lf 7379481350381815316524) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827031) (lf 13557309514) (lf 1827031) (lf 1827031)) (node (lf 3440913) (lf 909811792090529818) (lf 3440913) (lf 3440913))) (node (node (lf 103365905588364) (lf 954873085252239432) (lf 103365905588364) (lf 103365905588364)) (node (lf 8634058123378647646346) (lf 9372026952319524274228) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7583932461) (lf 639585915219591176) (lf 7583932461) (lf 7583932461)) (node (lf 3211591) (lf 1126010965704917028) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1597573) (lf 3490121) (lf 1071984262045827108) (lf 1597573)) (node (lf 3288719375) (lf 1135017068199903304) (lf 3288719375) (lf 3288719375)) (node (lf 42336231399437) (lf 9371864823832450269238) (lf 42336231399437) (lf 42336231399437)) (node (lf 200119438377004) (lf 7305550239107557474312) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 7527046286980976582788) (lf 3408249) (lf 135255903092846) (lf 7527046286980976582788)) (node (lf 16577388711) (lf 5829873772398985314328) (lf 16577388711) (lf 16577388711)) (node (lf 7718264915) (lf 9372081032898448162936) (lf 7718264915) (lf 7718264915)) (node (lf 66528440148023) (lf 747674506507747340) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107194376) (lf 1116982327987077144) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 9372026939125384740892) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 141303753916436) (lf 14564384969) (lf 14564384969)) (node (lf 8389615709) (lf 115458251046926) (lf 8389615709) (lf 8389615709))) (node (node (lf 160531650773029) (lf 918841537910636588) (lf 160531650773029) (lf 160531650773029)) (node (lf 117111747289221) (lf 6862999537914772619308) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 15570108449) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 1125984577425539098) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110510650499205) (lf 3408215) (lf 8781532975879558823974) (lf 110510650499205)) (node (lf 855780697969049742) (lf 1144030864524427348) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027415751) (lf 9298140900131284402234) (lf 14027415751) (lf 14027415751)) (node (lf 1144046262788374702) (lf 747672307484622856) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1187857) (lf 3359103) (lf 8560235117180634153034) (lf 1187857)) (node (lf 16711622839) (lf 6641602569237720039448) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400518164) (lf 1157559253780561928) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 945832893064970252) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1080953531236483100) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 9371783745845017919518) (lf 17114325175) (lf 17114325175)) (node (lf 67626341195803) (lf 1107970178647597082) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634747966) (lf 8781695092272004923406) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 22542605918217) (lf 963865988708352046) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 8855274919476792344620) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777825) (lf 1157559257807093828) (lf 1777825) (lf 1777825)) (node (lf 3522847) (lf 9076680874462378754074) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403045515) (lf 3162467) (lf 9224480013630762303526) (lf 10403045515)) (node (lf 11879702701) (lf 1144052856904466556) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065159878) (lf 9298239987019668127816) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8255348851) (lf 9002758780282980319240) (lf 8255348851) (lf 8255348851))) (node (node (lf 6493974569610265067656) (lf 837759150552727568) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11585104751533025091610) (lf 7895918118056491204636) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907527) (lf 1157559254048997388) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812229816) (lf 135249326424076) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280084) (lf 954870333990141982) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 8043564134837543878696) (lf 1564857) (lf 1564857)) (node (lf 138003407790235) (lf 141301337702436) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 882796790993436692) (lf 1056881) (lf 1056881))) (node (node (lf 128104447402121) (lf 1080962877555081268) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 9150539918246993887276) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1157555960211685458) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 891803990382395428) (lf 3162411) (lf 3162411)))) (node (node (node (lf 112710479093899) (lf 3285391) (lf 115462277578826) (lf 112710479093899)) (node (lf 93091568025198314593222676) (lf 8855148803294062952464) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712273) (lf 9372081008709192351820) (lf 1712273) (lf 1712273)) (node (lf 139104933028021) (lf 8560235080896750436360) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801155093) (lf 774708756306296856) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107765) (lf 8855274910680699322396) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 1157562552718147598) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140459) (lf 8781343811501069385742) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 12819095707) (lf 954870334661230632) (lf 12819095707) (lf 12819095707)) (node (lf 1630403) (lf 8855419032465845207080) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 1157552658723962918) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1071964470836232212) (lf 3178761) (lf 3178761))) (node (node (lf 401453) (lf 954865386523361338) (lf 401453) (lf 401453)) (node (lf 1663051) (lf 9298239972726016966702) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 630578717038575624) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440961) (lf 1044942872669356068) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 9463472261) (lf 3244363) (lf 107763280150566) (lf 9463472261)) (node (lf 7449468967) (lf 963882481382768716) (lf 7449468967) (lf 7449468967)) (node (lf 6241755205) (lf 9372080996614564446262) (lf 6241755205) (lf 6241755205)) (node (lf 1648386740367253550) (lf 9002650693891923230728) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 148437156888591) (lf 3506553) (lf 137455463252086) (lf 148437156888591)) (node (lf 3825655849) (lf 7379400274593406222360) (lf 3825655849) (lf 3825655849)) (node (lf 117661972979906) (lf 141304022384673) (lf 117661972979906) (lf 117661972979906)) (node (lf 13798732086666477846614) (lf 1098955282677137420) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 1269787) (lf 734173611149213724) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 6862963501421172195358) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 747686059164614682) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 135249460641806) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368103) (lf 981879287706239020) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 7896017206044386557996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761937) (lf 15972966510) (lf 761937) (lf 761937)) (node (lf 3522841) (lf 107762474844186) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001391241) (lf 3359067) (lf 8560181054193896308774) (lf 92919001391241)) (node (lf 1071961176664227982) (lf 1144031964036055126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027382927) (lf 9372026955618059157562) (lf 14027382927) (lf 14027382927)) (node (lf 7584210993) (lf 909801896485879816) (lf 7584210993) (lf 7584210993))) (node (node (lf 82209907429036952849072140) (lf 3506559) (lf 8781695129655400267858) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 9371765728147973521432) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771141) (lf 1157509776025010188) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445950812216) (lf 91268860657676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008776331) (lf 756694358199435294) (lf 102815008776331) (lf 102815008776331)) (node (lf 516157) (lf 9150566932148176764958) (lf 516157) (lf 516157)) (node (lf 67626072629275) (lf 294945) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578889967) (lf 10334978068) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 26940786647049) (lf 1135002774548742190) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 7896107278036934131756) (lf 57729259986953) (lf 57729259986953)) (node (lf 2900082) (lf 1157552660871446598) (lf 2900082) (lf 2900082)) (node (lf 3260709) (lf 8560235090792355086362) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155085) (lf 3309923) (lf 127556503011396) (lf 1155085)) (node (lf 11879686313) (lf 6420151563962208682000) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065127054) (lf 9372081006510169096264) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8255332435) (lf 115457848393736) (lf 8255332435) (lf 8255332435))) (node (node (lf 7674638256168252833928) (lf 918841536031588368) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 9371657643955939688476) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 88520215789582) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979507) (lf 8560181039900245147660) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 87971467575436) (lf 1116982328389730334) (lf 87971467575436) (lf 87971467575436)) (node (lf 1548473) (lf 9150422822457658785832) (lf 1548473) (lf 1548473)) (node (lf 1126021967331803290) (lf 134149076582436) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105585) (lf 1098969576328445972) (lf 2105585) (lf 2105585))) (node (node (lf 1044936280432255142) (lf 1144021519816441908) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912455598217) (lf 9371909854331165917228) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 1157562557281550418) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309867) (lf 1098969576328445988) (lf 3309867) (lf 3309867)))) (node (node (node (lf 95118293082253) (lf 3441009) (lf 135253487173706) (lf 95118293082253)) (node (lf 16376070325) (lf 7379472327789397770256) (lf 16376070325) (lf 16376070325)) (node (lf 16174948553) (lf 9372081013107238862932) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 9224416946743304585224) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429905049) (lf 810737553325326360) (lf 14429905049) (lf 14429905049)) (node (lf 12685107381) (lf 7822320292945868685340) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 270356) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 882783596853886990) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1318945) (lf 1116985077504344104) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 9150666016837537234984) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 13154394180) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 1098987168514752532) (lf 3293453) (lf 3293453))) (node (node (lf 368653) (lf 1080966176089964602) (lf 368653) (lf 368653)) (node (lf 22146662475) (lf 8043618184630142189620) (lf 22146662475) (lf 22146662475)) (node (lf 1117024664621220008) (lf 7305541231908302716936) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3547567) (lf 945864778902454308) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1122313) (lf 3457357) (lf 127554489745446) (lf 1122313)) (node (lf 61026049777679) (lf 1117004868713644108) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 8043699252721969889338) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194347) (lf 882780298318872584) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3244411) (lf 8781695121958818873412) (lf 9731956875)) (node (lf 3825639449) (lf 6420178589958019465240) (lf 3825639449) (lf 3825639449)) (node (lf 51132995625029) (lf 141296371138568) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672215) (lf 7231817308207136849932) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3959660571) (lf 783715955829489692) (lf 3959660571) (lf 3959660571)) (node (lf 8523341871) (lf 9297933719155262193694) (lf 8523341871) (lf 8523341871)) (node (lf 16711884953) (lf 17248239642) (lf 16711884953) (lf 16711884953)) (node (lf 140754468896956) (lf 8560172033800502018062) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 161631833538599) (lf 1144008874291871788) (lf 161631833538599) (lf 161631833538599)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 663585) (lf 17249026170) (lf 663585) (lf 663585)) (node (lf 3473693) (lf 127553684439066) (lf 3473693) (lf 3473693)))) (node (node (node (lf 756688309946753156) (lf 3318163) (lf 9002956955159259398182) (lf 756688309946753156)) (node (lf 3288719377) (lf 1144034163059310682) (lf 3288719377) (lf 3288719377)) (node (lf 13624729743) (lf 9150503904843137646664) (lf 13624729743) (lf 13624729743)) (node (lf 132507191877809) (lf 1107960283042971656) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97316511015053) (lf 734172510832263184) (lf 9076870056433054236754) (lf 97316511015053)) (node (lf 1531963) (lf 9372026936926361485336) (lf 1531963) (lf 1531963)) (node (lf 134154714497220) (lf 10805673996) (lf 134154714497220) (lf 134154714497220)) (node (lf 136905775554777) (lf 9002758782482003574796) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 981886983952629915) (lf 878297595452440606) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499761) (lf 9298239963929923944478) (lf 499761) (lf 499761)) (node (lf 138003676356819) (lf 107756703219745) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099734106334) (lf 294932) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57728185999369) (lf 900818892459933748) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 9298059827641410191404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 1157562556476244038) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 9224317877447106904090) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217805837) (lf 3309929) (lf 137452107808836) (lf 42334217805837)) (node (lf 16174686377) (lf 8043483056850111528976) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 8855401037858544992332) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 135249057988616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 150638596145172) (lf 1116982327450206224) (lf 150638596145172) (lf 150638596145172)) (node (lf 137451705688218) (lf 7822194192156302082076) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384967) (lf 9530515470) (lf 14564384967) (lf 14564384967)) (node (lf 68727732068411) (lf 747675606019375118) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 34636696870927) (lf 783718705078321192) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 9298059825442386935848) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 141304022384676) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 14093533204) (lf 3318163) (lf 3318163))) (node (node (lf 1044936280432255112) (lf 963870386754863158) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128107132035209) (lf 9150666019036560490540) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598065704) (lf 1157562558757945448) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359035) (lf 14093533220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112710479093893) (lf 3539313) (lf 134154512400466) (lf 112710479093893)) (node (lf 65424767508519) (lf 8855211853688846254096) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033618231379) (lf 9150666044325327929434) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982617780) (lf 639588115316588556) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117659959279768) (lf 900809545872900120) (lf 117659959279768) (lf 117659959279768)) (node (lf 12685058221) (lf 9298113862040845713436) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 107756703195156) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663447770) (lf 91268994875406) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 270353) (lf 783720904101576748) (lf 270353) (lf 270353)) (node (lf 178126521466949) (lf 9372062974519473537064) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827035) (lf 13288611910) (lf 1827035) (lf 1827035)) (node (lf 3293455) (lf 1099009158747635732) (lf 3293455) (lf 3293455))) (node (node (lf 103365905588364) (lf 918844286085726280) (lf 103365905588364) (lf 103365905588364)) (node (lf 129207314784459) (lf 9298113875234985246772) (lf 129207314784459) (lf 129207314784459)) (node (lf 137454927306954) (lf 8781280757807751200776) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293509) (lf 1107994367903711268) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 40134926082057) (lf 3424597) (lf 137450094542886) (lf 40134926082057)) (node (lf 131403519221903) (lf 981901277938794580) (lf 131403519221903) (lf 131403519221903)) (node (lf 936861435992506508) (lf 8855392020763685584954) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718443) (lf 84671522357256) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 3416479) (lf 8781695123058330501190) (lf 10671480971)) (node (lf 8120639513) (lf 8855148807692109463576) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045637) (lf 10805641224) (lf 64327672045637) (lf 64327672045637)) (node (lf 139654621749462) (lf 9395535884) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 6107160603) (lf 900809546141335580) (lf 6107160603) (lf 6107160603)) (node (lf 12819325087) (lf 8043618172535514284062) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978123) (lf 1157540563290570778) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243663455) (lf 8781596013080202592270) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 100067236438178) (lf 900815593925050414) (lf 100067236438178) (lf 100067236438178)) (node (lf 21878194247) (lf 7379535393577343860780) (lf 21878194247) (lf 21878194247)) (node (lf 2105567) (lf 1157540566109143108) (lf 2105567) (lf 2105567)) (node (lf 3408159) (lf 137449289236506) (lf 3408159) (lf 3408159)))) (node (node (node (lf 900812294652559497) (lf 3473761) (lf 9003083055948826001446) (lf 900812294652559497)) (node (lf 7583703085) (lf 1144046259834699888) (lf 7583703085) (lf 7583703085)) (node (lf 16040845511) (lf 9150566955237920948296) (lf 16040845511) (lf 16040845511)) (node (lf 1153054011731607728) (lf 7453232278088559411208) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 114910844559503) (lf 774708755769425936) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228341787) (lf 6420178592157042720796) (lf 4228341787) (lf 4228341787)) (node (lf 65426915254343) (lf 1157536164304470028) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238713) (lf 115458116829196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 878304192522305566) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056825) (lf 7379472340983537303592) (lf 1056825) (lf 1056825)) (node (lf 138003676356763) (lf 108856349065249) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105473) (lf 127550328438804) (lf 2105473) (lf 2105473))) (node (node (lf 97318121824393) (lf 954862087988478004) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125765) (lf 8855355984270085161004) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 1157559258209747018) (lf 16443580645) (lf 16443580645)) (node (lf 3375401) (lf 9224470999834437779482) (lf 3375401) (lf 3375401)))) (node (node (node (lf 86321394720907) (lf 3309933) (lf 130855172161606) (lf 86321394720907)) (node (lf 64325524299813) (lf 6641539514444890226704) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965201) (lf 9150666036628746534988) (lf 7583965201) (lf 7583965201)) (node (lf 13724918087124272185396) (lf 8781532959386884407304) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 5704491029) (lf 878287699444989976) (lf 5704491029) (lf 5704491029)) (node (lf 4094124061) (lf 6862999529118679597084) (lf 4094124061) (lf 4094124061)) (node (lf 14967038163) (lf 1157552657113350158) (lf 14967038163) (lf 14967038163)) (node (lf 69827243499579) (lf 1098956382188765198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10551960982613844549658) (lf 900812295390167080) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105521) (lf 8855355982071061905448) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 882796790993436705) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 16509747220) (lf 3482023) (lf 3482023))) (node (node (lf 19998916652) (lf 1144021519950659638) (lf 19998916652) (lf 19998916652)) (node (lf 8560226109437932765320) (lf 9372080991117006307372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 1157560360539963508) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522875) (lf 16509747236) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7526974222789667537028) (lf 3211639) (lf 134155988795496) (lf 7526974222789667537028)) (node (lf 16577405111) (lf 9298077826646756917264) (lf 16577405111) (lf 16577405111)) (node (lf 7718215763) (lf 9372063002007264231514) (lf 7718215763) (lf 7718215763)) (node (lf 69827109511283) (lf 8559928838321111941132) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10330428900450345582600) (lf 954852741401444376) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980091053) (lf 9298140883638609985564) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 141302814277652) (lf 8120901705) (lf 8120901705)) (node (lf 1144052309766652090) (lf 9002758783581515202574) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1319057) (lf 837764099630121004) (lf 1319057) (lf 1319057)) (node (lf 125908377215173) (lf 7527055302971760164908) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587351) (lf 13557047370) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 945840589646364698) (lf 3457297) (lf 3457297))) (node (node (lf 12617883788) (lf 963880282359513160) (lf 12617883788) (lf 12617883788)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 8389238829) (lf 639585916293333000) (lf 8389238829) (lf 8389238829)) (node (lf 3227975) (lf 1044950569250865188) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1335435) (lf 3539273) (lf 1099005860212703268) (lf 1335435)) (node (lf 7449485359) (lf 1144024267454660680) (lf 7449485359) (lf 7449485359)) (node (lf 6241755211) (lf 9298239977124063477814) (lf 6241755211) (lf 6241755211)) (node (lf 1957999) (lf 7453124191697502322696) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3424633) (lf 137454926381166) (lf 1171471)) (node (lf 1107989974287311014) (lf 6346382606463792283672) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12470512453668972429395) (lf 141300398063649) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 69826975260759) (lf 9395404812) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14563877001) (lf 1134996726496591896) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 9372080982320913285148) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 141304022384660) (lf 16711885015) (lf 16711885015)) (node (lf 8389615677) (lf 127552879132686) (lf 8389615677) (lf 8389615677))) (node (node (lf 160532187643941) (lf 954857689941966892) (lf 160532187643941) (lf 160532187643941)) (node (lf 125907840311429) (lf 7379508371979579588652) (lf 125907840311429) (lf 125907840311429)) (node (lf 778333) (lf 15570313320) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 91269800181786) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001325701) (lf 3424599) (lf 9002893904764476096550) (lf 92919001325701)) (node (lf 1071961176731410598) (lf 1080981569252753494) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040730827) (lf 9371927876426256826426) (lf 16040730827) (lf 16040730827)) (node (lf 1974385) (lf 9127100424) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 3383707) (lf 8781596046065551425610) (lf 9346855575561)) (node (lf 12416622761) (lf 6862963498122637312024) (lf 12416622761) (lf 12416622761)) (node (lf 119311307530437) (lf 1157560353292206088) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 1044912086343516172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407194837147) (lf 1116982328255512604) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 8855355976573503766558) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694859) (lf 1107970179386490906) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 9076842997451894620174) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112241189) (lf 981880387217866798) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 9150422824656682041388) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105553) (lf 1157560357318737988) (lf 2105553) (lf 2105553)) (node (lf 3178789) (lf 7453376403172240179226) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624270987) (lf 3195235) (lf 108864805060676) (lf 13624270987)) (node (lf 11879702697) (lf 5756068777307456864272) (lf 11879702697) (lf 11879702697)) (node (lf 999913480043151502) (lf 9372026963314640552008) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852679251) (lf 107761266884616) (lf 7852679251) (lf 7852679251))) (node (node (lf 7674566190327676371080) (lf 900809545336029200) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001394393243) (lf 8043492070646436053020) (lf 138001394393243) (lf 138001394393243)) (node (lf 12617996333166656897094) (lf 1157560353560641548) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9445854497302006923448) (lf 137448349712396) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736280076) (lf 963859941058854942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 7379535391378320605224) (lf 1564849) (lf 1564849)) (node (lf 1126021967331868874) (lf 141302814277668) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105599) (lf 945847186716147732) (lf 2105599) (lf 2105599))) (node (node (lf 128104984289417) (lf 1116991674574110772) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502125705) (lf 9298113870836938735660) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 1098993765584617505) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 945847186716147748) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112711552835723) (lf 3309935) (lf 127556905664586) (lf 112711552835723)) (node (lf 12617973941) (lf 8855193839290336739344) (lf 12617973941) (lf 12617973941)) (node (lf 14027432137) (lf 9298140914424935563348) (lf 14027432137) (lf 14027432137)) (node (lf 136905641205973) (lf 9076743914961557405704) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801187861) (lf 878296495538143256) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 9150422815860589019164) (lf 4094009373) (lf 4094009373)) (node (lf 16577716439) (lf 84671052595220) (lf 16577716439) (lf 16577716439)) (node (lf 140204713140443) (lf 9002704740385986658318) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14966579355) (lf 963862690173468712) (lf 14966579355) (lf 14966579355)) (node (lf 1663171) (lf 9150566937645734903848) (lf 1663171) (lf 1663171)) (node (lf 6376087639) (lf 1157562554328760358) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 1098986069003108372) (lf 3211529) (lf 3211529))) (node (node (lf 3020201997) (lf 963872585778118714) (lf 3020201997) (lf 3020201997)) (node (lf 181425459003467) (lf 9372026949020989390894) (lf 181425459003467) (lf 181425459003467)) (node (lf 1117024664621449384) (lf 6124949611188743929864) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3473729) (lf 1098986069003108388) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 13221568645) (lf 3260747) (lf 108862791794726) (lf 13221568645)) (node (lf 4228243471) (lf 981896879892283468) (lf 4228243471) (lf 4228243471)) (node (lf 5167947789) (lf 8043681238323460374586) (lf 5167947789) (lf 5167947789)) (node (lf 201218144985134) (lf 74769206771720) (lf 201218144985134) (lf 201218144985134))) (node (node (lf 148437157003279) (lf 3539321) (lf 7748524331441874059332) (lf 148437157003279)) (node (lf 3825655833) (lf 8043483061248158040088) (lf 3825655833) (lf 3825655833)) (node (lf 119860996235458) (lf 137449759055994) (lf 119860996235458) (lf 119860996235458)) (node (lf 13798732086666477846582) (lf 693631310845132812) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 2080612379) (lf 878288799225069596) (lf 2080612379) (lf 2080612379)) (node (lf 4228309023) (lf 7527046288075924013086) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 10335035418) (lf 14564368537) (lf 14564368537)) (node (lf 140754468946164) (lf 137448483930126) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 30239724216359) (lf 1080958479508570156) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 8043591158634331406380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1056861) (lf 17248927854) (lf 1056861) (lf 1056861)) (node (lf 3375389) (lf 108861986488346) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187435657) (lf 3391835) (lf 9076689888258703278118) (lf 110511187435657)) (node (lf 1450033) (lf 1080983768276009050) (lf 1450033) (lf 1450033)) (node (lf 16040730767) (lf 9298276008120105762874) (lf 16040730767) (lf 16040730767)) (node (lf 111225898279995991730552880) (lf 945830694041714696) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 3539327) (lf 9003056058540317540434) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 8043618169236979400728) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 76968230133772) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445145505848) (lf 7748380185467472363532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073901723) (lf 774708756708950046) (lf 120409073901723) (lf 120409073901723)) (node (lf 516153) (lf 9298140884738121613342) (lf 516153) (lf 516153)) (node (lf 104576584825608357357961242) (lf 1318948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578889951) (lf 1044919782924828692) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 57727649128485) (lf 1144009973803499566) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 8043681230626878980140) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925349) (lf 1157555959406379078) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 8781596019677272358938) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740957921293) (lf 3342691) (lf 130855037943876) (lf 24740957921293)) (node (lf 11879686289) (lf 6862873421732043227152) (lf 11879686289) (lf 11879686289)) (node (lf 1071978770662473870) (lf 8855392030659290234956) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 221205) (lf 954852740864573456) (lf 221205) (lf 221205)) (node (lf 1126004373065261210) (lf 6641602571436743295004) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415315) (lf 78073982910478) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979483) (lf 9076842996352382992396) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 103364831715482) (lf 1134996726899245086) (lf 103364831715482) (lf 103364831715482)) (node (lf 1548465) (lf 9297996775047603634216) (lf 1548465) (lf 1548465)) (node (lf 1126020317460381850) (lf 141303619682340) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3187075) (lf 13153894420) (lf 3187075) (lf 3187075))) (node (node (lf 1044931881915957384) (lf 900819991971561526) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107668906181) (lf 8855419034664868462636) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098120) (lf 1157555961688080488) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326251) (lf 13153894436) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112710479126669) (lf 3457393) (lf 137452510462026) (lf 112710479126669)) (node (lf 16376103093) (lf 7527046280379342618640) (lf 16376103093) (lf 16376103093)) (node (lf 14027399313) (lf 8855419057754612645974) (lf 14027399313) (lf 14027399313)) (node (lf 134705544077493) (lf 9003083039456151584776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429905055) (lf 819744752580083736) (lf 14429905055) (lf 14429905055)) (node (lf 12685107373) (lf 7822338307344378200092) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 1318932) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791643) (lf 891790796242845710) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 270367) (lf 1134999476013858856) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 9298239969427482083368) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 17248583748) (lf 6376054815) (lf 6376054815)) (node (lf 3326221) (lf 1071972167417741332) (lf 3326221) (lf 3326221))) (node (node (lf 33538124849165) (lf 1116994973108994106) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 8855274923874838855732) (lf 14698520779) (lf 14698520779)) (node (lf 16846282987) (lf 7453115184498247565320) (lf 16846282987) (lf 16846282987)) (node (lf 3178821) (lf 1044943972181000228) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 22541666230281) (lf 3277139) (lf 130853024677926) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 1135019267223158860) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 8855355991966666555450) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734831) (lf 1044909887320129544) (lf 17114734831) (lf 17114734831))) (node (node (lf 96217938927759) (lf 3277179) (lf 9076843027138708570180) (lf 96217938927759)) (node (lf 8120639541) (lf 6641539518842936737816) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 141296371269640) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 7305604284502109274124) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6107144219) (lf 810737553593761820) (lf 6107144219) (lf 6107144219)) (node (lf 8523341855) (lf 6862999530218191224862) (lf 8523341855) (lf 8523341855)) (node (lf 9150562459341049888920) (lf 1157532866709061658) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2089087) (lf 8781532962685419290638) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 1144021519279570988) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167279687) (lf 9371756731943835041836) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 1157533969039278148) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490077) (lf 130852219371546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900803498022609028) (lf 3375457) (lf 8781695105466144456742) (lf 900803498022609028)) (node (lf 7583703087) (lf 1117024659922944112) (lf 7583703087) (lf 7583703087)) (node (lf 16040845515) (lf 9298077857433082495048) (lf 16040845515) (lf 16040845515)) (node (lf 132506789224625) (lf 91268592222216) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114908697059469) (lf 734173610343907344) (lf 9003083092232709718120) (lf 114908697059469)) (node (lf 4094124059) (lf 9372080980121890029592) (lf 4094124059) (lf 4094124059)) (node (lf 134154915848388) (lf 882794047046451212) (lf 134154915848388) (lf 134154915848388)) (node (lf 136905775456473) (lf 107761535320076) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 981886983818403978) (lf 810737553727979550) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 499745) (lf 9372026940224896368670) (lf 499745) (lf 499745)) (node (lf 122610245066907) (lf 107762944606244) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099733975230) (lf 107756703219732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 89462576903014139050622984) (lf 900827139937992756) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135754527527676485877768) (lf 9371846803936382615596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 1157540566511796298) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 8781695098869074690074) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1206988891270283277) (lf 3342697) (lf 111063962566726) (lf 1206988891270283277)) (node (lf 16174686353) (lf 6198817656675055681552) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 9298122895628379537484) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 137448081276936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3556974613) (lf 1134996725959720976) (lf 3556974613) (lf 3556974613)) (node (lf 1548349) (lf 8855211860285916020764) (lf 1548349) (lf 1548349)) (node (lf 16577667287) (lf 882783596853862414) (lf 16577667287) (lf 16577667287)) (node (lf 68727731871803) (lf 9529622542) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882915343) (lf 810740302842593320) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 9371846801737359360040) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 11140382753) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 15570108436) (lf 3350935) (lf 3350935))) (node (node (lf 3959808045) (lf 1080963977066709046) (lf 3959808045) (lf 3959808045)) (node (lf 128107668906121) (lf 9298239971626505338924) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 1157559260625666158) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 15570108452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112711552835717) (lf 3178869) (lf 135254024044626) (lf 112711552835717)) (node (lf 65425170161703) (lf 9150359758868735950864) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839167571) (lf 9298239996915272777818) (lf 5839167571) (lf 5839167571)) (node (lf 1117027413064843444) (lf 6124958620587021942796) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 14362787992) (lf 900827138058944536) (lf 14362787992) (lf 14362787992)) (node (lf 12685058205) (lf 8855401011470265925660) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 141300398063636) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663447738) (lf 7231871352502177021966) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1319071) (lf 810742501865848876) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 9372080988917983051816) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 17248600134) (lf 17114587355) (lf 17114587355)) (node (lf 3375377) (lf 10335059994) (lf 3375377) (lf 3375377))) (node (node (lf 12617908397) (lf 918844288233209928) (lf 12617908397) (lf 12617908397)) (node (lf 15772377291) (lf 8855419039062914973748) (lf 15772377291) (lf 15772377291)) (node (lf 8389533773) (lf 9002641686692668473352) (lf 8389533773) (lf 8389533773)) (node (lf 3342661) (lf 945866977925742628) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1188989886728962057) (lf 3473749) (lf 7305793449980110340134) (lf 1188989886728962057)) (node (lf 105015105872015) (lf 1080980469741125716) (lf 105015105872015) (lf 105015105872015)) (node (lf 114362968260748) (lf 8855401027962940342330) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773485231) (lf 7748326140072920563720) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222795) (lf 3441021) (lf 9076843028238220197958) (lf 11745222795)) (node (lf 12416639157) (lf 9297870665461944008728) (lf 12416639157) (lf 12416639157)) (node (lf 64327135043605) (lf 1157532865501102088) (lf 64327135043605) (lf 64327135043605)) (node (lf 139654621749430) (lf 882782497342259212) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 50031738740763) (lf 918823944650850332) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 8855274911780210950174) (lf 17114325179) (lf 17114325179)) (node (lf 67626206978075) (lf 1157552657918656538) (lf 67626206978075) (lf 67626206978075)) (node (lf 69826975227999) (lf 9002956941965119864846) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1384489) (lf 900827139535339566) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 7527109346167288709164) (lf 14430052551) (lf 14430052551)) (node (lf 1826977) (lf 1157552660737228868) (lf 1826977) (lf 1826977)) (node (lf 3440927) (lf 7305793443383040573466) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597722763) (lf 3490145) (lf 9076870032243798425638) (lf 9597722763)) (node (lf 3288670225) (lf 1135043456478969976) (lf 3288670225) (lf 3288670225)) (node (lf 14966907023) (lf 9298140907827865796680) (lf 14966907023) (lf 14966907023)) (node (lf 9445818464106941382832) (lf 7748380183268449107976) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97316510998665) (lf 783715955024183312) (lf 97316510998665) (lf 97316510998665)) (node (lf 8254906427) (lf 6641539521041959993372) (lf 8254906427) (lf 8254906427)) (node (lf 52232641470535) (lf 945844441829752844) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905641107641) (lf 127552744914956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237069845) (lf 900809546275553310) (lf 51129237069845) (lf 51129237069845)) (node (lf 401441) (lf 7822194198753371848744) (lf 401441) (lf 401441)) (node (lf 138003407855819) (lf 108860308766756) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 130849265975316) (lf 1056895) (lf 1056895))) (node (node (lf 128104984289447) (lf 954870335466537012) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 9150503889449974857772) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 1157560357721391178) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 9224480007033692536858) (lf 3424553) (lf 3424553)))) (node (node (node (lf 95117487743115) (lf 3342701) (lf 134153707094086) (lf 95117487743115)) (node (lf 64324987297813) (lf 6862900443329807499280) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712333) (lf 9298239989218691383372) (lf 1712333) (lf 1712333)) (node (lf 13724936101522781667380) (lf 8781541966586139164680) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5704687637) (lf 734173610880778264) (lf 5704687637) (lf 5704687637)) (node (lf 8389107771) (lf 8043591149838238384156) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164807) (lf 1071934784021995534) (lf 135804116164807) (lf 135804116164807)) (node (lf 67627683373115) (lf 693632410356760590) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 86441664369572614550798350) (lf 900827139132686376) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9298077839840896450600) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 882796797234806822) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 16778215444) (lf 3514795) (lf 3514795))) (node (node (lf 19998916654) (lf 900822190994817082) (lf 19998916654) (lf 19998916654)) (node (lf 8560262138234951729288) (lf 8043618181331607306286) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 1157562559563251828) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 16778215460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7527046280383705464964) (lf 3252619) (lf 135255500439656) (lf 7527046280383705464964)) (node (lf 12819292327) (lf 9298239956233342550032) (lf 12819292327) (lf 12819292327)) (node (lf 63228026216531) (lf 9298276037806919712880) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440377431) (lf 8781289767206029213708) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10330573015638421438472) (lf 963859940656201752) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16980091037) (lf 9371927859933582409756) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 141303216979988) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 107761669537806) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 900814494413422636) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 8855220876281263800364) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 17248632906) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 1044919782924910618) (lf 3490065) (lf 3490065))) (node (node (lf 103365905588364) (lf 963880284506996808) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448843) (lf 8043618185729653817398) (lf 5436448843) (lf 5436448843)) (node (lf 200119438671948) (lf 6124958618387998687240) (lf 200119438671948) (lf 200119438671948)) (node (lf 3293511) (lf 1071972167417741348) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p39531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3a8f8c3752296061a88ac74d0e9607142f34ca18ec21e025e1c9dd1785327e1ac81d518c300340054c0da1c216b2605c74b0e9219ca604d1d5029d3016020814e84cb09943e9878497871d1c3a68c610e922f0c6324c038b4e0d7c1ae803101992fae44586b0978717e45e14b9b8b5a44541f44b1b86e22b868a581848f231e4444e878494f31d7443749dd86ba0d4c0fb48879942327c1d48ca2900721c44014759801e07521bdc7610f85019e0338beb1b21019e3a3874d18121d24606874b18160dec60185c70bee30142fc8b9b0c9e13f44ed89dd0b460d7c1ac8b1b009a01c403c806714f22b843ac829d110d2c6e3a3874d18121d2460685f917362ab61ae835303f5221e5568b4d02150dee3a3874d18121d24606837b23e11d6e3a587490b8219c21bdc7470e9a30243a48c0d13b627742d385f917360dec20d8423008601dc00547598e921d1c60682eb0ac61d34604845d048605d43a58c0b0e7a0d7c3588885110e1d643ad87910ef620ec0a380ad0b2e04340ab808723762c6a1bdc7490e8e30341bd874d181217e45cd89db13ba0d741a991f903f547f6024800aa3f702c43bd875b0f0e040a8fcc067001547de1cd91f586e647ce87c87f8a3e317dc60251ef8a5a36da8f6c8851137227444d4beb8e921d1c3a58c0b181a0d641a9864f0cae2faa8f5d0cf03b947a68f483748e9f437c422874f0f4e06228f4c7f7227e06228f3d14f0325452e3d787f5906a1fd23d8c7b122960dd28f2c6070455227e444889ea3c71d843c651e18932340a8efc6571b2147762d687ef23b722444224beb84d62faa8ecc0450271475e0b18132a3ab01040055111880a44428e9c5a70b46004400683e2a3a310140f380a714dd1d964488764a2871d243a386f50a86448a3ddc7bb22860e6a8e7c0450015473612f8188a3971d1c2c085aaa3930c74096816aa38f177c36451c58aae159c8de51c389e61d0c148830d0d0a47061a086af237f462c3f251ab88ce46aa8ded189029146562ce8747232946ee1a5859d02d504a6094800aa373010403f51b58b2e46d439351b78b2e1cac8dad183106d46a60bc91a8a36722944538898a36305e4178831906c146be2468548a17f0d541a290bea35b09140fd51ab86ee0f6a8d4c5750b55466628584b299730d8c2308575233216ac1f7850b072532de65b8cb906c1469e1bb841c8c831d3432051a587de111a3f1c7e3068143362d690cd03b5468e21e85aaa34318a4307519988c246642d5519f87de107a1c8c363072146168c28340a33b05fc0e5519b8f2e0b143af87daa3330ef4223519786ca002a8cac447089a17c431251938bea16ea8c8c4f32311463e3b08842a31b1cfc3a18b74a3171d6c44351898b2e1e4444e8838a2e745cc0a1481b913a206a41fc75f107e165a8c3c599088d46163f09183914e2292801c3ef0a913fee80185291ff51f4e44e87d2a3030d043e9889d0fc545fe69d8d3706c145f62df8390a2f7178c3645179996632c41b05177849a0bd40fa4d539aa635541b0517585ea09a28b9c79706821d7c3f4517186320b2a8b7c3e9221b44340ee51298b5a44a40c8516d811e1dcc3fe516ba18e202a3b9c87f0ee545a639686a28fab229c3ea51678bde16ea395c73f0e55459644e8790a2c71d143179161868221bc43887e6a2bf1d043a28600a2bb21fc44a515b8b2e20b445388369047229c41151598f8a21664488858a2af44341f551558e922e045f150df8c8a16b25a6c5a70016003c006842296970d741a9801103fd2d1e3a6874b169a2d1c2e38b4a8f731ee41cc47ff906a1ffa3a9c75321bd454e10581dea2a306440c3914fa23a1eca3e7c03f22491d5e3ab87cea29b1f3c1b8914b8eae1fda8a4c3ed221a077a880d1010731451e3ab87baa28b1eec1ce91438eae20023b8c8930ee145063a6874b0bca179c1d1819f073206443dcc7ff106a1ee289cc00f0015444e88985ac901b21fc4065131a26244e289fc7570f6144f61a9834b05961bda89dc3670022105c1c951399a3a033c67d513786ba0d4c0218011082e07dc041513583d20624899d11d0f8944c60698d14903320d440c481790ca205a897c3bf0bc944b610681daa25716b4894c7b51126211a893c21503294496008800aa1e71d2c3a390f2a24734540678cf2a2430394681511f895619c288ec8910f4d446e3a5874906b20d4c88cc2670ce51da64488768a22f441c1f55115a19620323aac8110eaa4392889c84d17cb442c1f64b818e9a1d245f28b80a2230fac887d0fb06e144363e6910b906a2042884c40307d5441e40885ad0eab1d54426510587da440e1ce91018ff6202a87fc40321fb0fac1ba90fb901243e644887eea1ef1d2c3a384df0d3943d6139819497cb1d343a485fb0bfa2f92879c4e30d392e065c085f716fd1d463e387510f6a0642878c1f3081243be09e805aa1db07a46a450eb801a43a601f800aa1cf100c1ba50e58c8616b2871c5ad073a438642387fb91261fea86fc7c903b943762d690cd03bd436e43f87c89b8b34846dd85291b8943663a990d7909216b286ac5b521a7138424850d18bf617f463b50cf8b5a43363e490cb90fe2122864c7c7218f224c3da50c59b06191c6c850c3841a077a6e7c20d1b9d43061ae834b217f05fc11250bd88b209042e5862ea177169c2d1839f07b1) (ReplayFast.packedGroup 6 0x12a3e1c0e30aba46ea2c8c01500561d243a3874b190a019c1af85a70b460d742c8858d08ba11545418c65019200c4017807100de01345bb8ab717ba2c1c14d82e72376038c91d41038f161e3403387490e8e1cf41af85a70b4616741ae83d9247e040c317845d08aa2a0c63280c9082e111a081c78b005637443c680150e921d1c3a58c8506b20d4c437887510e21fb43e18103156e00cc5bb829b0376490667e827104be2ff2081c78919161d243a3874b190a0a7428081028f1b019c3a487470482090c5bb803115051e2e00a802b0e921d1c3a58c8500ce1cf4626845909fa1e2c55b878d1ba233f45f583b9100a2104439923f0c5e42f41218b77005a2a0a91fc5a70b3a181c2264beb80561d243a385a306d6127c91d478d8e8e1d243c58ab70e96321462684fd00ce1164015874d0e7a0d641a985ed005a09c45418bfd04860a5c3c686070c5e179443785bf10e248f45f5478d8b4e1674226478b8e921d1c3a58c85189a13f40338459002a1cf40b9829d02061e2c3c688410fda223440386b107720dac91ec02b0e921d1c3a58c850b460d641a98271096e2ff432c8c6ca47712dc636523990e6487e420877e9813090c22e80ac955b05cc081402b8056446a025c061001500ae3a48747005627745ee402b8e8e1d24015866f17fa16f4556804b0b82290c522835f06a6487c6049238a43f1d243a3874b190a169c2d1835d06b207541f18b7716ae487a91ccaad0b7a012c0f085c10b4e481c20d804300f61d243a38b07005619bc5fe874b190a019c91c8c4d0b8e351c67e818101c22ddc0168ab6a47316f43a487470e963214033803100562ddc33785c917fa487e0c08d46a40f1d243a3806721a717ec6324aad8b822ab48698a3c80971d243a3874b190a019c1ae835923a648d40068c4d156e0754903402b8e921d2c2de85c10e8e321403385a70b4627745ee802b07b231342e3921c805700ac3a48747148a487a015c5bd0b821d243a3874b190a019c2d385a3096231b491c85c70b9231345bb83d907c600cc0188015156e2a0c015824300ce11743a487470e96321414e84f9148629141af8353009601343b180e318122c1a91cccfd1b3e12646e152378b7a16ea90ec1e91a8d012e556804b06ca487451e523189c203ca90ed0d30e961d241ac8353242e002c1c282670ce9485e1ac835304ce485a88fc365001e0f041c750d38b4e108a613c5c1223d2cc60b9829d0a02040491886b0964b228c3cbc8410f2d2bfe1c2842295d72c9457f8aeb023e2b32592cb31164a044c6134d159986347c09e8cfc97f70d948694ab59a2a0b0c6ca404b86ba0d4c0fd804a8ec31d843d2404b8096011c2d38ab480972fec556804b07e628f2904c3c100712d46033874b0e8e30c42e48b50966304640888b30a40b17042dd5201858607728dfc3c1006d320e68c8409195930b60b88c2c990313e40b8829d01c630b6082879102891fbe3f7837497b30bac2b1870b23da1ab2033c0670e9a1d1c1ae835906a60d2c0ff8bd9185a07a48bc4c2d8e8e1d34033835306ba07fc0f68bd897f7169c1ae835300922c160fd8ab5883e28f69028bc280cf1d243a3874d19061d2c640804d00ce2ad40b98501053a47fc5fd8b0506be0d4c0a787470e9a30b451d8a3d23a946ee0b9921ca2431d2c3a3869ea23f1d2c3a4911e98f30d0408187e50f0f22243c34c738b4e0d7c1ae809b019530b63a3874d00ce2ad41ae835906a600340088c2d18e607542de8267181530b63a487470e9a320c3a58c810b460d641a98c2c98e70034033874d0e9648248e985bd0bcd311e2588674960b2c142b180e1188e1e440804c6b8fca0d02616c4b704e231ac8908bfa980b16fc2f24b37a37e0d023cdc74d0b4e46523b1c173020a02c43afc78711121dea135c173111a1d7c9004067a46a01343a68747147628f41af83530696002c01f8041008630148dd8b05166e09ac63c806701da31cc2b792370e921d1c3a68c8305d6158c0b8873d06a60d2c0a3878f0f2e1d8c3af879b1146057438583090d960b446164c798e921d1c3a68c8305d6158c0b8873d0b3a0c3c91c81470f1e1e5c3b1875f0f36228c0ae870b0ad61b2c2a68c78a4731d1c3a68353069648de08882cb185909ae3a3874d0e92320c3a58c8106b20d4c327865704d62fea91ac5a306be0d64006810a980b0d7c1a98c04a31346240a35233853a1ab40829231911a48be420878a9b9f373c6b2522d808e002a907c5cb241d482e142869e988f0bac0a44b71852e1ac2443d20b110e365c1d68d9e96af1d343a38b570b8e2dc25abc74d0e8e2d5c623522b86ba0d640ea5229a44a20da3bec787111220ea3aec75d0ef9489e3b08832a44b229c3cd489f913e2072911c095001548862cb88370ec61e6c0ae521f89c2123290ec1050f22052290dc89310f948663a5874709d21a7290bc74b0e9216cc33952158bca0732906c05f0015482e44383af241548163a687490e8e48149068c82a427010c005514ba2960dca5b8c5cd16e1481e5bb85c7240d48466d384031b7d2d5e2e48b56a41f006c651520d8bf62f72902c74d0e8e4812905c3ab1b5948263a6874b0bda1d1c6408ab516e2311c2e69207803a328a902c5f70bfa2f62901c74d0e96169c2d183db0bc948063c58100a243195c89051ff86b20d4c13351f987a6)) (q (ReplayFast.packedGroup 6 0x4ad626184411fa14ace1a087ed0fd54ac628c91d8a55f00fc059807ea55b17bc37e52ab8c4e1892954c441241347647bc520381664822865c1a70325113e227908d0c9a41da431c4c30a4e4412227c64b0c9241e2224c5ad2196218a116c44f0b361122114c229068e08b26edc40306e133fe3a48ddb1a9236846eb8cff0e02127c12f8bf4a22b445490147d1914e1f42953c399254b1fec3d452518c924942951d1db03094a8642285aca53f441c1f68519252f4a5c248529d87b2003c1f0529b8dea4a6628c9112a52f12e487152958a3212461b48490a52747cc1cd52918046028a947c64d1b051fbe3fc88910fdd47d68fa8398a51b47cc1b8528b8e023742944c3fd07d147660b191d8a50f00348ea4b678e921d1c5b35285892e0dca941c74b0e8e1a7c34e82730972491a3bac8350ee9054e0a980f0987b1d2c3a48c490d9e30f21afc35f0b4e0d74065800d01914a062e48b54a4ff06ac0c9527d8e921d1c29f86f491032194440489790ca225a891c54522452d9e2a286f496a71d2c5b28b670b8e2d4a93dc39d24f31fec3e352778806445a93ac02701ed49ce0c491db8b5a476c3d352718f5606128f7c35d06b2073263ecc7d23de347263ec52b0a4e34625b5c74b0e8e019c63e85c916d549be3a6874900ce31dc3688c20a4db0e74307926ba4c61ff2934c6450e0216b4370915d1091499e3dc8194a4cb00dc443523da47a1ff2931c87f10c5498644887a703092256324871911292bfe2d38afea4bf431c3f8525da3ba0dd292dc3a3033e17b292cc52d2225493668f8db921b314b41f648958dc6436444a50df9092437a61dd23506be169c1ae924c82a748d41af835302a52d963a6874b187631d42e68b648317069c0c55257834e061292ac7fd0e3248f643f88630c21312e258867096eb1d343a5874924792d5e3a5874700ce2d5c5ba85cb1895494e0b180f8a4a319346e550e5908e4392927c067004a17dc5e1484b909616b2926c021019944ae8958192a4971b44367914896eb1d2c3a38b5716e9492638c861090c3224c4305247a28a0652922cddd1b96309c6d35243a2560652427c84f0b59490642385aca47f12e41ce523d98fe2dbc2e68c44a273169c2d183d922720f8291dc6491b2548a636e86d70049489e36d86d5004930662fb8c24982b1d245e18c190d9e305268bc4031a2d481e61585fb183147ee32490d6982f305c8fcc5f9183146961f28c830a5a340a89bc3a906e143865cf86dd1775434e5d186d117a1340e2048cc899e7316c62c85f9177533862d690e10731332e61b8bab0bf230ca652c17101c60a640824c95803208ec0278762990b19ac2dd4c6da216219a632c5770e7531362be84ea87bf11c412b80ca87bb0f742d083de97fb0bfc3894beb88be46925eec00d02992dde23385aa8c5f1d143174b7188de0322583c17902a52c1600785bf23f12b862cd841e956f14142bd84610b552a0e2cb922902c1291608f86d71f3921be0b882dd023205123d2c15d0a5e489c3d2480789ea04023ddc17500a215840a4478d82e20b9c02781488efb0d441a7846b00de0332081c25f1ea100ae14e85010b2e1df408040258f7600ac012803f0f1900ae015800d02051eee1ae83530f7607ec51e47bb8b4e108c015c02500561e3401f80470b4e0d741a98b04805700ac3a487470e9632141af85a70b460d741ac8353001e00440a980cd04e2042c5838a8317fa2adc0708d03192a196400c8c6d06fe31323c6c7490e8e290c522800a8f031eec0c94073883e0e32012c7490e8e1d2c642806706ba0d6401280730f021e2c66e85c70b9231345bb83c103a91e2e3a6874b077e30123c0c073005648f4670459195c20dca039c02500e616441e483bf020700ac3a4874706be168c1ac835304e2042c91e84b717fa2adc0818d028b2301cc012802b0e921d1c3a58c8500ce168c1ae835906a609c42c88bfd0b922ddc0ea83c1006633cc25b8ab70207039463640738e921d1c3a58c8500ce31342e38073020616460158dd11a8e1d243a3835906a64902081c0670e921d1c62684590e96321427e8025072a171c1db880510822234015874d0e7a0d641a985e50b7e09c491e8b7117f901ce3a48747189a0d7c2d3835d002a032c54180a70e8e1d241af83590b46042c55b802b0e96321403380190f0232945f58c94804b1d243a3835f0b4e168c1ae8359004a032c541807302162adc0818cab192a029c66540738e921d1c0398b070b4e0d741af802501962a0c2ce8591226e111a3c0c50108ba090c0ba85c7003202c41dc877f8f021fb440345918e8e1d241af83590b46042c55b802b0b4e0f6c25b8c4d18da00640718c9480e71d243a38a43148a1644005807500e6481c5ee45918e8e1d24033806300ca434c5ee40258e921d1c3a58c8500ce005401285c70b9231345bb878d006600c455b8a8302e60a74280845d23f6013403387470e921d2c64280250b8e31342e48b7700662adc679810380561d243a3835f06b20d4c0a98271160e03845fe40258f161e3408183d30b221d1c3a48025150605d400a886f10821dfc058804d0e921d1c2d3835d06a6108c0ff8c6500a62f72437c78b02060f4c2c8878d00ce1cf4439923f0c5d00963c587490e8e290c522835f0b4e0d7401280c910de481c9068bdc90df1d243a38a43148a) (q (ReplayFast.packedGroup 6 0x3a1a902c7171b0f361c3494d5d877e0e82686c1af1a1a35749025307981a0e6a902d20524821fec984839d203d481698385bf240a16b2983d2410ff60e8c887c39b201d34366ae81af221e34ac6949307074210ac21e93091f864c1468681ed1d354c262018b9a9a1b17bc686530787460efc7e18ddba3ba376a887c1e9248216b486b92a12436442c86d884d223a034c0ee81db22be0ad444e87170d261a3414883070d9606240c282d904660b146ab910ea60b004442385030b554c0e28386c4a40b442c1f483fd08120e3c0088eaca21f1f5c3f1486b908a1c2c44d886a9a1b16fc1df878b26020e840698007000610ac21e8391071e140c1fe85ab22de05e40bb8d0d056a04c26aec1af098612ec260900f09720e841d183bf0b5a435c950910f0fea442c86d884d223a07a41f683e9240a07740ed915f0312061428d83ff1aba0b64183823305261f22980c3630b7e16ea887d10f1f8543ee87d83e8a5ff0a8c07952fd82f216aa0d7c60708e60f94365867b0f4e06ba97dd0d704164be686d81daa5ef069489452f587520e6a794c0d11e514bce20192f186ea11ec1f552ef83da10243f5c7eb25db14641f552eb8416076a974cc810e514b9e1d6839a8fd7077430282b50fd54b960688f58a5c70e8c6ed52e18b62475296fc2c925ad440e88183e8a5bb011496dc16301454b6653c862e85930b1c16452d78bde1bf437d87330e1a0d8296ac40917354b4e23580ca85930b241b04f2f81a23cba968c2ff160d4b3e442889b0e154b3624083eca5971024964c0a700b14b1e0f492b49e7f034479f52c584b619da85ec1e921794b0e2fd83e8a58306740cc82730d261c5c31292bf88c64ae295ed2332577034479a52b984aa1902955c40309320dd2347c68f0ba21c5c95552b583660612919c1e92393435c86d81db04024a8488e91c8a40b100c1ba847507d547260cc91c7833e06128e2c19f033146f60209124a357088c0cc51a7833a066c100819f03b6463e8998184a2fb1ebc3e690bca21f100c88783e8a2f71fcc4268604a2e71d5c85ec1851a63076c0cf820103313296020801106c6002a64ac3632409320641f88ac98cb1bfc31385fe97b307b42048604835f06bc7e04b3187d20e8c1fe838e914f0d948ea489188120fa20d7c6cb03d2224486b92a121b6213488e81db03ba457c06990151aae49cc186828b05b20b143ea92b7035e0612448c1e9248216b486b921b2216436c0ee82b511221a4c38b9017113b4ab4449c51907d9224626084bb03d2435c86d81db03ba0c1c426915f0b5a442c93986cb05b2355c1f683e90a52146c1ff82c50fba165a444c25b03111e960b787a490ff05c48de487982e245ca43bc171238921c622d8c9480e70d8c03948658e822f62015c1730055216e3a192328f8713ec3e148538aba3202420c4fb194920d63a18b30900f05cc40348298e96471a3f6c74b22f51ac63a186b08d5f1d0c35746ab8e861aaa0a3c171028d05160b88144828705c40a1414982e20522393c73f0e4d1ca639f87288e471cfc39147258e7e1c92055c17501551ab63a186ac816305d405840ad82ea02b2082c173020903fe0b980fe820305cc08040fd82e603f2385c7410e1503563f680d48fbb1fb43ee47998fda1e62402c84110511f7e42088048f4721043d1476f8fbe1dba3b6c8350ed920564388814904f2224413481d91122072417c89d105d1f5e44e87d6905b229c416485190ca21e2426c87f10b51dae43f876a9087224c429476791261d9a41ec89110ed20ee44888508b5b21342d645979086165a41cc83d0b2d20de41d85968fd320e42cb47e7906e165a1a0c7e906811e0e3f3834081ab1e0c06a47cf86c61f3a0adc16f02b505760b7815c82bf05bc0af40af82ea02ba0b0c16f02c12f760bc8bdc97d715d45f54c098e8e31925fec74917f92dc60be8b70960b05d4604486f8aae21ba452c50b235521f60bb91c89093119c8d3484786c645f2066c17d0199031e0be80c6818b05f406240cb82fa032a0a7c179029d0e3e1b1838e819305f4064414d82f205320a8c17902a118fe3a6863e8c7b1d3431e463b8e9a18ea31cc74d0c710e361b1838c87270d8c1c9448d86d21232245c369091521163a290bc87170d8c1c543a186ca0e82247c369091d042e0bd810a833305fc0cc43fb86ce0fea38ac7490e291b263a586c8833705fc0cd419d82fe067239dc7470e751b1e3a586c68d8b1d2c36246c38e961b0a360c74b0d8105ae0bb816a8e731d1c39c47378e8e1cda39ac7470e691c4e3a487128e231d24388470f8e921c3a1efc17d07bd20461b18b048fcb06e41a087e50f7f22243df47eb8dfe1bea3e4c3410b2e463c3f547a78f4e419c3e48fd28f4f1e9c8388fd50f93069c3dac1e925451e9e3d387b503d243323dacd2d1a6216b4424887f0f92076c0ef81e503d6490c13b827510f91e9e40881e90b5a211c4248845112621fc44887b50f921e9c0ee88a51b0f063c0c248a583d2082410190cb032636146c381a303120b6443ec0d30fc30d0416287d50fc12046105820904063f5c7ec8eeb0b5a213441a8811256a0fb42948f7710fa09cc0b1925301e214242bd844109d521f62d6884910fe1f24423889310fa3f642f78d311a5a1a4c34886a90e2e146429086fd0e520ad445281dd114e07ac95bc7e10681) (ReplayFast.packedGroup 6 0x4c842d785b71c1a0ff430286030dfe1be424784ab1ed6124438b84b90d1a0e6c2e3907a9c1b082c3ff848f09563dac24784ab0922383425c800f07360e8c1c74f6b9ed64734850532183d2077415a86fd0df6123c255871506861cec2be84909b0f07a486b90db03b6077415a92a1223a490490d880d1b0d4ab624884b9073a411a6c3c8931b0d38366fd87cf1bef378c8e68df69bf738348e68dfa9b0f361c9565289834e37ca6c3c717092212e46c34e7d9abe07a486b92a1101a447473e92571e96443e449848e9e9712ac7a550338a6a16aa80fc6fd092215f42d54e7d83d2301486b90db03ba0ad4920921b0b5a1ffc4268d5f0bde39f4811901f2226146495686fb0e2e1bfc300849109721a342e383969e2720341f64e7d83d24a8488e90d7101a17bc86d884d25de40c40d783fd03b6077415a924124363c4c1c7838d0b82129c44992ad0df612443a387170e621bfc38a84b90c020d4417f82fd0d1a16ac0c2842f08ca17240428e7ca063004400781851d6206cc6f3502b86b60d440bc817d03ee0212789d0d7101a38fe2d687ff1c7d3abe282848c9c7f0e8c1f68519092212e48874d5f980a06a41f286cb0cf6357c3d390209abf06a41f286cb0cf61e9c81592a1223a38fc00781e921ae16b43ff880d07d20ff4686838f0b8240d48e68f469a1b0e8c1cc4c059abe4c8c0f481a920623014270909320660efc86b92a1101a44741f487eb1a1930162708c049cb34a241c74c05a19e07a40ee81db056a435c92092a1101a486c88e889d07d21c5c1fe84090d1a1a9475787eb1cb2110430b8c051e2539661df83c91cb13abe8108eaf0b7e0efc008838ea063357c81884e1264140f637d871506861cea7a5d03d239a3d2a818cd5f26464c9a71fd031258e38fa993d0cf08820e7c27081e903b6077415a81a907ca1b2c33d8f1321ae4904406921b07d222741fe84090e2e1a343d390311d5e1a9c00890351c0717041c74d5f83d20e842308e031aba357a701d0d7101a0fb428c849103520f94365867b0f4e404a6afc3c50792380c8678d5f03b5380e8128e5d23b61faa6afc43d0882380c6af8d610b55380e10592a11c0644743f54f13a042082c7895323a1ae203499183e8a4af07a4812925721294c96255848ca647101c0f481a921ae436c0ee81db060e4a8488e880d0d960fb42b38121031214bc16c87dd90661f74162532183520f94365867b0f4e40ca73ece7d04163ac298fd0d70b5a20343fa92f0a63b070c0cc531b83da3a7298cc1c304f2066a98bc14b02614c56234863ca61f0d8c98753138bca4c16231863c9a9b435c92090db101a213490d81db03ba080415a819d04e61a4c38b8609260a0fb26a5d0071a9635340da53118ffe0e6a987cea1237a3de2986c5ef19294c1628c86f90dfe180295ec6290ba506a695e81a8a5fb086c976c1bf03313cfe97e81329d9303447a74e5f8eea1f32354c0d31f1d06a65cd92ed03521aa472f8f3e8d5316b488583e903d24bb486b90db03b608341058201254244743f585ad22161aa40d4840908063b2478b8e5d007e02cc05183ed0a52058c7d152ed8d5216b488583e908064032902c76f0fed1aa60d484c1240a1aa296ac249044d06d692090d71086218486d884d03694aa63ab81daa4130a743e452058b5a442c1f48e5f841a333686b90db03b6490443088478bf6183a354c6a91e7d1c8602291d902c614f4051846508891aa623981e9248216b486b92a10ff6442c86d911d03b6083439087eb199a1aa41ce88469a1b16fc1fe840910220e3c0088df4999b07a4950911d0fd61c8486b90db03b608342d6910b08e6130c35488479cbe4a2440847eb834a0612390c1e921ae436c0ed820d254244742d6910b08e61aa42df83bf07d20ff4204911f071e00440c281a51be91aa60f490d721b6076c106860d87ca1b2c33d87a6876b084c0ed41eb801e211a0f2c3fd08120e3c0088e9a836b18a41da860d03ca07ac20381b48c1b0844390860c876b18a40ee81db0c02180c18382070abe0b7c0dac3ff0f9220e435488030b9e17440da83b4898303447a1427580223aca0d7c1e90fd506a668681a9199a09d495481eb240a1b2c2d690d72216436c06981df056a13040d790e31fc23bbc20192ed2411333613a92a903d6481426185ad21ae442c86d81df056a33340d78fe11dde100c1f585190a524822666c6cb098316b488583ed0a52130213ad205199a438c9028274999b082c26181af19994aa695492cd8986438a954d205219a09d613a8ccda6123f8213ac20b035f11049848eec835306bc6868275035248146664d3f8ff60e7269ed18b1155333692087fb073a3f4213ad2050d960efc3c58d5d01a615ec215844104ea082c86781df03b607ac260d2410b5a1dc4863910b011e06541f6830f0a420b140ae87a30fb509d6666930525aa39d20d4c5bf240a12e42618d5d0352433c13a81ed1d4200441c783fd173512ee88583e884ef082c0ca42759aba16b488592a8835312e46ae84c3240a0f4c71584c31a7a34fc26084bb248216b486b90c72216436c95481e503d606a424083ea8353101c1ff8275032a064c10481a90f9109d613b82750f914aa60ee81db056a082c77783ed0a3214a4954520583d249042d690d72542486c88590db223a07740ed82b5259a481444e530b81a2)))) (q (q (ReplayFast.packedGroup 6 0x435c40683e9081206bc109871f02fe16b43ff90d7101a06d40d4868f19621f3c73e8ea0996339f4777471f835e435c931880d21b61c7c598c1db108f211c1f4471f835e16b43ff90d7101a06d40d4868f041a39f47e241b5836a06bc0f2d0d7101a33341f441b5a1ae20341f481af03ca08040cc819f166206a434784031a7234dc69d8d351962100c920884321ae498c1ca8629257a174427e81b50e3e182a598d0d7101a0fa40d790d721b62cc486b880d07d219ec0d481e5035e435c4068201033206740cf82132482210c931836b072a1a3c303840919d6171431492bd0ba213f435383ed0c16146438f848f0956352a675c17f19d616fc1df8d5d234612240bf848f0922129c255839f1ffa33ac2df81bf262533ae77987cf1d4d079686b880d07d207940d790d724c6436c34784031f86083442381da996302147f241e5a1ae20341f481af21ae436c0f28b3183b6498c42341e5835e435c40681a90d1e08341098ee907d234a469584091d361f3c2d98b3103ca129c65848698eae21a264cc17f0f9d06a634781a91fa91a3e0d7868f2466435c40681e921b6076c1f48403041a4032347c68f035e326486b880d0b5a1ffc0f490db03b647241068e7d201d33a691f849099331a3c0d790d7101a07a486d81db07d210241fe8213041a4a8488e8c991c7e353264cc1e9193216fc1df8e592346004425581891d6a097c7424c9983d240c480a92c71932129c2558ce9239a06147228efd1d6a067c9014ce99daa33ac674842d1b0d32662468fc7071a133464d8c9919630eec6c3468f835e435c0f490db03b608340d49233202507ae1e981ea835f06bc7788fd8810b13841d0846101090e0e22f838a84eb124c24741af87061a3c77881af0b5a1fd43ff8cb1092609d48738fe09e730eb41cc4cb18b5a1ffc86b880d091e14641f5840304ea3f82435c00d019106be1c181af0d1e05fc77890d70b5a436c406884d0ffe428443587ff19621ffc06782751ef132c60868275261d21ae13a8f38870706bc3478ef121ae16b440687f5070621ac2158cb10926439c9904cb1891e4bbc28c910890d706bc347817f06d217bc2dd83830b86490490d90d7101a436c7f6866b11261bec24882b50972077c10092c0870706bc347817f06d217bc2dd90d721b6203442690a11de2443c253838307120df4449886b205632c2990c42b0bde05fc9808d371a761384042c3a109220f148194081810a000404052ef9a6e34ec971c48f091a133481952ad8dfa1bd41798714a52b003401d4ffd854a1b12306c60d00f93fb6270848c9de348cc0d7486b885617bc43591cb0e921bd2347c1af035248cc7ff868f26123f8a347c5ef02fe06a41b18c952002435c2d690db101a21343ff90a11d4a00443478ffd1cb23fb42df87a69cb316fc1df8e588d1f1a9c920921b1086435c86d877302fe1a3c100822303be3bc4889808f23aa047c7be52578746067c58d468f833206740cf82730d1d1d4e3a987aa9f8f0f041f4800f07fa0e32598c00307220e4c247848d0a0a3f1a3d3cb31073106be98487a7253e06ba8d1c48f071614641fe83ea8c1b0bec0fb41af8c1a06bc7e8514389ba12423d3d0d7109a203486d81af03523ffc7f190a10f4e3a92850c5ef25dd1e9e0d790a10c1a06a47f68ce10022435c40683e50d9619ec3d383a30b7e3962883c7ff073142860d78fc0a11f100c86b85ad101a1fd480fc3eb0d1b14643464fc78a6a2dda7b5c4b907351836984860c8d1b123c24983748c1b1a340d7860c9e970f0c1e28d87a066361c248460d8c1a435c40683ed0a322fea6afc56b0f4918360d48fe321ae20341f481a907fa102475280110c1a16fc1df838e8d1b06bc0d48fc71f961a346af8fc29beb150c2474d5f88060fa440490f925c6227627083a08d1b06a47e38d2b1a5217bc3468fc921ae203486d884d25de3a6c0089241108622746af83e89b0f13642d54d5f9a5234ac1fe85fb10d60e8c2e786a71f9a30162e084ab072521ae21e886a913b06a47e38d2b1a5217bc86b880d21b621349778e9b002207741f482b507fa2274398886b077a0eec2d5486b871a129c21585aa8d1b16fc1df930100060e44253842b234506be36581e9035e100c86b85ad2542203442687f5223a0fac302860306e20dd40c481850aa20b9432d886a84eb444c6fa839c835f476c0d48c050d1a357c33d827521ae436c406884d112206bc6c34e7d873a38fe1f68df589724a526c3d0d7101a16b43ff8893255906be0f487eb0b7e06bc6fa8d8707fa0fac30185190c4e123c1bb84a7095637de2f485e5055e1b126c3c5bf10220e4c2558e19239a39ba0d7c5bf03d2077415a87eb06d217bc8a181af0b760ff40018811071e0e4c1e583cf095637dc8159033203d09d60d48c050d1a357c80681e90b7e361c7a590d7101a123c28c83eb07fa102413a83929b0f361c706c8592541361e86791070b7e0da42f785bb000606bc1fe8e3f071d357e2e281e921ae16b4950880d109a1ffc88e915f1abe40846cd908f0fd60fa420383ff07da0e741cc84f10ace0ee440188389abf4a8488e81e920261fac86b880d07d20ff44088e4c8d1b30146af8e7d21ae4a84406911d1b0e495c44888930d1937d6008800f1be91a360f490d721b6076c0ee82b5254244743f59241243616b43ff884d0cf6) (q (ReplayFast.packedGroup 6 0x19c3a6874b0e8e31bc340869d1b252c0e365859d0a8e309c57b4b018b4e0e441c58011083d2bde88b8dbc94ff019c3a6874b0b4e167463a8c2918ba1534095812f083e04345808b33009a0c5c2b881470f371e6c3c7471b80e630bc03386d10d961d343a5871b186230a238dc073185e019c36786cb0b3a0d4c1a5871b021a1534168926e8e3717141d18c2f07fa01cc2fe85cd16061c6c03393311b311c6e2e283a3185e0ff403985fd0b9a2c0c0338a7f0e364844380874b0e92168c2018dab1b7a43dc6254a7f8b8a0e8c61783fd00e617f42e68b03166a2d1c27e84530e0a1cf43f48a7f22ca2bda5a3cc870806322259acd171a312c0e3a6838f16964cf45a04af78d960e8c617806700e61b3c38287070b9a2c0c38085c50e961d2457b84031b5636f4338935907412bde033874d0e961d243a38d991b4a1024338814726b21a7457b868124212c0e1fe85c50e9a2d4c57c933d028e103c2048d9894ff01cc38284fd0e7a114c3f39225107e1c0461780670d9e1b4453f8073185e019c367874d160604940958b2b062e0572581c5cd07fa01cc3808c2f00ce1b3c36886cb074617143a6874b0e922d1c937933d24221a0460f93590ce230741b68da494ff223445680670d961d342ce867b0d5a0cbc14b872b0c0e29fc2a3812b06d227b48c94a7f8e9a0d641a9826717ed01ce61780670d961d343a587490e7a167463f84fd00e6151c63b86d3245215a463e92a11856043442c85ff0c02114c2a991891606049453f8b34a31305c41738055231129fe0b7831724411e6e912815c80e71d243a68c2f147217141d18b7500e61b2c2d3835d06a60d2c53f8c2b05a222749158c7b03f6107c5eb879b18bd22761d1889c94ff1d243a68c2f0d9617141d18b7500e616749139229254231dc42c854d0bfe180444e83a316ea17141ae835903aa1e6e3a68749147231ec3cd8d1d001e36ac20492a28f371d243a5874d18fe019c2d3835d06961e6c064822514fe065c0298c070d06331a63dc00d1d3501ce3a4874d0d960e8c3a5874721ee1a746188c2b244e48a463b935900e6444c6d54c3186a60d2c1664c2f9afe30bc2e385f925821b2c3a5874706a60d2c91386cd059a30c2617cd7f0b8e0e8c2e2874b0e92169c9b28c7b0bf6318c20d80730b4e1d243a58c6308360dac6179245173530be365874b0e921d1c1a9834b185e1a7299ec759071d4b0642790d70eae203499e4c7b8e921d2c4ee8bda985f4d6463d9229059a30ba3acc35d06b21d62039d2c100e54d9e3a4874726cd4dae3228d90a6d3069c0c853678dea1bdc28c82b522914d961d1874b0e922dd42e585c716e54d8e0e68038a6c3097c0c34cfda39a33f29afc1e723994d7632186471ba643dc6e1535b9b7e36f48f0c6430b5933ee8f08da519f6367424d8cf6a53b169c2d1929ca6b316742448546a183069c0c28b6ba29e06425a8d14710ad06be0d783e8969f2d3c5a84b6986ba0d2c0bf90c10882089a5a8cb5124522daa5a7c74d0e961d245b492290d9e30ac61785c9169d2da63a4926f26b217245b486d116914d663a5874918f61b4461152458c8a49120ecd0cf03b14916324864d24894d5e1ae834b044e10ec11251238e921d1c8915355875233829a9c5a326a312dc24647cb912e1f2a891d1230de94d3e3238497090d4d364b589710c1225526e6c6430c8e378487b8dcca69708340c8518fa31e077299fc1850f5e4cfc3d55349a45243729a3c89b0fd130ee0b18045239e03c461d80a2a68b0114098806901454d0e8ee8372a6832f943e6533fa216436c99ec3ed24520772039c5a706ba0d643ac8072a6770fbc2a351e199f647846e44cfb892e127c67d4dcb9b961c646e64d059a0e1c6468253399baa1c646e9533785be45ba8f3d1e70309440688083e8a66b05fc8de5333841a4332997d0d705864cba998c6cd0d9e444a997d0db03bd36ae6dc8dab07523662996cdb51b520ea46ea532b901a1b3486b46d38da61b64012532986ba0d641a9834b1a8e45fc1d48d40a5470d741ac83530696330c65d83a9196d4a361d48b1aa3e7079c9514d65a27e061264dc3a91935328e8f9839899374a341cc4c978166066464d8c971a5606ac6a34c9b9aca328c0d38c9a9acb06940d98d64993f0d7464f53278c461cea991c175107220dc3ae8787015e0ce4082532181424b22989c24b0c794c3e594811115e54bbe114822b048e066a964c32702d54b060088390a55318a4901ce0d0c05472635385d0a3470e8c2f451858642456e1518286a213130c1ce50a18b021112818c76f102540ae44d87e28b9f18a42e786810c152cc6931880d21b6084c598501f87d6046402d4fed83da47aa7f0c31d05953f1e25c8fc5892612327d1c54309213dbe23186409dfb0bb41654ef18806407a76ac641069e1c5275ac54317f53a6e1b491d49a3b0da48e74cc183da076a65fccc1197e0d8268dcd1d1a360d8272cc4690c8138fe0688f509b0f10242018eb69a9b125c7a64d4b84a218f23d3d0d70b5a20343ff87a69a7303c428484ea9a6f3bfc1d58e009a6b0ebc2e94d29a2b614ba675c0cf1edd3336261839a99634614394471f81a63e8a347c1ed00b106d60f692c8835f4aa440941a9a1ae20341f481af0b5a1ffc86b880d036a06a434784031cfa3f820d7c1af21ae498c40690db1662) (ReplayFast.packedGroup 6 0x16fc1c4801107021d645a5800f091e03346178541156a2e745d28a6b241e2cea553c5b30b62124424683f900160e242d985b109220fe400585410b4e168c2ce834b26a616f45538435074205ac1f1802901e52a9e246866f0b7a193c2d985b109220fe43a3874b0d3a002c1f785410b5e49f43a6835d06b20d4c1a5929d05a207dc55a8aa7039a0a1c07b9235185e2e945ce8b3b0b963622553c35306ba07dc2d985b100164a740a7874d0b4e16741a58aa7232a05ac1af8b7e954f0d4c1ae81f7029e16cc2d8800b0e9a1674553932101362dfe07c8081032e30bc59d8ad1174a2e742e58d14954f0d4c1ae81f70b6616c43a583590332075464f8015004e30bc51e8b8515a22e845538ba7173a05c407084f10d02216a5a9c0190ec52bde30383e50e411c1687b84b28bff17fc57b87051afe008c2e285a70b3a111c5a983fd22012d4e01f80110b4e168c1ae8353071e2d4c1f045ff8e0a2bdc00887210bfe35fc2e285a70b4616745cc83fd071e0f84223803f16fe02cc6da807f0c8a07849604bab83d235025ccc7210bfe35fc1f4880d16fe437c6da4b7f8e9a1d1c37c4af78e4217fc6bf80230e9a1d1c2d3841f16fe32ec57b840903da1a462f78691035d2dfe880874d0e8e10245bf86f919912dfe3228c2f25812c061ae835303f61d246178bc095ef0d741a981fb0e9232ec6da81ed08121c045e045ff9afe17fc0118af70b8a169c2d18b0107c24a746bf85ff07fa102466285a70b3a0d741a98447007e2d4e0598b0383ee01fa580c5ff0e0a35fc0118af707fa10241c7801119892bde8808db08e0b008c2d3841b0b4617141ec8d7f0e0a2b5e2018d6e8e0b0d741a9870515571d343a48c330bf230da2ffc5ff113b07a469946f98bde4d9c348c2010c4917fe2ff87491afe1d1c86b92c121b620340ee83ed056a146437c8d948bff17142d385a30b3a17fc1ec8363184e485c2dd928f160236522ffc0230e9a0d741a985ff03ee2ec22ffc0230e921a441ae83530c5217fc0fb8bb48bff22741ae83530d9a17dc2ff870583ee2eaa2ffc74b0e9219c43a385a7083e106c1c28363242e16ec382869d0bfe3782382cc2706c6168c2ce84eb1b2a44848ea8704913b1d343a587490b4e168c2ce867b0d0e19f461c8c43189213ac2fb8c27083630d2348c74706ba0d4c0fb8bb680e71d2c3a3920a80471d343a38073004617bc312820126ce35fa011c0230e4101ce0398d94804701cc6ca8a671b1e22746c183a300462bdc325862921ae4904931884324360e848d085d1097208040cf86910332063c0d48d6294cf0d942f78a6714ff05fc2dd45ff8bde3762011c0231606171c2ff85cd00e6365428c87490e8e1be490c85c506a60d2c1658a7f06b20d2c14383650b4e16741ae834b14ce112c1138c3a94cf1d343a3835d069611042f782250c491a9e1ae835906a60d2c0f48d528047171c03385ff0ad213f42e680730b8a1d3439e85a70b3a0d741ac8353004607540fb936503322d042aa82e918e630bc533804d02ea116c11d87e90b2e20fc44d8ca1115a1c2c05686a7010e1c8c303844a8c4303bc051402396a60e8c2e285c70b9a29fc581836500ce17fc2b484fd00e61d343a487470e7a169c2ce835d06b20d4c1a581f70c420664011803715ae02cc22586070c4a17bc6e08c8d1aa633940f48bd716fe2aac2aa8315040a0a7439488ad115e20fc95983ff266d2b5e1ae85a724460322011c35306ba07dc033856909fa1d343a4873d001a008c5838c2f14ea2f5c5bf8aab15ae05d422d82350aaa0c5414e82eb0f9118862e385cd06a60d740fb8b5300ce17fc2b484fd00e61d343a4873d0b4e1884006841f185e2f5c5a08aab177a15540cb817308a620fc5cc88ad06221a0c393462196a60e8c2e285c70b9a29fc58183650b4e167401b809b089618842dd4b538b8a171c2e68a7f16060d94614819b033a009c0058b530b7530be0f481ed196530a61d18b0301da0e8260fc353007e01140a84b538b4e1674310809f08952d1e25c9102960701cc6ca87490bfe14643a386f50bde1c862d3859d088917fe2e285c70b9a29fc03380730b4e16742ff867d16061c846f08db30752369c1b185bb160317bc2224721960617142e6807307461d2c3a3869d097235fc390932d1b6a2c049ac8b53267a0ff48814721a1e61c82599c88323061c9a390c5ff0e8e1d2c34e869f160617142e385cd14fe0e8c3a485a3218a0a1407680ef0ce21c14599872106c612c2390c5a306ba0d2c2dd85ef0de6089c3908b47194a12c25a3c5a706ba0d4c20f80c9168e00045fbcb0702612d1e1d1838f24c92cce2e291ef16a51c163a487470b3a0d4c3824b038bfe171c033867d15ef48646c94a7f8e9a0d741ac817f039a25aa383c1e91aa11c162a491710df117fe2e3870710964a842d6881710b2442c2ff83ed0b8a0e8c5ba83fd267a1d343a48c771b5636641b68c69074212e424487051b6d1c1e2e687070bfa444c427913f030a350a38dcdc1080636a2383d1171afd1c163a58749090e4d3c2498b3280e70e8c3a587490d9630bc03380730da21b3c36687050e0e1c0438d8a7f15ee2c0c88b8b338ce236f2581c74d0b4e106c95090f918b2019c3a5874709264d6434e8c550d020dd46d34af796022c0c57b884b102e124c6138b330972121c88b8db69667))) (q (ReplayFast.packedGroup 6 0xecc1db836b08362f8c5af844b0136006c53e466f80ce2d9c1ca80730e9a1d2c3a487470b4e167463f8b6f08960a6c04387050cf61a741cf85ed188a2dd427e8db90d5e222c401889d0cde317a44ec45308060eca382c5a700e616743a4874d00ce112c3a58c7f004a2d9c38285c10b7a106c62f92110d0231c444e90bb08062dd46cf4705810e01cc3a6874906ba0d4c3378c5f16ba1c14026840903fe350c0f98bd696bb1d243a5874d18fe009403985c3242217b4340839f18e11c1604387490e9a2dbc3a58c7f004a16cc2df870507820e7c6388bab0d0235440d98ca68e0b16fc2d98b75175119be03985b30b4e107c20d8379009a16fc5ba8baa80cf2d9c6c780730e9a1d2c2d387050836227433785c30bda2d740338b6316ca31741cf8c550d0237743808651177237825b2c073080648446d287190c862ee438d4b638e961d1c1cf869c96bb17e42fb85a700e62d72337cd8f0cde22742fc85f70b4e01cc3828b5d88362f0c555c609035d19be2de889d0b4e01cc382841b16ce1d343a5874706ba0d4c3378b630d3a35bc20181f71b1231745ae8bbd0b9a0e7c5554b638e8e1d242d786f50a3222742d380730e0a106c56b80670e9a1d2c62e8b5d07ce202440690f921ae19f46e98b651b4d19be03385bd113a169c039870508362d9c6c7874d0e962d8c99c866f00e61c6436686cf2422445a5b1c0670b7a169c039841b0e9a167487b854716c6367c6ea84030d9e31625b1c0730b3a43dc2a387470e961a7403385a708361d345b186cf0cdf36a438d8d5518ba2d743378b658b9a0dc25b1c39f16c91c16382889d80e635fa382c5c11b22363c5b385bf0b8222745e48701179637346aa90d72542498c41d91a104021d343a585a30332359c0d38b6d239219546f0870516c52f2e2e085af0e921d1c37a8bcb0a8643145dc4bcb8e8e1d242d7913c97933744380935d1baa2ee63a387490b5e4a6a44ec5c10b7e2d9c0398d8f0b5e1d243a386290bee36e46e8870126ba22746ea4bb7996606cc6484bab99ba2ea63e78cc28cdf0a6c32787f30fea21342d686030d9a19f4174818117e619bc627855b09f21c2c8f686ac974f462c41b4ba180e636645b385a3092612bc1b990f70fea4d6a5ccc6470c8636dc87b8dbe96cf01cc3904b55a49219242244b3b813e002a57fc7f506e522963a387490b5e227637a8519222d1e960f491ea80e7277403944bf8b664b821afce0d0c0901ce03984330f4a363a039caff0f4a16bc3a6874706be36bc312820126ae01cc6d9864b175643321afc7a50b5e1d343a3835f0c4a363a1afcaff26ae01cc1af84bf09861c1a25fc35f26ae01cc0f48d5115fe192c871435f8f4a363c2ce85a306be4d5c03984eb0402227457f843b114a130c25f8ce303b61f1c86d8771011e2d5459d806696ab2bfc3a385f716762f0c1f78bd308fe435a59dcaff0f4a0c5c39588ad0f46034c0ae48a58e8e16bc3a6820115fe1d245e58bcd0bee2ee41f786f517921b3c6f0864b219922763d285af0e9a1d1c6c78625113a0d7c100935700e61fbc866489d913a1e942d7874d0e8e48742df85bd154e16bc10085a306be12bc57f874d0e921d1c1ae835906a60d2c0f48d4f22fe191c24b8c690bf6314c1f786f518ce4d24353489d8b6616c42d7874d0e8e229459d862526ae30bc02191250b8a169c2d183d9113a07a4994489d804a1d2c3a48747189217245aa81970d3e22746004b3b8f4a43b2452c7a50b5e1d343a388a5154f189487648a58b8a16cc2d89357185e010c452819722722dd2452c7490e961d3463f80250e8e1a7c603889d8d061c1a3d2c89d0f4a0d7c5538067004a2ac431487011676193445287a5154e009438085bd1b212cee6e185bd1b912a9e1af8aa71b052bfe1af8d82954f2a9c3d28aff0c9a1d2c3a3869f04e601cc6ad8b3b24052d364268602967718249214aff86ba0d4c0fb87a50d961d341a9834b15fe17dc36882cd17492bfe3a3874b154e1a7c3a6874917ae18245c0828526ad2a9e3d2835f0d962a9c5588dcb0e3249443a485a306ba0d4c57f8ddd0e022cec2df8da7095e125c0fb8bc69677374c3148e0d0c012bfe3a587490b4617046a8927304b6311a558c0670bee0092553d2510e9a1d2c5538719004a1c0445285bf0b7a36946a792a1223a43e40c2925b06e1229603386290e961d2445285c11b3e351c950911d21f206241ba825b092619d2553d251110d229603380250c524a2a443d2a1255221646e986050b7a1c046ee47a586be1e9489847ef9b26192c6c147a59b2a16bc5b347758fde0e721fcc1a50f010e063ba87ae86bf16bc93e84730b6616c43a687490b4e16741a9834b154e1384166835f00160124023804307e60fe455a919502d646b40a88a3d185e2e7c5d48ad117462c342af85690d9e044c18b87a486bf2a9c2708353069616bc93e84e3059a16cc2d8874d0e92168c000838106be12241fd8aff169a229403b8075026e12dc55a85bd110e304460985f917390d7e1c08353069616bc93e82cd0e9a1d241ae8359091e15041f78ab5167616f413481f706be2e945cf85f717510d7e1a9835d03ee1d246179235029e02041af843b19fe2dfc3a68067183a2ac45f780e51a092dfe2fd91f896771d2c3a4835906a6099c33a85c287030d4c1a585af24fa0b343a685a706ba) (q (ReplayFast.packedGroup 6 0x2ca41a9835d03ee019c2ff921d03e2019c2ff87211baa06346bf874d0e8e2cd46e78625258216dc9138b0122dd2cd65c081ae96531c840f880670bfe35fc1008b291b5a48746ea81af2582100c94192449653019c3a6874b0bce45040cf8d411b6a07a499f472183e2019c2ff8d7f0e9a1d1c39085ef0c4a08040c680670e9a1d2c1ae83591b12179c2f29141039635041e981e91b2e1be620181ae87cf019c3a6874b06ba0d642f385e50062072a138c5a70b3a111a0f8cd7f0e9a1d1c2d3859d088a1be40f88b350e961d340338b290bce067c2d3859d088e35fc6b3817f222a35543e78d0307cd07c659a80670e9a1d2c59485e50bce169c2ce8447088a0d741a981f102fe4454111827103ee1f3c96e85a7083e1b2c6bf87490b3a0d4c1a582d10a9a28f487091a521a507c659481f11afd2cd659485a70b3a111c6bf81f100ce05fc88a87cf185d2ca603385ff1b112c066bf840308122ea46cf41f180ce1d343a585e50746179c0cf835d06b234ac0e581e907a607c46b0477f83da331a38dc06714cd1a9e0f491a6897f19242d642718b4e168c0188c030f9e0f6a039cc2502222bf2033c0731afe16bc3a6874700ce1894100936704e20ff425f42718b5e1d1c3a680670c4a08049b38271097f06bc1f486a710261d5c0ef9229244e445a138c5af0e8e1d34033862504024d9c039835d06b20d4c1a582711aa61a9c38d81db0b821f146ef911d239a341a138c35306ba07dc3bf85af0e9a1d1c0338625040201cc3a5874915ee09c42e085bd08062ac459a8d9f1a76492c25f81e923a62f5c5ed85c7176922761ae8359001a474c0ea8b5684e322742df87470b5e1d34033862504020d4c1ae81f70e920d642018ab11a76369492581e919ee09c412f8b94913b1d1c2d7874d00ce18941008af70efe170c44e8d0b1a4607a432292c095ef14b4161914895030ad49148a7d8e922f0c62d86d1182922962fd90d2913b0d4c1ae81f7002217042d7874d0e8e019c31280730b66169c2d1859d237231cc04d844707823a6c259838c8eff16bc3a3874d00ce189410093670efd221e3a6874919e51dfe3bf8d030cde170444384091989221e33785c10e0210241a5835306b20d748bc81ff0e9a1d241388cab04be2e542fd8bf88eff01cc2d3841f16021dfc03985a7083e2f0c366c6cd17351dfe2d7874d0e8e019c312820119921cf60f681ae8cdf0d741ac8353069610242018cb68ca307a40f8c4031635019e1ae835303ee01cc2d985a70e3a019c0a9c41f0f9e106a033c07302a6350c0f48dbb00ce067c3a6874b0e920d741ac81f11b720754314862b0cde2f5c5ea865119791c762d3859d08951946039840f1b3219442e08dbc8c57003495741f180e6054c6a181e900ce067c2de8dbd030a44745b38b992541054e033819f00e6169c0f885bf0b7a106c0a9835306ba07dc3a587491bae35246d0840303d22f043158bbe82a707c42de8067033e1c7420181531a9e07a41f3c18506f30fa488587ae82a7100c1a9835d03ee169c03985bf08360f9c2d380730b3a112c2df841b17860d4c1ae81f700ce0d2c617803f06f218242fc9155044e028404d81970102054c03f471d83e216fc6b746758efe0eda1bcc5a700e616fc20d85bd06b20d4c13883788ca3194432b871c8c57195c32a91f087cf1d2c3a48bc1177e19445cd41f183e217043158d4907ce3682315c6750c5218aa33ac1f10b82351c1f38d9e8c57019c1ae835903e2169c03985c1083627740ea859d06a60d2c3378403081218ac65b43e783e2169c03985c10836100c3a587490e0a19d412d8d8f00ce067c2d78747030e1ebc3d5911d2216213439e862925420f9c28c86d30dea375239ec66f03c2180a38ed1db030d1c16249851c8cdf019c1ae835903aa01cc3a685a70b3a2ef4617862b801a4abc225451d880643ec87343b3880a2e6a1bcc74d0e961d2462f8c5d0cae2fca0f8c3791a9e019c0f8936b033e16bc3a4874706f2377c37a851903d23c4c938437983e2363c32190c51b2643dc57b41f180ce01cc2d3859d03e2112c2d985b106ba0d641a9834b173610248bc803f193d07c60f492a1223a471c033c0730e9a1d2c6c78b670cde18a40f885fb00ce17b46a38db90806367c2e08dd126ba213c89f8cfc80cf19bc0f88d8f00ce0094304862916ce0de420183b31b3e17046e8935d03c90ece2df8ad686f30e8c3378d8f0c522d9c0398db90b7e16f46cc8dbd17322e842d687f506e6125c6db839f091907c66c7866f0c522d9c039874d0e9607c46dc85bf0b7a17b46cc8dbd07460dc45cc91dc83e3363c03380250cde1824314862d16ce01cc3a587490e8e1cf42d3859d07660de45f18b5f18c6112c1cf80a105361a7462b8b290d0213cc2b6816f062e35446e986af0b7a220c447918325661c9c0f8936b110d0de603985a706f2106a1d9c067004a363c337860900e61d343a587490b4e16742f683b318c62dcc5f48c490896106c1c3809b0072483c54043b38e9a1d2c2f68067004a363c337860900e616cc2d887490b4e16741d98c3717c2106c1c38b3b08950ece6c7866f0c52322c03380250c1218ac5b3839500e61cf427e83b30fbe200c44687050b8237449ae90d7114a20346ea83e70e3a147441c470580e61d242d3841b0b862d7c327829b0d610ece3a485a70b3a) (ReplayFast.packedGroup 6 0xd741a9834b03e248a401285bb03ee0b344be89ed0bf227c2012cd9503e2008c01286cf07e2493a012cd9503e248a4303815300460d741a582d1004a089c1f8915503c20762012c2d11b2a07c4914874b0e8e482c6ca80250e32054c38381d885a3365401281f124521d343a48353069618241668c2a83e336540f88701004a1c641a9834b059a1d2c3a39269156a364c34e84b905a218a46c480670e9a1d2c2f283a30972054c2d687ff072e0e7c6bb42d19b2a1c040a9802300ce49bc2a090d70b5a360c4268819269e18042438d6f03da124c89d83e683e30d4c033874b0e920d6488c8d9082a7365491d90f3251d027601185f121d9008e1688d9500ce446c04e815303e2008c2708af082a7169c20f80110835008e04e80230022168c2588d7f00ce47fc6058cfb15ae1d2c3a48c5318a2477c5f8402386ba0d4c0fd809d004630bc3ad874b177e493c6bf874d0e8e299c51e86911bb1008e0f88d7f00ce1d343a4835d06b20d4c1a584090cde32fc3c5911f16961d641f38cc3176e008c0a985fd0bf62dba0a9cb3d06fe2cfa04ec1f11afe1d243a3835d06a60d2c0a9809d0b6e001c44e81f724321bdc44b82cb0106150c61787ef130610244ee409d82a607c41b28d7f00ce16741ae835906a60d2c005871d007e01140fd86f30812320c337911f013a152465f852906dd02760f885a306b2138404e810b01e51bce03381f106ca002c38e80450b761c6c1ae8353007e07ec60f8153249e35fc3a6877f21aa02743798a7d195a34840f68a668eff07c41b2800b0e3a011490c871b06ba0d4c01f81fb02a6493c6bf874d0b3a0d641a5854906de371453381ed0efe32fc32589dc94cf2aac5de471d83e2019c533871c93bb35fc0d48cc682a707c42d3841b0f16107c3a6874906ba0d6438d871d02a6277401f817f16d222740e6889700f6325c594c96f12d617e44a94b278ae20c5c8da4b0d862e1ca23acc78b0eb12bc60f885a3074212341bf84b695a7490442192bc9563460c3944a818a8604ca53ec74d0e9229f460b874d0e924c3c2fc8b2702222bc253ecb9f15a604445874a3d8cfa06a2452cabb16220464586471b8e3607c244ec7490e8e16dc37a48978e921d1c1a9834b0b6e1bdc09582ca910f16dc37a812f0ded054e2d38152901f2c143ae87948eb748640f847218a4e445a1b7c74d0e920dbc5dd8bd10bee2f3a1b7c1e10e9a1d24868888685a335fc40784030eb6169c0f882d10f16106c36587490b3a0d741a981f706de2f040f4870721ee151c3908d44901f0b440f8878b1add1d6e3a5874d00ce0b442f3835d0bca07c41e4835903961e2c324875b246634ea1b7c2d10e961d3403385e51afe100c380880f07461d24338849321f60dba407c0670e9a1d2c2f283a30bce067c6a781e916351d6e1688d7f0c92019c3a6874b0bca0e8c6ed47218a4e316a371c29d0a021abc369c62f0d9b29e444545ff835606421f3c4930eb6331424d8caa85a30f9c6bf85ff0a321b34369922900ce008c36586e321ae490486d880d10860774390801105a22d3c0cf92c30ba51c862ff85a7083e0d741a981fb147a0d4c2d3841f24521b2c1a586cf059a1d343a492068dc717fc3698d7f0dc619bc5cd46e38b4e106c1f385ff0a321b34369922900ce008c365874906ba0d6486b924121b6210c0ee86e3033e07542e9800d16fe0b460f8836506a60d2c8ea82d08dc70f9c2ff85190d9a019c01186cb03e20d943a6874906a60d2c5a782d10082002c8e9889d187a1b3c9408c448d9b1b2c1ae835906a60d2c0bf82cd039a2d3a2ffc3e71afe1b2c0f8859d0bfe151c87b86cd0dc6192488946e387fa35fc0f8806708064844922911f2542329c88e92c71aa11b360f890f71afe48ec88b45ff9afe1d242d385ff08361b341f58bc32656316a366c5ff1afe1b3420186e31b391b363658d7f186249bc0f890f7080617ec92292c08bff07c41b586cd0e4243dc922880f056a17fa407c35d0d9a0ff4407835303f61d2493788a51479203e0f880670d9a0ff488f872107ce1b2c3a4835d06b200446188b4f24de467474d8ab518311b36365835d06a60d2c366888714fa283c54081fa8d9b0f9c44b86cd06ee203a366c067004635fc3a486cd187d203e6bf880f222d2a0665282d0901f019c3a58749101d225e03383e7004635fc3a587490e8e2f0c6208377222e203e338936a8e432ac46bf835d06b20d4c1a584090e4232fc407928f0bff17fc86b480f8e920d741ac835306960b0c3688d1b14663292390cd7f0dc7193488945ffa2ba436c0ee85fd0dc10f9e6bf86cb0e920d4c1a583e707d20fb49268ab10806102429392290d9e367c6618dc300223a6c16689f087cf35fc365859d1012203c4098859112e1d5c1f385471b86193429387210bfe35fc2d3841b1b3e100c54045ff9afe370c293864d0d9616742a385ff0da21b8c5ec8cc28e431b2c1a9834b0dc207742fc82cd24dd1b8e6bf8dc30a4e1b2c2ce854703e20d943a482c30da2347c51991bc8bff07c41b287470b4e28d455886e317860b0c20f91bd1a3d0f9e40681f121ee47ec6e942718586077a0f8c27106a60d740fb81f1031a019c2ff8d7f0e9a1d2c2d38359010e2ca439085e70bca0f9c0e5801507a6106c315866f185e2df45378bc3177a08dc304845d160318bc91c80ae8e43))))) (q (q (q (ReplayFast.packedGroup 6 0x2b960bd8aaf02f22b8c0be8a7b02ee2c742d2816d06821f8c917889b14aa303c3bf8ad9183613ec071810094ab48bc90f84ff14a92b66327866300e6158c3854acb82fa29ec11f824316922c8c6104ac7989e1b1254dc6650e292a3e2d2859f06ae0d2434b86c7189e3ff2531c5a906b6186431e4a558032116c082813d0161043e08a810e94a7005c11f8bef02091c0e1a8835b03ed054e3729236821f05dc0bc811b158d03d62cf8177069205ec365810f0e6e054c34b869501e90cce41b82bb904e13220a9c10f06a21b2c389817702f20aec0a9811f02321b5c56541538d96167c1a487370cf61ce40be817915360ccc0a98a630226294c22e861715c9054e52a8501053a0d44365871302a61d04292851f02fa05b40bc85a906b62e9c41f85c5111a190435687030f922a3c0898a5304862b92547c17d02ee297c1218b1e86670d44365871302a629542cf83490e721cdc33d8a8f06652a6e0bb81791642044c573415382ee05e40a94a8f82fa05e453181130626294c56c845d0c322b92531c17d02ee297c22e8617163d29560bb817902f62a2c0898a9886670cbc19985250a3e05b4280883f111a318a15dc6cb0b3e0d2408787370cf60d44389817d02ee05b42d4835b02f6317c3208a5505762c7453d8c25155e308c610874105d60a74280824318ce32848f192b302aa0b06582813d02010aee0be817702da0aec1608a9b02222cb45978a6318d22caa52ac17d02da05e40bd8ae315fa2bec52a8a8f15f20aec1608c698e820a7428082432566319e4478c638e021ab262fc6cb0b3e0d2408787370cf61ce40bb81790b8a317c6318afb02222cb2631ca9b0cf60a7428086af111629e4303817d02ee318c0888a6317a6185c5954c638c0e05f40bc8a5517a6185c57c4a9b82ee05e40bd8a9b02222a3a5d3c743053a14045d386ae98bf181c0be817b14f62abc611829d0a021abc4458a7917a6185c6104b238b520d6c2ef8640821f05dc0bc810f15d507663ae8782821f0d44365871303b22c8c0bb8b1d02f2043c57141d982ee05e436e86d103b12c8e0bb81790d9e054e0a98b2298bb033c0698f3a98b7316c7a084991fcd316e24b849b1e6d0f8e62183e2958705c40ba816f14a200bc5614c5987524c1a02bc17102ea015a62bc2a90a1e042a62ac2130c1d314627c86550d59313e39b87ed0e7531260649295019501e603c8b06988f093c06644ad895a0b52622c28516ed310e23083a098830bd41334c3f88be0fea61ec00f07192fce0f6840917e530ee1d781b3256a174c61cc8430f5130de1e083a0986b07e44c14c338002475a618c5850e6d30be2a08490985716bc33882ab0cf130a62f992ac956b117c2488ab5091d309e268848a983f15d41fd4c1da1ae498c8d04c19877e16fc2f44c1783e6061260ac7ff1a19304e3808645093e304612f865e96d706945b587ea9817453c0c24c078756069458d4c0382ee05ec9184c018d6619ca5fcc7010c8a0d7a5f9d10d07d51e6e3cd814497e304045f7c78718d52fa6175870a97c716f45f0c6b30bd52f5e3378148975343e488e837301ca061a0fec465175107e60fc834f03f92f5601d80350a0a11bc16a4bd384861174317475f853a1404556875f015d2f4628284ea979b0224189816083a70a84123819703a52f2e14e86ac9793142c28183a097870c942be869b0e752f065be863f08e200e25dfc27f03392eee231863887c70f8c1d04bb9865616140b54bb788ca03325dac2a303352eae38986789753092404d80c896cb0ca45b24ba1864a1cda5a7c573169d2e7e3148602973310141b84b818afe4b225bfd3470e152df6236863e96ef088c0ce4b75a0b60eac8264b7389d203da5b7c45f08952db634f86a30a0e1b225b4c5810e712d9e1d5837096cb16049934b63855a03c255bcab70ba92d7e2ba914296bb14fc2484b57838a06625a7c50506c12d2e178812b029d2cfe1de82d4967b093417782d29677127c1b94b358f521faa578c46315d3186c125863e95af0ea42e98399156f1ffc42a4ab58a062aae2bd82d4954f1cb434e4a7d8c4a4afc0cc47678ff61d9c863839b003e064c25c80fb04e603da533c53f07f528f620183e893bb431c3fd839b0d0a064a44ec2fb029d225e04d862490f7011c2f983fa90331a647fe47ef8a0e1b1a3f6c5ef246d1e2e271848c8eff0abc3f6475b81c2201a3acc30505161f8a3a6c2970cae1ab23a5c57d064a1a6c39b474985fa1c4a3a3c5150562042a38ec25701991c6e282851301ed1c1e91b87148de7003458346918216204425b466f8f2204022d5c5150d91169e1e785ea8b4716cc2f3459d8a7e123a224c08300fa093c06541c3838609ec0cd402380463d2a042c02301090fc601192de87cf008c96b439780463cfa1bfc02325c50dbe01190328593008c164436180462dda1aec023156d0d660118cb886a7008c8d4434b804646c216ac0230b550b4e011836085a30b0c796426f85a60d0c16a426d84de0d3413640258d161842011c023004a17cc89141f1a4f20e620ecc073165d054e0898ae8813b112430840678fea21ea012c0251b2a008c1b380670e921d1c1ae835306960b3404e81530b7607dc4be89950da2264a0a9c025004617c46c7409d813a008c1b380670e9a1d1c2dd817f26ae2a9a012cd9500460d9c033874d0e92) (q (ReplayFast.packedGroup 6 0x1bea6d3c1f3081e04f46bf83749b4b19348314da1969a0dd2663c64b03512c5e58b8539198d302e0d3820d18152c5e58b83fa9b3f0c841124d9d864a2da26ccc3c51b2f134c1d04d95881243c481883ea9b270a943644d918b7a41d26c7c7150ded36268c58ac09b0707b40ee4d7fa40a016a6bbc40f03e6016a6b7c72d0df9359e67d85c11f9d358e0d38c169817302c9b44d61850a469a6adc2531639355601a8b71007530c641e8c309aa7126424b8f729aa309443204d4f83ce34c460b4d49908a06e41bd88749a8f103c89b4cf7892633da32fc49f04be197a6a2c49f04be191432f4d43853e099a651c3ab1945350637f8cb69a7707a48be4d33842649b2695c773011d175635285d49a4707a48e64d21833a0a840cc4d1f89ae2a9a651cca316cd346e1d48e309a3306640ce82a103a9345e7eb81ab1f8134560d393609a17192c8294d0787560e62682c3af03662c6a681c03724ae00d2648cc910c0533fe3268f0e99fb125c2c84cfb8c8e3f6a59dc3ab16752d365a687f299ef0eac8fa47b78c1e1edc9b44cf384920b4a672c5030961338e0a7807a99bb0ff492e4cc98aea1532663c42505a93316128825700fd2c5e2188b16998701ec969808285eb0bd40fb4cbfa3ba2c7a65ec2850d4d019e0338c129977140c25b4cb985da09a2370c7010dc132de0c48cb38c0a324642687aa97db0ca434f4b1986320b4a58bc41505a92b7644e807e957f0c646484a6395ba298c55f81191631298e08f8a6295bb2b745f68113162d32b6178814e995744fc10091c5030d329e2668bc90919327e1d58dda955730fc5554c9784f22d8c0cd4c9186360672647c041026d32362d084b699171cb437a4c898382066a643c07d05f601fa641c285033531fe12480ca9837306c7854c7d85de020263cc7f706e931de194873898eb1c548b886f698e7138c3504c718e5a1a7a637d1dd255531a6142872d22d2066c34f84d70bb60abc3644c678e5a30a2631c2c3218531861d5837298bf0f1426a83a0989f06940c94c318d4a19725bfcb7f167e3c7a5bfc49716fd3096268848c98470eac8fb4c218b6616c46304c1b84be3b5a607c53f156a299a5ffc50d09192fbe1e483a097d313a41d0465f9096213c92e8851227e197c2fe818888f711ec88b47ad90a21eb25efc40324b92f2e1d49342974f034476b4b9d8a9601ca5bfc49f1db52cfe24b84991db91a4e0b98692951f05cc54740f582e603d20a9c17502a51a462878690964f05bc5934b2f8ac246221cbc041072d2b961828ae4955f05d45574b2d82e62e9a3acc2d90eb12cae1dd8b3e87cf01cc1f3487189fe21c2015c7430055216e0b9885a95fb117c57e475b852a1d6a2d3c5bf0b4d2b062808ac083a3158c5f441cf83a20d540e74b238a022f2a533c5f314cd20a6157882880f30bec03c4b21865630c23bfc5110efd16ae15885aa9033141c40c471d88e21c724eec9dd0ba92c7e1d78372963b11940644b0d86ca29fa57ec5a108c20e3c1c685c10965199632486648f6f498c3db4afb850a067257cc4fd0b8e1aba575c24504492b9e11b862e95cb0b64145878295c7091c190819704492b7e1aa8ad9869e099a565c5770e712b0614e86ae955f0b6c11d92b2951f140414e8c7894f7065c11347e38fc61f4c1314a6382222b7a52ac04307f5294e0f3927293d7138c248484189be1242419c683248d1c1e43486108d27140490446658e321a4a1adc4ab091d0d5e419876102b90b0625d885c83ff0d9c91641d380322e720a9c29914a504fe2de86b30bc904d62de86b30bcd045e0d3928c81eb0a7428091c080e705dc0bc81351a2203d4090807281eb01cc0bb817901ea045c560410f911a1ac207ac11d00e705dc0bc810f163a04fc6108073062e0c4c5758a6317bd01ce0bc810f15c605dc58e89eb13d216a41ad813f184218f4320815300e60bac303817b155e07fc611829d0e0e05f453d80f502da074c57585710e5222bc95982350c362f7a0e9c5a906b6185c31e41598ae22c320aad2cf0d61054e1a887130fda1c5209fc17b021e2abc0ff8c230a020a74383817915c605f453d8177163a05b41a8835b0486117416080730e261c540a9813f05ce07dc5d1415393d227ac0bd8aaf02fa29ec0bb8b1d02f20c5c0aa8313061e2bac3af8bdf17fe054c00a801703a62d2209fc15908ba090c3e48341027e48bc080415984860562160c2430a020a74175835702b305640ab8341243e48bc160435785d6158c22e82430a020a743e4859702aa3284582813d005507fe383810f13d227ac0bd8aaf02f22b8c0be8a7b02ee2c7407a85a506ae05b41a88ae703fe0a64147829516922ffc5f68b23151e3084575845d0ae2199438a86c50efe01cc33d8c0f0ac613fc593466582f62abc0bc8ae302ee2c740b6864f0cd2199460d80730aba13ec5bf4707821e27a44f58177163a03d40bc83510b520d6c3a2873f0e82323c6108aeb00e61b94383864083ff043c57c8ae7159605ec557817915c605f453d8177163a03d42d2835702da0d441ad83410fc6487c9178a551136303c5728b49002e210460d8ad90e2a1b2403985dd184211742fc80b1174601340ff4ae5821e2be45738acb01ea2b9257cc9e913d605dc58e8179062e0c3c5758a8f17fd2b9e0bc810f15c605dc58e835105c60bac5f68a9b00e5) (ReplayFast.packedGroup 6 0x23ce13c805d00420d541a682a111e61bcc6aa48f382c60542475c12502a1239e47088b391d624c4005486b80ba07e213cc0e9004104a60dc837b111d017601080e9001a05cc0ba805d016600fc45988b1001501760068021064605cc0b6812900da017405f806f242209e4169814b05fe2384473886b22f223946cf88f291cf05cc47d88e70bfa242213cc021025202fc908805d00da0034191817311c224f400588eb04f2089249ed0bf12632394479c1d711d123ae47381d711d5238647888f3001504a60068021064605cc0b681751a0200d45258ae3149a075c527812500c7160c0b5402182e600840b7812900c6010400688e111be002a094c16f02e600840948931128a2a4a498c2fb03e904a60ba816f02e60084524834f049e09245498a9503ae2a64379806302de05cc01088e111be04a2032c32119e5008603292d1127a0084032806314b205bc583834f05f624c458a8045019233e42358b130bee2c3a52cc065128924f6032817502de2c1c17d894514b124d623a852e80cb018c020800d14be018c151806514b6052c0b6816f017e0d2c169832114c224f40eb893494c305bc020800d250e29740eb893294b701040068a5a80cb018c0ba816f00da22dc45c928680c70194031814d001a02cc52fc17502de22dc45c800a928b07a40f68cae80cb018c01f814c80c72a44032802100c6053402e80bf128a0a8c1a5816f14b6075c52ec93b127a002a52dc16f12612516032814d017e0174548802114b60bdc4a24931925e24c4005494580ca0534548802100ba02fc4a28a5b854605b40b782d30642296a4a2ca9100ca00840a6806f017e0174017816f06860bfc4a28a5b926a24cc0054945844a05fc4a2850f1842002c1c78369096125160b7838d14b6297467a894522f129761b4917894b7308433c4065829a05d40b78a5d14c20194006806314b222e46718cad06860d3c52f81d714b645e41124a5d82ea05bc52e920f14bd29760318a9102de05d452c81d714b62b8c52b82a314ca0bdc6968a5c94cb05bc0ba8a5902da47fc2fd8a6480c705d40b782fb152e22dc45c8151001a018c0054a9182e605d40b78a4915222a5e17d806d02a12a460ba816f02e6292419f833b066216240b680151526483c54c81d7152a2b8c1908249045608945488607031a368c16982ff05ee2a7c54b8181036e1efc68488ab05861ca42fc8aa10c322a726d1c16f02e62a4c14f8a971a5b06046964d9b85e20b2a435c0b3017e21aa680c0350542482a435c32302d6166c435800a99f311c49014cf599ea366c67c849f1b8d33d66808cf50936368a680c4970932340290bc2f704cd482e17d82d3049a482a908c125241f0bc48b8520b849e00d28a8c17302e205d40b78a850042294256bc1a7193617ec56b50358626057a58cc29f1631409e1108bbe9b7b36f40ed4ffb8aee0b527fbc1a522a13dee7fb8f851efa149c7bd4ff79ff614b42958ff6a043118c30d93129e8f0fbc2a64d4d9a9a4084813849b1e89353681a8d4d1e8d40d624f84992069481e16c9206a41311c431f520785264ada901c25701912ea63b281a51752007a8ffc32104960b4a8fdc4d523f3042c07851f1954e459c8b482a50b7e1b228f7c5031555322e2f78c8aa3db140c2b982d4a3cf19c417c8266a35346a41c851df942e30d48ebc5f91425474e0bf85070d6a46fa8e4c40507d547162f591c18bca09548ce51bf8d7e145407b80f3237b0c8c14351b5987e472a6a1c6730d420bdc6a151b184de0b3418e8132a35b15f437e51a987262d3c24751a58b660a9c15585eaa32b0be413451938722462628182d49bef16cc6fb43c38786118c2f2517f882e0e3a8bec9a912ea17e44d6517982fe002a8aec58308990fe61d583f8a26316f48984b278e7e2c9a6ecc3671bb130062de8c00a1f716f487d4c7b82fe31ea8aac00f237d36ae0248daaa29f00340598038a1d30d94874514185de0b2a89ec1a723cd44e61b3817f0be648da89bc1c5033544c61e48fe6a24b05fc0ff50cda19a437a891c3a920fd44868d0926b0731437e3fd90c70732437c0c84dab8be636aa132c26502091a9635285eaa23f0a0410f819ca23711a488a51198bd6445612a863ca21b17c42dd50fb8d6619c287bc5f10c7943ce0d3859097c3067c5f050ed84a6032a870c57d0e69437e0cf91a29e3b082c78e50d585420a1a869c32b0e75434601d803704a60732866c6270c1d43162588678a187084c0ef4b9d841a2bda167c34906a20b3c5ce4fbf9f7e192c6ea50bb849e0bd2648cc9103092cde59b86aca06712c474d4d4184b635027f3c6b3027e17ac12a93048c0321643004f4b8d4a4b12440c64b2109199642588810cc93cfe0b08f138ec222ba74dc6b30ced3836359869c9bc312c433b4ddf9e1e19147854d9d8d42367434e431f863e1cea6eec6790ce2376e15587ee962f17cc58b4dd98be616ea6ebcf5f0c923d726eacfb30c923ed26e9cfdd0c923f7a6e8d0770c8641d26e7cf0d0c923c3a6e6d01d0c92406a6e5cf9b1b9319247ce4dc5a10a19248434dc38c9641b26e0c4e90d4136fe194862316d1322613c8c889b7b45643014dbb9b6634ea6dcc1e903b536de0f487ea9b6b417c2de905a987330e495e4db3880612ea6d8c799104136be21f842d05a936b61a381f69b5715141fd4da98a92))) (q (ReplayFast.packedGroup 6 0x25dc33b865901ca2a847a081b31ee521de14d85c90d5d0cf6065809901362c220e9c4ed0b4205cc25c81d301c2038c5c78b8517162e442b381190a1a1d142cb8b930f32478c14e8147009a29b455641d389da168419e801503a62f3c55e874501960334026887f0ade026458841d3802a13b42d081730ace229443b8597009a1e64066886f03a629aa452c0150b421d145d28bb10232007400c8b4114ea339c6478216867b13b40b988a50ace29cc2cb8745067a2e9408c8c2c94e71e648f1886f020a0a545c248a589da16645d18b8f179e0a546168105021a04443c488a50eba05ac043809914e629c612180ae94db00540668a7114da2af42ab856714ee00ac0708b87003229a253bcbb3003229da55ecbaf003229ca536cabd176211745364abd8032116453a4a71975a00645384abb8fee44fc3f990db1a9d16a607980f90a1e16a255cc16301e52ad609982f105992ace5fd84e118be07062ba8c4305a906f60de81c105a52aae17f814e9543389c54fce5304be384a1bec37d150a0e8254ec5ef1add2a6622f83cb071d2a5e2bd838f08be2a1a54accc909212a4e255807295233efc3268dd49167149c88948359166238441a89ee91672a2c45981d7106a2642545c8e9106a26aa039c07309192a268a2819093ef27d44fb85ba8ea71d4c5fd407380e646a2032c07300c92a1e0399192950b01cc8c44a6580e647fa530c07323dd297e03991b494b701cc5554a5980e63fea528c07323d9293e0398b18949b01cc6d74a4b80e62c5a524c073181d12b603984ac948f01cc5ea494580e62d3a49ec073156924c60398b3c921f01cc595402380e6008a042c07301090fc603983f086ff01cc1bf436f80e60dba164c07305910d86039836086bb01cc1ae435980e60d623e8c07323950b5603982d485a701cc169475389c201cc2ba8c43194e0b52381c6670a1a16ac364827d01ed176e142819b0d42176c15786670a1a1b22370c071188d17b60b1925301e616a6151810a8b4b0d8c2e08a7e8b3f137c7d14589801e07fa20ec6450dc10d460f38753182d0d261058974859f0ad444a417d8f9a21740ee86050daa16b20bdc0e1156505e63d787ea82ef06940c34073859e01cc2d28cb480e70b3c0398351069205ec165817702f21f420bdccd302f616241678073056a34bc64e81e703ba1f343b692ca82f710742f6859f02fa16a40bd9155088d16262f68d7a883b16a42f6804d083a1c0c167807302fa05dc0bc835106920b2c6bd8d6b1a5e334c09991d1080a079c0008589193923ee0f4835e8bdb0b3c039817702f20d441a482cb11f604ca167c51902ee05ec2f682cf1af6243c49880f2859f15042a282ce926312e460191051ae5243e6c080d119dd24265678a8701ca2b5247dc3510692012416548f3870a123a475c17f260123762e488348f6306ac56942cf859e05dc0bc835106921ec4166804902610b3e2cf82ce90fb12ac3c5486b8d3e184c2f248458812082c39e47df881207b45fc47d1808a04ca3e0c21316a91ef610992488f63167c1a88349059a151c0394773a682076a379c1cb0bd119d610590c08c2b473424f87b08bdb33bc0678d108b4b16942cf817706a216a41a48073072e0b2a2cac20d16d5164e10681ae8b1305f40bd8d02876f16fc2f5433f875247da19dc19b048e0672198c1bd0432066213cc5090a1e123210bc253019906ee1618f7682db0d141a18266825b0c8c07b41238d421cda048c6e91641022e2b686d10e4e46cc38540638962380c259405f89fa006c2e68675015d01761b391fc80430174074802100be45440b8816f121a243c0ba922314a1017e02e802102e205d40b7801500c6017c5288ac3005a33e455c8ac90b962c740fe824f157a2aec04587bf10da211410981ed1951022e19f833b037206ec10581e71951018e02e80e900ba00840b8817502de2944561802d018202fc55c80630b8a172c3208ac880c705c4010816f00ba05d4528802d157202fc017890d1586018c0068015011606346cf8abd0416083466d8cdf02461854048930119ad02460b8816f121a243c0ba8a51067e0cec04887bf037607a49068aba824717a42f685af0b7a145431286971ff9024666f817102de2434487859506621624455886d15ce2b2430b8acd0e561a1c984921319b1022e0b8816f1572243448785950b260cfc19d81b90f7a1f043df91830fa21f7c43683b7072a022c909822c811705c40b78ab9067e0cc42c481750c0e2114564861b0c2e2af456682170e561a1c045877321ad018e0b8816f0042017407480ed1589017e074805d804201740b881730122236c0ba8a4711ba002c0318a87049e017c58e406382e605c401088db11ba05bc542805d0122002c0ba8a47024611bc03180c9069e092454481d7151604b48b8406382e205cc01088db11ba05bc542805d06464a1c031412382e605c401088db11ba05bc542805d0122002c01d8ae31512075c545858310f902460b88173001a07e44a28a8680bb05c40b9802102ea291c0b780991509008613c805d02e605d4435890902da048c178802102c602420b6c123069e21ac13c805d02e605d458e8908812321ac13c802102e6025c0488bdd11cd048e01088f310d609e402e832302e605b4475815105a6048c37988fa9213251452548fb91c222cc12482470069) (q (ReplayFast.packedGroup 6 0xd3c2c5855d0ac2155c5c58b89171e15d416a850f0a162a945c3829d02ba1e7c3c38aad002a006453480cd00d6012a8f1c2fd05f20bfc56791e3240715848ffc45f1711478e22882fd05e60be45c282ff159e04443a18171236648943f384fd170e119c8f18b8889f31d0c0b88b8b09f21f9c91291b2a3fb0b542b2858316160444184815d0f4622b48f7c5650b0215d42bd8b97171e2e3436e91ed8d021c9a8f3c6630d89478e17e82f305f22e14184815d0f3a459417f8acf05ae15840a380512397119453451c1822204645858b8f0af205aa8dac2fd05f20d3c228845308b22e245c88e5903d6108a8d9cb85061204440ae51b188a61fa48b28147009a01440648a6895532aa455280e317152aa607380e11551300e0f48c02a353022411a80ae9a5b13e4696519f88ea159c1995195960e0d3c0665193869a2c1a597c1110ade2cba619cc33239d1b8623586e0a313003401f862b05f601f263ec2f118f9461628a82b10d8945c63458726a2a305cc280883ea2971a549814ac78d2a141c2be8ac694e311745384ea183d207b475050d58a120b5285dc45f233d2b1e56387eea06f136c248435388be0d4a390c64d0e41400632688b2992307cc204862919213cce0698f9097b307b45ec86d703b930e60d98c39258d3a7e1069148999b192c6068ccc832b065486481da9b5f119410b46b9819e3cd20fac2a5056235ec15782a505621ae44778b011d3e07d2580c5110557118416a41f585560a9435c89b1056207d400182af00762a8235cc6b903ea16cc15782ab0562400416a845108ca11842318a450bd2360455088c1138a2c042e589b4960308fc0bf8e411602063c4cc4d819ee63ccc45848e78006001c4734d739b5e23ba30cc619044d2c060bf8355068a42fc11380870c0e2c02522c003006a11bc01d496f8b6618c42f446c1a06e06cc7e546b9a0021ae415781f50b660a941588d810b42118423185e90d811ae635c82af03ea000c00382b1069a0d1485d8d73007611bc16a90d50e5e15dc2c28711059a25a4496896f12b604e452250d58d7242ec1588003055e35cc01d846f05aa0a9427386a29ae735cc15582af12ae07d455050bb855e35cc155895703ea000c1588035154135ce15782b111c6368c15882a501ee400415882a51ae5400615882a50a0e03da6d1c46508c222ec35fc01912b907d615886bf054a35ec16a81f5055e0d341aa846308be07dc35ec96112d617ec4a941f59b461af435f82a505623604232846103ea3dcc77e48f98b96393a0fac45f08ca0ac40fa88f89e7b122433c4d179a2e06940d990149e67006c47a4e839e6606ac79e41f585620abc47182ab11da000c003834d06aa0ff4800866311fa07d40fb88e500fe06045838caf1d0540061a68355120e17f40fb88e49ffb17ec4694ffb834e38b27f1c96f12c217dc4b54fbf9c2603447264e2f81a238ba71dce4707523922715c1a71c720ea471d4e11834e384268dce2b1a3638a277ecefd1c4d3dce00b801d118d3d062be86f49e273c4c5ba8efc82870b8c0a144fb89f613fc4fc4efd82fe3bf279dcb751c8e39241d48e4e96eb2dd479bc3ad075e411a789ce271fa20eb47eb4efd9c6e069c7274eaf92aa06044ba4e9f92b200744e74d739ae60b52701c57f09d5375607280e1124107d602681f5160e239402a88da9b8f026c85f4daf91c6063c474491592ea01b448a4da385620abc35f82a5000600ec01a846f1b030b546bdc0f71ae715fc0784cf982fe0a8467c4d6f84aa05fc28482ad05aa18c40e64d6b82fe43526aac15d1e261c9a697c56f0ae228b2696c659052e1ab2688c1e9035d342607c80f30632456a681c3a109aa29320b6cadf02fe05b41134d01854633e6192828699eb091c1124cf38a163aba677c3a10af6339e21582d499bf05fc079918501f1336e26c8575092133668a5818899af05fc0e78003000e00b41568107039a0b541268cd388be01fa65ac1cf12ad32be07380e511b510560018007082a119403e4ba5974a25da654ca3f144619644e44ca78b6609b415491e68227000c00389e90226297264ec5b308ce11a42f24c8f82fe073c2d98513055a470262dc17f1e663cdc7078f3d075e06ac4ae4c5187ba311c62d8e291c560ea46284c5b82fe311c0d58fc3075e314650185c91401311e4b5896d0b8e257261ac003006e241447a88e30b9a38c400d88b0984309348ce412d825a05aa607d2bb1fa9300e0f68e8e97bb07b47414bd583763f7a5e7cc5b1fc6400424f8f3a964b2c940a24bb38c2e2da25d8c25f1d0d2ebe0f9840918692eb62968ba2974b261c073891297470b0c4f44b4f881e3aea5a0c015039d2cf67ab825f20f92cae17e8b1984a207da58bc003000e0bbc0fc807d049e07da58ac00723612c4e0bf8245044d2c4659281d0961f0bb41334b099d8e0b0c7494ad983d23a7c2018ea295ab07a47474ad38c0e1ca2566c16302612b264f889ef0caa2792562c04f00a2260a561c25103e92af6001800700fa42ec0414a778d960b3253ac9290bfa247a539c31d1df929b626a8bc902fe0e8428883c70a26073c4a988a50e360e8428988e50a22264414e83c71792261c27685a102fe0a7c0798323050e19ec53688bd002e2ab4917888d18a22c8c4c9864f232929b604c8ad9019522960bf81cf12a623944c889870b66) (ReplayFast.packedGroup 6 0x13b430382fd05f22e1c5c8845905fe2b3c0b882f3170a0d0c28a850917262e340af8b97061615b434091b6867b0cf405482d4867b0bf417982f9170a0bfc5678b8f0232181c2e2802f170e05245c884590152201c0b882d7069e0d0c27684f917160cf428a85090bca2e342de84750ace1c3c3f386cb23f90cf65c584ed170a2b3c5c78119170e2e4422c8171154a2aa40e9886f171a1e548b2850714f21fa45c98bd315ce15ac4298a69002a0cf227cc2fd05f200bc5c381491722116405482ff159e0bcc16b834f06862a145c6850f03a62a920afc6e70e6e04fc387414985fa0be40a48b970c2e21220a9c6e7246e1c3a0a4c2fd05f2054c5c980a905e62e141a7830b05aa190431e85c50c0e0524542850f171a2a942b686810e5634f45604149869e0bf417c84f9171218f430386410b8a02a416a82f3170a0c2c0178b8702a62e4c27e880705fe2b3c0b8897712f205245c685170ada1a048db872b08b622ac534918b0d5e0a6c59c802d1b5e032c01f806b0015052617e82f917160bcc5c2830b05fe2b3c16b8509154a2aa40a48683170603bc58581110ae2162c429815f002a006404383df14d10526560888522ca21bc0a48b8f009a42ea27cc0a905aa1c5c17e82f902a62e4c0178b8705fe2b3c1a783fd09f215c42b68b0b171a2a142848b8b15520db40778b830d063da41c585bf0c8113e617e82f9005e2e1c22980a905e62e141858153172613f440382ff159e05c43f391831092181c39586810d062e345c18a8509f203bc585471781520b5438b815301520be43c788490fba16f474d8a850d3921261a7863c8fbb171433d82fd05e60be45c2830b0e2e2e4c303870f0d961a7439285091156362455247c389ae2e320a9c34f0c8202a440382fd05f200bc5c3897712f2177c59c87dd172e1f0c0a986bb05a91f0e054871d8d6e0b520a9c2fd05e60be45c2830b05fe2b3c0b8834d05ae4c0c3629185171a13b42868aa5155215b45c5801d0532054c3e1810514d201343c3871d236a20da3eec34f0bae0d0c3ee82d4900f0be417e897712f20d3c1a187450e7e1d0c5c88b9717260b542eb878f0fbb1adc39b86e50b751e3e1a786408baf175c32040a985f20bf41798b8505fe2b3c69485990aca00bc5c38171069e1e3c534858316160c243ee88af100e02a42cb845917221f442ba8b97171e18f436e8ad281530be417e85990e7e02a2403c5990aca0bf417982f9170a0d3427b84fd09e22e2c5c98b8d23ce15cc2be867b171e2e5c36e87268fbb0b5c1a787990ec2051c8f7804d010e03223c7c2f905fa0bcc5c282ff159e34a40178b8702e2116c3c78aa509fe201c2cc856506121f445cb873f24411e3e17f82fd05f22b3c1798b85005e2e1c22d81710fba1e3c58547dd8aca15e42c2857f01d22e3c5cb8b8d17061b7439f830b09e232048b8478f88b616642b28171236648943e8857b172e2e3439f84f10fcd0d5e00a801902162a92054c7d1172d00be16b82f905fa0bcc5c282ff159e00bc53480a905aa34a43c7814700a22e2402682d50aca0d5c58585790b0a15fc5c78b97171a0c2c36e87dd10910d5e16a856506120d743e88575171a2e5c5c786dd06ae2126297853108ea0f944248b8a8f1f2e1456782d51a5215943c792250b06483458548078b062c2a054c2f905fa00bc53482ff159e0bcc5c282d7069e0d0c27685110a26482c5c98aa5053a201c04380a92376041402680510f122e243ae8a71172219041e78422900f043c337c66f0289043e08691c081530be417e8513154a14445c9829d0a0a2e3417f8acf241616641798b8505ae043c02880a91712201c0a2886f021a2e3c015856d172e1b9c7a3443f961602845bc410f8a262a942888b93053a482c2768bd6805f0bfc17e82f9159e0bcc5c282d7069e0d0c0178aa5021e13b4288850524162e4c5c6829d087e0054066804d0292201e3c98787100d10fe14e8743185a46ec0868111009a470458580cd012e00c45bc8b39060e08cc547410f85f20bf40178aa505fe2b3c17982d7069e0b5421f8b71019a021c00a803116720a64531810f1551298e5c28acf1a5230b40a284f50f1e2e349128a629a53044408c8b0b0af22e3a087c2fd05f20d3c21f80cd00622ce416a802f154a0d340879199096e0ddc4088b890d922e4c3a1850108e6159417f82fd05f22b3c0b882f3170a0d3c38786410d9614d45c88b8f08aa046469451fd905a14ba8ccc2f905e60bfc17e8acf170a198c8fe8b92821f0a6416a856505fa0be41a784b123320ddc408864f0cc62e243208b9317221d0c2e4850108aa4544087443f85aa0be417e897912ee00bc552804d087e005401880b316720a6494382fd05f20b5c17f8acf05e62e141a191c1028e1e3c3c992250f0e483c585857f171a13d4556520f8aca0bf417982f9170a4836184815c887f0be417e834f01960b544bb87cf087e0f6a531c565170a15fc2b98b0b14c647be184815e805f0d34289802f0215162e02582fd05f2478c1798b8506120bfc567811105ae1e743d19165115a05148f7858b170e0b54905c50b0a262aa22c5c2d700960bf417982f9170a0bfc56781110f3a45940a3804d0ec2478c3a18171069e13f42cb845b08a611645348b891722032431e843b083d012e17e82f923c60bcc5c2830905fe2b3c088897712f2)))) (q (q (ReplayFast.packedGroup 6 0x117c2318b891722014440787ba81032b3c0e98b8b0aba1684040810b154a02943a28c93172200642368b86814b1684228817110fe165c028879917120514233810f170e021c1ab932281032b3c5c5855d08a205c400a808117221d1441c85970eba1e645388105028902060528b8b159e11b42348b87187a2e24040836d00a23a220a9cacf02a62aa41a685a1021600541a182d7170a0cf402891fe867b090c5c5855d0b3611444bc80b10ef245940a3810d022204640878b0b171e03ac19cc429235d074e5c584f701fd012e17e82f9005e012c0a9c46317210416043810e809700bc22f82fd05e60be45c282ff159e012c5c781190aae00bc22882d7171204142b3856b171a2c2c232846114d22e1c0288243028e1e543ae80eb01620064552410585fa0be45c482f3170a0bfc567804b171e04642ab8745005e11440b882d7020a2e4c8f18b0b03a629a40288153028e46445c641d388ca00ba0a9c74502e201440a391650fd203ac2808aa4820b0bf417c8105172e012c017897712f20d341a18663158e16840a4c4910965041617e82f305f22e1417f8acf00962e3c08c8557005e16841a6830b0dba15a40828b930cc6479c33d8727115220bc2978473096504162b482fd05e60be45c286dd06160bfc56785570e8a00bc228817123c62c2c08288ad107e45442798aa501d62e32082c7270d021a0c0a98b8c809700bc2d082ff05fa0be4567804b1726052438686e7172e117c5c48561020a2e3424484b282a703bc5c14149805e117c17e82f9009600bc2cd82ff159e2e242b0870f0cd60524244854707ee0bf417c897912ee32120a4c2fd05f22e4c017859b12ee25e41a18b8d020a2e5c39c861d0b7504162798745005e114417f82fd05f22b3c0b882f3170a0c2c35585c701ff11845c3404b8e8a198c387834d005e16848f3867b0cc61b2422882ff05fa0be4567817112ee0bcc5c289790d961b9c37585bb172e4c042ec830b095e2e1c2448b8d09e215b439388ad240620fa017c2f905fa0bfc567802f0aba155c5c58b8f00962e4c28680a98aea0b52025c2fd05e60be45c280a9172e0c2c17f8acf005e155c5c7855d171629445c685611712163c2c3897712f20b5c1a7834300961a04585857905aa142c2878aa5020a2e4472c80ff0b8a1b2c5998ac0820b0a745c38b8d0d022e1418585c715f203d44418243046e460c5348b790e56025c8f240ff8e1e321425690f7083502a617e82f905fe2b3c0178557171e15845c4855d171625dc4bc834f068615dc52c86e70a1614342878739170e2e4c55280a917223964309815281530d0c17e82f905fe2b3c2ab8b8f0aee1b9c39c87370cf6181c2ae8b8b0b1a25dc4bc85c70dc608dc5bc861f190a1c3a017c0a905aa0bf417c80ff172e00bc5c381491722116405482ff159e0bcc16b834f068604142838515171a2a940e986e70e6e1ad4387410585fa0be40828b8b09da03fc5cb833d005e2e1c0a48b9108b202a440382ff159e05c41a18b930b8e10fc41f87e7111a21cc41684f9171a162c39c87370c0e19ec31783390d5d162e17f82fd05f22b3c1798b850d961b9c5c78119126913e617f82fd05f213e4567443f85fa0be40178b8702922e445c985c7020a03fc5cb833d01520bfc567843f171a13e62848aa91ead10fe17e82f9170e2e4c2e382ff159e05c416b83430972159c2b78517171e2c2c37387390c462de411b91c301d22e0a082c2fd05f203fc5cb802f170e05245c8845901520d0c28684f90a1e2e4c3738aa50b8e1ce439b86070cf61b8c11b862316f103fe17e82f902922e44054802f170e0b5407f850d1726171c2c540ff81520b5417e82f9005e2e1c0a48b9108b2201c17f8acf05ae0d3c07f8b930b8e041207fc4ed02e2141c28a8b8d154a2aa42b6883710fe1e1c02680ff002a00640668a68867b0cf417e82f9005e2e1c0a48b9108b202a440382ff159e05c41798b8505ae0d0c3498b930e2e2e5c18582d509da1aec28385150a1a1c3c5c68aa90d9615b441f8597115a1e6439481450c12044421f810e8e2f0d0c38e873a8d270cf42e282fd05f200bc5c3814917221164054880705fe2b3c0b8897705e62e1416b834309fa04145cb815f0e721cec5c786e50cf6046416a93010d26108c02681470f2645948c587e91582159c552850917191a4e5c28b8f02320d0c39c873b09fa05c416b834f17121a4c8d8887b1b324282349cb8f0ace1f0a082c0a905aa0bf417c858b05e62e14185802f170e13f40a48b9108b202a440382ff159e05c416b834f06861aac5c68509154a2aa40828571161603bc5c1868301ea2b041218237110a29a45bc91650136043c0a24105853a05c441b869310fe1e1c121804d020a29a400a80cc8d5715b4340883f115a223439386ab0d96193c387458b85fa0be40178b8702922e4422c80a9150a0b545c6850f0ada1a045968aa4867b171417e82f9005e2e1c0a48b9108b202a44038343067a0b542c58aa502be1c5c5cb8b8b150a14345c68b930ada1a04596471785f20bf401780a9100e052419e82d50b162a942768607170e2e4422c82ff159e05c41798b8505ae0d3c1a1815f172e0c2c38b86bb0a0e1c3c5c686cb0ada4ba238bcb970616181c2e28b87172211640b88b930bca0a742d791630c4a090c534809b0196043c00a88528b17) (q (ReplayFast.packedGroup 6 0xec40247bf83ea1b1c16a86950d2e161407c40fb83ea03ec3df86c705aa1a5c6bd480583022dea3dfc50703ea05fc70780fb0a0e0d0634b80f68157175c0bf81f5036e000c2d98e17015603ec1a087bf0a1a144435a848d07420e4401d8805105a2a844de89b5179e38ac72d8d531cc920b600185b3072205fc00e8b6713f1201600185b307221234595895312c607a45e747bf868203ec416472b82fe3dcc70843419c2e141c34c82d50afe0d021f0c0e101c626f21a0c0fb01e102ae2eb8e17068214542d582d509ce02aa1a0c5d71c2e05fc0fa81b71656000c47688e511c60604320824b04ae00d41a0869901561b2455085111b010d06001803511c607d40bf8b6d0d4635cc35a8e2505aa360427283e0836f09540e640ab9c2e1a8c33d81f50d6a198c16a85650506190412b824b015623044e089bd11da266427780e9126e2f343cf88270aea132423a89c281571904125825504ae08bc16a85651656001c055899512e226bc46c890b05c20604149817501d2028c4a88313179a02249128ccf256d02ae39f864104aa095c11782d50aca09cc595800301563abc4ba89a512aa268c45f88e905c213bc149817501d2042c499801500720c5c1d1834118d620143df84cb24ce06da055c73f0c82095c1a7822f05aa15945958315105a03a40858015004202ac1498a771c520b840c08cb125661efc45781b7041a1caa714c92f179a22f253bc2930e7e48943d19207115a293c3938a7712f902ae12a8257069e08bc4a98e29117624b43d080890eba02ac026804f160e2442714c25704aa22ec5e6892c905b20b416a4e1783ea05fc3f786c71c1f46fc3614b7b951a346c1d783ab1fdd2bb611c823316f52a367148fe503563f0a0bdc1811c1e05ec57680e5151905ee073817a9c23385c7088e0e9f9b0d3c5834f71825a03ca586cde51be637ac0d383a91bce2c346f64cb18e7e0c546354aa38e7e32c227fc4f709fe2a8a158c51505621b1a751c2af03991f2639f83150ada1f22722cfcd1c8a06cc81c4e6f9cba1b047214e5d834a069c7344e19a16e3dc424d90ac8cc3397470c849f1cdd175e2eb834f0e2a3a8c33091670c71175e75185d722ce18fa89dcf551eb6125c7a7512f88ea3d52880c181179d3a8e320834f0e252d860f48ea296b70d543204ab18e7e0c2c558920696b32d642a9855916c12d665ad855116b143fe3768712a1ef0c5c3934b119622051a850c539160125164a2857300221064543441388260b521abd17f227611841ab4fc58d6616bc09f85eb04aa072a7d3c64d25413da629f8bfa9d2f011c5244e898b5212326ccc49109b3136416a4d97882610c44878d9705a93626021846515bb2b7403e4d298dda3cf2673cadf0f21324e2d78676990b0e4409f846909591de61d4877925e931fe2df83a1153216fc59948f38b8212ac1c588f30721319e902837492f330cc4bc91d8987b03dc3a386a0887b10f46734be18742310c38d82d490ff119443f4bd78b7a2f825dfc6450b59087e10f8bbe972f15cc2a64221844229f4192819c972303c426b810a971f48fc9294b8d86d2459a5c4c5a1230d01860e28060970f09140fb421d8af24b2205ac03f02c602d416982c9262d02d601f821d016a028a1f9c00107e60e325c2cc430aea2f2416a4b83a0ea12648284b7985b21d643eb82c496cf35340d28bce949f08e41708340913f1c2c44f84a29497010c52546238492188c194822a8f230bb4527475b81c20b8c3ad879102892ce62ba845f05a92cce2bd8a86965b16fc0078bef03d6140c2bd8a9905a92c2e1df84df07410dde0218a4886af17cc25683770a720fea030c19906c60f4c0078811007211ac8bc809300c20d5a569c64303512b3e1a1834f04492b1e20781ed0c092a9624684cf05a929a62a084170826012425382d514c615fc6174a6382722986099897985e22c1a49ac1f1076922162078b6690ff026c63f487b83ce076a439c40507d121be14f8287068609a2424c3ad254e4ad213ec1f504fa1a82416c58301e50f8e38d83e2903b138c5ae48159f4e010c74b480f9b5e028a403cbbf04fe0c9c07847dd881e49723e1c491091a146424990fe8f770eac3ccc78f0b5917863fa85e08f2b138c3c584030f27124c248851921f91e3e3ff87f507361de625c8fc506e51cde1a7835504d11ca620191008e3b100c64d471789d20a1407b85ab0d411aae1d58ce08d2713541e383a08cdf0ff46d5466b8ff63ce230fc54518cd161e2a085870921176e27185db0f1517868858ef08b0f16bc2a080490b0d163e1d492931a8d16361ae848c8b1712442c3ca61091d15a62b691ec8a4315b48b844f984aa0a8416944a581c6157433744a18e5a17bc31244558cb20202094c5c9025221da21fc56906221a0c3938d3d0d5d051e2b182eb028d10461a1834f04550d5e12480c8867b16fc8978c19055e4c0c6ae41d38a0a0b520a9c64d1f39043e22d84ff00320a540708762820b01440708de281ff1cfc3048455236d029612a85e116f9020614b86b08097198c364402f85fa0be401791cb005e0be417e80ff06860b5c1a682ff05f20bf41798b85005e012c0a98081159e074c5c5855d08a2029408781450f261e5440e881508be2e24028836d0942129420886470a42444a052c2d705fe0be417e82f3005e012c0a98acf010e) (ReplayFast.packedGroup 6 0xee467390c487731a742db86f70d460c640fa86f516b2008407985150d920ee422982c708ae178c62944578a2a07d436485b30bd242842ba854888a714540fa86c90b660b2c169853d08a60b542f483d50e8d10360fa85b30b6e27dc4a08983142e34bc17488a90c9e1dfc65c849480432a6c1d180030b660e3c34e80f30a2a12dc34e86a303ea16dc37b831901e614543648021000616cc1d1838f0dea19ec365848d077217a44c0845305920d2c8ce8105005a115c2068a1308b20f6222bc71f212510361b6840d144a0c544d144538a2a07d436481c70e8d0ee6982834f0c6e0b2c29e82d48043000c2d983a3071e16dc34e81f50dee1bd4351831916b203cc28a867b000e1b2c01084570d6631ac169834b0f2232c416b8083105218c4508849506de114c1b687bf095e250c5938a248043000c2d983a3071e1a740fa85b70dee1bd4351831916b203cc28a86cb15361b2463582d30f220b5c65888290c62125416a836f0aca12bc667834b0a2a12bc22981f50d9217143df8747002a00841dc88031a921cfc41c4d4992e228944ca91011395333e27b84f1143532c60bf84a1044a15d463fc42f05a931ae2d986330bd2091c2504a9b8b6e1bdc37a86a306322d6433d8a9a96b345040958b169537193c2db86f50dee1b2c5ac8d2f11522a6c2788a2b0bfa262a454ca19142e0c5c0ac88a9115a226c3d181d102ba247c0868d9a95372a6c5a587be96b324bc4a785fd1281115e34e86a303ea16dc37b83190cf6000c0bf80070d96115c16981cd06961e4416b82ef010612543df8a1115362a8e49785fd129d2a6e2298b2714af26542fe8a4294230e8c1d083a709e23a844c547bf8abe15844944495928228644b089b9130605bc6978317052608e455144578d3a1a8c2db86f7063203cc28a800307461bd41a782cb0a7a0b5431a84a10492091c01c8746883716cc2db840f15b22c3400d88bc87b3282c4a08a11143105ee33d841b0e5a115c55386b503ea03e41d080030b660e4c365870d153631ac1ec84a1048e00e424a86ed02f6307c2068a0b1282232c50c8a0f09ee116c2a88b2682f725844b18a5716b2259c4b8845302f5125655383d90942091c117872d0cf6000c2d983930d961efc24a8c1f08a6258c52b896712e215640bdc4f702f531ae16983211ede12823dfc72d154e19ec365822f07b21284206824709290f6631a83d8892b25045068a1913c625844dc816f0ade2ac220dc67b01f2000c2d98393091a413c20d86970cee19c414f870d04cd044e08981190222252220dc3a108ae1efc20d840d1415106e1b684f7092a250450688cb143205bc20d47bfa15a0ea484d440d88a60db450d88cf144a13c40ba840d02f5115e4fa89f9118e24fc4fe8a070ab205d422b856f09de1efa634c8d30b8e2352632c7450e8628da629c9f512fe17ec5004c1f82fe2dec60f81b3034a408a60fc17f1702396a5fac0070b6e113460f822c97cf0ca418d86f6970338ac68d4af58af20c74097816a95e70c341888be6863f15f418f4a5782de05d452b4aef86320a1a47cc01d11f12ba66f9813d1c412b067c98a9381a23cb2457ce11115e3a0a53dc0891e49284627b8b268e4b15c479f8724941315d4801489f8ab6227a4ffc01d0a032a3472d81a71c7109ae560850104d527ee87d8c65027d273698884be8a6f366429b82d485032fa41428c830bc6370213dc28104f60b4a4dfc00d21d126de0f68e74933f1b949804997842644824c4c5cb1a911da64488409014e20243b4868e8ea3082c3a892ea9303091c1908a7a92e74d2c864912c92cb0efc63f495f8dba184249cc0cf1d2523de00088cd8b822a4a464cc6922cd21a610983b510d2468245cc1f3259522be0d281b31e911f260d98b3c8e471c8c5e382e117e91c8e17482e517151b0e2cc933a8baf06740e6441b88b605ee2b687be820b04140bd855b0aba2bca0bdc10515de158c62941058ab2157c2b08af4812f00640824009812e2e02002c6c305e6001415782551d462afc16940058bae00141ec85110a2a141c1b3836308363544004803b02f6095c62480cd01062ae4555417b87b2145428885d7000a03ec286836706c6106c6a8800900fe4b440bd8005007626220bdc005007226dc4c0895f119205ec00b88f687b31b0c179871305aa15942eb836306d22db495c836507b21b0c1b3841b000a03ec6a886cb12ca1bb457486410c7206642c1822f06aa095c303857b0d8e00e433d89390e4622bc4fd4723800a00e40cc85b10b6a25cc391898113ee257c4cf88c9141227fc170829302ea115c27787c88e4713dc45c872308a6116c46649738ab2154450848b986c60d944b98805132d1c8e39f8723164e22b445c89bb82ea20fa49cc9b7137e26ec4e6893909ee114c2ac8b268d874ae43614b6d8cc612ba53bc583027127862ba86fc92cb1cbc39886c706aa18fa361c5d7000a25941b283630d860f644c4803904ae19024c4c36306ca3cea4b2c5d706ca0d8c36183d913c21904128824b1302075c4cf48af86c60d944c4880512c91b0e36188af257229dc574819894ef141c8df46c3915e145428386c3054a03da457c6b51da920b65b38aa08f7f1cfc8db45d7815603ee17c8a9a8157175c0bf81f5036e2cac00185b3015603ec3df85070a1a145428888ed11ca238c1d0839111ea))) (q (ReplayFast.packedGroup 6 0x3042d4452f932a1a044c844c78b6e1bdc261817f0d96145407d91e7091a07dc7ea901303d226544be897512ee1a1c1068203156244aa181c6810d0a276a0e0ca410d1627620b0c3d9004234bc002817f0b6e337c07c80f3054605ec14386fd06060d0c1a381c11fa205840fb81e912e905860bf900f041a082c82e81611e02110c3cf842f05aa209c2768e3f098d0f66002817f19be03e407989a5054605ec14389e706860d1c0eb81f713150c5e00185b302fe03cc2878513020e14546538a1b0722323c4e08677105a259a054c0f9000a05fc80d80210d96337c07982a302f60a1c18180a902360c5a054c17f01e60a8c1438343060605ec69780a902ba27cc3ce82670fae272c16c82c483830e8428981c0862f27cc4cd820d04161c9215dc36f09210086010894312a2251c002800302fe001c2db8cdf01f203cc49982a30a1e05ec37b8a5d23ce2534340901b041a075c842892f04732cac3124021800a16dc11c802102921bf211cc0050b6e052437b417b82fe2bba0a4c17f1a1100864a389510006001c36586ed14ba0c2c010894d0d0215a4455918b1a5a24dc0798493194d008607c800700061bb452e81f5000a05fc1438cdf06860d1c49981f703ae24ba002c003000e1b2c33d86a30d3a0084002894712a215b439f8149128613bc0bd86ed14ba0c2c39388ad0bba15d459c82d5128211442328559137622da0bdc4ef12a215b42db86cb0dfa252417983190596154423a810d0a5e0aec418414980421a74331850d0292143433180030b6615d459c8b0105aa0e3c646400580421a740fa86a30cf616e4365800501e6145418b817b047215d459c82d501fe0f6451291af021a02a21ecc0f30a2a07d43318691009508e633d86a30d3a07d40108005064203cc28a831702f616dc36586fd09220bcc165810d015208e218bc3210b6e1b2c22882d50aea1bf417982cb00ca299408680a91476117446c417b8d461a740fa8005064205bc010867b0b6e1b2c0bd86fd05e60b2c532810d015228b451a8a3b09de15443a2919e82f7124c246869d000a03cc28a8d2f02de008433d86cb0dda15d459c82d508c603fc2a4810d01520f6451689f31476156427783090e8a488207fc17f084e10a411440059a5e1a7401080fb0cf6000c00385b70d9600141a1834f05ae1c3417f82f30dfa03cc2ba85150b562c0416a8b3907421144232840d014608b45ae806302f627cc4e5892b144a0c24088855d01ce1e6a002cd2f00421a740fa86a30cf6001c365800501fe1bb418c82cb05a60434099822f015226bc4b8831309f2094c0ae8a3b11b21e84044845d0eba02b402692d081ff001434e80210a7a19ec00185b3000e16dc37e857516020e842ee82d51672118c232838f014608b45ae854516da03fc29a85b70dfa15d416a846308a22ce434e8b0103ea1a8c33d86cb01e60a0c169824d19ae05440bd8a2d13e628ec4ca8a19144a24ac2778745165d05ee054817b13ca0444490417b82b62c9c2778ccf13f9056e2ae8559123d03fe697816f12b625c44b3895512ba258c4b58961061213c42ac80fe800b1a74010853d01f607d4351867b000e16dc365831702f6021c05184650bc6383435a800505aa056c4f045e38e2a00822eec51501e5056e697816f06320b2c169810d049e02a40ad89cb135e28ec4ca87a305260c4c3a28a4e8a7b14f425043179a5e008434e86a30cf616dc3658395074214445808cdb0aea1bf418c82cb021a02a451689af062605743cf8827099613bc11cca250cc612ca0bdc69d004214f40cf8d2f02de03ec0fa867b000616cc00385b70d9608b42ee83fb17ea1bb485085a108ca17a401c86c90096178c39f831721ee05ec45691830f4608e45e6860911a5178e00185b3071e28645038a2506da307a2eecd2f02de1a7401080fb0d4619ec00385b70d960fbc37e83190596043409980a9139626bc51d829306261d140ae87a3149e01e44ca453d88c6001429ac6b30e2908e64cc89550a6a090411c89a9165625d229ac99b240e2552010c69d0b6e1bd4079851516720082095c12b1b35008635185b70dee0c6437a867b0d962d64010834f059604341ec8aa30152295a1ecc941143202a669783171aa9008601086070b6616dc34e81f50dee1bd4351831916b203cc28a867b000605fc365834b0f22089c05493050aea0b545808451188611941c7853d0d6612bc08285350bba0f644fb45dda2fa1594304898e8acb17ec2fe8a388a7b000c2d9838f02fe073401c84950772182429aca5714310ee61dc89a0892b05fc4b58a01131e20144e240a98b6e05fc34e81f50dea03cc28a800306de02a40e6874708c2114e232803881531e2c07981f50d661a42010c69d03ea03cc28a80210f1602a434886c8881b18c465843b992ea17f44d640a98b6e1bdc35183190dea150c165834f0a6a1a740fa80f30a2a0dbc001817f1c1a07343a38465160200e2010c6cb0d3a16dc37b86a306321bd45ac8021081a03cc28a80a907723834229849505960d3c7b78cb0892b000c29e82d508c2018a229c5b319ce19e21dcc1f50b6e1bdc37a8b590a2a1b241dc834f196217744bf85fd14090ee628a81f50d920b4c319845281530ee400185b3071e1a742db86f501e614543a383cd0151115e4c985fb14710ee634e85b70dee1a8c07985150b66) (q (ReplayFast.packedGroup 6 0x141958287065a03dc5dc8fa30b421b1c2cd90d318860b84232828d13ae28dc469868516ca16843638a3702fe26a42308a0100c625ac0c785cd2075018e22f8a13000611842d9838f146e16842cd817f039a335c1268adf00c637844c789c5143e014c32c8ec2851b11942d086c702fe0a1c303829113b223545b289ab08be118414b8a03051a25b412681cc851b090c0c7828d08290a5e4c885fb14290a462d086c702fe0a442e485c708c2311c0e6824d12fe117c2fd89f4852316843638c6502fe0a1c3038451000616cc14888c302ea2f4c4368a792316117c230838f13a2273c1978297053626c44ac8adf03990cbe27986b10d5e193c25789d30ab20db441c84c521210a46279817f05221a14793903b0d5e082c4458a7917a618bc45f822f04490b8663280f70c0e05fc4ea8a29144e0a441978967039e07341268033005a08bc123898b15be27f446889a51382171c0ba8bd3061a0b848b0432f8522289c30384510b920904317832f134a1184232818f13fa234420ac01b13110cbe43a8005065605fc1128aeb0492262c468832f13ce0d861828aae865f1ba42fc8a2a865b00142cd842f21a50c5e0b18004861318c42d9817f0bce17941ea81ca827707442b18b24822307d40bf85df036d030e001873305a6030c29a405f800e119405140058d220c5c62185a108a2017c00285b302fe16dc36580f901e60c9415182870e5a1a5c088849106121bec09d8b0f0e8219cc19689491462270c0b7856f09e61d34446883f0ab612cc50e432d8b4211442aa832d06c213cc277832e86c305bc2aa85670e8220dc8cf918b065e1d3425989bc865f12cc510432d929a24dc27982e50e9a195c96743098b6e001c61f832508a2000c2d9817f0dd204e422f846308c211941168c65071e17940ae80870146260458982270ad201fc1a7871502a2193c1968567065e0c244a0893f116e24bc4968053066f006c586432f8aae154c48f430982de20dc541918b065e0c2435689ee865b25244f48a0f131a2cbc491415d89e613c4501413b8b4211442d985b70df628cc51f8b0f0e8613cc339845f129e05bc50b8553233e12cc5114111800a03e40bf832501e60a8c14386970d220c5c2cd845100be001c36586e70de20444199832d08be057409d81310a9203fc20a846308ca07e46328337129e27c450b8b2f13250cde09d8105066e15bc4a085fd125d0cde0b885970ec245f471485fd23ad057619680f901e60a8c228815d129e288c4948a3f142e05bc2b78559242e1d0c41b89c9231634b20aec32d02ba15bc360415d81f203cc151859b08a20574086854908c60cdc0018d8902990cde48f85f7124905762d986710006001c0ae921722ea04c40418c03122505761b0815d02de0cdc4a68943126e1d3432a92ce865b13cc2778a2082bb1d041b08597106e20fc3b0918b114605744a6874d126d05760ae832d06122b2438543618ab6157c50543338b42000c57e84b08223001437886e701f205fc19280f305460a1c34b8691062e017c36584731f461e2c08883330dda2434494816f0ade249c3a185a10b361144001817f0992208c441874d0fce245c2af8c5715be247c1b0846b193a4d8a376c0030b66001c6a185a9029a3234060841915b90cce001800709e613c44938a0308de119c56e814c8223114419986ed0ade0444184815d0f3a1e7c44d8827099213cc2788a3f140607442d4864f079a3232376c94f08be1b0623189410bee252a199c171127627bc4f8856f0e8613cc2b183328d2300140bf867b01f234040794317862e03e230cc3ab12b9177632a81548a5f000c0bf90d0862f4bfc0028325000616cc0bf828701e61cbc34b82d50a2609e428781070742329c1c88c8f0cee17ac05e896d12ae258c4ae8aa1179e196459e8b83075e3d9a05ec5b30cee000c1c8817f017a2f3c5bd89f8817b16cc33b800307223c4c4da87c91541017e002817f01f203cc19282a3050e1cbc02f82d504f20c5a02fc00501f205fc19280f305460a1c39685dd128e0c940bf82870cf61a5c514805f134a0c4c228874302de02f416981cb05ae259c14d852f0f064acc3ae888f09f218645138af908c227f230cd20916fa23444fe801b235113e62d985eb08da168a05ec9a50c3213e44b380bd0d2218dc2d1469182fe18cc10582130d8118ce0bf8633035606cc77440bd800e02f4051463382fe3bcc0d28efa89f30d3c0bf84f9049a073c513898b193a17ec5064619869e26946218273128e16cc0bf80070c32067c27c8253039e234405185e501120e8c6ff87811c0918664d2846312ce28a42d9817f144e179c2e48e690bc70834720405f88a209cc0bf82010452260411382490496021c2308967045e234451389fd0536017c27e801b248e04a22d5c5e302fe16aa2eec00502fe03e419280f305460a1c3968569134a17742f185ab8b563bd22f1c17f0416084c80b45dd800e17722b4c17f0ad2089a2eec0bb014516ae1068f088ad3030c00182470a6b118401c452f82fe08cc12089a50c32289a263c9af0d0226aa1ecc9f30d0227ba0b0c9ef03ae26aa054c9cb0d02271a010c3ab15fd0016002802102de34bc05483d902c2337c07980f904e60a8c0bd817f050e0d0c1a384c70b6e1bf426181f70a5e03cc001800703d207b47ea8e9d1f46123413c836f19c6) (ReplayFast.packedGroup 6 0x39aa031c0050656018c33d872d08c602dc34b8301095e2ee4074827d02ba04a2135c29d04d509960bf8e631ff638f2120c17f1c663974721415d8b6605fc0ae846f04a648520aec0030b6605fc23085e504c904a6094808708a2168c5228465048205744b688bb12d6368c121875e848305fc20a415d810e11442308f7302ba235446988c718d20904371808708a205fc2308f7302ba231c45f8c690bc5057614c823f015e1d7c3bd8a290f0e05745564129800616cc0bf88ff120a240c279846108ca02842f28037116223a40e7824311c630d46c0829b1cde083409444af800a058c18080050b6e001c0938c3f00c61cb4621822c88ab000c00388348603018c05b869708c616cc18084610bc90d86003845486030c0422f836088ab1b9c374813686c3000c2d98461071d0cd6489897701c22392180c46106010156029805512250c06182846500c602dc34b84630cf60014001817f0d960cd45ae849101d21b9c01b81cf06c2193c2108301142a258448f89f5142e0a6c27e886486c316849a8433588ca018c05b8697000a310c2d08335095e09b4001817f01d200dc0e780bd117625744ab88e300322a8219ac063016e1a5c2d085b31bc2018c05b86970b420a7c13385b30e1a312a182c4650006001c22f807c816f018c00285a1000e1a840fa80b70dce1ba422a8137177203dc1b08005065602dc37386e908aa03dc24880630d4203ec0fa84630b42000c365830505fa0b4c2308334860b16dc0038c3f02e2117c27a4171931e25ec489897d117a25dc4c6874504860c140b8811916f113d6003800300f604dc601805316c20cdc29484c583d23a9219bca0f0bf628ba029c053009e0cda029c8b500a6247a22bc1e917b911562db8007016e1b9c61f80630e5a310c1168005016e058c55543f18cc61c52196c3ab034a40b205bc005065a0b845dc83f108aa02dc0a644558006001c22f807f02991056113834f029d0fc6002889d05c316dc09382e0866f0154465423d833e000c01c85b30bd20e3c2db823d19960cdc4654055958a015445e43618176042a19ac24d05190cbe8ef823d8aca08f2196c4630006001c22f846500fa477c180c003000e01f40fc845703f215942fb898e852322f400c88e484c316cc0bf85b70036307c5bd8e2b161a39bc7208e63049707cc2078592830307a45bd408182fe092c113406388c6018c0fa8081069a0d540c081f71321060603181f5010228dc2fd8260810300142cd90d3085e0c041fe818110da462c00284650102018c0fa8c430b42000c2d98bb91f4611842f2838f052212bc01c826d065a02f42798966865b16cc2f2826d017a255c623845512c50c06031834d06aa098422f81f713050a46001817f05210986232808100c60d3422f826085c3049437d426194261c542fc8a1683030604002859b21a611940408063069a0d54303826105c207dc4c7898317a6119c2e3897e85c30d3430382e117a617e42e38715142e119c50242e188be284a148c2ad04cb00dc0e7426180c61194040834d04c20d341aa82650bee07dc38a899284cb0d341aa81f7131d098638a8564847b263c2fb89928303018c2328081069a0d540c081f711790606469834d0bf21c5446b408188c60202082c05315b10206327806303ea0a241a683550b360014869860708a207dc04088d111a6235445e84f3047a02442e488bb05420c02048c6d30d61020603182910dce1244002809103ea193c2d085b30102179c2f282a707963782040c0630b36001486981050c0e0d341aa81f705c205d424881f518ca0a24040826509e6060413089d713da263c4e2868505b20c1411d8b3684c30b8414481f504ca13cc632845104860cb434286ad1116223c53c862f0b8e09844bb836113650986121817504c225f416c83052565098613085fb13c6119c4ef432d92b20c0615680f684cb31944ec8a3713de264413089c683030c044eb898f138a1a140c08fdc81030d341aa81f70b6e001c61f81f505420a8c5228081146e25ac4c789c51206060400b826481030a841a6835503ee07d4144860706120c044e389ef13220b640c08080860313cc2e483010d610c2622f86bc81030a841518a450b6e001c61f81f50512181c040896d11c6368c132ce351c5a19fc0d440818102241427a80171c5e0992040c4f30b920204180c6cd17a50b860ba81f518ca0a242288a29144e279c4c5824305b60b844e0826113aa0a841518967148a23fc2e48181002e38c2130c2db048605d43ac87d303d20982170c1f514520a2414f82a713aa259c18285c922c50a4603181f50b6619cc082c29f055203da031c59b000a434c031842f1771018e22f859b000a434c031832b08ca000c003810505220b4c17d807d03f10a46126846112dd04162cd800521a6018c0f18465000646e408281271f9a0fc2082c59b000a434c03181e30c9e0cac170810483c718c42d084611bed0416318810d08ca171430384510d960a44082814714ea244a0a3cb1103a22b1445092d911a5041608686310b8a181c2d086cb045e0cd416982c906120c043628669020a1c2c45088a314f21e5c1968147158a078c45e432d924a2f4c45a42e1800e02443738136852328e450b85fb132506de1828b7880c705fc002832b050e168400180f700c611c423681b7051b00e4085406382fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b12366c005024a049c1d081630d811b160b988b08d8315a4031804b000a113454e86bf8cfe03da356c2ff05c11a460258adf0c7d1a2e2a8919e8d0b142c0bf8229083e13d2341c56507c223b2340c38f096919fe0bf91bc860719ec28a8303038115a600285b70af216142b486f5063a0bcc0b382ca80c719fc031804b000a04240b382d48cff018c1a6804b000a3f842b4810905a919862fc85fd9b0222ec35f88e28bf316cc2f58aa11dfa255a2f1c17f16ea345c4ae455782fe35344f2898703ae268a00bc8fd12c6005c46744759f46142c2b28f55021a15142ab896712c611d44b445578a16158c50d88fd124228742ab875a85cf05fc4e388ed12ae25dc4de891716ce0b9c42945df82fe1594457896d12c622ec4888659009e3a322b6c17f1a9a158c471896d12aa039432c820d1ee9158e0bf8d4d179e2d9c0d38aa107ae2cf227ac50b02fe255c4cc89bd16ce2f3c6a681a7041a38641eb866089e3082c5bf8f14883f168c0bf827d12c628844d18a1f0b922cf47e4820b1de509f60bf8bcf1a9a2cf460d81a704162552094c8e312ce255c3ad8910816f16cc2f58003007609f2031c0b7025213d40314129800a13c40944063809607d42d98355083e19042f580b7069a00142c282d50a16158c170871500c619da2b1c34d029d107e05b834d000a107c38a82e1029d107e27a80630b6607d433b85a306aa012c00280030b060b54285803b083e050e0a1827d91c6311c4ae88bb0032393a0a1c0030076168c07ecd811df902de1a6835503ee07d40258005000616cc0bf80070b6e13d407b829f0b060b5407e81290e2a19dc2568bc90a1600ec2f5841f0c8201ec05b8d810846014c5868deb1bda379c6f28df315ae25fa07ec0f7053e13d41aa804b000a1b2c13e80fd0c2e4c1207ec58305aa15b4285834d0e2a13b41aa81f703ea0a2407e8977138e245c4ab89c9137a271417385c90ac503f60fa85a3069a1c541aa81f70512000c0bf8b290aca22bc00a8035013203245dc804d021a177407e878522ca050c49389251252195c46e45dd920623942fc89068adb0d3438a800306aa07dc0fa85b3007617ac3208b29083e15846c08aa0883f0264624427d809600142c182d501ee0a7c27a834d06aa07dc0fa8345000616cc00386730cee12a41b0850b02d600ec2f5827d0132190439d807b0876107c029856d1b021af22b6cdef1bf2331c6f845698b6e15e42c286fc8ac715742ee415583ea0a244908a231442158c32b81548acb32bc6ea88fc8ac325dc4e285f9139113d615080f6883f07d41a285b32176108c20f843b0e7630a4256867686733b0c5d88e9c8097118c02542419bce4a246f2423d83d2100c2c94129869a0d142db86f70dea04bc1654063853e03da025c4650095015673782411f9606ac802404b800a018c09481f50b42000c0bf80070b6e01542e286c70d460c8c074845f00961bdc37a812b16b2118403e80530a5e08f40e786bc8097117c00280630b4204a40fa80550b8a1b2436386a306460574621804b0e1a0ce40b18dab04590ce6031859b000a16e42db816b1fc20ce437e44f1852e2aaa02ac45f00a90c262db8931049a1bdc17e82d284cb0d0c6d64055800a018c094815d03ea168436582650d461b1c362830903f213d4029805509e2157e0f48ea889e307e4029805508a2089423085551476289c4698a011426275c57989250e7e15b40ba84f10a42158464045558bf6286430489a080ab1a8c4ca898b12f61a2c76882250a69014e0298055130513d62db829702a21c3417886f68613000c2d9800700fe01f417d81f7049a11842f4426580c60014001800704ca07e403e82fb029e0a5e2db8127024a1bf2132c0050646018c094815d1886166c132822d1b5605aa132c003000a04a40fa832301d2118401b85b30b6e05fc14380630852058c1328e0d0bd2072c1a78c7484cb000c2308037000e01fc0bf81cf0612360414b8264844b05fc2aa415d83ea310c2d080030b6605fc00385b70c4a10bc213832708be1184232822515d601fc12385e900721b1c35180e906123604132815d052f38c45d78df282bb36042d98003071e05fc0ae8b81140105762d985b70b9627dc2fd897e8253018c00280030b6605fc2db869d02520c0c0e084f50c4a10bc213832708be1184232822515d60e3c2f282470072157c623815d052e28da2afc003000e01fc8048e6b1d9e42ac79391d1212d13d6031800509ea04a22acc1a50a93079c4b944f58d3a0c0c0e0846509ea310c0bf845f08c215242aac0a1045115262d985e500060e3c0e0869d02fe152481d9029205e0ea42a9ca07140218244ce4549800616cc1c781c10d3a154c2a48fe91fea0ea4106899c8aa716cc2f281c10d3a41fa2a4c5b30bca000c1c78007034e311c15685d7049a01fc29a8ea115ae07b47654535932a263c304897489eb310c00185b302fe402c851903f08be11841c785e5213242e41d48ad7034e0e649528184860705fc191915a83830c0c0e08a288253119409444f382fe0c9c96a44af82fe39bc62890048253018c34e80050252105407b4303860628b434189d4882b0c8c6b5412988c2291403180b702520c060ae8a370b96280a0aec5c90b9a2802094c063148a02dc6c085a31c9d02de2d1869d12e225b445d896711c6311c4ae86810032) (ReplayFast.packedGroup 6 0x7e4112895d11c6254c45d8c47122200640278df2844b16cc2f28003006e03f2096c17f048104a60fc817f1cfe157c1a48eb282070d7400241018aca1a0c48b40a58d2a1cea040c9071622236a031c0ef0009012e33b8017817a0b1c4ab4005800616cc0bf80050096018c2b482d50102005c28a85110a1a03dc1d0839106460a1c35b86b50605005e0028063002e2a9c33f804b0ad20b54052871b020102960028063002e2a9c33f804b0ad20b542d981030e1a099c0528676820716cc0528670820309b41d0800500c6005c553867f009615a416a80030b66040428b8391020e323c2f585e30bf10406025856905aa029628780f68103005c025856905aa018c002848d04f214340944017809615a416a801716ba12345e4844480cb417c0818fd0802f1b2c00280630ad2012c16a827d01020e84288869d00ca144c096817f078e0f140e78225077a2f2433d85b30ace19dc27a801701490206002831100ca1b2c031856900960b5413e83170d4203a45dc867b0b6605fc0408017014a04041a085eb11c6345c77e4101800602e604c8036814b2414043850b11fa34b4445875d017202944818099116229c45828015009a30840a685508173241428588fd0cb2096c2d9867702fe238c2b185a707a22a8472287c90356401a00bc25b000a019436580630ad2012c16a827d062e1a840748bb9010e19ec27680030b660a5416b85170cee11d400b801507ae0f4401a8aad017213cc9178bc10ada223450f8a2110ee258a00bc063009615a416a80650d96001413e867b1772021c18b86a101d20b5c28b847504b616cc33b8aa10202039404c801682030a54276817f020248bc44684951a5a1abc4b185c5115d125612d85b30cee05fc510896d0ac6169c4574475852a13b40bf80a5092a46740e78c21069e094c2e2814f0aca0404135878522ca11d224ac29509da05fc00a803107ae2ab40e687850f1248bc1a7824d22ca1d74446814f0aca11d46968a1f14e2233a23aca21124e23544c8855d0f190b5e16a827d062e1a840748bb909da16cc28582d7068214bc0e383dc868316cc0bf919d039e09542f242d78cf6000c2d9817f007617ac1a08a0312ba0b5c4578d8101c224740a78aab0efa350c340434184b616cc0bf8341003a22bc55082d701c219cc5558926868325b416b8019013222ea16bc29515422ab4327922f111a2c8a040c00506221b2c031856900960b5413e83170d4203a433d84ed02fe02041a0850b05ae271c47689b5053a0f84556922f111a1abc2e285cd0a5e32d21f0c015003a00644ab88c104a6467216bc04b0ad20b5428580050d96018c13e83170d4203a433d84ed000616cc620826719ce09b456f816d05ae0be432783e1007617ac3488c650bba11d4501896d11f228da23ac17316460a74446888f245e2ab4594917d003a2bb44ef830725650f862d9817f039a0f7631e85e48683159c4de4081800a0c4403286cb00c615a402582d504fa0c5c35080e90cf605fc2498567138e145c4768081130226641a081cd069e09347f0897703ae26ca1a0c17f0b8a0f5c13581cb07c20d3c0a789168103018c002856900960b54365827d06220c5c2b3832b0d4203a447685170b6619dc4ab83dd0682169c2d1808109e90f7600183d1006a13cc27a434180ca15a400185b302fe16dc1ee88af07260f8448b814f029a2aac17884171b510c5e28a834086231b2c00280630ad2012c16a827d000616cc0bf86a30d3a03a4288850d0d6e1ad41c883038a5e09b40e782c7136a26f44ab88ed1a9a2f3c45789ff034e126424f90ae858f05fc0e780030b660e442f18aa084fb16cc33f90d301ee1c6c5f0851504f2143c0838ca70606323c2f580bd12c625b44ac896712ae25c469683111a7a1482073c0cf1eb902ae396828680cb012c2b482d500c6001405580e70a220194094caa70d7d019618b804b0ad20b54073850b0b6614440318065188219dc7d1817f089a0f141de83c7039e352c34240e78156012c2b482d50742039c286856900c6012c002817f02ca058c07b844d154e0a1a073c3a10156012c2b482d500c600140bf851702ca058c07b844d088e0a1c2a2872d0d6a30a2055c06500c63104025856905aa144c1d080651f46001428785b30a2a19dc0018513072205fc0b28163020e2bac64785eb017a258c13e895680cb3e8c025856905aa00142d984cb02c611d4223854500ca1454289850f020e323c65385eb017a258c4b3891112ae25a4073912e80cb001c2658569000a058c0258475088e151409b82c7089a059408682d509da018c2dc80030b6605fc07b82870cf62a9c645853d0a22143435b86b501f602ac5718065006e0e4424a81750e8a04a44e089b5137a270c460845b0d1504a60bf8565154222bc00b89110aba04a223ac00502c605942658fa3021a012c2b482d500c616cc0bf83a11792317c5f083bd078e144c28881cf050e159c553867705ce11d422545678b6609b4133870d0ce1154646d88e5009e22c2265c04b0ad20b5403180050b660b8435684cb0a2a143c13385318cee1c52265c005052e0cac0318125024e0434025856905aa13b40bf86cb0d9a142c18b86c101ee0e5462f8a6d050e19ec396822508960f9429881d713ce279426589e88a6326944d389a30997159c2a884cb0a6220bc412417582ea)) (q (ReplayFast.packedGroup 6 0x134426a83430dee053c504844d0472020a07ec0050afe013c070846505aa02fc2a2812c817f038402780050afe000c2d9800701fa0434232835d05aa2ccc28185070a12123c0818155017e135406583df08921b841298adf0bca19dc16382e682ab000c002857f009e0384232810305aa16dc0378a55025b13545c440bf800600142bf804f01c2119408180bf025a0b542848a470a0e140c07e85b3000e04dc17982c9054e14c2096c003000a15fc02780e108ca040c16a850301fa123c284850709da0d742d98b3302fe001c2db86cb110e1bec17086710656188c164808109ae1354080873b088e185c1fd8071025a35348be820b1db62cfc76c412d93f2287c39189bd1442171c0aa410385aa1424081411183921902087d13b0936127c82541038192031c1298a4681fb0384002857f0b6e05ac5dc831d0df9038604c804e80c7115c89d8986809f00140758103000a15fc2db804f00c603f40708507021e03ec16a8a73025903f617b814f04da19b417040e1800616cc081839102fe00dc03180fd039e17f412d80e10ce21bfc7238efd1c4e07a44ae896306da32da07ec5b3234a4712070c26d00c7013c08180050b66038417f8111052e018c6fa8531065615fc28380a50d2a33bc7014063809e038417f8715000a013c088857f01c22a1409282ff0206018c3318b07021a0bfc00180070d96334c001803702ea16cc59581f718ca1794117824d01fa25644ab81b712b504460278aab01c3013c08180050afe16cc2db82e101c2140c16a81110ce632b4096c6f706562ee421780a482230b840028503000616cc2db814d195a12dc37d8945071d03860018037000a16cc0bf85b70cf2053c656834f069a1bdc0e5914b0cc1013e0818003006e018c002857f0b66001c027804d00fa01ec070812d044a19e4088825108d207dc72c82d5069a141c61085ea822304040fd822f049a0442112c0050b6616dc28182d5083211a46468ce50ce612240fa86f518421a542f486c6825b03840038003009e01ec03e804d0206018c002857f16560bf40fb822f049a044422f8a84822316cc2f48003006e05fc08088af11c625644b5895d117613fc147845916a503860038003009e01ec56f82f4810316cc338826c809f013c136804f0206000c01b80e10b66020407d82250bd62b7c7b74081800a15fc040804f14e6040c001803701c216cc2db86f70df60cac5dc8111025a19c42318a50825b141c63f80a4822316cc2f482250d2a376a027c04f025a04420fdc003006e16cc0bf81fb0bca02dc0e782b283f716cc0bf81f50a0e0902096c1fb025a000c0818037000a16cc0bf8503047608940fa82418de61b2211dc0050afe140c16a81fb025a000c08180370b6605fc2db822503ea198c0e585e90fde1a5437b86f51a520cca0fdc0050afe07ec281846305a907ee0808457009d051e2ef8956825b000c0408103006e00142bf85b3068e05ac096825508c6340c16a85030a0e1344025c5eb009504b6040834f1fc200142bf834702d6013c08185b7044a141c16a842f014a1bdc38a86630223040422b40b7800600dc2d9817f068217ac45780b6809f07e402780810206000c01b897f12260a4408880e112a625fc2d9826d1c26038c4c386690bd626442e68ae882230cd4709404f8102040c03180050afe23bc09688b111b6000c01b804f01c2238c6c0827c81c305fc1538adf0395013e45888db009e08ec0f088f508b6000c01b817511da0c5c6c088e301c246741a2834d03ea05ac7f08905010e23c43a180ad0eba2b92070c34f048e3f8447340818206000c01b806302fe043404081f5021e038447788b111b623b414582e3028e078411d804f062e360447181110396091c481834f11d21d14186887902020fc42ee414781c204b60fc88e481c3000c0818081021e0014283803701c204b444381470482198c08081fa848307d400180370b661b241208b2b184217a2120c003006e25fc4bb8291154107ee0bf86b303f2073c3958952828f001428381f5021a018c8f384fb03f225ec4bb8913130e0a3c17184a4825b00142bf850705aa11440fa810d020616cc0bf80070d961a54195914b014a0d84363864f0c0e33bc33c85c512de18c47018c21039629242558913132608bc2108146821f001428381f50afe09b407d82670cd2221c1a18df50d2a029467784ea81c307d4001803701c226d448b88c107c209f2070c003006e043c18b801901c222d2087c0e1123902060818003006e09040968303068209541a682a703f60c4404088f5123a03844da4081820609040968303000600dc1a082a704aa0d340fd83110102241446a892705ae271c11d810e8103018c0818003006e1b2c0868241025a0c0c1a08289054e05fc0e785c504aa0d340fd8311069205d43a184fd062e0f1c458855111da08ec0db88f1025e240421f890b06c2020432b8906878f006445a88c101c3038422b434991de230c48c89b101c221c2191c17f1c4a079c6f343179c4e079c6f44311800600dc4bf83350522384a181c003006e257447188bb1222006413e81f912a509f60278de8825b040c00180370b66067c6c085eb025a09f416b85cd123a231c02781f912fd0b5e46a8927009e07e44c8427d8206000c01b85b3033e17ac6c08e4e8483040c112c17f000600dc2d985e5039e) (q (ReplayFast.packedGroup 6 0xd5415082a3016e051c0a1812b0dea291c16a8a510a0a04042f588af0c7e2ca20a3c063069a1c5205bc063069a1c54004806306aa05fc1a2822700be001405f8819054213e41518a450b420d345e18239009e000c00385b702561bdc66182cb018a2a042598101114a22bc0a34063800a02fc5e182391032013c00185b302fe001c05b8347069e0a1c27380ed09ae138c16a8715025612cc080828f01060e4c031428b8b6e363a05bc0b70b6e02fc16983191b1d02de05f8239000a20640bf8343050e139c07684d709c60b5414582ff096604041ae846508c602da145c17f017e0d0c143800509ae138c0768239025612cc080828a851f11ac2338469016d0a2e0bf80bf050e001427384d705aa03b440c930506ba119405b4239800a05fc2db8737053e21bc3c882690d360be437b40bf817e00142bd8003009e001c11c807f08ca0b542848289801203c212ac01d1c9d094612f8b8283fb05fc04d8228817f00140278239017e09440fe805300060d742d9838f0af609b412a8cbb0202142416a827d01fe26e456c8ba484fb3b0c12f8e9c84ab014c7434251817e001411c857b009e0024060846508c6017c029812902a209164ba823f935208be2fd89a082a305fc109820d1ced02fe11c800506ba00240bf8007017e08bc6d781cf0476028c0a88341233a452c1a3834f0e2a04aa0a8c0050af60d742d9834d03ea05442f28dab08c6112a11dc17f048e072c1a28226845f02fc0bf85b7047e071c1178005017e000c1ae85b3047208ec2328463047e16846fb8009000e028c00284e9045a36ac0a6424184163f2a044c92f011222f211fc0bf000600141ae85b30476119401b82ad02fe3f340e6423b8af60d7416a85070a1200dc12981fd07ba464c2eb40bf800a15ec1ae8003017e00e4523846521a902fe002857b06ba16cc11f80bf0a0e1b2416a84630bd102fe002824104720d7402780090b66001c2f58fcd048a028c11d82ff07724c140fb80bf04263c1a11dc239000a15ec1ae804f001205446d5823a848b05fc2db822f845e089a120c465232908fe11c80050af60d74027800902fe0d141aa834d03ea089c0a88dab176e08ee2d985eb000e028c225846303ee02fc38a8f0704260ee211cc009000a15ec22f80c0845f0d0c38a8be6844b075c4bb41fb841a3c5a0e4c02d01e105ae00285b70ae646b2065c14301830b54038c50901e1013e002835d0012013c00180cb007601c4056852e809f07e402780cb0182001428480e38af60b52038c1f9009e032c06080710b6601b400285b701c6179428382d50ae615f458b86fc81c707e402780cb0182093c31e81f9009e032c2d9800501822cac0a182d50a0e17ac0e482650c2e0c22065c04f10fe013c06581f9009e01b40388009000a16cc0bf805f0af60b5428185070a1205ac05285eb01c622bc55e810081c7000c2d9838f1222258c471895d12c2038c1b68f631c2a07ec1d684411ec107ee0bf8f45041a3d920b5c00300e216cc1c781e1122a26844ce89a311d20db40718f4e8197093c23280ca81b316cc0bf81cf184207d42f240ad854203c2027c009000e02b410080a3000a013c28280030a1200dc2d985a10a0e02942f585fd01b205ac6a881f682d7082c70540d9800a013c2848505000600dc05285fd0b66141c2f5817f1c8207dc002804f0a0a16cc28380030a1200dc05285eb0b423542056c005009e14140018509006e16cc2d085070a0613b40fc804d02fe02b40b580d904ca2c4a0fbc301188d02b6002804f0a0a000c28480370a0e02940fb80ad03b2186c18041f7800a013c2848505000600dc05285fd0b66141c2f585990b422a1c28184ed03f201340f08e5b01b207dc21d86f91cc507de1228005009e1424004817f1b3e03c206cc5fd117e26744d189ab11d2255411f845b053603643b141d9933a26ac2e6895482d709341ee81ce815b255430d8c46814b141428385b302fe073c61085e5069a2c62027c005014a2cac2d9804f06ba0bf42f4824d03ed013e004817f009e09340e682a116c5013e132804f015a2c4c004800701460014001835d0072015477e8633042622fc00d899c809f029417e8b2b03f2000c0bf80070b6e09940618aeb0c4a013c3e8845f029e01f2061c44318fd02b605282fd165607e402688bb170e25ac22e8243001224b43658955011202b43bb9183244a030c37486e712b625a42b5811f2069030e9a6815912e102960fc8003000e050c16a80a508d2331430640a582860b5422f81f90286099416a8451009a00240028003000e01f417d81f7045e0d541268245018604ac052921702d504ae2db86f502561bda0b5cfe3000e028c2d1816b03f607641128a150b923c1a0eccc65129628dc46989c5147205bc189829b015a0b940ec42259e0e17242fb8a3e82d705ac10981fb935226b42fb89a082d70d7405f40c38012001c0fc8143000601f417d81f7048a09341aa826505aa05fc2db86250942030c14391f882ab134c16a4143800a16dc2b98f40825b16cc0bf85e50207073c0a140fd92762314044899a80ab05fc02a40e18c66382a05fc5b30bd2000c01c817f017e0c047379004817f16cc2f48007014624b445d8955188e29ea027c009000e1ba437381388013038405f8af5009e00142bf8003000e16dc23282d5020603f4004816b1772) (ReplayFast.packedGroup 6 0x1c6119800500be141c28281f7000614242cc8a470b6617ac2d08a8702fe0604002805f0a0e31940048509015a005c2d985030ce21414276864f127e280450188f50626182414e86b1140e223c37492b305b6277a031c17f183e0cb45bd405f80e2021c02f8063009e00140bf835d0af60b54231845f0156000c2d9845f071e118c2f484650072001c03f842b084e02ec4a9897f1306106c60f40bb8b6617a40018039000e01fc35e8ea1000616cc1c780bb13ea041446340bb82fe307c5bd83ab0752079c6f9407180be018c0278005000616cc003835d0af60b54232846308be01fc01c85e9071e02ec215842f00e102ee2d984630bd2000c232803902fe02ec1148955135226742e580e08177000c2d9845f071e118c2f484650072001c03f8429149a02ec4a9897f04c222f205dc0030b660e3c2f48039000e01fc35e80bb020a3ff205dc0030b660e3c2db89f704c2232a055c229048902260f489b680e302ac0f4817f12a625fc07086331701017e038820100c60024002857b05aa017c2d58003000a0d742d9845f071e119401c804f000e01fc004805f0856109c055804f02fe07a404489531c0e069477c40ab9dda26dc7778dfd075625fa044c04f02fe07a45d789531cee06946f440718402018c02780050006001c2db80710af60b541ae846508c6117c4b7807f0c4a1284004804f0112000c01c8201002e16cc10581d7064603f42fe86e9056219c462b867280e300142bd80ab009e002416a81e908ca0222031c0050af601c4100806300120b5402f85aa8157084c0bf824080e3013c00280070b6e01c40558a5b0a720b5405d8463135102ee00385b714b625d459c822e815700142bd804f00e225d4031800905aa02ac2358471047d02ae02f8b6f117e25d400185b302fe001c03f89a1020a0e3c1e683cb039d01c6031819f002e013c00284b9000616cc0bf80070b6e08a4123823b044e0d0c1a2832906362f9c0e6816b0dfa0b54230842d01764c147f38b390bca01fc8f380fb160e014c0388a891d59018e0cf800502fe16dc031857b025a0b5437b842f08ca118c22f86250402091c85f81cd06ba000c027800700fe005c3868005097216cc0bf8cef0bca04fc8f380fb09d637d4583805300e22a2403dce85019e3a42038cea1174a3a2a031c72d16ca0024002857d05aa017c027872d19f21ccc00180070c2e119422f842b00fe313407882ad00c60b4c0388053150201ec22b80cf15a901ee4ba80891cf101c600b82f1029a150c1f340638006013c003807f069e2c1c1a7800919f203c40278007000a005c3658a810596014c1a782ad0006001c03f85b304ce042c0e387ef0cee12240b88ad502260cdc486811f1235005e0278005000616cc0038063002e01c413680ab01c615f439680c105aa0d5412980cb00f60d7422f842700a60e3c13e897715b226e2071c0ab002e018c0a1815902590306055801700c60024002857d0e661cb407182d48157005c0318009000a142406080aa825725dc47280e5130d02b60b7817311bd02ae0028509001203c40a380170b6e0a840bd814f0ded01c6056807102560d0c055412b8e2a01c405685b70dea2d2c37b4071802e018c004872d19f22d8c00280630e5a005c67c857d015a013c0048071019502de05b8ca90caa271a065c003000e0b54065834f04a6117c03f8b06815b005c0318009025602b4060c72d19f203c2056c009002e04ac0568063000a002400b80c102560564096850701e2347c0bd412d8b6e0b54217812d02fe078a095c0c1002e018c002817f0b6e142409580c302b235bc31281e3863633d20acc57b000904ae00b8063009e0024002857d0e661cb409582d48183001406081430a1216dc37b8009002e051c078814f9ad60d0c38a4147800a141c68f8062828716dc37e816b002e018c004817f05aa0a2c1a1834f069a038c20681cc818300240b5801700c6013c00287330e5a35ac060812b8006001c071834f0c6a10bc123825300f6117c029871522fa39c422b808881c735ac5b180cb82fe078c0e6401784da005a05fc6e912b5005e002835d002d02de32d8ca8802f00240028017016e0d3c05f8715019502fe05b8355002e00242d0812b23f102de00280bf0a12038c1a680b705aa042c095c00308a5038e00280bf0a1204ac16980e300c61ccc2db828b063604b623186248257005c05f8063000a14246778009000616cc00385b7068a07d4638857b05aa13ac09584b70e2a12241c786fb0832298c165412b809e123c6fa814f05960a2c37385b30bd6000c003846308be11940fb856100a6020c59e8ea6817f005c14440b782860bcc0b540ab85fe04aa00bc0630c0e002400280030b6616dc36588190bd602fc05583430e660c8418c86250dfa118c52880ed016e00ec0a78df5002d02ae0028819000616cc076803b0156140c25b84b3071e137416a846b08d204b2055c003000a03b401d8063017e16cc40c85eb04e612e40bf83910156255c4b688e312c62a84072865918b63d347b683f91ecd02ae00280ed017e05fc45780bd020237d4555814f02560d3405540bf89aa33ba05bc0030b660e4401d85eb02fe04044578c5b12ae25744968971231a258c4888a9f167a0ec427f816f0ae205642ae8c8080c7013c00280030b6605fc2db80bf103208e45e18063068a)))) (q (q (ReplayFast.packedGroup 6 0x10ec770820b135a1d244ba4155800a290c3a48994805700ac002873516d23674192832b0a2a03c2015c289000e16dc61f8533000a09bc0bf802b0abe10d421981550ae100ae2db80070512296c284850706ba15ec61f80030b662a1c25c843d0a660014137802b1f26054c871402b9746000c003852b0a3e149482582c313be27bc47083a5019e00aa2afc289087a14cc002826f1f1e131482c852b13d110f600385b70b150a26299800504de159c14485690abe2a5421e8bad1f1d10f62478503000a05fc4208a4d087a15c687085ab045226bc4d386dd133515a60028cc88513159c00290570512336c2a685688acf159c2b6cf910ad7033c7a94567800a157c54a835d0b66000c2bd854d091e140c16a845f071e124c25c8533073a1fe43fe90f9101a43648738f8c8abf14cc002826f0a9e0a245d680050a660a242af8f9302a6444a144c0050a9e09bc7c88567051227a22b4cbfb20ad159e29982c31f21159629982c31f29158e2b085330aa30b0c2a882d08ac300145ea455f8a4e14b47c9455184be3e6229ec6b91eed14e613c84d11ee114de8778f5e8a670014298cf9d0a53033c7af4521875a1ee42ff451b881207b40c287af231e1db4885901e8a23079c3a845018d3a364c35144ff9b7244cc96344fd89d203e227dcaa50a66123a27cc04315b90a5e213829686f311841bc44f587960e2a158c429056105a626e81690b5113ce228914305a913be2f883fb084e114226cc00517190aee26c82bb0a6e2a52275c00f1a390eee31483ba89a71c6431490b28997129c22844c59f1e0b0c83144b7801e45e2259c4cd084a1362257c1ed098912961ae810485af004416b44a182fe073a1f3c1e90ea10eee2ff8b5107cd0e0e1dd8382863f4ab418f903c82ab13940aa449ba16a18a48584495877e16fc11942ab88260aac1c74475877e23ca0acc5c100220562238c74b164203c2237cdb1028911b63c584e30f2511ae40987f725e10bd640982f4878b310c1e283a087e3140454683f10366408a234c0cf1ea9119e20783f888b3103c229cb4d06e1114629982d48893415421fc2c31f1910e60028dd8883735fc1b8441981a23cc2206c0d101a63cb21fcd14d19810fc60d28a8c87cf06ac2e943e19c02082c71b43c5878a0b521eec84f07b7079c89f9172879b02cc8c443c781c6350487d43b98d3a30c4950429d853a2ab21d8c4b307210de65af858d06c3142c16a435783d2463a1a4c1a7041644a20c0c181254a4b9a19bc1b3075a2adc97343358c8a4a82199cad71091092624991f6812720043bc4035800200ec01a809304922dc2196d0e7080645ea194c48d09220da42de92371c1a08bc35984a90c2629641ea85e4864749ec86143218092292218ed32506b612e418bc51922090c4e1068194862300148b3430d87564a12184c7af0f9a353a181c20110f50c062028379182d0bf600682d685eb1fdc77842e38c92213a170c1bd03310b5e1b39212859707b46de42b38b5e4ab2158c43905a90a8e25484cf09150a6e2f98c94805f00bc3884297886e0b52148ce5f01190a3e1478291178a196c5ed42918cb2195c5e3428f972a2e4c32a8b8a85170ab45da4289851241e42969064851314a4295906e84fb420c12f8f5884c3191c326908a84bb02b401c4255868a0752122c1e910d1090610a8c1c847f07e421086291b0e2ef211cc5eb22361792119d1190bc907ee11981fb1ded08ce1058213204908c620190e706e2124c1d189fa845f1acc70686a1064a2b2a113d1fb01f1078e1d681ab108627720eccae10a99071e14280f883231acc2de81350bd611b41ed4187801e30dc1e08afd166506060d9818682bf15dc0af417189de1a2a0b7c5af10d505b61b191f081170b7c045416b8b7a40ca087c64f021d05660218356829f2aa448441479e6e38ea0a1c5bd1fcd02de24980b682770bac09d412d86ce443208fc6c31671044e2df8a98820b00448bf40fd8aea3d1a071c5bd1d35038617990fe8197161486940c18c92199205fc6b30b7a19c417c8e9a81771a842be869e815b07e4126860c806311bc01890ec8157213c3ab83b48123082c0c8916b07d101c63258c6e80bf07a43d787cd030a06240ee81db052608cc12e83070fc1005e20181e921fa439c28d87f30fee436c426913f03ba076c302818503120c1c11982df0e160a4c8154009871e321409f86b30b3644541db40058b66000c002801700be166428185070a12141433b800902da159c30d82a71b8e46940fb8a470bfa393a027c0030b6600dc29781fd0c361792004c017000a017c28385b30a0619c43868677009e16642828509001225d4133899d11d2000c15391a5148e25540ec801d00e1002600b800500be141c2d985030ce21c3433b8009054e099a004c00500be1354004407183d238c2004c00500be141c2d985050bd614242d0800900e2024432080f106aa0d1c002805f0a0e05fc68f82868123001402f85070b66005c28186770a1200240bf85b70c4a128439980f1053e0a1a038c00500be141c2d985050bd6002428480ad002e140c338804f09da1684327863918ca07dc038892d12a625744b688e312d60c4c118829d0d621164447809125664d3416d80be80e3017c2d08599000a141c28285b30bd6013c31c81f7000614245238a87095e01c44bf825511c9) (q (ReplayFast.packedGroup 6 0x113426a80f6815316841aa81091891022e2d980310bca01e42cc85a100560014001817f0b6e073c0838693006e14bc6e382a101e203dc0b184d7089a2c843124079806200ac00280030b6601e40b2816705aa118c22f8465071e040c07580e90742048c35081c101520ab42d98031005601e40b382d508c617940b184650206000c22f838f01d60e8407486a102ca001409181c10152335c0bf808b039a16dc126824700a618947678ed11d02091475540a98b661794001817f03ee00e4804903b212e427c73581a50c3101e60158003000e01e41aa834d01fe08ec098813905aa0d4c2328b03160d01e6018802b000616cc0038079047604c416a846308ca179404580390216040a045c03102fe0d040e6852f069e335c5834079806200142d9817f00f215ec16a846308be11942f2808b01e202a40e68347069e0b32054c0030519022e2d985e5000a000c0768319006e0b3425082f105de31f40fb85fd00a637ca03cc0050006001c07c831902f60b3434e82f105de0bcc3e88bb308be119403e832e806300ac1ae846100621f4416a869d02ce052411d403186ba00ac08680050006001c289850b19e61c6c55c80f302ca02a404582a11ad600c433d869d02ea2ecc03c8a29120a28840b8811f025e049c03e815b02c2249c8bb875b138d01e6015835d0a262ae404582951712142c079871b054200c40b28d6b0cf6001434e8bb3015233cc001817f000e01e4144811f025e01f407a83d7039a093456f805302023a1a07ac50b0a2612848ce8c21053e171456f88fd020209aa03ccc650a16144c015817f000e16dc092812707f601e40b08a1f13ca268c47e8987046e0c1c16d80f5151e17145a041618a16144c27680050b6605fc14f801507ae07341a78adf0cee1c4405b81fd02c10a7e2858513000a16cc250919d0b8a0d3c56f86770e2202dc0fe8454852b16640bf83c50d26073a0b8cc651452288451b8a3111aa11740b8408b8e36142c04580e5853e0204133408b86ba1c6c0158513157203cc0b280a919e6142c08680050b6605fc33b808b01fe0494166817b02020bbc179869d1766179c59488af07a2107c17340a9800a05fc6df90bf0d3a0a1a045c5b30a1619dc015835d0a2603cc0b2871b157200140728bb30d3a19fc1a68711011602a40b9c0b71952195c51040a98d3a16cc33b90890152131c4d240a982fe40641058f0a811727044d989bd133202a44e589c9016e0c1c2ad808a81cb16cc28586770a2600ac1ae8ab919e613b463285e701ca05cc20f8999137a05fc5e78d4d034e13c20b9c50b0006144c015835d157216cc0bf800706b20f441c98137115e01e40fe40e592b6258c4b588e312aa255c11b8173052a0c1c16c80e517e10a26230802b000a05fc0038137162a04cc07f834f0b06072c0e683d705a908ee01580070aea29da0fec12b11ce268c0728998803326744748019117d0586473885b02c226420ebc6170e69064e0bf84a1048e07f40fa81ca82ab133452640ff800a0d141a682cc8173135c34e409783ce0c4a040c2f9010101ce2878ca680a345140c9402b80e601442d5802b05120014003857501fa152c29c84ee80a300ac14480050aea152c158827901fe00ac00285750a960a24158848d095209b419280fd04de000c00381550172026427c814d00a2278c4ef88e1118a26cc04b891a80a303fc01580050aea152c14482b101fa000c27c814d091a12a41368563161226e448b80511181055607f80f2825704ac10081d711ce279407289b281ff0a2401580050ae6152c03980ff0475040e2d985e5000605fc01b810281ff10a421385aa80e70014137815500560cac2b9854b091227942d9800300e612e44cd828902fe03f46df835d01fe278c4f989df05aa13ec1b684cd0a0e40348239053106627ba195c00504de05544cd802b05120cac2ba80ff0a962ffc16a432b800a09bc0aa899b1b7e0014137815513ce266c01582890d3a0f642ba80ff0a960b5424684cb19e609e45e4905313be07f4891906082ab0cac0aa802b0a6600142ba854b091a0d844d786d1135a0e94331870e874b0cac4d281550a661a7426382c31f350d862998005005603f42d98003051215d42a5848d064a0e3c21f8b85098a03fc16a82790a1a12a40fe826d0ac615941d489b4865700ac1448533000a000c2d985730a961224039843f01fa0d7419580ff0477134416a41fd800616cc2f285eb0c3608ec0fe803682ab00ac2998005000616cc2bb854b02aa1224039843f000a15dc2a5848901fa36fc1ae832b9342268c1b6899c82ab00ac00285770a960a2429980030b6605fc003848d170a13140aa8dbf06560c941c7899d087e0ea41618f951f0e03cc13c82d509de118c39a90df027e49043228f98864b11841b0415580560fbc144402b8a660014137815513d20b0c002826f02aa27a42b082890b6e001c299817f1f0e07a44c6874914661b4451a8a5f0b0236fc01589a70876082c7704155800a09bc2998155064a08046df89f30db21b3c4f8874912fa4cbc0f48f76864b0554144843d0a660014137817f13360c942959013041a082c839843b1e090cae1958bb908762da2192c155000a09bc4cd828902fe3e1c105820d1dc210ec7cb4155851216dc0038533000a05fc2b086dd0dae0b0c7c381e902aa297c2c08dbf0056) (ReplayFast.packedGroup 6 0xd943658f910c9e1fb405b8cc71f7234946938f831f163e940f4801708064ccc896847922ad02de00183650fda3e4405b8f97017602147d040bb9f2202ec7c1823d1f1502ee05d8a3d1016204c86387571f0e000c1069127225a36e460189bf1dbd02ee0d48a3d0d12202c4308611041a3e1a05bc00306ca1fb405b80851f5d02e60d2912a816f3e347c38f771f2638740d2934b228e0bd2058c69f017631dc57d40a98d6616fc6ae80ad0786070c27281bf015212b405f40ad8332408460c40a984f60b4c5f6819c814b003c1e083a115fa1394543409980060d8c35992371f8a0edc1a282a1054e02ec34f816f1802267c39c408b877e2fa2040c00306d20a142ed84910d4602042dd4083877202062bb86ef0a9901fe8ee8b3a80fb067c641407980060da4194923700e71bbc706406f866e3d2c0c0406d817e099c0714063963e497c2ff405596aa32ac4274053875e0eea028d23d0739013e0cc93130269012e10a9120807712a427d40398c1619f42e8403780060bf2018c4b9264900ae3968aa70a1a140200ec20d0a410066001800a800f15cc0e9400581a23d72001c005000e00ec00e800305aa013c3874003805600c401c8003000e006400e80fb03ea00140bf845f08ca012c01b80530e1e1c4c331834f0202072c2fe8de2809f474c00c401d803a00ae003803b006200e400c81f5005605fc2db81f904ca012c16a850707422ae407980f7089a2bac33f86970d6e3544312404b800e0c1200ec04b000e00ec0188039003207d4015810d05aa13b4283850d074203cc07b867f0d6e1ad429784a1058e09b44da88ed12ee272448b89bd12ae040414c801d05d2156c616404b8056000c231845f08ca0152003c007009615ec00c850705aa117c23180510055001e01880390006012c2bd80190a0e0b54232803708be118c2d98a9703ea00140038b0704ce01fc06c85e90d8e1b2427184b11755012e0188039003207d401580030b66001c2db83a101e603dc0b381270cfe012c61f82d50d6e143435a8391009e14bc1638269094226d47898956809f000c0188019005600e40798167024e001c2db804b187e0b5428681f501ee19fc35a86b7024a2ae41d0817f069e052c17d82f7159e2c7401b82c70105012e00c81f5006200e401580f301ee19fc34b816715720e84223822d08c60572018c01906ba00c45804039800e00e4075802b009604cc09880190a2a038400180070af60b5422f846500fa118c027404b8032145401c857b05aa117c231802b009601460a582fb05fe0cba025c0190a2a00e42bd82d508ca117c0fa8003000e2c1c03f825d021500e600c851500720b54018c23b00620bc401d4039809600ac0028003000e118c22f8465007201445fe80ad00ab46e419740518096000c003845f08ca01f401c8463003200ac002817f0b6e07e4029804f0e260d0c1a782f31d4604c409b816302be2b3c312812902a214d42aa89a8809f07e4197404b8e8e006201dc02b000e059c2ba8132806300ac0028167047603e418c82cc803300c403c80190a120e84031401980aa006412b80790b4200c4001804b0076044403c804b000600c401d80550032095c01580050b6605fc0e6804f0b8a01440b2816317660b4c6ad814b00da03dc2818081020219dc387806f016e05cc4de406f82fe2a2c76e820b1e9901b6077869d0829014600c80030062012c01d804f033e01e4349802b0b66001c07980f109722a5c28184d709a209cc6b5817b068604c41338677160e01b42ab808300a20192025c01900aa01e4018802b07be02646818ab901e2140c268806f01ca012a037c2a10681006603c8031000a000c2d9817f00de1424281803700e6073c0c983410b8a46941a680ff0cee1c440528083154205cc00c812b08a9020e4d98225133101ce03c806f09ae001426880550b32075c01880030a1200dc26a85030b662a5c27685eb0bfa2bc402580811dfa17f42d985eb000600dc4ae896d11c622ec4aa8971231a346c14e845b046a0c543c48a8f0eba02c402681ef1586254a025c5b3009501be02a80790b321684018802b0b660e840318ab901e603dc22686170d3a105433f85eb16b5018e03c8031000616cc0bf810704f2143c0398c8f072219dc2f580bd12da258c4ab8bcf1a9a019432c8aa104a22cf41998f6680ab01e401880030b66179404581f700aa00e403183a100de09e42878073072219dc05e896312ae2cf45e7406f80aa00c408140638062015403c85090205015603c800500aa018c28484d708e1018e02a80790b3200140318ba1164203e2031c0310742001402a8dbf011601e42d0802b0006001c3508d9d0506018c5c480a90076312407980c7069e093c166808317d601bc09b40838056000c00385b707f6049c04140a98b661794001810704f2143c03983910cee02f420f895680c716640158005000e026455c843b04f2151c55a813880ab01e405c8031011607dc2d985e500f200ac00280030b6e02a404c88970136340c074803b157203c425c8a9704e601549a6855300c639b40608e6a80ab015473490950c324272074c1f70b66179408382790a1e01cc05e867712c64d3470c40a980f216642d080310b6e02a42848107074221fc312844c815300c403c808b015216cc2f285990b4205fc2db852f189221fc1a38625050e))) (q (ReplayFast.packedGroup 6 0x3ae42ce849316ba0a2c2719060851736d482382898c861f72135c26b0ea60a0e2198cea84d709ac82c8e9705050a1e2ce8b5d0a7e40dc2138a8485073c0413dc1a707cd09e60f3867484d7416c2198753215909a61d480bc84cf06cc64842658756341c5d487f884bb0c3c6af424783ce4cca0fac3ab0179054e0a98f9283ab0a2c0ea41838ea62b02058c6b30161001e0c1800701022b020d5c36303d607d20c5cafb050a13f42c19320830706ac549818b1f22091c7c98183017609720c1c3630b8223dc25581eb02e64c941ad80190972137426886eb00220b546158ddd0cf2300c1e5825b04ce0e2c1a793150bd2067c7bb81831a7e1ea2123c2471f1d02ee05d8f9a84bb06a47cd424d880611aa10cc21925d902062718080847b213c3ab924110c2084c861895f222507962f08d3a83573ddc0038f9b1f3a0b8c89f87572179062e7bb8f8d1f2236ec003412ba21634ea08fc1dd0f96107205ec39923ea1ff4249880d221d001e0038f86801717040af4007823e3e44005800702aa062a003c11f0016001c79486cb02aa02f2003c11f000e3cba07ec4e9186d002e08f8f910256001c00580fd02a6062e2d6910b1f3a149c1f640fd83d63e5412e81e4817b344c687818a801704ac00585c1023e001c05e81cf0b8202f41b1815f08e603f40a98f950356069c9208843047a13a45f4861d0746175434e423d82a6490442181a7047906ae137854f1c363e147bd81ab03762d2207ec5c1017a3e5479481a701fa13a45f48c430746175412640fd90ae44fc07e424d86c617040af869d0e5e1b94256867083cb3dfc7bc8f810c520834307926d03ca219c23f8be4823f3e4c003812b0016093408f878b09c6129c24881b70a99047e126800b000e04ac08f8f7684bb049c7cb411f9f2a0d8c3c584e3094e124428086ef02be1c0c639827321961ecc88e811e84af23dc128c363049f003c00c424d801621f409542478ea63e4a0dbc5770a0100ae015848c800f2a4c00340fd9b6e387204cc14910160fb2003c12b0016001c7c94083965a0efc04c40079eee03f40bf80071f3206dc796825f0f16138c0414007895604941e59325000e123a07ec5bf06c63e441888247049a03f42df83630622138c24885191f2e07a4106877281fb3ebc07e8fa8849b2cb45858e1f1f5e048e0d28122848f16fc1b183111efa3e04585820d1ef205243e3880b11220fa48968e8f07fa211c008838f182a219a11ecbe9047a0e8c2ea423d89d2367211dc1f319660612101cf99036f19147ce40838926020c248418b834e07a495090d7225244ac88e90db0406062c0db81dc846f11f41b9412b952604aa112c49702b9000e00184ea83ff000c16b41fd80060a6a0fbc003137d07d600188c883df000c4bc41eb80064c320ebc003186504b6001812c83a7000c2c4416d800605b202ec00300b9073600181fe8397000c87541c180061fb20dfc003250d064e0018d1c82ff000c980417b800632920bac003239d05ce0018c9482e3000c453416f800648da0b3c00323a90596001919682c3000c3e7415f800616ea0aed0e702b71fd402f41558c8e3e620a8c1e90251052610680e4826b2b5c860412b82563e4a097c4e917d21764553412b80163e343ca8f908253100c1e38493065a47a437f825b180103fe271807980f2124207ec20d1b721f1c072c8612199002e7c38f9b1526002a038c3fd1021002e7bb800b00e2039407e80ff109e44fc08fcf951f32345479640fd9f26002c08f807081cb03f4094812b07a60392095cf9d1b92212c42882e3227e16fc07281eb09263e64796825f26c219740cf86a482533e4c25581eb024a0e8c70e8dc9034a49043b38f8e824b23cc5cb932481fb2cb407e80e59f3a38740d28f9905c644fc07240fd9f260efc2df84ab08ea03f41c5411fa64a2e5c1ad400b9f363e44663800a81cb4d8479640bd801e30dc1e08a9680173e4405e800301ca3ddc0388363024a003c08f88f700150496001930d024a388471181278c5208343db4125800632542e081a5024a12ac247848d0dd6377208fcfad034e0492072cf9b00e23ddc5498f91023e04a470f881107fa049c001930d01ca3eba094c1a5024a049e5698fb0824b000c9868faf024708349a590c91b71047e7c881a90176000c2df836322ce12ac0f581e91c3a16547cb4111a26644b207ac38306fd01c67c6807101ea11cc5488f911f3a149c93b40f581ea3e6a04ec20d013a044436d86df0c2231b41f64111841a3a7c0ef86d90e0d027610690dd22261b7404e4103834e3a6206cc00301b103d603880f4820306ec86e40ff8c8619247de40f59f2203d407f8dc9211d03fe5488fb501f7100c0f4927706be1b5c8f540f59efa3e14324908e81df36cc3d740eb8806005c23e847a816f05541d040719f3602dc7c380711f1a3e4407580ef1f2a3e3c079c1a707521942077cf7f0e3a3de2075cf8d1f223ddc07780eb017903be1b48f9281d7000c3f6823d1f2d03960f48592816f02dc20c80719f1a3e440388f2c816f02dc3a98fa0816f02dc0728f871f223e547c981a703d2359417a40e58ea63df206ccee11c3a43ac74940b79f2202dc07280d91f4a3eec074c4970c8e2f7a072c0b70d963e4406c8d251a4e3e0c7d28fb31f76178402f40d9816e3e4405ec1a90177190c7cc40b78006) (q (ReplayFast.packedGroup 6 0x1b2c07a819519a233540978f0506d237d40e0817f09263c2c0ae8efe825f335466886cb02fe0aac77f40f584b217bc14f8053026e001c36580f519a23354780836503823c2c5698f0d0b3e05fc78282251dfd03d612c829f00a604dc003812f05160d940e082a103d20b943e687c5223a1fac7268e531f4603d426f85e115a6414a145c5ef20b20a843e6817f0bc2411a097c2590bde0a7c0298137000e0a2c1b282a103d2331c3e2911d0fd60b9472a812f06210a2e150817f0f9a411c3fa910b25e5096614f813704b20a2a12ecba71e0909660ca8f09041a07a46888b6b07fa100c70088111dfd0656365820b04b20a840f48d110f8e06543b984070ee2097404742bb9c7e4162145c29f05163c24780820d03d236e43e687c5223a1fac7008b2d1b663bfa145c29f00a604dc00382bb05150b9659682e4851708b418780f5165a0a2a187c2a103d21f143ab911d0fd60b9472682f51c8d0b9615087cd06ca06fc6d988451d6d0aee15082e70f9a12145f242ab81d203aa154d1090c963032152d1351b710a7e0298137000e09dc7d184b91e062acc82b828da4f60a8213bc05304d7093c832425984160b9c6dc848324f5093e0688f52845316fc26c4137819e04dc76b41fb87561e3a012c02521c9073e3e18403168d03d60bf85bf161617bc07a84ab094e0cf415d8637260905b63219050826f014c065856a8243101463c411d819e3d42089c5ef02e62e240b641118ffa436c1da41098c96191c84440cb8416032c3b8808f023604748a440cb8f8e202c0659152820717bc0bf4025842a1fec8638861073a009489340e5842a0392077c0ef0fd5032e09083ec80d7192c786405380a60ddc08180530a7e01ac248848f149212e4281804901963de414b8f8118060ba2081c06b0d71032e7b4805280eb003c02e405380d6014c7ea406b80d6014c0658dab0a8a10ec49e907300ea412c20b84af12e606940e98e4c80eb15146d5893d086a416421d907307fa0d9c64d907100ea3af418a811120ea097c7aa40cb80d63a5c13580531f2501ae035837700d609ac0298f050196040c6d584172095040e2f98fa1053a09ec7d640cb84161b2c7c98dab07fa07a46dc87cd0f8a1fd488e885906ea0dc40c4860501be13dc172865b113d01ae029806b019615146d5893d00920d9c8258f05049e0a2a065c05304d601ac7c9853f01963b8c7398491091e0d6c2818ed31dce0a5c12f8328819714fc1f2820b01963a54248848f149212e4259850300022054279811302062a22065c53f03ce09e40658491091e292425c850300020ba47c684f3052e044c7db40cb8a7e2fec2488a491f3e3eac26884dd000216fc155406b80d60dac154406b80d609ac0298c031f2614fc24884e30a7e124425c848f09260cfc7ca853f091e124c24884b906ce3a4c17487dd1f2e070405d406b86d60aa413580531f263da47c7405380d6032c1878dab082e3f3c065830f00a601ac6d583fd06ce06fc195405381960c3c6d5854506ce01d4065830f00d636ac20b8fcf06ce032c18781bf00d63bac7e88e27041610cc1468fd900a63f5a035c0cb061e36ac2a2836700d601d46d5841706ce06fc0848eff0506391a084cdab07fa328c70081e925f6120c23e877480d7032c187806b01ef0d9c6d5854500e901de724812320b901d60ba807503ad01ae065830f1b56105c2a28367031a06fc19681cf00d60a7c1f884331496135411481fb168612045a2406b865a0d9c0df8dab07fa1514021818d066e10cc525817109aa08a45dd807700d601d412c81370592042407b8273054a0cbc3f890c704ee313c70043379c923c0482d820b09fd0cbe1b883750746124c28b432d86ce06fc1468e49034a0f9c780432b9946389a065d2bb061e032c18fc545008e058c53143158be60d9c0b740cba616034406585f306ce0c7c187804902fe079c18a8f07049e2124700431f861e0aa66d5845f0845032e18f830f1b56117c02485450be60d9c0c6824f03f2031c1958433086208a400c8d970826243c5318387070a317c26a80cb0c72073c12c8c290dfa46fc1648517055219da187c30f15250cae7248f011d7202360d280a70416305c1c0808c8653044477243258f9a44b218fc30f1d920c7c5498dab07fa11f406883751dae3a1c3f9820b03ce4be218fc1e901a24ccc7a884331eb10c5613c8f56861f11cc18743138756441a187cc5d04d709ac069837708d10c161008a8885fb082c3e68db884d709ac74b82a684d70ab413582f704f20bee0678f5685ef033c74342f3819e3d3a174d27b22590b9e0f492fa85b7033c70942d796ba167425c849318450b1e19f8f5684d7034c135881d08d109ae13582ad819e3b5a135c26b031a0d9c10582a70a7e033c5ae84b9055a3d6c7ae8e870c86079c97d42ad819e04340e0814d04523d64191811502422b6a153c0d308d109ae069826a8543082c6dc429f9e2209ec848429d8022105c52a85bf06b20e3a14dc20d22510a668388ebd04f23c1214ac20d25ed09ae1358468851b317c525428b9c9a0a0e0d283e684d70d9c2f9828b04d60a0c234411183ce04440c442838ea60ddc74b82831e3239ec0f38c0a85070a0c13d8ecc850709e482d426b84d60a0c82c426b86ce17cc135828b82de14fc21c817f16ba0a2c219857b10820c7a145c5c506ee) (ReplayFast.packedGroup 6 0x541b28077209a3f3c82781e7047d08161b28387000e06fc1dd8393201a35646ab8ef51f823ab40f38301080a12ec3d787cd031221ec0ee8293040a083c16c92b70faa1c84162439386ca06fc1e1803307250f161b281bf26150f0e01983c287274c24325839287871d4c7e78eb7070a0f721ddc7532026412c3a98dbb1fa90ee60f380aa813f079c0ee403397d2320c142803316e5025600783c106ca0e8400c809f012a06740769154876f0c241d2d10b11210b2e31482ca872736ec7ee4303860212ec0cf87cd060606621c8cd8703f210845de403d97de0f2401e9136871f082c13843878ea60a9a084c1091ba10e16685904a870715341c0c1630b510dfe35c800686e714b41618bf286db07a49004361880a06ba01ec1c516ae03b401e4359a0323ab47a1935f1f810d5628c91c88137389c70993611ca500f604d803c86a7190c78543478c9241ba1a2c64320d50d0e2a080490b150cae3d68c1284ab0cac7a9419b8676066c12a92ee867b190c7ed4333a1061914843432fa102191483e43299fb619147ef42e1842613fa10dc2d304360b82192c3252082192482143258c8a190c8224305a0a60a5e324905482db05b482940f581ea1914321908c81eb4224324908a817b0dac05e40f3894e0a5a054c2810e2d020e0548082816714b4161889480530d940ba84e917d22ae401485130bd9021601192ba80ef3adc0e58e46804702cc1b4807701ea014c01181a7010a01dc011805301e60c1407a82f702c20bca079c0f30ad50c1607a80531ac6079c3d4913d0ff609cc5c78007019e069c28d8f52810b001c2a18fa309720c12011c0b3004603d40299067064a3afc0b0904d1eae021412c432586d203d4029804d065e001c093c54303dd02ce03b8127004603d483883251d7a0584825832901660ccc7264329824e0ca2192c12700a641940119071034e03d46b181e70f5244f43fd8273171e0c9212cc0cf000d01de12c875300ed0aae0678f5880ef0aac03b825906d2008c07a805320b6417419e8eb9068200fc0b08b751ea2411c5d487b30bfe49fc067820104e6001c92981630a86134426e80a308ca0e5a19ec02320b6069c0298d6303ce47cc3d7913f231e442c15a828b20c2190c82f82f5208e0d6c2a183258a36001a12cc077024e03d482c81f7888241ca03bc02301ea014c192800703ee0da42a18fa31bea083412c8c0b03ce2fec249834100ee018c82341f7824e008c07a820d20e2302c0f381f71d7a39340b0904b1eaa3fdc06f8062864b03d4197833d041a302c0f380cf06490d0675c81cb1c910c967a88e87064a13840b08e13091a3d3c2498062867b049c234432f80460bea155c12700a615ac00390651d6a415a131cebf0396393a11bc26319e233b48c0412781ea08dc09381612615049e197812701ea014c0f38d63227a1ea413987fb01a62e3c00342379d920cbc09380f500a60ea40698007026a1fec86392f50556432a09ac7f1046e4902059c163007e02cc051820102690cbe011815c84a30114128412781a2008c07a8f571ea211040938f58865b069c8f940bda276043c24c9074816f4b948394023816e02f42a1836901ea008c03bc16103dd008e02980f5016e02f40118fa30972150c1b480ef00ee02141968e46810b1c146fa407781ea02dc7d18df50a0602140618076804703bc6fa84931f4612e48248e4b0046308c82b432d834a0c16022816302ea075c0f78069060a028a0c8c19f032103be1b48543039607ba05ec0bd01de03d405b804504a216fc1b18e4d034a058475e8549062241ca077c0f502c203d405b804504a2092c0d280d11d0e079c4b980eb82063d6205ec0bd01d6412c02980ee855712e4139925281df393483281e901dd02f605e8ec884ef070482740bd817a100c196424b81a2384a0a4d12d20d103ae075904b1d9203ae05b82770556092c07a80eb008a3af40df80b30b62058c051820102921f1c40581df07da0ad495841498402052486f861b20e503ae36580d119e233b4187864701d50c3e92091130ff612041ce424b865e0134029904b1eaa10140f3824b0c2a41cc83a830f03810cbe7648405065b4c7c23e848521f90aae13b80f505560cb407a81f7a0b207dc75e432d809a412c82c844105f90aae13b80f5055603d406883259d0e07dc7a842ab9d92034420281e71ea2110425d83251eb102f6029824e816f02dc2df8053000e03d415584d90ad6033c7ac81611d0e079c2048592816f02dc02982f3000d02de15580b700a6001c19680cf065e02f41d58e12865f033c1b480f503963a1c202824b1eb207041974337822a016a197c0cf1eb611b45698f5c865b014c2b6432b9d764d7c835431386264782187c42103f2261205bc30f010a0aaa011c023016d0aae155832980a60c562348006861f014c08e800685fb41cc1258ebc8283050444f42e580222592155c053053f034c00340098b7a0f4c0078008832b392c0e58eba826f0da40df40f580a603d40ca8f031e0e069c09b8007024e07a47848185231e1ebc88e82b50fea442c950828b1e1a01ac5698f051e1637d477884ab1dfd0a2e4498a9c832b09ec07a8053026e001c833819520e237d4249820b05fa0a943fa90e7209a12ac59e425989c2416a0cac0f502bb03447ab412f953e062207ac2590bde0a7c0298137000e))))) (q (q (q (ReplayFast.packedGroup 6 0x49043fd813d04fe412c83c8d07153e015213fc44f1096205c1e284c3000904f62de813c80c72f440314025804a0aea09cc3db1d79041e83c864520e90336838904b1a8e3af2027c1c517c60f540274047875a30e2012c607224a0094013844f0562490408387fb247e2ae2012c3c7008e058c09c853b0c0e449400983b1089e009413f83c308520d3c06680a3040223ac1e4924110c2183c30884d309350f2692087fb01a20e742618f5c878f011c0b183f702710f1624380d1227504e609c813305e20b3655f82cc869704e41a5813287870b345fb43c18456151c2cc85ec86fb058c0228a6123b10cee303839083df16640f74187884a0f040c383a10af60cec1be83f28763058c14281c7192e2e421c8c0030703303c3a98fd086770d9425b424186d20902193c3690396138c1c0878a83df151c0f7430b820e135c55c422b8ae6151a036c1c300d903c62a089ea8007000c7ec40b389c60a146419275077501462548c24800702cc7758003181e03c41158fcf0a7a084c3658473021a3e8c25c8323220a440c1ce8051061610043fe8d5f1a5508ae07880b3181e000c7e78795072208ac19d89ea84573f7c7758213045504162718afb1906071c193810487230da4775853d1fbe06fc74e8fdd10e631b43de422b9c4e3f7492a8d06843b004c0ba40b3981e0da411581cb0166049c29e40b3981e03c41f2821d000e02cc7ef8b9d1f8102ce1f2800701023f7c0598fdc843b03c410e8fdf013a3f0210ecc0f06d205d411581cb01e2009c10e851907da442c7ef84bf1fb908ae11580f1181e07d4713434982ea08f4009433b8a320fb440587fb1a0e389a18dc36902ea08f410e40f181e23f4a10ec36903dd049e1b4812681e303c460783910a7907c62718afb13d608740e340f183e200dc60780f10a7907c60f88fd2849312e4124423d82c600fc8ec81d705e201a4166831b014507c61158c0f00060cec11e83b106920f0c7138f771f820eac0f88c6286930ddc2a08348876308f41d883c31c4e3a747bb8eeb1f82029c631821305210f0e7ef80531f810ec611e839180921504524834993d60d221bfc369008e004c00c433b86760eec1bb823d06933f7c77587c11fb90cee29e801300b908f610a853c8457000c7e740f186d215040f74027850a2bec64180f10676009c4038163045503c61428c83004e03c20f1c0490a8a298a082c411037902661fe8ca2804b058c69c9252803b190c0f140039fb204141bf81051fa6303c00e80031dd60c747ed80251f463f7c194823c804b12e4271839d1fba1ffc8f0401d820a0dfc1c88c0f1c4e0ec47e0801d1fae16fc01280990a3227aa012cfc1181e0c747ed8fdd069200947754349863a3f6c0b0834887630ec47ee83bb850a138c61e43b1863a3f6c1c9c643253d0d26321929906910e460828fd286930d8c0f74105820a3f62119c28524a505362e085a1079e04f635d8232820b04140ff813c81630a14058413d829a16fc79a81f91d3a07b41a48fdb227204f47ef4349869210e47ef434983da191442780cf0eae3fb40688f77076a0ad47ea8eeb0a8247620a6cf350726053420b8011180a0e420a6cf351fae18a40fc83491d3a07b479a8393027b0e443658e9d1e6a08e413781bb1eee053409e8ad087273f5c7ed83930086105c1d88fdf14ce0e421d8c0111fae18a432290d724c631548928eea872718a474e81ed066a0d267ef839116ba12e474b8d331dd50cd619a87010c0104160828f35072608e41c841059fb23f041a48053065204121c9c0cf1eed0e460688fd4820b08342df884f0eae330474e8105074633821a4c39507ca00c211cc54106b5018e2898ab8801316fc00783d31022002411c86b7076100c60188fd32576018a120c0470031018e7ea85f106ce057c2c3853c807717c402184270b1600ec228404b87520d2462c4031a5763f4c29e8fc11faa3f447eb8fd900623bac2a0804b1f9e0ea41b4820d00c6389c0e584671d39018e13a80628097014c0e9835b1c4e0ca41d687b080633f5c0188fcf0752012a10ac541091e124428182b080633f5c02982150c520904936803106510e1e32489cd06933f1c9a141e383c64902181cbe909d20a141f14301a3b215d42a34001800225920eac28519060cec0ea8b7285fb058c40742998c4e468a02ac0551ccd031697e80c48437079c1ed8d3b081e1fdc42f876d0c0a016c1ba849902750326052875304d502961c380070192003c596803d0ea60d940bd8019008a086c14c864d05fa029401181e71e1e19d484040a58c960dac3a98fdd1ace029217ece9d00463b1a14cc753007a03245968387000e05ec1b2800f0032011410d8b2d02ba4a84068911d0532358c79a42999d3a0d2473c421b85323f52107c405263d032601e8387000e083c064821b080a1c84042c085044303447af421b9d920322107c3c501930d940df875320963f5475e840503ce12ec3e682fd25d61104782403d870e001c01e875301920816260901281930d940078019008a05ec59683c10ea6061c1d085af0af60814107842b0442322410d834f01924554076819d04024c2c204873c841f003c3a98afd089508167ea83b71d7900f61028441070e001c1028365037e0eec260803d066218ec107930b047e3f647eb862903da0e4211fc4050605083e01e83310c76) (q (ReplayFast.packedGroup 6 0x6560f48629187211640ca41d583d200041b485bd0392392c0e58b57038a3aec100840f08ce0a646de41c98ea6415c2b681c787563e8c1248df4838700042558f531bea09620dec0251fa6065e74b8000804b009421d80e92466009421d8fd281d30d1c836402581d2065c01280010ea6415c836906707520d1c3cc4199842a00020cbc00103170da42de815f0bea00960008025042a062c0738f9a831748cc6e586490a5103a601280e9209200040a7c3690b8217d40af40e9800203a40a79053052e48ca0a7c3690b82057c090c5c109560d6c99283f51bba0e2c38982f90a0a0d343638c9281d303a4829800101d2415417181e90eae480410a8f8c81d30534158403987ea13d4228402580021d4c00bc00301d1000600b8001031613a41194001807200940008017086a013e02790648073053c012c039000204840128183998e36ec8294121802e10d401c906d012b192c9194039804a005c21a84410242331c19d900a8003005c2208183000200e40cb80170882025464c90731c9a3af413390708073065c0c18017086a110401c80c903aa060c00b8441032e0a0401cc435214e02548548e610002429431481b3258e1ed43d4884310c200e20cbc183029f005c220814e8307005c21a81830192075400b842d030606642208d5d092a1a6435341839932005c0cc8441012a00040128017088210d40cb8183198e42120c1c017086a065c0c1864b1d8a3954133907e8307005c86b80d321b6060c01382011b71065e8368ebb0143192c1ee4001812a32642168219077e12542df93050bd20abc00081970142089a0ccc01708820e42090c33b1ff100062168199042e06746ae80010c4103a619d8ff0816b217c5cf40b187b6048202ac2c1173d005e00b8c0f016241941db8ebd1932013e6dd904a802f02c40128017009e088c0de80552356067c66380e9188a02d2074d1ab033e088c64c80e91d8a146c0038251004d03a62f7872d02fe29f202ac5ef00aa3f6c3968a7d020603a47e741bda356067c0f58c4500aa02d666381e920a6061489f824c80ab331c7ee404fa3563f4c82b81e9009e41ac02a9049047a3cca02ac647033e125c67e8bcb0756419c0e28e4a809f3f4c79981eb2092193c365810d043602d475d401781620094365804f181e005c0aa905f198e418414f8d711aea043402a8225208d05560b2830e802f02c414f864f181e0094058804f0d96055482e8d751ae2331c83081bd00aa411c2018d3b002e442c23c83ea837b07a402a904708060544954905a82ab02c4027815502cb120c242910482ab0c3c027410fa612414a027cfd303d2013c8358647109e44fc03ed1cd1ea5013e7998fd303d2415c087864b20da01548248131009e419c1d4807d0b21013e02783b0826312647a9410f8c9e3f4c0f490691afa35e4427913f0eae03448f587b50312076c16c82930422081c3f140f7843201140b193190026087c07b82c905a605d4604813105fe16d437b4013843201140b19319043e0b2416981310296004a07bc163037a476205ac2231a42409c05a40b181ee303c82c843b20e60d9c0f4810f20e218a405881d30396412c0aa8ebc821f00942f991390432059408488eb223e070c169904b20ea07a41368f55096a043c12f8615171633641fe81f907560f347264165a0ea07a4427913f239a3d520aac3a908b103de71f80d3181e059401281c7006e10ec07b8e1d1f2e3e3479683ab093230e49a18f95227205520e3c31f081906f664b82c882cb103464c831f0049053e19d8ffe821708fc75e403da0963af409c87f7173100b67ef8ec7047e41ba013c163008a028c6d78198804b0094220814f20e6009c012818b0676009c0a7827e804f053c7aa8025008a05942208027031a00b41f28025007a053c7ea8365089e042c94c8348805b053c016906480c7018c838414f881a0094220804502ca009c0688025005a11047ac8f5d1ea63d7c29382cf0601042e01280c9037a00941d0842d19320114064836502c6087c18081ef0786325c17682f105de042c1a78227069629440f4814e837b0ef41cf85ec805b10d4012c025005a4162099c25f14a500b671f8025804a04cc01683148267009414f802d82660b341118b57004a00b2099c1c7004a06f422790652532058c0228132838f009411581bda23e01140b183b1050a320c01381c7037a0724273844508be151c643837c859b058c0228025078204ce8ec837d0266052c166422b804a03447ae8f5f10c63d4a016c2231a4246ac5bb8253066201140b1834b014608ac0168ab884a746ac11180451a32094c96d423da356088c0228c9904a20bf2012c02506564162012c43b00060cac012823d209641c41d4907300c600dc066c0cd02721fda11ec43b03a641cc058d07100c60eb47264025804a0b5419580b08043008469d40b18876000c11e843b0162041a1b6c64d210d0cae012840c85ab0aec012843b0006103413fc44f047b435c86d8f9306da41e209ec32b2399009621d8024804f009c1d84025804a02da02ac251076100961b3802503960ec402a40639872393202ac02519320d9c0e5912500aa0d9c0e58c990576113c920886110861fec03190712096393483b83a90b9e4b9a031d2410ff6442472a8d0720a501561b3823d0a76146421482d500c60aec227833b0c0e) (ReplayFast.packedGroup 6 0x3b632683dd20023aea05ac033010602b43a98433016a41c475e80ed20e502d6041864d086602d476080b383d202aa056c753015a0324069907120ca3af472681b30165034e0688e87016b19341ee40ad8ea610cc05690711d7a412c83982130772113c27f80fd1c9902b6219864d015a3adc1dc904e815b10cc0f480b5030e02b414281a8816b01d4206408380661d4c1109078806700cc1c0405f8ea6303a019c0330106411c087805f20ae07540198083208e043c02f90571ae235d436581e90806331c830812920be125c069815b06e9017e0e4913920be35c46ba86cb092e02d4069805e816b1fd405a8374821f00cc0419047021e415c71f81d583ca4162087c0330106411c08781c9a0b216741bb84931d72070e2078abb06e9043e0f485f306ce416c82386cb14fe170c327810f006e3ae4069821a821f411c7248d05016b19bc354408380663c0405a808320ae018472485bf03d2043c82c84d920ba084c3b982a50a320d6c032410fa0ae0d8c06987691f1e4cd475c40b5806602d482c808320ae416c78081e910d241740f584d920be2b4c2ed9060816b00cc041905720b63c040f48869198e41740d59060810700cc0419059064202a608e8f8e810717cc2d2905f0c8e07a4427913f239a3d42019c0a9006607a40418eff1b763c0c21991391e123c1c3148c3b1c0200dc73c83db081e02d2041c1e90ea63c140fe8f03198e469c1428f0c806702a43a98083006644e4087804e830736ec832410f849e0a040c1403381061d4c0199071209607a46dd9065086641cc109862909fe36f4726840f014300dc75e4033810600cc1f280c901de060a019c0a1006603ba050c10f019210cc01b81c320fe028475f41c38ea606f43258385210a3b14076c40f01d906f60f480ab07ba3b02087c1e9021e06a4219906720da06cc32587b4835307a40d4907f20f6192c05541a9836613fc3da82131101043e7258e550866192c056c0ab1ca1020e0548753021e07ac0fe80ad0352020c4b28011037a39343b48ebc837b25940088cc7076e3b120d4c0a903d61d4c08781a91c9a41cc170907083531d4c08780a903d6061c0fe80ad050a07a4663908510d241fa056d0691c9607a410983b509fe1f14833911d238e02b20cec3e50192391c11f8de88337213c1ed8e86815302a43a981092465066682781e90769065e00888cc81db084c165403594922d74076803481e703cc2ce419583c630fc8ae41878336067208cd06720d241247258629036634d2087c187019103be1408302816302c41ed849310260d5424740b39a760d5c204910b04761b5c1f540a38c8a04ca03ec0010027004c0598241010202cc0c940278922092424740258a820a8c1584013802600043a990611fa20094051864320be009c3a981e5208d009e01280010ea6004c7e8802707ca326475c84ab06b637d428c8f511b2a001a009c00106d2004c0e580a3004e00941f280ef044646ac5ab819f00fa001c08781191b76146c75b411983d6146c022410f9fba3a747eb86431fb6095c7e7840305ea0ea40f687572222106c08c8d8281df00041b480130396028c013802507ca000c0778007021e361c0ca8ec1209e0bd43b790f11eb106560f48015031a0fa48b781af10120af415b8201040e447442c8b57030a06245cf915f052636143f2410f86d2072c12b83b7008b3b143218ec28027028c013802507ca01140098007021e06546dd82f2832b009c8d5819f0bde088c0008025020607a453e81850e621ebc885842f07da14642488a85091d043e7ee8e270c863f6c0f58fcf01cf100c65140458006011407340f796ea0e62073c001004a039c02681e900020da401280f7021e098c38e8e46821f07d4424904c81ef009401383e51b763d3c07b825881cf0edc6f481f51d6d011600180250146009c1f28001021e190c02280e7000d043e64c83b7063a3b0a051c025004e028c0d4810e814700940138c99035216b41d28ec480d31d5c6c1404580020da47d18543008a064c25c812702c647640eb8069056a028c100927b03bd004e0138001032608f4009807c804f00043a98195004e418c3249060804f065401280f500020da401381970396095c0de864920fe414c0cc8ec4837b420476390550333101464d4197804a00040c5c0f50316192472a81f5063a414a0c5c31d0331009e0ca8dd3004a03d41f2818b2356067c0138007032e14a20c5c001032a062c07a41999cae07d482a419785860d5a0cac02507ca06540cb9259000d065e000831b0a32444c0124195800200941f291130a320c6c294800681c30da40b7407da356088c00080450326094c0b19290804f00941f2800106d216f40af85f504464c745ab8b77043201140c9802702c64d141a580e1063201f4169414b9d76079c69891f280fb00041b481cb007e058c18d814b159a3a241768f3c804b00940cb864f00fa46ac0cf906d1fa60d143da407d800200940cb864f0ea606548368345109e44fc0f4807c832f000474b864f01ea00043a9843b002e213c89f90d721b607a48e681991e5a07a49008f5e804b009483580011d2e10ec07a8753032e422c86b81e921b6480410a8f98832f000c7f9419580063faa012c025032e06f40e1904900021d4c82b836903d2075483383a9032a41a48d581c9033e392c58d81cb169d))) (q (ReplayFast.packedGroup 6 0xb4010802f264a12ac0cb8239097237d4725806f20ce01b407490d721b6052a0acc15d20e100be65e802f089e48ca08dce4d0c9a395a085c01b20e5035e2278e4d259a3952017c01f004200b41ca81eb005d026e6e19064805f09ac02481590a8a17cc0ca401f8136007c085802f01364a7c01640a780221e9a00fc02f013600840168df51f4612e41b1817b014e1364081838902ce0e7408d87f9075a06cc42481810eca007c06b8456814f3e8c25c839d0ffa1ffc0d6880d07ca2cc405341ad9662420a0bdce5315a604ae1dd8e54805f026c016802102f6042c010809b005a05ec01780ef0042026c016817b005e06b40da81d520de35e4303812a83ab030413681f903d2072602485410be20fec21b8a690826122c3878507051d06d683580490a8217c41fd843714d2309c20941ad82f606b40d8c01b066506b686b884f21b644fc0f483b504fa06220c3c01b20f500be0108e531c96395c060826d153e07e46f481f3005d05ee1908fa320d6392c25c8f5304be06048338103003641a208fc8b32119026e04d83630042047c72680c7266a3af208fc02d02aa026a08dc0c71d7d026e04d802d023e046c83285f101de05fc838411b823e026c303811b004200b4130818720d635e483780ef025705ec0958eba830f00b42f880ef02fe0572095c1e90f4a1ed45fc833505720afc0d881ad0816458a08fce4d03d2394c3238a9f24e5026e016809b003602da04dce531c9a191c871884f098644fc72a8c83033e026a08dc021005a046c08f812b20ea41946d5861f07fa105c83b8ebd23c21db40da412b81de02542f78363025616fc53f412ba0ce187c83f411f9ca63934725861f1caa47843ff9108823700b408d80ef003641a483d85bf0871046e7298e4d1ca2191c05940bf8d6619c405f8712821f1acc1ce84b91b39042e1dd80f480cf019c59d40c58a8209d4630402f805e1c045ca40ab8586047a010c02d00423b8470e800701562b0400d8f970be203840778f94815700b401080071c3a02ac7c6840d1f260b5c10187ba815700847cc802d000e387477080c501563e740ff8e9301463cb2062c021158102ae079801b1f2d00861568021005a0a9c05580c50216043c08d80cf06d203bc09580e71ea504ae82480ed025643620c1d04f01ce41a208dc0cf00c612e42468cf71e9d042e72b810b2216020425f8e54818b043c06783691c26006c36580ef0189043e067831d1ea5042e72590d91cad031607680e720d2070483340ab854e07c40168021054e033c06280d305b6006c07780ab0756042c2f880e121020e1c83f410b9b8a1eea055d04f01564132069d13916ba167425c8493058e3d3a062c5c1025a384c00d8f58815717c40704021855a008401680c5054e042c087811b0156034c02083130102496484640aba116020486c80ab2111046e08d8ad301ce0204829411b81ce4142087d049010241b41a287ba8217392c729808107263952075d06b20ca0c3482440c5804200b415380cf1c2603140408f5b1ea63d7c7ae875521b1031606786cb003603bc075810b20ce2b4c040907e814f1f343d781e9258e07748f091cd056a03ac83f9067051641ea010c0210559018e1098323073a046c8b64021854e033c0108377030d0086153810f005a0b6c00d80ef0306033c0f481f9004201040318b090f49018e05380c5110a481403140c584de413c22480c514d500862ce849300423d3a0c1c1e920fa060c0d4c5c320f61364840419d8eda0cda087c02d054e0b6c067801b01de043c2df8439030f3d7c02082d10f49043e0f4907d021e060e9008645219d03be963866b0f51006e0f483b5126a03bc3e2801b24c1043e83d80f32101042e83e90830452422a077c21305220ed2076d05504ee4132069d05521b2020488591e120a502ae88584be80cb190c7ae404183e203d2019c5f102bd00b60168fd100be00b6019802d20c63c040698f51019e3e3c0328c7b02f60eec82390610c9202ac02081e520ad0106020854101dd02ae059905c80cb00b47808eb900ca3924055905711721db469d40ab805a00cc8318f0101a63d4475c8065077602ac06780fd1f1d02ae830864903ce02ac82e4065805a3d440678f8f01a600cc83180ed00ca415c07ec541009203be2f8858a81db079c78080ed20b9019603280b1208d01960f3825720be01943a740ed820a418432480aa81a700b415d40c7912240c445c40c18b0e1294617406383e6103c02c402d8ea600b412e403d87ba39e2016c753007a018c01682e50116060c031802d007a0b9404580b581a236ec7a9408b8ea6020e764904a805b018c3a98033010600b40859064805b36ec016836b011619340648ebb03ce029c05590690856031c75d836b084207e42078a6e811703240ce8e4a810700cc01e875301063af4825808b089e0f72041c0d30441018e01e8753006610cc03190730502113c0594063806610cc110864d01a202cc7ac403d8ea600cc041803d00c6032405a90650182412c077844f261103063a9817b062902d6041803d00c603448008f52815b032412540638ea610cc0ff80ad20e2412c83980371c9a0ebc03140ad83fe10cc0568037030e09cc125815d0c9a03447ac80ef1eba32fc23b80c0815b07fc764403d81061d4c01980ad06d602d406480ed20e2419401e83af1c99) (q (ReplayFast.packedGroup 6 0x31ec01e40638586027c0314075855a3b82037c041006a3bfc027800500de0794781406f9dfe167401b8493038639e2036c2fb1f2901961558f96806b01040278005006a019469d876d0fea442c51e806d1d7631ec2b6406d881e35dc1ba80dd1ea5019682483b71d6e31ec03540358082013c016800500da181c2f8806f03d234ec91980fd0f1e0ea401a8d6100c900d601b86cb0b3a00d40d484931d7e3e546d380d280df00dc75b81e900de3584829829707b901be190806a80db00dc2398015031a01b40de81e900de01d46b08dc480eb00dc7608b5d006a12e42c7907a80df07a41098245076a24d43e387c5074e1fec3b88861223a0e740478c550c2206240c2856f0c5a1a1c14984c903720dec415403596ae44dc0e28037006901b60cc87c70ff60e7425c84910a8201ae1798f8c80cb019407a80e120fd019633d864901ea0384840404f80820014016806500d6013c01680050082019403584850906441465e809a80d701ac82581e9006e3af420780cd038a2d5c09c82010fee217c1fc8dbd06ea2b1c1d186270ca636442f4406b80d6192c241847d23ee07a41d48d610212113c89c907e80d732f41c2406580820014016806500d6412c984906480d7019405a830f20910196032904b006e3af420781391a761fdc3b683751aee03747aa4065806e03440cd4041a466001402080651e0a01b4037806b18f6095c0448f0b1bbe469c32184d91f46150c786869b056501ae032806b1e0901be0168395045901b6020800524660194782800f00ba01ae0f8825706a63c32032ccbd00d5018e01b8e7880c3079c022d30b1d7901060209233000a00b4030807500c631ec12b8065008a0edc033cec30c8a3b1a022c25718f613647d1854309720e7415987ff0e5a0c2402240659d760d140f980a680c701bc0f58cbd089d01860209233000a0184016807500c631ec03383b703d23b044348ebe80c701d4030806d02ca019a020c041000e48cc0028063019e095c7ad81f100c9018e02082a7000d01069198063025a170404a80f30081025609685c100df041c0d5810880c700b4002923300de041412b80f500c602ea037c00500c21034036d07103d221a48394067a0ce09148344063819e2d7425c80631eb100be2348f928043306c0c4401f8b8204b2002c02f005a0014700801f004207d477f40218042007c0178005005a019c18e8ddf253d019e7d1854309720d6c1ce8f0b0ffe47841dd8f0c805f00147818021005a0014700801f0a8200bc69b8eff018a1fc43fd8f6b092100be190823901823c2c6ef8ed7026639e200fc00504b9006e9b08f4e800b00b4010801f000a006c01780670c0e039c037806d0776414c14b929e80db0da4365806c80df008400f802d000a00bc03380e7021a01bc1dd905120aa19143808d6d1ad211cc82980eb080e0ffc88992a121c61464291883d097212f42cb848b01aa124c608406fa0a22b4c1dd905280cf391c20183e91012442c87c90e7092637d472b84bf025500be01780e720960aa404c402f9c8e393438e84030552393c1f48e55101243e442c90e70462125c729401b87ca00bc033801b1c8e1c7420193091c9e440c25c8fa3092208bc0c54067805e019c1f2801b8036060a033ce471ca6100c98491030c8a12e47d18e56805f01bc07381552095001600f802d00420e540178067000a03f47259049075602540f480ef20ce16f407680bf092612a40c8859081db03a43cc409586d207040779066800b0014832809503d2029e6b0906c800b019c017801f005a008405380ed01ee17c41b3800501de05bc8384005997a0eac666800481ef393472b811b1f4e435c88e90db217903b60879232814f0d9c30386cb038236ac1fe806d193641c40f480951ac241fa036ce4701de03b2033c02f003e0084016806d014e03f4835904900ce35f46bc810d0d9637d4249815b18c103ae82a90510e0223ea053c02d0042007c017806d014e03aa033d06f00ce3d4a075c083020e1aaa053c10d005a1b2c053906b1af235f40ad80ea814f00b46d583fd1946412c04a809983d23584829406d9c9603f47df402f803e00b4010802f0132029c07b806d0216412407483ab03f647d442a8493023216f405f410b8a82124425c839d0ff21ff487c90db018a0662036c06d01ef392c72885410922035e25c81e902220e72053c11f0642029a04cc02f003e00b404c80d701ee042c087413586da41ca098d0650c9a41ba085c3ab1a0e1fec09a810a821f4154326904a81ef01b406bc39501ae046c2d68ce10ffe051c0878e4e813300bc00f8021005a047c07b9069209e02646d540f7805a03dc8249065075604c48fa40f7872a44e45ba80f7030e1fe40d9883b2579047e7258e5122720914727402f803e0084016802f023e052c0d8806c82bb41ac322906e8297394c7258e570a82191494b411f823e041e1308106823f01b472380c79ca6395c6a28e12805f00bc1908e4b014f071c824402f8d960434017810b0036413c8418d8d1b16056c186406d8b5a435c3ff90db1a0e0662017ce471ca6393472584970c8e33746d5401f805a00bc00f831d005a00bc00f806d197a07ac2e0844f0296047c06380a71d79047e154811e8297393472b88631ca901b6016802f197a01b2037c1551c9901b67df810b02ca0f22017c01f0b82) (ReplayFast.packedGroup 6 0x241b18017003e008c035813100de00ba038c0b701a6030a037c20b004607a44228b6b01aa06fc08d406b8012005c00f802300d612ac18e83470f1641b2035c20b004605740f483e716d6069c68880a500e20cba004c0171dae01ac00481051dae007c0f4884f227e033c8e68ee104723c2a004c01f00463c3c0048ddf047201d2035c0171dae3c0c082806b003e008c787836303d203cc42787b51cf244fc0d28113032e37ea035c01f00463c3c6e7864d1bbe21f47824009803e008c326864900de3c842e0812d00fa007c0f490c116d63c6c0048e08802f005c0358083057601dc0e9843b01f2058407340b9817203e683981231c99039e01780b701a2011412885591c25034e0b281308187027483c407780ee02e401780d104a2007470940b98046034a03bd06500ee00bc128801d1c9901de7aa802320f2058475e80cf0812054c12880fd1c9901ae00b8c0e803b490405c87fb01f1006e22185468033490489587fb033e34348a7401780320da400d801700d63f3c011830520923f3c00e8077012f06943da401d9f9e008c0799054802f0d6c25585c1002e014c00e4017812e005c011814e812f4c9425c819701ce001c35c8023024a0e8c08e839b0ffa033c4068f5311223a1a028c3690396025a01cc0510185007600585f10242053401c401b80320da400e816d1f9e4144427913f021201dc0d2801a82133f3c9af8f4e803b006400e81d3027204bc008841702120de41c6412f80a604ba09cc43b002d007600c8369003a008c07a813904a2072c00382f703ce0cb4036881107fa16b48f5876d058614da09cc01d02c2008c097c0f50137213c89f809b03ce1fac097409b9bd20ce40bb401d9fba005c7ed8fd10136040c7eb801d1c4e094429e409b82c2026a07cc273171d039e128809782c63a2426880c28033006404b806a806716f40194097821210a427d40198032008c7e78023002e17bc08181730129006600c80972092415404e904e812f04e400c8161002e064c00382f709c627ac2a6857901f209cc04b80648033006409c81331e9e039c18580c28273003c099c78b09c627ac0b48382813704cc74e40198032026c46690491d6e41541b98193000d03f60d283570daa08ea04dc09b20923adc07e905481370da43c589eb02ea15340ec809b102205a2099c3291fbe03cc7e9412b839a3c2208fce871ea23d5c7ac840f075218a422941199caa192472b41158eae0442089c1bf00e9044640088131cf901ae10a806a809f41640278e4c821b00dc709410b819e03c41014109894e0ac2082c0d11e09040672b809d1ca103ae72b8e531c8e100c07540fd816a03ca07bce871d8e3b0c75b8d8701d50156204805481e7102495090d7222e216486d8bd881df1dbc3ab80ed80b604546c140eb893e191492e403f8c8a4a7a00cc03f06d20062073c0cf1f19017602e802e81ab3b1c3268ebc81a7193411040c189c60302066ce87127203162a08026818308bc24840bf8ff6341a017c40d005d02ee2f88098816b4154322905081633b1c73c838f1d2502661b4815e80cf03d4033809902b9026e4f5809b0a99029e0cf829a814b394c3228e56813716642b981b681331014236409589c600aa049c2631e0d0246202868d239102262028f028103133c217836e80fb083478e406f9e3e191479140698be205fa031c07d0009013e1f280a480030004002403583da05f200fc01f1dd500b66609159158d007e6078753003e3f42005c3690015007e001802d0be20f9400f8753000a00d2016c003003e1d4c1b48005005a013c08981030bde0c440b984b900620c5c01e404f803e018c7e9402d80061d4c016810300623f74569831d1fb500b60168fd2806b05fc018402d9ba64a7a00fc753002e1d4c7e88005005a007c1438fd3005a3f047e7820b080628f4881880b0972431c87a9168803f001400f8fc104161d4c1b480311fbe3f4c2f8815f01c2161c1948100803f00b47e08fcf006a007c394840306520e8c5eb8090805b1d4c7e8802d1f82014c7e985ef06d200d40b7929f00830cf47ee40359f9e1c747eb402d86d2374c7e0820b1f9e3f7c97d90dd03da06ec74e81bf0d56389a00fd3091f9d001600280351fa6007c020802d009e3f7c38e8fd701ce389c5ab820115ee100c7bb81af18f64c6a027c02d000a00d47e9801f00820da400185ef04d23f5c0b78fdb0a3a2b4c2498fdd1bea020201ac005005a010400f806f1fbe000c2f88089009e038407e8fd7037600dc01a80691d39013e037832926aa3f5c5ab820121ae436c660804e811300b40028041003e01bc0018e2701fa1eec0f88dd280df000c26c853f092216741bb84b909263a7419f8fd722723f6c01e82891fb9007e0208005005a007c7e98fcf0006018c7e781eb1fb62b4c0d58fdc80c70c74194929e803f00140208fcf005a000c00f80f31fbe0ca4427875700c6389c007803700ba3a740dd8d8280c700147e780631fae00b4020800301e63f7c00f8fdb177e1ffc79c4063800a01040168003003e3f6c07985f1053a3a740fc853d04da07b40e4404f806e3a72020c005181d00f639682b2806b1fdc0494005800a010401a804f00de3bfc01e8f0300c6020463d80b11cf1018e01a806f1e1e001402780411dfe00f47818dcf01f500f665e8f0f1b9e435c86d80631dc2)))) (q (q (ReplayFast.packedGroup 6 0x2e02f8009801600241b3800d002a213c89f801705ce07a478087eb0681005e00a800d0012002c0f3824725f6417421d8f008013002c82b800b001a008c831800901f6005600580151fa2008c6d29058802b002c006802320c61924830801520ae27ac2a080a8802b002c004800d0046418c324879520c100367e8800b801200c4006864f002e00540058019003616b43ff8037003a341c125401d9a0e393200dc04503ce4bec12e40198c9e002c1b380190396006c01740198c9e01f4005c00b05ce0972005c00b005e00640f0801b0c560ff45cd826a803700747df4019a542447486b90db0fd606140ed818f00323efa005c0612542447486b90db0b5a1db40c2818903b647ac0d181a104120b641358045001608da00ac0090062005c86b90db001a008c0c6801b004200943dd8033006e0052019c5ad0ffe1504674402586d2435c86d80230f320ea401280b103ce091c97d8f0900663c1a012c0490a82162c03781e90be2091c97d8f0880430024018801b002e00343cc83a903d20da4999821500da00cc032401b801200c400b801b03d216b488587f525f63bc4781401b801a0da40048031002e16b488587f50f76006c0e58ef11c95006e0f48023266600e402983b320d1005e01880230042009400b801b011207a4105802316d600dc08d401b83d20d9c011843b026a08345b581cb0235005e012800d0062002400b801b005d005e0f480230262005c227401b8062008c0128009009a00840f48023089e058c035811b0036110c185805c80d702fc59a404d80e204c2012c021001a00c4004802500d6013401b8082809b008c2a0802709220e8c1d483ab09720a3402185410b1617c41b4804d1b9e050c049406b804a01ac00380cf00ea032c7a9406b86d200840df806a802f100c0a88017022e3c1a035c025001200c403f8e0100d6392a012c021001a00240188079004600941b481cb0107020c03fc1e900fd020e16d8e1c804b0da401285410396009c1d5811880f30da40118079000e033c0e581331bad01e60118079064e07d4074407986d2072c725805102010086006803100460024010807901aa079c041808904f24bac3e3808706ce00cc2de80e50269022667f8f04810700841b5802f004603540f3844f0106076c5b590c102b21f1408d830b223a22240b54083841a10ec09a4079801a00c40048079011200840418367004601d413c808d012201b406780330182375a048c0911c3902260188009001a008404181e7004601242a0858b092217c425c89eb05d23712041c0231d8e3a1c3248ec501e224e203cc0890062008c7af86491eba0024006808303ce008404d82d106a2069c0d284e31eae01e4709409b8a82031421d848f0746103c08f8493027e189c6d040898062002400680830042085404480cf0123079c0118dcb0f1603fc249806d075243ca044c36b06fd020e74380231d8e19247628021004a24e203fc1fb02f1010623784a2804301fc01080830112026c0f380410f5e1eac3fa910b21b602449758f0281373aec0358e788113063404d81e7013a02340448c06813b0f841b08e4a813709946f4407f804604c406a840503ce045c03f8087a0e21934840407f82a2113a010c08304b2020c03f80208107008c7a98f5f1d0e101432481e7022e3d740948f5680ff008c01c805303ce01043d787ab0fea442c86d80910291014e75d8ec7013a3b02020c1e70046305c6b18189033e096c02084050016037c633404181d2419c5f1807901c60f5426d8a8480430da41b5821c802b0f8472b82711c390036018800900a6010401080150b5a1fd4043807f017a4d0c63083a308763efc006914f014e04aa03fc01500460d9c0e587bb018d01be1738e78802b0054010c1e92542447497d8020802b026c00a83670046021c037821500fb10ec0228077848e02da037d2a1223a435c86d806f03ce027c0c485510a6101be74380cf01b1014e02080310046041c07a810b1ebe19147ad4041801200c402080531ea6197c83540538012010402980bd17bd014e00480410062014c920836900ee001c0658075039601bc0d283ab0ecd01de1b480090b5a1ffc68381bf00df0024018802306d603ac7094053a542447412a83b300460dac07b40418062008c0ae8053040601040658ddf020e0da407a81cb02650106018802300820022029c0310046057408380090082014c6ef806b8416019e08887571b71014e083832701e90106033810680630634001806b00823f4c01883670065010602080531d3901060208009211e083c7ea406b8006007c21d8041001201ac7ed8f3501a201fc0678fd51c4e04dc7bb406b9fa6010400485ad0fea3f6c74e840506ea127c79a40538a7a4aec7ea801f00a2000a020c0090082000c79a80d11faa00e400f404199f60ca40208fd500a61e547e9405d885e0e5a00bc20b1a21002e0f3840500b6036c0c44009802e007c0048eff208e002c1b3802305ce0f9c15080b5034e1f1c82685bd00660394827400b802e002477f801f208e412401182e70542045408740098016005c00f800905ce008c8318da50c8a192482c905f10fa4182005c009002e007c1738009002e007c011806b0016041c2e0812d0172003e007805c8017007c037800b07ee0d6a037c023054209ec3e3832f0b7e01a4072833280d7) (q (ReplayFast.packedGroup 5 0x4c38e80cd1d7500d60318035001200b477a80011c6e011c00140358752018c4cb802d8012405a009c1ed006a103c0098bf9007a00b41ba8da10fe61dac86d884d0d1e016c6608d83158e08d422e82eb060e0b143ed87d9243e29e401c8ca3015d00e622e83b519362b9a016c1ed081e194c24e849f005a2b1c42e885f0eda1d5c02d8d8305ba00e201ec1ed081e00d45fc8013109e47ac3ee835f0ede1d5c24e849f0e12016c6608039828a0c1c8cd4035881e004c0f6803d007e016c3b6885d158e156c3e68cc11b060c1c16f803500721c2a01fc03d081e004c239803f158e217442f87f50eae0dc46c183a705ba010201fc03f01ba04ea01fc2eb081e00fc1b883a7008303742ae8040807f103c3fa8034807b07b4207801306ea1fcc3fa876b21b6213402d8cc11b062b1c183803505d6074401cc8990faa0b12009c1ed081e004c1ba87f30ed6436c07640138072103c00984730926123425c803d25260dc201ec03d081e07b41d3803f10be2b1c022876d0f9a360c15b80cf113d0116877814100b500fe0f680ee807b103c0f6864323c206748f5403980c60024009901d0072404440e901a80731014236901a802711cc16181ed081e360c3e387cd0f8a1dc43b687f510b2015c02c805b21de351c442837106ea2b1c8af860308b615741d387010486128c410881f1036328453c87e914e218bc0ab8213011d00160098004806738dc0008eac8063190c80d402f8012407432290188053404474b901c804b00247e040158ea60052011ce371a0a4052010d1db2399006e00d803f2039007600483588037040c00c90190726025480d401980324c942688b3906b5006699284ab0b820d741c5401780c63d0a00ac009201d00060e5800906d2000410240118bde00f404c400f80a2049a006c0cf1f15002e0f98054801300240088433001e0034005875301a2005400b8295016d005e0868e86802b004400484330016003c3a980768023002c007800d0012025c056400f801a1934042400d801600243a9800f001a41942199073052a091c0508e4c801b002c006800f004600243a980fb20f1003e005802300121d4c083844f001e3c14008906508660f9c13d81a520e244c4726401180121d4c005800f1e0a0e54141804e801f1d4c011844f005200ba006c00d01160022006c009002200243a9800d001e0322006c015001a002c004875301a20114125808d1dad0056004801503a6032200ac00d001600243a98045049611040d28549016d00360048753001a3af4008c0110ea605c4017400d80121d4c1ca800d009e39340079064801b002c0048753034a14442a481f71e09) (ReplayFast.packedGroup 4 0x1402590148003000400f400785863e1a000c009000a000c000843b202100060028001004a006480c83e5001e001c0018ead06e6407456981030022406a007c025000200140018029001e4072014c005003240643ef8eac804b0004011c005201a00760028ead00260052000c025003a00040028009202200b47e0802302c24032011c00503d238dc00183690806327c0118dcd0062070480c40258876000a00ec0030876058400e40118032000c00880810055007600180010266138c3c584d922d22a9c33380330e05002e0028009004a3d0c691901880070024005802d0006018c80b900d0032406401e802f1d5a007401480a3002d0076031802f1d5a002c80680191122202488e801c805f00b40058063202e403400c901902c200f2005c02d00c6002400581cf2021002e016800900c6004c7568377006a38dc3dd8dcd001600ba01ac0371d5900ce40c86b726a1002e4f584e300160da4060807302dd002e005802d800a0052005c063005a002401f9011006a00f40019015008e002c019403f805a00d4004803d00060f94014864521ae436c0f49201007e18a419a403f842a3e2201ec0031dea084c0598645203a00f406b8b5c807b019c8084035806a002401cd01900324032016c063005900d601a800900c6405201ac0350752))) (q (ReplayFast.packedGroup 3 0x740028007000617c4070901906ee0c94006c00d002d003e002800b2019003600081e90041002e0028753001a4044005900e801b000c03480068017001400c90190036000a003c005002a0004002800d0016000c94f87a5202217c41a18287000e4072006c00d000a4034001800b000a006480c8645012a4072005c005001a003c427913f201a0064005400f800a00c401c400d800a005c016800f00220ea40138013039e40442a0853f203a19240064013805a001400883a9004e0dac0018013039e40442a080bb0b8600ec03d4011801e00b400280030026073c758901106ee40743228649203200ec81d400f805a) (q (ReplayFast.packedGroup 2 0x143a9900f001a002c002800706d2000c0e080011b9a4a7c808400d800a40640068005203200c4005c005000240443ca800e8003002c002900d000200140018011050e407400385f101c240640f4800b027a008c00081e9000a000c0088287203a17c41a1800701c24064021858b1e5614640554011801e) (ReplayFast.packedGroup 0 0x12018c26090130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39531 : (runProg 6 (evenMask 217) (s39531,get4 s39531 0) p39531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h9 h21 h25 h50 h51 h54 h67 h74 h75 h82 h85 h89 h103 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have good : Claims4 f s39531 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7549 u82 82),(R u65 Z20 65)⟩,⟨Z1148,Z4574,Z1148,Z1148⟩,⟨Z1929,Z5670,Z1929,Z1929⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R Z6737 u25 25) u89 89),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z297,Z3855,(R (R Z7722 u25 25) u89 89),Z297⟩,⟨Z1404,Z4901,Z1404,Z1404⟩,⟨(R u9 Z2096 9),Z5870,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3005,Z6899,Z3005,Z3005⟩⟩,⟨⟨(R Z588 u11 11),Z4102,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1570,Z5187,Z1570,Z1570⟩,⟨(R u48 Z2261 48),(R Z6221 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u54 Z3163 54),(R (R Z7119 u25 25) u89 89),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z894,Z4332,Z894,Z894⟩,⟨Z1754,Z5429,Z1754,Z1754⟩,⟨(R u112 (R u103 Z2435 103) 112),(R (R Z6506 u25 25) u89 89),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3399,(R Z7407 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z178,Z3715,Z7590,Z178⟩,⟨Z1192,Z4662,Z1192,Z1192⟩,⟨(R (R Z1975 u110 110) u118 118),Z5743,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u103 Z2829 103),Z6787,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z346 103),Z3877,Z7791,(R u103 Z346 103)⟩,⟨(R u96 Z1444 96),Z4936,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2158,Z5996,Z2158,Z2158⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z6950 u82 82),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z4162,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1603 96),Z5265,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2306,Z6336,Z2306,Z2306⟩,⟨Z3229,Z7156,Z3229,Z3229⟩⟩,⟨⟨Z990,Z4386,Z990,Z990⟩,⟨(R (R Z1815 u67 67) u115 115),Z5458,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),Z6556,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3464,Z7446,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3763,Z7630,(R u65 Z225 65)⟩,⟨(R u32 Z1219 32),Z4726,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u103 Z2022 103),Z5782,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2892 u118 118),Z6812,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z392,Z3998,Z392,Z392⟩,⟨Z1482,Z5062,Z1482,Z1482⟩,⟨Z2201,Z6076,Z2201,Z2201⟩,⟨Z3099,(R (R Z6988 u25 25) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z679,Z4218,Z679,Z679⟩,⟨(R u32 Z1642 32),Z5323,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2339,(R Z6368 u82 82),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7212 u74 74) u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1023,Z4446,Z1023,Z1023⟩,⟨Z1848,Z5479,Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z6628,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3514,(R (R (R Z7490 u25 25) u82 82) u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z277,Z3820,(R (R Z7703 u25 25) u89 89),Z277⟩,⟨(R Z1329 u25 25),Z4775,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5813,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z2983,Z6856,Z2983,Z2983⟩⟩,⟨⟨Z471,Z4056,Z471,Z471⟩,⟨(R u32 Z1530 32),Z5137,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2230 75),Z6160,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3130 u53 53),(R (R Z7071 u25 25) u89 89),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R Z749 u11 11),Z4278,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1658 96),Z5398,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z6412,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z7248 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z1095,Z4516,Z1095,Z1095⟩,⟨Z1869,Z5549,Z1869,Z1869⟩,⟨Z2673,Z6712,Z2673,Z2673⟩,⟨Z3614,(R Z7522 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7555 u82 82),(R u65 Z30 65)⟩,⟨(R u21 Z1159 21),Z4588,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u54 Z1934 54),Z5704,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2796,Z6741,Z2796,Z2796⟩⟩,⟨⟨Z308,Z3861,(R (R Z7730 u25 25) u89 89),Z308⟩,⟨Z1413,Z4907,Z1413,Z1413⟩,⟨Z2110,Z5922,Z2110,Z2110⟩,⟨Z3012,(R Z6907 u74 74),Z3012,Z3012⟩⟩,⟨⟨(R u75 Z601 75),Z4116,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1575 32),Z5208,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),(R Z6293 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u54 Z3176 54),(R (R Z7124 u25 25) u89 89),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4344,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1758,Z5434,Z1758,Z1758⟩,⟨(R u48 Z2460 48),(R (R Z6512 u25 25) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3436,Z7417,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z182,Z3722,Z7595,Z182⟩,⟨(R Z1197 u85 85),Z4682,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u103 Z2007 103),Z5747,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u54 Z2841 54),(R Z6796 u82 82),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z366,Z3882,Z7801,Z366⟩,⟨(R u96 Z1451 96),Z4959,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2165,Z6029,Z2165,Z2165⟩,⟨Z3061,(R Z6955 u82 82),Z3061,Z3061⟩⟩,⟨⟨Z652,Z4182,Z652,Z652⟩,⟨(R u96 Z1607 96),Z5283,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2313,(R Z6350 u82 82),Z2313,Z2313⟩,⟨Z3235,(R (R Z7188 u74 74) u82 82),Z3235,Z3235⟩⟩,⟨⟨Z997,Z4406,Z997,Z997⟩,⟨Z1821,Z5462,Z1821,Z1821⟩,⟨(R u112 Z2485 112),Z6568,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3489,Z7454,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3769,(R (R Z7689 u25 25) u89 89),(R u65 Z238 65)⟩,⟨(R u96 Z1235 96),Z4734,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u103 Z2026 103),Z5786,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u49 Z2904 49),(R (R Z6830 u25 25) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z403,Z4012,Z403,Z403⟩,⟨Z1508,Z5069,Z1508,Z1508⟩,⟨(R Z2212 u11 11),Z6100,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3104,Z6997,Z3104,Z3104⟩⟩,⟨⟨Z697,Z4234,Z697,Z697⟩,⟨(R u96 Z1646 96),Z5368,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2343 u110 110),(R Z6388 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7221 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1035,Z4462,Z1035,Z1035⟩,⟨Z1854,Z5494,Z1854,Z1854⟩,⟨Z2646,Z6644,Z2646,Z2646⟩,⟨Z3521,(R Z7495 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z284,Z3825,(R (R Z7708 u25 25) u89 89),Z284⟩,⟨(R (R Z1355 u82 82) u89 89),Z4800,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2070 112),Z5848,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,Z6870,Z2988,Z2988⟩⟩,⟨⟨(R u75 Z544 75),Z4066,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1534 32),Z5146,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2235 75),(R Z6182 u74 74),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3135,(R Z7082 u82 82),Z3135,Z3135⟩⟩,⟨⟨(R u75 Z768 75),Z4294,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5410,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z6493 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,(R Z7255 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z4534,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u39 39) u53 53),Z5584,(R (R (R (R Z1894 u5 5) u33 33) u39 39) u53 53),(R (R (R (R Z1894 u5 5) u33 33) u39 39) u53 53)⟩,⟨(R Z2677 u115 115),(R (R Z6720 u25 25) u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3618,(R Z7529 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3668,(R (R Z7580 u25 25) u89 89),(R u65 Z68 65)⟩,⟨(R u21 Z1163 21),Z4604,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1946,Z5713,Z1946,Z1946⟩,⟨(R (R (R Z2813 u39 39) u51 51) u53 53),(R Z6751 u74 74),(R (R (R Z2813 u39 39) u51 51) u53 53),(R (R (R Z2813 u39 39) u51 51) u53 53)⟩⟩,⟨⟨Z328,Z3866,Z7735,Z328⟩,⟨(R u32 Z1420 32),Z4921,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5956,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3023 u51 51),Z6933,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z621,Z4126,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5217,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2285 112),(R (R Z6306 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3206 u118 118),Z7128,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4358,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1762,Z5439,Z1762,Z1762⟩,⟨(R u48 Z2465 48),(R (R Z6524 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3452,(R (R Z7436 u25 25) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z186,Z3737,Z7612,Z186⟩,⟨(R u32 Z1203 32),Z4698,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u103 Z2014 103),Z5751,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2872,(R Z6800 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z379,Z3974,Z7821,Z379⟩,⟨(R u96 Z1458 96),Z5008,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6046 u82 82),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3078,Z6965,Z3078,Z3078⟩⟩,⟨⟨(R Z665 u73 73),Z4196,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1630 32),Z5306,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2319,(R (R (R Z6359 u25 25) u82 82) u89 89),Z2319,Z2319⟩,⟨Z3251,(R Z7200 u74 74),Z3251,Z3251⟩⟩,⟨⟨Z1003,Z4422,Z1003,Z1003⟩,⟨Z1837,Z5469,Z1837,Z1837⟩,⟨(R u113 Z2509 113),Z6592,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z7471,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z262,Z3793,(R (R Z7694 u25 25) u89 89),Z262⟩,⟨(R u96 Z1242 96),Z4751,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z5799,Z2030,Z2030⟩,⟨Z2947,(R (R Z6835 u25 25) u89 89),Z2947,Z2947⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4026,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R Z1516 u85 85),Z5091,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u75 Z2219 75),(R (R Z6125 u25 25) u89 89),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3109,Z7032,Z3109,Z3109⟩⟩,⟨⟨(R Z721 u110 110),Z4250,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1650 96),Z5372,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),(R Z6396 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z1039 u82 82),Z4478,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1859,Z5501,Z1859,Z1859⟩,⟨(R (R Z2650 u50 50) u51 51),Z6664,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3536,(R (R (R Z7513 u25 25) u82 82) u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z289,Z3830,(R (R Z7712 u25 25) u89 89),Z289⟩,⟨(R (R Z1359 u74 74) u82 82),Z4807,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2076 112),Z5858,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u121 121),(R Z6884 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4078,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1548 96),Z5161,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6191 u25 25) u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,(R Z7088 u82 82),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4310,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5414,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R (R Z6497 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,(R Z7279 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u54 Z1113 54),Z4546,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u103 Z1900 103),Z5618,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u113 Z2719 113),Z6724,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3633,(R Z7535 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3704,(R (R Z7585 u25 25) u89 89),Z159⟩,⟨Z1180,Z4618,Z1180,Z1180⟩,⟨Z1963,Z5723,Z1963,Z1963⟩,⟨Z2822,(R Z6760 u74 74),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z335 103),Z3873,Z7764,(R u103 Z335 103)⟩,⟨(R u32 Z1430 32),Z4926,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨Z3035,Z6940,Z3035,Z3035⟩⟩,⟨⟨Z628,Z4142,Z628,Z628⟩,⟨(R u96 Z1599 96),Z5242,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z6320,Z2295,Z2295⟩,⟨Z3222,Z7139,Z3222,Z3222⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4370,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),Z5450,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51)⟩,⟨(R u112 Z2473 112),Z6540,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3458,(R (R Z7441 u25 25) u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3759,Z7620,(R Z190 u67 67)⟩,⟨(R u32 Z1212 32),Z4714,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u103 Z2018 103),Z5776,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2887 u118 118),Z6808,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z385,Z3984,Z7838,Z385⟩,⟨(R u21 Z1475 21),Z5057,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨Z3088,(R (R Z6983 u25 25) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R Z670 u73 73),Z4204,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1636 32),Z5314,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2335,(R Z6363 u82 82),Z2335,Z2335⟩,⟨Z3261,(R (R Z7206 u74 74) u82 82),Z3261,Z3261⟩⟩,⟨⟨Z1014,Z4434,Z1014,Z1014⟩,⟨Z1844,Z5475,Z1844,Z1844⟩,⟨(R u113 Z2520 113),Z6608,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3505,Z7484,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3810,(R (R Z7698 u25 25) u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨Z1250,Z4769,Z1250,Z1250⟩,⟨(R u48 Z2047 48),Z5807,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,Z6841,Z2962,Z2962⟩⟩,⟨⟨(R u9 Z463 9),Z4046,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1520 32),Z5104,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2226,Z6137,Z2226,Z2226⟩,⟨Z3117,(R Z7043 u74 74),Z3117,Z3117⟩⟩,⟨⟨Z740,Z4266,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5383,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),(R (R Z6407 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R (R (R Z7244 u25 25) u74 74) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4502,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1865,Z5505,Z1865,Z1865⟩,⟨Z2668,Z6696,Z2668,Z2668⟩,⟨Z3594,(R (R (R Z7518 u25 25) u82 82) u89 89),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z293,Z3847,(R (R Z7717 u25 25) u89 89),Z293⟩,⟨(R u75 Z1394 75),Z4848,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2089,Z5865,Z2089,Z2089⟩,⟨(R Z2997 u121 121),(R (R Z6890 u25 25) u89 89),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4086,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1558 96),Z5183,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),(R Z6205 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3154 u121 121),Z7099,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4320,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z5418,Z1750,Z1750⟩,⟨(R u112 Z2431 112),(R (R Z6501 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,(R Z7402 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4562,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u103 Z1912 103),Z5648,(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R u54 Z2749 54),Z6729,(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3642,(R Z7542 u82 82),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R Z7551 u82 82),(R u65 Z22 65)⟩,⟨(R u21 Z1149 21),Z4578,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u54 Z1930 54),Z5671,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6738,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z298,Z3858,(R (R Z7727 u25 25) u89 89),Z298⟩,⟨(R u75 Z1405 75),Z4903,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u9 Z2099 9),Z5871,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3006,(R (R Z6903 u74 74) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R Z590 u11 11),Z4106,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1572,Z5188,Z1572,Z1572⟩,⟨(R u112 Z2269 112),(R Z6224 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3165,(R (R Z7120 u25 25) u89 89),Z3165,Z3165⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4334,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1755,Z5431,Z1755,Z1755⟩,⟨(R u112 (R u103 Z2436 103) 112),(R (R Z6508 u25 25) u89 89),(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,⟨Z3410,(R Z7409 u82 82),Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z179,Z3716,Z7591,Z179⟩,⟨Z1193,Z4666,Z1193,Z1193⟩,⟨(R (R Z1976 u110 110) u118 118),Z5744,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u103 Z2833 103),Z6789,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z347 u67 67),Z3878,Z7792,(R Z347 u67 67)⟩,⟨(R u96 Z1445 96),Z4945,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2159,Z6008,Z2159,Z2159⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6951 u82 82),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z646,Z4170,Z646,Z646⟩,⟨(R u96 Z1604 96),Z5266,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2309,Z6340,Z2309,Z2309⟩,⟨Z3232,Z7157,Z3232,Z3232⟩⟩,⟨⟨Z991,Z4394,Z991,Z991⟩,⟨Z1818,Z5459,Z1818,Z1818⟩,⟨(R u112 Z2482 112),Z6557,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3465,Z7449,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3764,Z7631,(R u65 Z227 65)⟩,⟨(R u32 Z1221 32),Z4730,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u103 Z2023 103),Z5783,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u49 Z2895 49),Z6814,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z398,Z4002,Z398,Z398⟩,⟨(R u21 Z1486 21),Z5063,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2203,Z6080,Z2203,Z2203⟩,⟨Z3100,(R (R Z6989 u25 25) u89 89),Z3100,Z3100⟩⟩,⟨⟨Z692,Z4226,Z692,Z692⟩,⟨(R u96 Z1643 96),Z5334,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2340,(R Z6372 u82 82),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7216 u25 25) u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1024,Z4450,Z1024,Z1024⟩,⟨Z1850,Z5480,Z1850,Z1850⟩,⟨(R (R Z2574 u82 82) u118 118),Z6632,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3515,(R Z7491 u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z281,Z3821,(R (R Z7704 u25 25) u89 89),Z281⟩,⟨(R Z1330 u25 25),Z4779,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5814,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z2984,Z6857,Z2984,Z2984⟩⟩,⟨⟨Z472,Z4058,Z472,Z472⟩,⟨(R u32 Z1531 32),Z5143,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2231 75),Z6164,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3131 u53 53),Z7072,(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R u75 Z761 75),Z4286,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5399,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),Z6420,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,(R Z7251 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1098 21),Z4518,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1870,Z5557,Z1870,Z1870⟩,⟨Z2674,(R Z6714 u74 74),Z2674,Z2674⟩,⟨Z3615,(R Z7524 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3663,(R Z7562 u82 82),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u21 Z1160 21),Z4594,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u54 Z1940 54),Z5706,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R Z2808 u39 39) u51 51) u53 53),Z6742,(R (R (R Z2808 u39 39) u51 51) u53 53),(R (R (R Z2808 u39 39) u51 51) u53 53)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u39 39),Z3862,(R (R Z7731 u25 25) u89 89),(R (R (R Z322 u3 3) u5 5) u39 39)⟩,⟨(R u32 Z1414 32),Z4910,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2130 u121 121),Z5930,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3018,(R Z6908 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R Z617 u74 74),Z4118,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1576 32),Z5209,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),(R Z6296 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,(R (R Z7125 u25 25) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4346,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1759,Z5436,Z1759,Z1759⟩,⟨(R u48 Z2461 48),(R (R Z6517 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,Z7421,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z183,Z3724,Z7598,Z183⟩,⟨(R Z1198 u85 85),Z4686,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u103 Z2009 103),Z5748,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u54 Z2843 54),(R Z6797 u82 82),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z374,Z3883,Z7806,Z374⟩,⟨(R u96 Z1452 96),Z4962,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2170,(R Z6036 u74 74),Z2170,Z2170⟩,⟨Z3073,(R Z6957 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z654,Z4186,Z654,Z654⟩,⟨(R u96 Z1608 96),Z5303,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2314,(R Z6352 u82 82),Z2314,Z2314⟩,⟨Z3236,(R Z7189 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z999,Z4410,Z999,Z999⟩,⟨Z1822,Z5464,Z1822,Z1822⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6572,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3491,Z7455,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3771,(R (R Z7690 u25 25) u89 89),(R Z244 u85 85)⟩,⟨(R u96 Z1236 96),Z4736,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u103 Z2027 103),Z5787,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2907 49),(R (R Z6831 u25 25) u89 89),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z404,Z4014,Z404,Z404⟩,⟨(R (R Z1513 u85 85) u89 89),Z5071,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2214 u11 11),(R Z6104 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3105,Z6999,Z3105,Z3105⟩⟩,⟨⟨Z705,Z4238,Z705,Z705⟩,⟨(R u96 Z1647 96),Z5369,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2344 u110 110),(R Z6389 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7223 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1036 u82 82),Z4466,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1856,Z5495,Z1856,Z1856⟩,⟨Z2647,Z6648,Z2647,Z2647⟩,⟨Z3522,(R Z7497 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z286,Z3827,(R (R Z7709 u25 25) u89 89),Z286⟩,⟨(R (R Z1356 u74 74) u89 89),Z4802,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2071 112),Z5849,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2989,Z6872,Z2989,Z2989⟩⟩,⟨⟨(R u75 Z545 75),Z4068,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),Z5147,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2236,(R Z6184 u74 74),Z2236,Z2236⟩,⟨Z3139,(R (R (R Z7084 u25 25) u82 82) u89 89),Z3139,Z3139⟩⟩,⟨⟨Z774,Z4298,Z774,Z774⟩,⟨Z1712,Z5411,Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R (R Z6494 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R Z7261 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z4536,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5597,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2678 u115 115),Z6721,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3619,(R Z7531 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3670,(R (R Z7581 u25 25) u89 89),(R (R Z87 u74 74) u82 82)⟩,⟨(R u21 Z1164 21),Z4606,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1951,Z5715,Z1951,Z1951⟩,⟨Z2815,(R (R (R Z6753 u25 25) u74 74) u89 89),Z2815,Z2815⟩⟩,⟨⟨Z329,Z3868,Z7750,Z329⟩,⟨(R u32 Z1424 32),Z4922,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2136,(R Z5963 u74 74),Z2136,Z2136⟩,⟨(R Z3025 u51 51),(R (R Z6935 u25 25) u89 89),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5218,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),(R (R Z6307 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7130,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4362,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1763,Z5440,Z1763,Z1763⟩,⟨(R u48 Z2467 48),(R (R Z6528 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3454,(R (R Z7437 u25 25) u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z187,Z3741,Z7614,Z187⟩,⟨(R u32 Z1206 32),Z4702,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u103 Z2015 103),Z5757,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2873,(R Z6802 u82 82),Z2873,Z2873⟩⟩,⟨⟨Z380,Z3976,Z7822,Z380⟩,⟨Z1463,Z5014,Z1463,Z1463⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6048 u82 82),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3080,Z6967,Z3080,Z3080⟩⟩,⟨⟨(R Z666 u73 73),Z4198,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1631 32),Z5307,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2332,(R (R (R Z6360 u25 25) u82 82) u89 89),Z2332,Z2332⟩,⟨Z3252,(R (R Z7202 u74 74) u82 82),Z3252,Z3252⟩⟩,⟨⟨Z1005,Z4426,Z1005,Z1005⟩,⟨Z1839,Z5470,Z1839,Z1839⟩,⟨(R u113 Z2510 113),Z6596,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z7472,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z263,Z3794,(R (R Z7695 u25 25) u89 89),Z263⟩,⟨(R u96 Z1244 96),Z4757,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),Z5800,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2952,(R (R Z6836 u25 25) u89 89),Z2952,Z2952⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4034,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5093,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2223,(R (R Z6126 u25 25) u89 89),Z2223,Z2223⟩,⟨Z3111,(R Z7038 u74 74),Z3111,Z3111⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4254,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1651 96),Z5377,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),(R Z6398 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3322,(R (R (R Z7240 u25 25) u74 74) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z1040,Z4486,Z1040,Z1040⟩,⟨Z1860,Z5502,Z1860,Z1860⟩,⟨(R (R Z2651 u50 50) u51 51),Z6668,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3564,(R (R (R Z7514 u25 25) u82 82) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z290,Z3831,(R (R Z7714 u25 25) u89 89),Z290⟩,⟨Z1360,Z4808,Z1360,Z1360⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨(R Z2994 u121 121),Z6886,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4080,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1549 96),Z5163,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3151,(R Z7089 u82 82),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4312,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5415,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z6498 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,(R Z7280 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u54 Z1114 54),Z4550,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u103 Z1901 103),Z5621,(R u103 Z1901 103),(R u103 Z1901 103)⟩,⟨(R u113 Z2724 113),Z6725,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3635,(R Z7536 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3708,(R (R Z7586 u25 25) u89 89),Z160⟩,⟨Z1181,Z4650,Z1181,Z1181⟩,⟨(R (R Z1971 u110 110) u118 118),Z5733,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u103 Z2823 103),(R Z6779 u82 82),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z336 103),Z3874,Z7778,(R u103 Z336 103)⟩,⟨(R u32 Z1431 32),Z4932,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2146,Z5980,Z2146,Z2146⟩,⟨Z3044,(R Z6946 u82 82),Z3044,Z3044⟩⟩,⟨⟨(R u9 Z630 9),Z4146,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1600 96),Z5257,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2300,Z6322,Z2300,Z2300⟩,⟨Z3223,Z7152,Z3223,Z3223⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4378,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5453,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6541,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,(R (R Z7442 u25 25) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3760,Z7621,(R Z191 u67 67)⟩,⟨(R u32 Z1215 32),Z4718,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u103 Z2019 103),Z5779,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2888 u118 118),Z6809,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,⟨Z1476,Z5058,Z1476,Z1476⟩,⟨Z2192,Z6068,Z2192,Z2192⟩,⟨Z3092,(R (R Z6984 u25 25) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z671,Z4210,Z671,Z671⟩,⟨(R u32 Z1637 32),Z5316,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2336,(R Z6364 u82 82),Z2336,Z2336⟩,⟨Z3262,(R (R Z7208 u74 74) u82 82),Z3262,Z3262⟩⟩,⟨⟨Z1015,Z4436,Z1015,Z1015⟩,⟨Z1845,Z5476,Z1845,Z1845⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6616,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3506,Z7486,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3813,(R (R Z7699 u25 25) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1307,Z4770,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z5809,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,Z6842,Z2965,Z2965⟩⟩,⟨⟨(R u9 Z465 9),Z4050,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1521 32),Z5110,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2227,Z6145,Z2227,Z2227⟩,⟨Z3118,(R Z7046 u74 74),Z3118,Z3118⟩⟩,⟨⟨(R Z746 u11 11),Z4270,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1655 96),Z5385,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),(R (R Z6408 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4510,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1866,Z5506,Z1866,Z1866⟩,⟨Z2669,Z6700,Z2669,Z2669⟩,⟨Z3595,(R (R (R Z7519 u25 25) u82 82) u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z294,Z3848,(R (R Z7719 u25 25) u89 89),Z294⟩,⟨Z1395,Z4854,Z1395,Z1395⟩,⟨(R u9 Z2090 9),Z5866,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2999,Z6892,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,⟨(R u96 Z1559 96),Z5184,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),(R Z6208 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3156 u121 121),Z7101,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4322,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1751,Z5421,Z1751,Z1751⟩,⟨(R u112 (R u103 Z2432 103) 112),(R (R Z6502 u25 25) u89 89),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3394,(R Z7403 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4564,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1922,Z5649,Z1922,Z1922⟩,⟨(R u54 Z2750 54),(R Z6731 u74 74),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3644,(R Z7545 u82 82),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R Z7553 u82 82),(R u65 Z23 65)⟩,⟨(R u21 Z1151 21),Z4582,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1931,Z5679,Z1931,Z1931⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6739,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z299,Z3859,(R (R Z7728 u25 25) u89 89),Z299⟩,⟨(R u75 Z1406 75),Z4904,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u9 Z2102 9),Z5872,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3009,(R Z6904 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z591,Z4110,Z591,Z591⟩,⟨(R u32 Z1573 32),Z5189,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),(R Z6228 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u54 Z3166 54),(R (R Z7121 u25 25) u89 89),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4336,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1756,Z5432,Z1756,Z1756⟩,⟨(R u112 Z2437 112),(R (R Z6509 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,(R Z7410 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z180,Z3718,Z7593,Z180⟩,⟨(R Z1195 u85 85),Z4670,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u103 Z2004 103),Z5745,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2835 u115 115),(R Z6793 u82 82),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z353,Z3880,Z7797,Z353⟩,⟨(R u96 Z1446 96),Z4953,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2162,Z6020,Z2162,Z2162⟩,⟨Z3052,(R Z6952 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4174,Z647,Z647⟩,⟨(R u96 Z1605 96),Z5267,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2311,Z6341,Z2311,Z2311⟩,⟨Z3233,Z7159,Z3233,Z3233⟩⟩,⟨⟨Z992,Z4398,Z992,Z992⟩,⟨Z1819,Z5460,Z1819,Z1819⟩,⟨(R u112 Z2483 112),Z6560,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3467,Z7451,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3765,Z7632,(R u65 Z231 65)⟩,⟨(R u96 Z1229 96),Z4732,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u103 Z2024 103),Z5784,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u49 Z2898 49),Z6815,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z400,Z4006,Z400,Z400⟩,⟨(R Z1489 u25 25),Z5067,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2206,Z6092,Z2206,Z2206⟩,⟨Z3101,(R (R Z6990 u25 25) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z694,Z4228,Z694,Z694⟩,⟨(R u96 Z1644 96),Z5335,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2341,(R Z6376 u82 82),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7217 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1025,Z4454,Z1025,Z1025⟩,⟨Z1852,Z5491,Z1852,Z1852⟩,⟨Z2628,Z6640,Z2628,Z2628⟩,⟨Z3517,(R Z7492 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z282,Z3823,(R (R Z7705 u25 25) u89 89),Z282⟩,⟨Z1333,Z4780,Z1333,Z1333⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5816,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z2985,Z6863,Z2985,Z2985⟩⟩,⟨⟨Z475,Z4062,Z475,Z475⟩,⟨(R u32 Z1532 32),Z5144,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2232,Z6168,Z2232,Z2232⟩,⟨Z3133,Z7078,Z3133,Z3133⟩⟩,⟨⟨(R u75 Z762 75),Z4288,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5408,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,⟨Z3351,(R Z7253 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z4526,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1871,Z5582,Z1871,Z1871⟩,⟨(R Z2675 u115 115),(R Z6717 u82 82),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3616,(R Z7525 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3665,(R (R Z7578 u25 25) u89 89),(R u65 Z62 65)⟩,⟨(R u21 Z1161 21),Z4598,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u54 Z1941 54),Z5707,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6745,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u39 39),Z3863,(R (R Z7732 u25 25) u89 89),(R (R (R Z323 u3 3) u5 5) u39 39)⟩,⟨(R u32 Z1418 32),Z4911,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5950,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3020 u51 51),(R Z6914 u74 74),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,⟨(R u32 Z1577 32),Z5211,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),Z6298,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R (R Z7126 u25 25) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z936,Z4350,Z936,Z936⟩,⟨Z1760,Z5437,Z1760,Z1760⟩,⟨(R u48 Z2462 48),(R (R Z6519 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3439,(R (R Z7434 u25 25) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z184,Z3733,Z7599,Z184⟩,⟨(R Z1200 u85 85),Z4690,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u103 Z2010 103),Z5749,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u54 Z2844 54),(R Z6798 u82 82),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z377,Z3885,Z7819,Z377⟩,⟨(R u96 Z1456 96),Z5001,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2176,Z6044,Z2176,Z2176⟩,⟨Z3075,(R (R Z6960 u25 25) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z658,Z4190,Z658,Z658⟩,⟨(R u32 Z1627 32),Z5304,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2315,(R (R (R Z6357 u25 25) u82 82) u89 89),Z2315,Z2315⟩,⟨Z3248,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3248,Z3248⟩⟩,⟨⟨Z1001,Z4414,Z1001,Z1001⟩,⟨Z1828,Z5467,Z1828,Z1828⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6580,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3493,Z7468,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z247,Z3773,(R (R Z7691 u25 25) u89 89),Z247⟩,⟨(R u96 Z1238 96),Z4737,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u103 Z2028 103),Z5788,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u49 Z2910 49),(R (R Z6832 u25 25) u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z405,Z4016,Z405,Z405⟩,⟨(R (R Z1514 u85 85) u89 89),Z5072,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2217,(R Z6114 u82 82),Z2217,Z2217⟩,⟨Z3106,Z7003,Z3106,Z3106⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4242,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1648 96),Z5370,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2345 u110 110),(R Z6391 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7224 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1037 u82 82),Z4468,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1857,Z5498,Z1857,Z1857⟩,⟨Z2648,Z6652,Z2648,Z2648⟩,⟨Z3524,(R Z7498 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z287,Z3828,(R (R Z7710 u25 25) u89 89),Z287⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4803,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2073 112),Z5852,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,Z6873,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z548 75),Z4070,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1546 96),Z5150,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2242,(R (R (R Z6189 u25 25) u74 74) u89 89),Z2242,Z2242⟩,⟨Z3141,(R Z7085 u82 82),Z3141,Z3141⟩⟩,⟨⟨Z777,Z4302,Z777,Z777⟩,⟨Z1723,Z5412,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R (R Z6495 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3378,(R Z7262 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z4538,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u39 39) u53 53),Z5603,(R (R (R (R Z1897 u5 5) u33 33) u39 39) u53 53),(R (R (R (R Z1897 u5 5) u33 33) u39 39) u53 53)⟩,⟨(R Z2679 u115 115),Z6722,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3620,(R Z7532 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3675,(R (R Z7582 u25 25) u89 89),Z141⟩,⟨Z1167,Z4610,Z1167,Z1167⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u103 Z2816 103),(R Z6754 u74 74),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z330 103),Z3869,Z7755,(R u103 Z330 103)⟩,⟨(R u32 Z1425 32),Z4923,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2141,(R Z5964 u74 74),Z2141,Z2141⟩,⟨Z3031,Z6936,Z3031,Z3031⟩⟩,⟨⟨(R u9 Z624 9),Z4134,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1581 32),Z5220,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2287 112),(R (R Z6308 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7131,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4366,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u48 Z2469 48),(R (R Z6532 u25 25) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3455,(R (R Z7438 u25 25) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3756,Z7615,(R Z188 u67 67)⟩,⟨(R u32 Z1209 32),Z4706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u103 Z2016 103),Z5758,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2876,(R Z6804 u82 82),Z2876,Z2876⟩⟩,⟨⟨Z382,Z3978,Z7828,Z382⟩,⟨Z1466,Z5053,Z1466,Z1466⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6058 u25 25) u89 89),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3081,Z6968,Z3081,Z3081⟩⟩,⟨⟨(R Z667 u73 73),Z4200,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1633 32),Z5308,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2333,(R Z6361 u82 82),Z2333,Z2333⟩,⟨Z3258,(R (R (R (R Z7204 u25 25) u74 74) u82 82) u89 89),Z3258,Z3258⟩⟩,⟨⟨Z1009,Z4430,Z1009,Z1009⟩,⟨Z1840,Z5471,Z1840,Z1840⟩,⟨(R u113 Z2516 113),Z6600,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,Z7473,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z267,Z3799,(R (R Z7696 u25 25) u89 89),Z267⟩,⟨(R u96 Z1245 96),Z4763,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z5803,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,(R (R Z6837 u25 25) u89 89),Z2958,Z2958⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z4038,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5095,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u75 Z2224 75),(R (R Z6127 u25 25) u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3112,(R Z7040 u74 74),Z3112,Z3112⟩⟩,⟨⟨Z738,Z4258,Z738,Z738⟩,⟨(R u96 Z1652 96),Z5380,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),(R Z6400 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R Z1041 u82 82),Z4490,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1863,Z5503,Z1863,Z1863⟩,⟨(R (R Z2652 u50 50) u51 51),Z6672,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3589,(R (R (R Z7515 u25 25) u82 82) u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z291,Z3832,(R (R Z7715 u25 25) u89 89),Z291⟩,⟨Z1369,Z4809,Z1369,Z1369⟩,⟨Z2084,Z5863,Z2084,Z2084⟩,⟨(R Z2995 u121 121),(R Z6887 u82 82),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4082,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1556 96),Z5176,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),(R Z6193 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u121 121),(R (R Z7096 u25 25) u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4314,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5416,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R (R Z6499 u25 25) u89 89),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3388,(R Z7287 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4554,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1905,Z5636,Z1905,Z1905⟩,⟨(R (R Z2731 u85 85) u118 118),Z6727,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3639,(R Z7537 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3710,(R (R Z7587 u25 25) u89 89),Z161⟩,⟨Z1184,Z4654,Z1184,Z1184⟩,⟨(R Z1972 u110 110),Z5734,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u103 Z2827 103),(R (R Z6782 u25 25) u89 89),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z341 103),Z3875,Z7783,(R u103 Z341 103)⟩,⟨(R u32 Z1432 32),Z4933,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2153,(R (R Z5986 u25 25) u89 89),Z2153,Z2153⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z6948 u25 25) u82 82) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u9 Z631 9),Z4150,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1601 96),Z5263,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2303,Z6324,Z2303,Z2303⟩,⟨Z3225,Z7154,Z3225,Z3225⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4382,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),Z5454,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51)⟩,⟨(R u112 Z2475 112),Z6544,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3462,(R (R Z7443 u25 25) u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3761,Z7627,(R Z192 u67 67)⟩,⟨(R u32 Z1216 32),Z4720,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u103 Z2020 103),Z5780,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2890 u118 118),Z6810,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z389,Z3990,Z389,Z389⟩,⟨(R u21 Z1480 21),Z5059,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2197,Z6072,Z2197,Z2197⟩,⟨Z3093,(R (R Z6985 u25 25) u89 89),Z3093,Z3093⟩⟩,⟨⟨Z676,Z4212,Z676,Z676⟩,⟨(R u32 Z1638 32),Z5317,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2337,(R Z6365 u82 82),Z2337,Z2337⟩,⟨Z3264,(R (R Z7209 u74 74) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z1021,Z4442,Z1021,Z1021⟩,⟨Z1846,Z5477,Z1846,Z1846⟩,⟨(R u113 Z2550 113),Z6620,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3508,Z7487,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z275,Z3816,(R (R Z7701 u25 25) u89 89),Z275⟩,⟨Z1325,Z4771,Z1325,Z1325⟩,⟨(R u48 Z2050 48),Z5811,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2970 u50 50),Z6844,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u9 Z466 9),Z4052,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1522 32),Z5116,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2228 75),Z6148,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3121,(R Z7050 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z747 u11 11),Z4274,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1656 96),Z5386,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z6409,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4512,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1867,Z5508,Z1867,Z1867⟩,⟨Z2671,Z6704,Z2671,Z2671⟩,⟨Z3596,(R (R (R Z7520 u25 25) u82 82) u89 89),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z295,Z3852,(R (R Z7720 u25 25) u89 89),Z295⟩,⟨(R u75 Z1396 75),Z4874,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u9 Z2093 9),Z5867,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3000,Z6895,Z3000,Z3000⟩⟩,⟨⟨(R Z586 u11 11),Z4094,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1560 96),Z5185,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),(R Z6212 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3157 u121 121),Z7104,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4326,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1752,Z5422,Z1752,Z1752⟩,⟨(R u112 Z2433 112),(R (R Z6503 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,(R Z7404 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4566,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨(R u54 Z2754 54),(R Z6734 u82 82),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3645,(R Z7546 u82 82),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3660,(R Z7554 u82 82),(R u65 Z29 65)⟩,⟨(R u21 Z1152 21),Z4586,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u54 Z1932 54),Z5703,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2787,Z6740,Z2787,Z2787⟩⟩,⟨⟨Z300,Z3860,(R (R Z7729 u25 25) u89 89),Z300⟩,⟨(R Z1408 u89 89),Z4906,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2104 u33 33),Z5914,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3011,(R (R (R Z6906 u25 25) u74 74) u89 89),Z3011,Z3011⟩⟩,⟨⟨(R u75 Z600 75),Z4114,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1574 32),Z5192,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),(R Z6232 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u54 Z3167 54),(R (R Z7122 u25 25) u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4342,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1757,Z5433,Z1757,Z1757⟩,⟨(R u48 Z2456 48),(R (R Z6511 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,(R (R Z7412 u25 25) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z181,Z3719,Z7594,Z181⟩,⟨(R Z1196 u85 85),Z4678,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u103 Z2006 103),Z5746,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2840,(R (R (R Z6795 u25 25) u82 82) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z354,Z3881,Z7799,Z354⟩,⟨(R u96 Z1450 96),Z4955,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2164,Z6024,Z2164,Z2164⟩,⟨Z3054,(R Z6953 u82 82),Z3054,Z3054⟩⟩,⟨⟨Z648,Z4178,Z648,Z648⟩,⟨(R u96 Z1606 96),Z5281,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2312,Z6343,Z2312,Z2312⟩,⟨Z3234,Z7161,Z3234,Z3234⟩⟩,⟨⟨Z993,Z4402,Z993,Z993⟩,⟨Z1820,Z5461,Z1820,Z1820⟩,⟨(R u112 Z2484 112),Z6564,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3488,Z7453,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3767,(R (R Z7688 u25 25) u89 89),(R u65 Z233 65)⟩,⟨(R u96 Z1232 96),Z4733,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u103 Z2025 103),Z5785,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u49 Z2901 49),(R (R Z6829 u25 25) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z401,Z4010,Z401,Z401⟩,⟨Z1502,Z5068,Z1502,Z1502⟩,⟨(R Z2211 u11 11),Z6096,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3103,(R (R Z6991 u25 25) u89 89),Z3103,Z3103⟩⟩,⟨⟨Z695,Z4230,Z695,Z695⟩,⟨(R u96 Z1645 96),Z5363,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2342 u110 110),(R Z6380 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7220 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1034,Z4458,Z1034,Z1034⟩,⟨Z1853,Z5492,Z1853,Z1853⟩,⟨Z2645,Z6641,Z2645,Z2645⟩,⟨Z3519,(R Z7494 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z283,Z3824,(R (R Z7706 u25 25) u89 89),Z283⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4795,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2067 112),Z5845,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2986,Z6867,Z2986,Z2986⟩⟩,⟨⟨Z478,Z4064,Z478,Z478⟩,⟨(R u32 Z1533 32),Z5145,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2234 75),(R Z6175 u74 74),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3134,Z7079,Z3134,Z3134⟩⟩,⟨⟨(R u75 Z763 75),Z4290,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5409,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2402 48),Z6448,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3352,(R Z7254 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1101 21),Z4530,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z1892 u33 33) u39 39) u53 53),Z5583,(R (R (R Z1892 u33 33) u39 39) u53 53),(R (R (R Z1892 u33 33) u39 39) u53 53)⟩,⟨(R Z2676 u115 115),Z6718,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3617,(R Z7528 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3666,(R (R Z7579 u25 25) u89 89),(R u65 Z65 65)⟩,⟨(R u21 Z1162 21),Z4602,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u54 Z1943 54),Z5712,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R (R Z2810 u39 39) u51 51) u53 53),(R (R Z6750 u74 74) u82 82),(R (R (R Z2810 u39 39) u51 51) u53 53),(R (R (R Z2810 u39 39) u51 51) u53 53)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u39 39),Z3864,Z7734,(R (R (R Z326 u3 3) u5 5) u39 39)⟩,⟨(R u32 Z1419 32),Z4916,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5951,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3021 u51 51),(R Z6932 u82 82),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u9 Z619 9),Z4124,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1578 32),Z5213,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),(R (R Z6305 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7127 u25 25) u89 89),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z941,Z4354,Z941,Z941⟩,⟨Z1761,Z5438,Z1761,Z1761⟩,⟨(R u48 Z2463 48),(R (R Z6520 u25 25) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3451,(R (R Z7435 u25 25) u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z185,Z3735,Z7603,Z185⟩,⟨Z1201,Z4694,Z1201,Z1201⟩,⟨(R u103 Z2013 103),Z5750,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2865,(R Z6799 u82 82),Z2865,Z2865⟩⟩,⟨⟨Z378,Z3886,Z7820,Z378⟩,⟨(R u96 Z1457 96),Z5007,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2183 u110 110),(R Z6045 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3077,Z6964,Z3077,Z3077⟩⟩,⟨⟨Z660,Z4194,Z660,Z660⟩,⟨(R u32 Z1628 32),Z5305,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2318,(R (R (R Z6358 u25 25) u82 82) u89 89),Z2318,Z2318⟩,⟨Z3249,(R Z7196 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z1002,Z4418,Z1002,Z1002⟩,⟨Z1834,Z5468,Z1834,Z1834⟩,⟨(R u113 Z2507 113),Z6588,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z7470,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z261,Z3774,(R (R Z7693 u25 25) u89 89),Z261⟩,⟨(R u96 Z1241 96),Z4740,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u103 Z2029 103),Z5798,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2946,(R (R Z6833 u25 25) u89 89),Z2946,Z2946⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4022,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R Z1515 u89 89),Z5089,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2218,(R Z6115 u82 82),Z2218,Z2218⟩,⟨Z3108,Z7025,Z3108,Z3108⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4246,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1649 96),Z5371,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2346 u110 110),(R Z6392 u82 82),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3318,(R (R (R Z7238 u25 25) u74 74) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R Z1038 u82 82),Z4474,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1858,Z5499,Z1858,Z1858⟩,⟨(R (R Z2649 u50 50) u51 51),Z6660,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3525,(R (R (R Z7512 u25 25) u82 82) u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z288,Z3829,(R (R Z7711 u25 25) u89 89),Z288⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4804,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2074 112),Z5853,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2992,Z6878,Z2992,Z2992⟩⟩,⟨⟨(R u75 Z557 75),Z4074,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1547 96),Z5158,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3145,(R Z7086 u82 82),Z3145,Z3145⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4306,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5413,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2408 48),(R (R Z6496 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3380,(R Z7274 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z1112,Z4542,Z1112,Z1112⟩,⟨(R u103 Z1899 103),Z5604,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u113 Z2718 113),Z6723,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3632,(R Z7533 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3703,(R (R Z7584 u25 25) u89 89),Z158⟩,⟨Z1173,Z4614,Z1173,Z1173⟩,⟨Z1957,Z5721,Z1957,Z1957⟩,⟨(R u103 Z2821 103),(R Z6758 u74 74),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z334,Z3870,Z7757,Z334⟩,⟨(R u32 Z1426 32),Z4924,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,(R Z5976 u82 82),Z2144,Z2144⟩,⟨Z3032,Z6937,Z3032,Z3032⟩⟩,⟨⟨(R u9 Z625 9),Z4138,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1582 32),Z5236,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2292,Z6312,Z2292,Z2292⟩,⟨Z3211,Z7133,Z3211,Z3211⟩⟩,⟨⟨Z967,Z4368,Z967,Z967⟩,⟨(R (R (R Z1786 u33 33) u39 39) u51 51),Z5442,(R (R (R Z1786 u33 33) u39 39) u51 51),(R (R (R Z1786 u33 33) u39 39) u51 51)⟩,⟨(R u48 Z2471 48),Z6536,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3456,(R (R Z7440 u25 25) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3758,Z7619,(R Z189 u67 67)⟩,⟨(R u32 Z1210 32),Z4710,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u103 Z2017 103),Z5759,(R u103 Z2017 103),(R u103 Z2017 103)⟩,⟨Z2885,(R (R Z6807 u25 25) u89 89),Z2885,Z2885⟩⟩,⟨⟨Z383,Z3982,Z7837,Z383⟩,⟨(R u21 Z1474 21),Z5056,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6062,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3086,(R (R Z6982 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨(R Z669 u73 73),Z4202,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1634 32),Z5309,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2334,(R Z6362 u82 82),Z2334,Z2334⟩,⟨Z3260,(R (R Z7205 u74 74) u82 82),Z3260,Z3260⟩⟩,⟨⟨Z1010,Z4432,Z1010,Z1010⟩,⟨Z1843,Z5472,Z1843,Z1843⟩,⟨(R u113 Z2517 113),Z6604,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,Z7475,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3800,(R (R Z7697 u25 25) u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z4768,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z5805,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,(R (R Z6838 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z462 9),Z4042,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨Z1519,Z5098,Z1519,Z1519⟩,⟨(R u75 Z2225 75),Z6129,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3115,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z739,Z4262,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5381,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),(R (R Z6405 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u21 Z1044 21),Z4498,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1864,Z5504,Z1864,Z1864⟩,⟨Z2665,Z6692,Z2665,Z2665⟩,⟨Z3591,(R (R (R Z7516 u25 25) u82 82) u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z292,Z3842,(R (R Z7716 u25 25) u89 89),Z292⟩,⟨Z1378,Z4810,Z1378,Z1378⟩,⟨(R u9 Z2087 9),Z5864,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2996 u121 121),Z6888,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4084,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1557 96),Z5179,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),(R Z6196 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3153 u121 121),Z7097,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4318,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5417,Z1749,Z1749⟩,⟨(R u112 Z2430 112),(R (R Z6500 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3392,(R (R (R Z7400 u25 25) u82 82) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4556,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u103 Z1911 103),Z5643,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u54 Z2748 54),Z6728,(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3641,(R Z7539 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3712,Z7588,(R (R Z165 u2 2) u3 3)⟩,⟨Z1191,Z4658,Z1191,Z1191⟩,⟨(R (R Z1974 u110 110) u118 118),Z5739,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2828,Z6786,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z342 103),Z3876,Z7785,(R u103 Z342 103)⟩,⟨(R u96 Z1440 96),Z4935,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6949 u82 82),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z634,Z4154,Z634,Z634⟩,⟨(R u96 Z1602 96),Z5264,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2305,Z6328,Z2305,Z2305⟩,⟨Z3228,Z7155,Z3228,Z3228⟩⟩,⟨⟨Z989,Z4384,Z989,Z989⟩,⟨(R u103 Z1796 103),Z5455,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u112 Z2476 112),Z6548,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3463,Z7444,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3762,Z7628,(R u65 Z221 65)⟩,⟨(R u32 Z1218 32),Z4722,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u103 Z2021 103),Z5781,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2891,Z6811,Z2891,Z2891⟩⟩,⟨⟨Z391,Z3994,Z391,Z391⟩,⟨(R u21 Z1481 21),Z5060,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2200,Z6074,Z2200,Z2200⟩,⟨Z3094,(R (R Z6986 u25 25) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z678,Z4214,Z678,Z678⟩,⟨(R u32 Z1639 32),Z5320,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2338,(R Z6367 u82 82),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7211 u74 74) u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1022,Z4444,Z1022,Z1022⟩,⟨Z1847,Z5478,Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z6624,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3510,Z7488,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z276,Z3817,(R (R Z7702 u25 25) u89 89),Z276⟩,⟨Z1327,Z4773,Z1327,Z1327⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5812,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R Z2971 u50 50),Z6852,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z469 9),Z4054,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1523 32),Z5122,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2229,Z6153,Z2229,Z2229⟩,⟨Z3124,(R Z7068 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z748,Z4276,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5388,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z6410,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R (R (R Z7247 u25 25) u74 74) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4514,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1868,Z5537,Z1868,Z1868⟩,⟨Z2672,Z6708,Z2672,Z2672⟩,⟨Z3613,(R (R (R Z7521 u25 25) u82 82) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z296,Z3854,(R (R Z7721 u25 25) u89 89),Z296⟩,⟨(R u75 Z1403 75),Z4899,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2095,Z5869,Z2095,Z2095⟩,⟨Z3002,Z6897,Z3002,Z3002⟩⟩,⟨⟨(R Z587 u11 11),Z4098,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u96 Z1561 96),Z5186,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),(R Z6220 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,(R (R Z7118 u25 25) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4330,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z5427,Z1753,Z1753⟩,⟨(R u112 Z2434 112),(R (R Z6504 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,(R Z7405 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4568,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u54 Z1927 54),Z5658,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6735,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,⟨Z3649,(R Z7548 u82 82),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39531 ok39531)
