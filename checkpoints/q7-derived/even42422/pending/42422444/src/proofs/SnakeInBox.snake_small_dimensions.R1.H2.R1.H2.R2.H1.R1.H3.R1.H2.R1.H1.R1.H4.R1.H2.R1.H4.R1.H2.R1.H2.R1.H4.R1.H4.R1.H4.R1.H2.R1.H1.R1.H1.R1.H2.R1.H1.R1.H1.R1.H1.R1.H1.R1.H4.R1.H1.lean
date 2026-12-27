import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s40615 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2105593) (lf 7305649318299359805448) (lf 90117)) (node (lf 12081004709) (lf 927828389891694622) (lf 134156391448686) (lf 12081004709)) (node (lf 1459212463588810756) (lf 7527046286976412385308) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 778333) (lf 7822320307239519846454) (lf 778333) (lf 778333))) (node (node (lf 774704907479523466) (lf 3490079) (lf 9002749776382260445198) (lf 774704907479523466)) (node (lf 131403384938639) (lf 1080977167783411747) (lf 131403384938639) (lf 131403384938639)) (node (lf 129756332400780) (lf 6862972508620426952734) (lf 129756332400780) (lf 129756332400780)) (node (lf 68727060930605) (lf 9372026966613175435342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 30238650343447) (lf 3293515) (lf 9224443976037650251798) (lf 30238650343447)) (node (lf 11437512784544570728470) (lf 9372080975723843518480) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 12544200349672429731908) (lf 7896026211044618059816) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007157) (lf 17248141326) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 3449251) (lf 8560181053094384680996) (lf 51129237069837)) (node (lf 12685107357) (lf 7600878297068635340824) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 8855419034664868462636) (lf 1794139) (lf 1794139)) (node (lf 140204713140443) (lf 14093533217) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 1107960283043233800) (lf 22541666230281)) (node (lf 57727112241161) (lf 878304193461829676) (lf 9224480031222948347974) (lf 57727112241161)) (node (lf 48933166964805) (lf 9371765730346996776988) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 8043681238323460374586) (lf 1810641) (lf 1810641))) (node (node (lf 9961593105864873607183) (lf 3457321) (lf 1044913185855406094) (lf 9961593105864873607183)) (node (lf 7583703057) (lf 1144034160575987747) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967751) (lf 7896044219945569435678) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127393965) (lf 9372081016405773746266) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419859607) (lf 3424599) (lf 10335322138) (lf 963870386419859607)) (node (lf 1515577) (lf 7379409281792660979736) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 8043699242826365239336) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982617780) (lf 1157552657650221078) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 17044242358287) (lf 3359103) (lf 129753513033766) (lf 17044242358287)) (node (lf 4228243487) (lf 8855337958876459368472) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356763) (lf 7822320302841473335342) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732084845) (lf 16778535034) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 109962438312073) (lf 3293455) (lf 91268860657676) (lf 109962438312073)) (node (lf 128105521160329) (lf 1080959575597105187) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476249747592) (lf 7822338307344378200092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129453998121) (lf 9372026955618059157562) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 3424567) (lf 9224470993237368012814) (lf 1187857)) (node (lf 1523894) (lf 6346382602065745772560) (lf 1523894) (lf 1523894)) (node (lf 7583965263) (lf 9371864810638310735902) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735787) (lf 10805641224) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7969822190145161576584) (lf 3309923) (lf 9002902905366661087258) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 7600815246673852039192) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 9371729710346070769708) (lf 118211661586583) (lf 118211661586583)) (node (lf 136356019486902) (lf 1157560354500165658) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 122606218076311) (lf 954870333050617872) (lf 9224317884044176670758) (lf 122606218076311)) (node (lf 516145) (lf 9150548914451132366872) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 9150566940944269787182) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 1157554860700041298) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 42333143965709) (lf 3473689) (lf 1107962482066489356) (lf 42333143965709)) (node (lf 130304812884109) (lf 954870335869190202) (lf 130304812884109) (lf 130304812884109)) (node (lf 1486246156383649802) (lf 9372080982320913285148) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 7449976939) (lf 8043735291414593568844) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 3293509) (lf 115458787917846) (lf 114908697043081)) (node (lf 2007221) (lf 9371729694952907980816) (lf 2007221) (lf 2007221)) (node (lf 14027399313) (lf 6862963506918730334248) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946281) (lf 1157515273583230988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 102815008792731) (lf 3441009) (lf 11006410788) (lf 102815008792731)) (node (lf 138001528610971) (lf 7527055291976643887128) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 7527172396562072010796) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 11141390374) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319065) (lf 981891931351760920) (lf 137452242026566) (lf 1319065)) (node (lf 2105533) (lf 7895918118056491204636) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 7600977391653600460852) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889967) (lf 76974940848136) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1597579) (lf 3195139) (lf 747672309497905160) (lf 1597579)) (node (lf 10846928735012546469922) (lf 1080950779503992862) (lf 137455329034356) (lf 10846928735012546469922)) (node (lf 1468220762757857351) (lf 9371720694350722990108) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761937) (lf 9298077847537477845046) (lf 761937) (lf 761937))) (node (node (lf 918828892453732493) (lf 3227941) (lf 747675608032788494) (lf 918828892453732493)) (node (lf 1071953480082833550) (lf 963886881576763476) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695823) (lf 8043564129339985739806) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 9371927890719907987540) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1252030385236410391) (lf 3457357) (lf 7305649328194964455450) (lf 1252030385236410391)) (node (lf 101717107859607) (lf 6862891440528599253016) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 7527109343968265453608) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 1157552657113350158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280076) (lf 3187075) (lf 8781596025174830497828) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 9150404799263056248856) (lf 16980091061) (lf 16980091061)) (node (lf 6376087579) (lf 9372026947921477763116) (lf 6376087579) (lf 6376087579)) (node (lf 139105067032763) (lf 15570575464) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 9740061028098951421956) (lf 3178761) (lf 82472767504396) (lf 9740061028098951421956)) (node (lf 89464347826477860678565896) (lf 954870334929666092) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259970569) (lf 7822257242551085383708) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105561) (lf 8043699252721969889338) (lf 2105561) (lf 2105561))) (node (node (lf 113809185431691) (lf 3391789) (lf 1107963581578117134) (lf 113809185431691)) (node (lf 16174686383) (lf 1144046255204073507) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 9297996769550045495326) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135037413930401964) (lf 9372081032898448162936) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10330428900450345598984) (lf 3318163) (lf 129752707727386) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 7895918115857467949080) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151174) (lf 9371873823335123632168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440148023) (lf 1098966829831716886) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915343) (lf 3473791) (lf 137450094542886) (lf 52228882915343)) (node (lf 12819325103) (lf 7600977376260437671960) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051418) (lf 9150485876150976970798) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 68727329366109) (lf 141302814277700) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1812045835) (lf 3457297) (lf 108861046964236) (lf 1812045835)) (node (lf 8560118005452542083208) (lf 918841538447507508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6107553869) (lf 9298077833243826683932) (lf 6107553869) (lf 6107553869)) (node (lf 1621361843598065704) (lf 9298077857433082495048) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 26939175854089) (lf 3350935) (lf 9002704744784033169430) (lf 26939175854089)) (node (lf 11363716799950966136868) (lf 8043483056850111528976) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448785) (lf 9150512888952648220702) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735727) (lf 1157540562082611208) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50029725442059) (lf 3260777) (lf 9002956948562189631514) (lf 50029725442059)) (node (lf 1531963) (lf 8855193843688383250456) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 7822230229749414133804) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 11006148641) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7010483411371519295630) (lf 1144021517400522768) (lf 15570108484) (lf 7010483411371519295630)) (node (lf 1056829) (lf 9372062965723380514840) (lf 1056829) (lf 1056829)) (node (lf 16980353243) (lf 9298239972726016966702) (lf 16980353243) (lf 16980353243)) (node (lf 2089087) (lf 1157559260223012968) (lf 2089087) (lf 2089087)))) (node (node (node (lf 81000834017446539126980612) (lf 3195163) (lf 6051207674188580175886) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 1144021520219095098) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448837) (lf 6715371534432717832222) (lf 5436448837) (lf 5436448837)) (node (lf 909419) (lf 9298140910026889052236) (lf 909419) (lf 909419))) (node (node (lf 7674638256168252850312) (lf 3227975) (lf 134150485868566) (lf 7674638256168252850312)) (node (lf 134702859460773) (lf 9371765723749927010320) (lf 134702859460773) (lf 134702859460773)) (node (lf 1522266157846528083) (lf 8855211866882985787432) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 111225898279995991730552880) (lf 88520081833996) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120409073885339) (lf 3539313) (lf 129753378816036) (lf 120409073885339)) (node (lf 4094124085) (lf 8043564126041450856472) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 7600977387255553949740) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 1157552658723962918) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 1144021517937393688) (lf 134154512400466) (lf 1351717)) (node (lf 1450145) (lf 9297870667660967264284) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 9371864822732938641460) (lf 6375989279) (lf 6375989279)) (node (lf 140204310388959) (lf 78074452492296) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 4630585349) (lf 3260675) (lf 115457848393736) (lf 4630585349)) (node (lf 100617059377319) (lf 1144021518340046878) (lf 1126008766681628740) (lf 100617059377319)) (node (lf 179226167328839) (lf 8043564128240474112028) (lf 179226167328839) (lf 179226167328839)) (node (lf 729121) (lf 9371909859828724056118) (lf 729121) (lf 729121))) (node (node (lf 43433863553039) (lf 3162407) (lf 115458251046926) (lf 43433863553039)) (node (lf 1450033) (lf 981902379597906006) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 8043591150937750011934) (lf 5302181903) (lf 5302181903)) (node (lf 132507057873101) (lf 9298239994716249522262) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1252047979033116695) (lf 3195219) (lf 9002749782979330211866) (lf 1252047979033116695)) (node (lf 12282290327) (lf 8043483061248158040088) (lf 12282290327) (lf 12282290327)) (node (lf 16443416787) (lf 8043618178033072422952) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 1157560353694859278) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14832345243) (lf 3277179) (lf 9003083054849314373668) (lf 14832345243)) (node (lf 1564735) (lf 7600896311467144855576) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 7527082325669036064814) (lf 67626072694811) (lf 67626072694811)) (node (lf 138004481663163) (lf 15972810785) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 79791760605869320014209028) (lf 3326217) (lf 84671790792716) (lf 79791760605869320014209028)) (node (lf 128104447402149) (lf 1144021519279570988) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 9150422815860589019164) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445732885817342951584) (lf 8043708259921224646714) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124955787) (lf 3359023) (lf 8781541969884674048014) (lf 113810124955787)) (node (lf 11879653521) (lf 1144052852273938467) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378695822) (lf 7822320294045380313118) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129856929839) (lf 141303082745889) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268893321) (lf 3473761) (lf 137449289236506) (lf 10268893321)) (node (lf 8120639529) (lf 9297870665461944008728) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 9372062974519473537064) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684412239320891446) (lf 1157516374034399258) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52231030431767) (lf 878285499884830736) (lf 1062940778772856870) (lf 52231030431767)) (node (lf 12819292319) (lf 8043708241229526974488) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 8855355985369596788782) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 141303753916484) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 221195) (lf 3211543) (lf 130851279847436) (lf 221195)) (node (lf 59926403915789) (lf 1144013269854748707) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107537419) (lf 8043735265026314502172) (lf 6107537419) (lf 6107537419)) (node (lf 136904835670185) (lf 9150539933640156676168) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072136) (lf 3473729) (lf 7305649325995941199894) (lf 82209907429036952849072136)) (node (lf 12416622757) (lf 8043492064049366286352) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 8043744273325080887326) (lf 14027448525) (lf 14027448525)) (node (lf 131407411798191) (lf 1157555955245629448) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 50031738740763) (lf 3309933) (lf 9224443978236673507354) (lf 50031738740763)) (node (lf 1414197357364871227) (lf 6420241640352802766872) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9076770979996205891734) (lf 7600878308063751618604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528306077753) (lf 90170758561828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191210140627843072142) (lf 878300893584719896) (lf 16509747268) (lf 8191210140627843072142)) (node (lf 1564861) (lf 6420178592157042720796) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 9371765743541136310324) (lf 14832803997) (lf 14832803997)) (node (lf 69827243663423) (lf 1157559260491448428) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 112709673787531) (lf 3375389) (lf 8559964868217642598414) (lf 112709673787531)) (node (lf 11142328850567662002214) (lf 963880284506996808) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5167947789) (lf 7822176178857304195102) (lf 5167947789) (lf 5167947789)) (node (lf 16846282987) (lf 9372026965513663807564) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295670937) (lf 3424585) (lf 1107967979624628246) (lf 14295670937)) (node (lf 31339772698647) (lf 8043681215233716191248) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410953392339) (lf 9150368779262130241576) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107185) (lf 1157554856002420748) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073868939) (lf 3162487) (lf 137449960325156) (lf 120409073868939)) (node (lf 4094074925) (lf 9371729699350954491928) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 9150503889449974857772) (lf 14564384921) (lf 14564384921)) (node (lf 68727731871803) (lf 1157560355305472038) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10773096719422698307588) (lf 981891931620196380) (lf 130857453863016) (lf 10773096719422698307588)) (node (lf 1630403) (lf 6862945485923151052828) (lf 1630403) (lf 1630403)) (node (lf 17114587355) (lf 9371873829932193398836) (lf 17114587355) (lf 17114587355)) (node (lf 9445881518900173848766) (lf 9002650693891923230728) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1122313) (lf 3326211) (lf 134149546344456) (lf 1122313)) (node (lf 12215238823) (lf 954870334661230632) (lf 1126034055449444420) (lf 12215238823)) (node (lf 117661167575234) (lf 8043591149838238384156) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827025) (lf 9372062982216054931510) (lf 1827025) (lf 1827025))) (node (node (lf 43433863667727) (lf 3309863) (lf 134149948997646) (lf 43433863667727)) (node (lf 3288702993) (lf 1144031966183538774) (lf 3288702993) (lf 3288702993)) (node (lf 52232104501263) (lf 7379535385880762466334) (lf 52232104501263) (lf 52232104501263)) (node (lf 130307900154029) (lf 9298239996915272777818) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782210711) (lf 3342675) (lf 7748380193164053757978) (lf 118209782210711)) (node (lf 135802505322663) (lf 6420178589958019465240) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 7896107275837910876200) (lf 1761367) (lf 1761367)) (node (lf 138555110105300) (lf 10805755926) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 14832345229) (lf 3441021) (lf 11140628518) (lf 14832345229)) (node (lf 8523341883) (lf 7600959361861928157208) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439131) (lf 9297996778346138517550) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372081034554964132026) (lf 17248977012) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 110512261243017) (lf 3326221) (lf 90169349013516) (lf 110512261243017)) (node (lf 128105521160359) (lf 927837185984806947) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 8043681221830785957916) (lf 128107132035209) (lf 128107132035209)) (node (lf 1917122) (lf 9150566947541339553850) (lf 1917122) (lf 1917122))) (node (node (lf 927828394321764490) (lf 3391797) (lf 9076861011850404134926) (lf 927828394321764490)) (node (lf 12483739828) (lf 7526956208386795044880) (lf 12483739828) (lf 12483739828)) (node (lf 1071978770998018190) (lf 9298059819944828796958) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826438324303) (lf 1157502079175065608) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119307280507017) (lf 3162467) (lf 1125984577425801242) (lf 119307280507017)) (node (lf 12416639129) (lf 6715371531134182948888) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 7527055302971760164908) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775308983) (lf 1157540563290570778) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550798350) (lf 878304191582781456) (lf 8707755006783841157158) (lf 86441664369572614550798350)) (node (lf 17114325151) (lf 9371873814539030609944) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 8855364992568851546158) (lf 6241820749) (lf 6241820749)) (node (lf 139105067180253) (lf 1157554859894734918) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 84671925944459) (lf 3326231) (lf 891789696731480076) (lf 84671925944459)) (node (lf 97318390243469) (lf 1144021519950659638) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181295627) (lf 9298140883638609985564) (lf 7181295627) (lf 7181295627)) (node (lf 136355079848104) (lf 9372081006510169096264) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 97316511015049) (lf 3178821) (lf 9224110709665224228886) (lf 97316511015049)) (node (lf 1548469) (lf 7527046280379342618640) (lf 1548469) (lf 1548469)) (node (lf 14027432137) (lf 9371927861033094037534) (lf 14027432137) (lf 14027432137)) (node (lf 1080995317913600174) (lf 1157560353292206088) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 85232590957989897477251082) (lf 3285391) (lf 7305658340891777351716) (lf 85232590957989897477251082)) (node (lf 16845873339) (lf 6641611576436974796824) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 7600896322462261133356) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554793) (lf 1157554857613033508) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270361) (lf 918841536568459288) (lf 129755660517446) (lf 270361)) (node (lf 2105535) (lf 7379409283991684235292) (lf 2105535) (lf 2105535)) (node (lf 1826911) (lf 7527172400960118521908) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 1126030759531855982) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 95118293082253) (lf 3490077) (lf 6125057700878335901710) (lf 95118293082253)) (node (lf 131403519221927) (lf 981896882039767116) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 7379472335485979164702) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 8855419053356566134862) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 116560313417880) (lf 3162443) (lf 9224263832052555104278) (lf 116560313417880)) (node (lf 65425170161687) (lf 8855364976076177129488) (lf 65425170161687) (lf 65425170161687)) (node (lf 119861130453186) (lf 7896017203845363302440) (lf 119861130453186) (lf 119861130453186)) (node (lf 9445818464107210014928) (lf 1125988426924900364) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 981886983818403978) (lf 3309943) (lf 1071946878650187812) (lf 981886983818403978)) (node (lf 8389107757) (lf 7896017195049270280216) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 7896134299634698403884) (lf 16711885001) (lf 16711885001)) (node (lf 13946306041455445884986) (lf 2105412) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 98967590600869) (lf 819741997224189982) (lf 130857722298476) (lf 98967590600869)) (node (lf 46734143692805) (lf 8043537106642709839900) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967038111) (lf 9371927873127721943092) (lf 14967038111) (lf 14967038111)) (node (lf 1056889) (lf 7305604282303086018568) (lf 1056889) (lf 1056889)))))) (node (node (node (node (node (lf 286725) (lf 2105585) (lf 8560027915313891016712) (lf 286725)) (node (lf 1368103) (lf 954870333990141982) (lf 135255903092846) (lf 1368103)) (node (lf 1459212463857246212) (lf 7600833263271384809500) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778329) (lf 7896107283534492270646) (lf 778329) (lf 778329))) (node (node (lf 918820095555379338) (lf 3522847) (lf 9076536752677232869390) (lf 918820095555379338)) (node (lf 131404458745999) (lf 1117005965339246627) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472298815628) (lf 7379481342685233922078) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129722466349) (lf 9372062995410194464846) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47830836387863) (lf 3342667) (lf 9224470997635414523926) (lf 47830836387863)) (node (lf 12416639143) (lf 5829873772398985314328) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230546) (lf 8043600163634562908200) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727597867093) (lf 88520216051726) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478020867438799962124) (lf 3473785) (lf 8781541981979301953572) (lf 10478020867438799962124)) (node (lf 16980091067) (lf 7822239225953552613400) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278171) (lf 9298140892434703007788) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204713140411) (lf 14093918290) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 1125974681821151240) (lf 40133852274697)) (node (lf 57727112224777) (lf 900827139401121836) (lf 8781713156148537688168) (lf 57727112224777)) (node (lf 57729259987013) (lf 7379535384781250838556) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 9150485882748046737466) (lf 2105565) (lf 2105565))) (node (node (lf 9961593105864873598986) (lf 3506473) (lf 1062927584633323534) (lf 9961593105864873598986)) (node (lf 11879702701) (lf 1117024657037197347) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 8043618172535514284062) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399416012) (lf 9298276037806919712880) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 117659959279767) (lf 3539287) (lf 108861986488346) (lf 117659959279767)) (node (lf 3825655861) (lf 7526983234382605828120) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 9371864816135868874792) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1062938032812687382) (lf 2023543) (lf 2023543))) (node (node (lf 34636696870935) (lf 3383707) (lf 130853024677926) (lf 34636696870935)) (node (lf 8523341871) (lf 9150485864056349065240) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 7896107279136445759534) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 17249026170) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 900812294652559497) (lf 3375377) (lf 747674508521160716) (lf 900812294652559497)) (node (lf 6789194545579406164104) (lf 1116988373152940067) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1044953874296258696) (lf 7896125283639350624284) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500509225) (lf 9372080998813587701818) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9346855575561) (lf 3359035) (lf 9224480000436622770190) (lf 9346855575561)) (node (lf 1482805) (lf 6862891436130552741904) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 7896134291938117009438) (lf 5436465169) (lf 5436465169)) (node (lf 132507192090831) (lf 17248092168) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269787) (lf 3342691) (lf 9224263834251578359834) (lf 1269787)) (node (lf 12416524441) (lf 7822176175558769311768) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164759) (lf 6862999537914772619308) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050661371592886) (lf 1125984577425514522) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 105014032031887) (lf 981891930814890000) (lf 8781695105466144456742) (lf 105014032031887)) (node (lf 1056831) (lf 9371909843336049639448) (lf 1056831) (lf 1056831)) (node (lf 8389369885) (lf 9298140893534214635566) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 1126015366369067090) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 42334217707533) (lf 3490073) (lf 1125976880844406796) (lf 42334217707533)) (node (lf 846773498580074636) (lf 981891933633462330) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486246157188956170) (lf 6346436652957855711262) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 8255283307) (lf 9371900864724097204300) (lf 8255283307) (lf 8255283307))) (node (node (lf 114910844559501) (lf 3342661) (lf 127553416003606) (lf 114910844559501)) (node (lf 12416622757) (lf 7527082309176361648144) (lf 12416622757) (lf 12416622757)) (node (lf 16174948497) (lf 7527046293573482151976) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946257) (lf 9395511308) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120407194837147) (lf 3457393) (lf 108862657576996) (lf 120407194837147)) (node (lf 16845856923) (lf 7600842268271616311320) (lf 16845856923) (lf 16845856923)) (node (lf 5973385241) (lf 7822320301741961707564) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 17248337958) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319057) (lf 1080947480969109528) (lf 127557442535506) (lf 1319057)) (node (lf 1515697) (lf 8043492070646436053020) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 7822338320538517733428) (lf 8523604055) (lf 8523604055)) (node (lf 140204578889951) (lf 630578719186059272) (lf 140204578889951) (lf 140204578889951))))) (node (node (node (node (lf 1589386) (lf 3219847) (lf 8781397851398063046664) (lf 1589386)) (node (lf 1324083581899038754) (lf 1116979577059827742) (lf 137455463252086) (lf 1324083581899038754)) (node (lf 1468220762757857351) (lf 6715398554930970476572) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056861) (lf 9371864823832450269238) (lf 1056861) (lf 1056861))) (node (node (lf 1171471) (lf 3260709) (lf 7748380186566983991310) (lf 1171471)) (node (lf 1071961176731410574) (lf 1080980471888609364) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465167) (lf 9371729702649489375262) (lf 5436465167) (lf 5436465167)) (node (lf 13429734148749316948012) (lf 9298239993616737894484) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1252047977422454807) (lf 3490125) (lf 7748371185964799000602) (lf 1252047977422454807)) (node (lf 12819292327) (lf 7379400274593406222360) (lf 12819292327) (lf 12819292327)) (node (lf 14564368595) (lf 7600896320263237877800) (lf 14564368595) (lf 14564368595)) (node (lf 1675407239156768820) (lf 1157554856136638478) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10478164998020239958028) (lf 3195259) (lf 9224317882944665042980) (lf 10478164998020239958028)) (node (lf 12684992669) (lf 9297978751853001097240) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 9298276000423524368428) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578791643) (lf 17248878696) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 9740205143287027277828) (lf 3211529) (lf 675616914483101708) (lf 9740205143287027277828)) (node (lf 97318121824421) (lf 1080958476085461027) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 7896044218846057807900) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 8855355991966666555450) (lf 1777825) (lf 1777825))) (node (node (lf 96217938927759) (lf 3440941) (lf 1125977980356034574) (lf 96217938927759)) (node (lf 11879686313) (lf 1144046259834699888) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 9371783745845017919518) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399170220) (lf 88520082333708) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10330573028833030774806) (lf 3375457) (lf 130852219371546) (lf 10330573028833030774806)) (node (lf 3825639449) (lf 8043492068447412797464) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 9371927866530652176424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 1157559254720086038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431771) (lf 3506559) (lf 891803990382641190) (lf 52231030431771)) (node (lf 12819325087) (lf 9371864807339775852568) (lf 12819325087) (lf 12819325087)) (node (lf 1126020867820241050) (lf 9371846805035894243374) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329366077) (lf 141303082745924) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 106507) (lf 3490065) (lf 115458116829196) (lf 106507)) (node (lf 8560118009301034123400) (lf 954870335466537012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7181295693) (lf 9371864809538799108124) (lf 7181295693) (lf 7181295693)) (node (lf 136905372803273) (lf 9371864833728054919240) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361898505) (lf 3375425) (lf 9224065673668950442006) (lf 44531361898505)) (node (lf 1387172460931514421) (lf 9371648630159615164432) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7583965257) (lf 9298086841542593069086) (lf 7583965257) (lf 7583965257)) (node (lf 132507191861423) (lf 1157552656710696968) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 50031738724379) (lf 3309929) (lf 9224416956638909235226) (lf 50031738724379)) (node (lf 67624059232283) (lf 9150341748868272947224) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 7896017206044386557996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393817) (lf 11007172644) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8191075032088930599054) (lf 878288798956634136) (lf 15838576708) (lf 8191075032088930599054)) (node (lf 466993) (lf 9372080980121890029592) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 9372026949020989390894) (lf 14832853149) (lf 14832853149)) (node (lf 69827243729007) (lf 1157560359734657128) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 81000834017453136196747268) (lf 3244315) (lf 82472901722126) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 918844288233209928) (lf 1433647) (lf 1433647)) (node (lf 5436448781) (lf 6862945487022662680606) (lf 5436448781) (lf 5436448781)) (node (lf 1007723) (lf 9371927886321861476428) (lf 1007723) (lf 1007723))) (node (node (lf 7674638256168252833928) (lf 3260743) (lf 135249997512726) (lf 7674638256168252833928)) (node (lf 16443220149) (lf 7527109330774125920272) (lf 16443220149) (lf 16443220149)) (node (lf 185823237144659) (lf 6641611585233067819048) (lf 185823237144659) (lf 185823237144659)) (node (lf 111225898279994892218925104) (lf 141296639967244) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 102815008776331) (lf 3178869) (lf 130852890460196) (lf 102815008776331)) (node (lf 4094124077) (lf 8855220865286147522584) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 7896125292435443646508) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979499) (lf 1157554857747251238) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 29140078370853) (lf 711654505380560924) (lf 135254024044626) (lf 29140078370853)) (node (lf 2105521) (lf 9371657643955939688476) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 7822347327737772490804) (lf 8523603999) (lf 8523603999)) (node (lf 140204310388927) (lf 639585918440816648) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 2483134469) (lf 3285391) (lf 127552476479496) (lf 2483134469)) (node (lf 100067236446375) (lf 878297596123529256) (lf 1126015363751493700) (lf 100067236446375)) (node (lf 118211393167559) (lf 6862999529118679597084) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 9150666024534118629430) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 25840603750411) (lf 3211559) (lf 127552879132686) (lf 25840603750411)) (node (lf 3288719377) (lf 1117010363385823267) (lf 3288719377) (lf 3288719377)) (node (lf 7449862223) (lf 6863008537417445982238) (lf 7449862223) (lf 7449862223)) (node (lf 132507057873069) (lf 9372026971011221946454) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985504407) (lf 3227987) (lf 9224110711864247484442) (lf 100615985504407)) (node (lf 16577388711) (lf 9150287705672744402968) (lf 16577388711) (lf 16577388711)) (node (lf 16443449557) (lf 7527172394363048755240) (lf 16443449557) (lf 16443449557)) (node (lf 139104933028021) (lf 1125988427059118094) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103914386186381) (lf 3375485) (lf 9224443983734231646244) (lf 103914386186381)) (node (lf 4228341815) (lf 7896044216647034552344) (lf 4228341815) (lf 4228341815)) (node (lf 8255135771) (lf 8043591159733843034158) (lf 8255135771) (lf 8255135771)) (node (lf 1144052860663447770) (lf 15973228654) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 92919001391241) (lf 3178765) (lf 693631312992616460) (lf 92919001391241)) (node (lf 97318121824393) (lf 878304193596047406) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906183) (lf 9297996768450533867548) (lf 128107668906183) (lf 128107668906183)) (node (lf 876579) (lf 8043735281518988918842) (lf 876579) (lf 876579))) (node (node (lf 113811198697611) (lf 3457327) (lf 9076842997451894620174) (lf 113811198697611)) (node (lf 16174686377) (lf 1144052856904466556) (lf 16174686377) (lf 16174686377)) (node (lf 1071971074416623758) (lf 7896107270340352737310) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826572574799) (lf 141303619682337) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12416393367) (lf 3490145) (lf 945840589646626842) (lf 12416393367)) (node (lf 8120639513) (lf 9371657641756916432920) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 9372080988917983051816) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684415537855774774) (lf 10335035418) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 52231030431759) (lf 878287698908119056) (lf 1107976775717650470) (lf 52231030431759)) (node (lf 17114325175) (lf 8855364980474223640600) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 9298077843139431333934) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672121417788) (lf 137449758998596) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9597722763) (lf 3227927) (lf 134149814779916) (lf 9597722763)) (node (lf 11068316686594672459788) (lf 1144021519816441908) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7181279243) (lf 8043744272225569259548) (lf 7181279243) (lf 7181279243)) (node (lf 136355549880520) (lf 9298239987019668127816) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 82209907429036952849055752) (lf 3506497) (lf 8560027923010472411158) (lf 82209907429036952849055752)) (node (lf 1515701) (lf 7527028265980833103888) (lf 1515701) (lf 1515701)) (node (lf 14027448521) (lf 8855419026968287068190) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 1098966828892192776) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50031738707979) (lf 3342701) (lf 9224470999834437779482) (lf 50031738707979)) (node (lf 11585104751533025091610) (lf 7379472332187444281368) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061472918) (lf 9371765739143089799212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 141298250580004) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1318945) (lf 819738698689306648) (lf 16778215492) (lf 1318945)) (node (lf 1564857) (lf 6641539521041959993372) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 7527109350565335220276) (lf 16980353229) (lf 16980353229)) (node (lf 69826975227999) (lf 1157560360003092588) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 95118293049483) (lf 3391773) (lf 9002686725987477143566) (lf 95118293049483)) (node (lf 11142328850567662002190) (lf 1080973874818842696) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7315496973) (lf 8043537107742221467678) (lf 7315496973) (lf 7315496973)) (node (lf 137454927315179) (lf 9298276018015710412876) (lf 137454927315179) (lf 137454927315179))) (node (node (lf 14295670941) (lf 3457353) (lf 1125982378402545686) (lf 14295670941)) (node (lf 65424767508519) (lf 8043699229632225706000) (lf 65424767508519) (lf 65424767508519)) (node (lf 981902380739748034) (lf 7379508369780556333096) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507192074449) (lf 1098966829160628236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 837756402579759242) (lf 3211639) (lf 891802890871013412) (lf 837756402579759242)) (node (lf 4094074909) (lf 6715425574329711493144) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 9298077842039919706156) (lf 14564368585) (lf 14564368585)) (node (lf 69827243630651) (lf 1125991177113255974) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10773132748219717271556) (lf 878294296917508126) (lf 134155988795496) (lf 10773132748219717271556)) (node (lf 1728707) (lf 7379454319987958022172) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 8043735278220454035508) (lf 14967070879) (lf 14967070879)) (node (lf 2105473) (lf 5682272789415183171592) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 13745036271621) (lf 3350935) (lf 135249057988616) (lf 13745036271621)) (node (lf 1384489) (lf 1080956277062172707) (lf 1126035154961088580) (lf 1384489)) (node (lf 117661570228418) (lf 6863008536317934354460) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105567) (lf 9372080996614564446262) (lf 2105567) (lf 2105567))) (node (node (lf 9961448981879765196810) (lf 3326247) (lf 135249460641806) (lf 9961448981879765196810)) (node (lf 7583703085) (lf 1080983770423492698) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 7527109338470707314718) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 9372026973210245202010) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100066162573463) (lf 3391829) (lf 8707610884998695272474) (lf 100066162573463)) (node (lf 135802505322647) (lf 6641539518842936737816) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587159) (lf 9150485872852442087464) (lf 48934106587159) (lf 48934106587159)) (node (lf 138555110105268) (lf 17248206870) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 14832607389) (lf 3473789) (lf 108862791794726) (lf 14832607389)) (node (lf 4228309039) (lf 7822320290746845429784) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139035) (lf 9371783754641110941742) (lf 138003542139035) (lf 138003542139035)) (node (lf 1135045110511911098) (lf 16509747233) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 92369178460297) (lf 3162383) (lf 738667309266403340) (lf 92369178460297)) (node (lf 128104447402121) (lf 927848737299611694) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 9150485866255372320796) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 9298140900131284402234) (lf 1908841) (lf 1908841))) (node (node (lf 927837190414786698) (lf 3424565) (lf 9224434964440348983310) (lf 927837190414786698)) (node (lf 12483739828) (lf 7822104113566684741648) (lf 12483739828) (lf 12483739828)) (node (lf 1712209) (lf 8043699237328807100446) (lf 1712209) (lf 1712209)) (node (lf 69826438094895) (lf 725162012505718792) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12416393353) (lf 3195235) (lf 7748524308352129875994) (lf 12416393353)) (node (lf 16711622839) (lf 6862945483724127797272) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 7600842279266732589100) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310192311) (lf 1157552657918656538) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550765582) (lf 900827137522073616) (lf 8781541983078813581350) (lf 86441664369572614550765582)) (node (lf 9371806279240076607646) (lf 7896161310237346398232) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369941) (lf 9150512897748741242926) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180221) (lf 1157555959406379078) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1155085) (lf 3375385) (lf 945832893065232396) (lf 1155085)) (node (lf 130304007577741) (lf 900827140340645946) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181393931) (lf 9371927859933582409756) (lf 7181393931) (lf 7181393931)) (node (lf 1117024664621220008) (lf 8855365009061525962828) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059465) (lf 3195205) (lf 91269531746326) (lf 114908697059465)) (node (lf 16443220149) (lf 7600833256674315042832) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 9298239963929923944478) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788145326) (lf 1125988426656464904) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10404369013426366930954) (lf 3342703) (lf 7748380198661611896868) (lf 10404369013426366930954)) (node (lf 138001394393243) (lf 6715398552731947221016) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 7822257251347178405932) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554745) (lf 1157555957124677668) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270353) (lf 927848735823216664) (lf 130855172161606) (lf 270353)) (node (lf 1548473) (lf 7526983236581629083676) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 7822320306140008218676) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711704186634616894) (lf 1157562559563251828) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 112710479126669) (lf 3359007) (lf 90169483231246) (lf 112710479126669)) (node (lf 131403519221903) (lf 1080976068271767587) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629901) (lf 7527046288075924013086) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478765) (lf 9371927887421373104206) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14228553880) (lf 3195211) (lf 9003074039953478221846) (lf 14228553880)) (node (lf 65424633159703) (lf 9371873810140984098832) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 8043591156435308150824) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 1157507577135939598) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 981886983952621706) (lf 3375481) (lf 1107975676206022692) (lf 981886983952621706)) (node (lf 8389107741) (lf 6863008534118911098904) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 8043708252224643252268) (lf 14564270233) (lf 14564270233)) (node (lf 13946297033705294348346) (lf 13288128545) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 98967590600869) (lf 878304192522305566) (lf 134156257230956) (lf 98967590600869)) (node (lf 46734412128261) (lf 6641602571436743295004) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587343) (lf 9372026952319524274228) (lf 17114587343) (lf 17114587343)) (node (lf 1056881) (lf 6125057697579801018376) (lf 1056881) (lf 1056881)))))) (node (node (node (node (node (lf 286731) (lf 3162371) (lf 9076536749378697986056) (lf 286731)) (node (lf 30239724216359) (lf 963877533244899358) (lf 137454926381166) (lf 30239724216359)) (node (lf 1630279) (lf 8043555121041219354652) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 8043681236124437119030) (lf 778321) (lf 778321))) (node (node (lf 918828891648401546) (lf 3178789) (lf 9224110705267177717774) (lf 918828891648401546)) (node (lf 855780697969049742) (lf 1144027563506122787) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 129757137707148) (lf 7600842271570151194654) (lf 129757137707148) (lf 129757137707148)) (node (lf 68726792233005) (lf 9372081009808703979598) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 3375437) (lf 90170288537626) (lf 47832447000599)) (node (lf 12416639127) (lf 6198808653873847435288) (lf 12416639127) (lf 12416639127)) (node (lf 12544308438262509879364) (lf 9371765736944066543656) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867061) (lf 141296774184974) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164982626875817996) (lf 3506553) (lf 9224263839749136498724) (lf 10478164982626875817996)) (node (lf 12685058221) (lf 7896026202248525037592) (lf 12685058221) (lf 12685058221)) (node (lf 8255152219) (lf 9371927868729675431980) (lf 8255152219) (lf 8255152219)) (node (lf 139105067163867) (lf 17248698450) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 8781695088973470040072) (lf 40134926016521)) (node (lf 89462576903014139050622984) (lf 918828887084204067) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 40136939708425) (lf 7527109337371195686940) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 9298059835337991585850) (lf 1810593) (lf 1810593))) (node (node (lf 87420906365067) (lf 3522857) (lf 1071934784022282254) (lf 87420906365067)) (node (lf 11879702697) (lf 1135039055815114787) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967695) (lf 8855274911780210950174) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399415980) (lf 9372063014101892137072) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1253401) (lf 3359067) (lf 115459056353306) (lf 1253401)) (node (lf 3825655833) (lf 7600770210677578252312) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907479) (lf 7896134297435675148328) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511255) (lf 1157554856673509398) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52228882915351) (lf 3408255) (lf 134151559610406) (lf 52228882915351)) (node (lf 8523341855) (lf 9298059816646293913624) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051474) (lf 8043681231726390607918) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 68727732019293) (lf 141300532297796) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1138699) (lf 3408145) (lf 7305658327697637818380) (lf 1138699)) (node (lf 8560118009301034123428) (lf 1144009971319816227) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769480) (lf 8043699236229295472668) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098088) (lf 8855355999663247949896) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 26939175854093) (lf 3391803) (lf 84672461881366) (lf 26939175854093)) (node (lf 64325524299813) (lf 7526974222785304559632) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 8043708244528061857822) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 141296371531784) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 32437673631771) (lf 3178857) (lf 8707809043382299934746) (lf 32437673631771)) (node (lf 16711622825) (lf 7895963151853741735960) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 7527082324569524437036) (lf 122609976533143) (lf 122609976533143)) (node (lf 139654554370230) (lf 1125984577896005658) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 122606218076303) (lf 1080943082922598416) (lf 13288128580) (lf 122606218076303)) (node (lf 499769) (lf 9298239960631389061144) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 9371927869829187059758) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513899808129212) (lf 1157554862176436328) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 42334217805837) (lf 3522841) (lf 9224443970540092112908) (lf 42334217805837)) (node (lf 1062952877965025444) (lf 1080966172666970147) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1486246157188972554) (lf 6420223629252828135454) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 893035) (lf 9298122895628379537484) (lf 893035) (lf 893035))) (node (node (lf 114910844559497) (lf 3162439) (lf 129752439291926) (lf 114910844559497)) (node (lf 134702591025317) (lf 7600869285471334072336) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 7600833269868454576168) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 10805673996) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 102814874558603) (lf 3482023) (lf 115459727441956) (lf 102814874558603)) (node (lf 1126004373065261210) (lf 7822203197156533583896) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901705) (lf 7896107278036934131756) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 141298384797734) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 303139) (lf 1116976278524944408) (lf 129756465823826) (lf 303139)) (node (lf 1515681) (lf 8855148809891132719132) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 7896125296833490157620) (lf 6376054815) (lf 6376054815)) (node (lf 140204578824415) (lf 9076428662987640897544) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 872488965) (lf 3227907) (lf 9127362568) (lf 872488965)) (node (lf 1324087979945549858) (lf 1134993975837745182) (lf 1044943972181000260) (lf 1324087979945549858)) (node (lf 179225630408775) (lf 6862972507520915324956) (lf 179225630408775) (lf 179225630408775)) (node (lf 729169) (lf 9371873831031705026614) (lf 729169) (lf 729169))) (node (node (lf 25840603766799) (lf 3309861) (lf 9530015758) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 1144030862041055267) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989319) (lf 6862999530218191224862) (lf 6375989319) (lf 6375989319)) (node (lf 13429788191944845393964) (lf 9372026969911710318676) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10256777044239291973655) (lf 3359055) (lf 8560027925209495666714) (lf 10256777044239291973655)) (node (lf 12819292311) (lf 7600761203478323494936) (lf 12819292311) (lf 12819292311)) (node (lf 134705007206611) (lf 7822257249148155150376) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675405039931916340) (lf 1157555955648282638) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10537361549) (lf 3219847) (lf 9076843009546522525732) (lf 10537361549)) (node (lf 16980091053) (lf 9371765728147973521432) (lf 16980091053) (lf 16980091053)) (node (lf 8255135827) (lf 9372080991117006307372) (lf 8255135827) (lf 8255135827)) (node (lf 140204578791611) (lf 15839010924) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 9740205152083120300036) (lf 3227913) (lf 9224047653772882788364) (lf 9740205152083120300036)) (node (lf 101716168335525) (lf 1116987273641295907) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 8043618171436002656284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105553) (lf 9298077849736501100602) (lf 2105553) (lf 2105553))) (node (node (lf 113810124972175) (lf 3457325) (lf 8560181040999756775438) (lf 113810124972175)) (node (lf 11879686289) (lf 1135043453861691427) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491791) (lf 7527172388865490616350) (lf 131406606491791) (lf 131406606491791)) (node (lf 1957999) (lf 88520216551438) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107210760) (lf 3408225) (lf 134150754304026) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 8855148807692109463576) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 9298239969427482083368) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684415537923154006) (lf 1157560354231730198) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 34636696838159) (lf 3539327) (lf 945847186716393510) (lf 34636696838159)) (node (lf 17114325179) (lf 7822347312344609701912) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967331868826) (lf 7600977388355065577518) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658419804) (lf 141303216980036) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1812062219) (lf 3522833) (lf 127552744914956) (lf 1812062219)) (node (lf 8560118009301034107016) (lf 963869282075574307) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302231051) (lf 8043708243428550230044) (lf 5302231051) (lf 5302231051)) (node (lf 136905372803241) (lf 8855365006862502707272) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44533509398537) (lf 3408193) (lf 90170020102166) (lf 44533509398537)) (node (lf 1387172460663054372) (lf 6862900443329807499280) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 5436416017) (lf 9371873817837565493278) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485263) (lf 1157554855733985288) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 32437673615371) (lf 3178861) (lf 9224434971037418749978) (lf 32437673615371)) (node (lf 67624193450011) (lf 9297915701458217795608) (lf 67624193450011) (lf 67624193450011)) (node (lf 8191327264458147414166) (lf 8043591158634331406380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295481) (lf 11006910500) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8191210140627843104918) (lf 878294296514854936) (lf 15972810820) (lf 8191210140627843104918)) (node (lf 1056825) (lf 6198817663272125448220) (lf 1056825) (lf 1056825)) (node (lf 14832804045) (lf 9372062977818008420398) (lf 14832804045) (lf 14832804045)) (node (lf 69827243728959) (lf 1126027460996972648) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 86321394720907) (lf 3277083) (lf 675618013994729486) (lf 86321394720907)) (node (lf 34637770711055) (lf 927851487487967304) (lf 34637770711055) (lf 34637770711055)) (node (lf 6241755205) (lf 7379454321087469649950) (lf 6241755205) (lf 6241755205)) (node (lf 16040960235) (lf 9150666036628746534988) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147990681) (lf 3293511) (lf 137449020801046) (lf 12147990681)) (node (lf 16443154597) (lf 7600896307069098344464) (lf 16443154597) (lf 16443154597)) (node (lf 185823505580115) (lf 7379481348182792060968) (lf 185823505580115) (lf 185823505580115)) (node (lf 132507192107241) (lf 1157533965281181708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120407194820747) (lf 3228021) (lf 134151425392676) (lf 120407194820747)) (node (lf 4094124061) (lf 9150368770466037219352) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 8043699245025388494892) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 1157555957258895398) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 24741763391493) (lf 878288799225069596) (lf 137453047332946) (lf 24741763391493)) (node (lf 2105505) (lf 6346436651858344083484) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 7896134304032744914996) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099733975230) (lf 8707502788712033533960) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 4630618117) (lf 3293443) (lf 129751499767816) (lf 4630618117)) (node (lf 11678318759) (lf 900827139132686376) (lf 1071986461069115460) (lf 11678318759)) (node (lf 963883583378350274) (lf 7527082315773431414812) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827037) (lf 9298239977124063477814) (lf 1827037) (lf 1827037))) (node (node (lf 43432789794827) (lf 3227943) (lf 129751902421006) (lf 43432789794827)) (node (lf 7583703087) (lf 1135024762163740707) (lf 7583703087) (lf 7583703087)) (node (lf 6375989263) (lf 8043600158137004769310) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639757) (lf 9298276023513268551766) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171548823) (lf 3277139) (lf 91269800181786) (lf 118208171548823)) (node (lf 16577388695) (lf 6198817661073102192664) (lf 16577388695) (lf 16577388695)) (node (lf 16443482325) (lf 7600959370658021179432) (lf 16443482325) (lf 16443482325)) (node (lf 136905641074869) (lf 1157562552718147598) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121506572230797) (lf 3391869) (lf 9076897052742051069988) (lf 121506572230797)) (node (lf 4228341807) (lf 8043618169236979400728) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 9371756733043346669614) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1144052860663447738) (lf 17248927854) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 110511187435657) (lf 3244301) (lf 9224065668171392303116) (lf 110511187435657)) (node (lf 128104984289447) (lf 900827139535339566) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502125705) (lf 9371783744745506291740) (lf 119310502125705) (lf 119310502125705)) (node (lf 23757406242) (lf 8043744288718243676218) (lf 23757406242) (lf 23757406242))) (node (node (lf 113811198828687) (lf 3506479) (lf 8781713106670514438158) (lf 113811198828687)) (node (lf 16174686353) (lf 5756068777307456864272) (lf 16174686353) (lf 16174686353)) (node (lf 1071978771065200782) (lf 8043681222930297585694) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 69826572574767) (lf 134151224172660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14563877015) (lf 3514795) (lf 1044919782925172762) (lf 14563877015)) (node (lf 12416639157) (lf 6420223625954293252120) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 6641611587432091074604) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672215) (lf 10805788698) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664234464075638292494) (lf 878288798419763216) (lf 1125991174495567910) (lf 86441664234464075638292494)) (node (lf 12819226783) (lf 9150512885654113337368) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 9371864819434403758126) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792886373586534460) (lf 1157552660871446598) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10403029131) (lf 3277079) (lf 135249326424076) (lf 10403029131)) (node (lf 11068532865974057410572) (lf 963870381587218467) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7181393999) (lf 8855419025868775440412) (lf 7181393999) (lf 7181393999)) (node (lf 136355549880488) (lf 9372026963314640552008) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 79724190736521) (lf 3522881) (lf 8781388851895389683734) (lf 79724190736521)) (node (lf 16443187381) (lf 8043537100045640073232) (lf 16443187381) (lf 16443187381)) (node (lf 16174948559) (lf 9150566932148176764958) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788374734) (lf 1157559253780561928) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10404224882845128286218) (lf 3211631) (lf 91270471270436) (lf 10404224882845128286218)) (node (lf 11585104751533025091610) (lf 7527046284777389129752) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798001593970114710) (lf 7379535393577343860780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 1157533966891794468) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270367) (lf 878301993096364056) (lf 115462009143366) (lf 270367)) (node (lf 1564849) (lf 6715326497336932417564) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 7600896326860307644468) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227967) (lf 1126029660020228204) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 112710479093899) (lf 3440925) (lf 6125012664882062114830) (lf 112710479093899)) (node (lf 91277957943850287122137102) (lf 1144024269602144328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 9150341752166807830558) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9372062994310682837068) (lf 1941613) (lf 1941613))) (node (node (lf 12080873624) (lf 3490121) (lf 7748524306153106620438) (lf 12080873624)) (node (lf 65424767508503) (lf 9371864802941729341456) (lf 65424767508503) (lf 65424767508503)) (node (lf 117661972979906) (lf 7600869298665473605672) (lf 117661972979906) (lf 117661972979906)) (node (lf 132507192074417) (lf 1157559254048997388) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 981871590655615114) (lf 3252619) (lf 945846087204765732) (lf 981871590655615114)) (node (lf 8389107765) (lf 7379508360984463310872) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 9371864818334892130348) (lf 16711885013) (lf 16711885013)) (node (lf 69827243499579) (lf 557089) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10773132750418740527108) (lf 878297595452440606) (lf 135255500439656) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 7527028272577902870556) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 8043744285419708792884) (lf 14967038159) (lf 14967038159)) (node (lf 1056895) (lf 82472499068936) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 22541129293829) (lf 3416479) (lf 137448081276936) (lf 22541129293829)) (node (lf 22542605918217) (lf 1144006672784883747) (lf 9224317901636362715206) (lf 22542605918217)) (node (lf 1646665) (lf 7379517370382741323804) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 7822320309438543102010) (lf 1826977) (lf 1826977))) (node (node (lf 9961593097067841052682) (lf 3408169) (lf 137448483930126) (lf 9961593097067841052682)) (node (lf 3288670225) (lf 1117012567442522202) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330831) (lf 7600896314765679738910) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104396091565) (lf 9298276025712291807322) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117658348617879) (lf 3424597) (lf 8781397861293667696666) (lf 117658348617879)) (node (lf 135801968320663) (lf 6715326495137909162008) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470487) (lf 9298059825442386935848) (lf 52232641470487) (lf 52232641470487)) (node (lf 136355885252788) (lf 82472029683734) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 8117414157133615939724) (lf 3506557) (lf 115459861659686) (lf 8117414157133615939724)) (node (lf 4228309023) (lf 7896107267041817853976) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 7527172397661583638574) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052309766652090) (lf 17248993398) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 109961364504713) (lf 3211535) (lf 7305649320498383061004) (lf 109961364504713)) (node (lf 128104447385737) (lf 954870335063883822) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874766045382) (lf 9371846795140289593372) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66528037642313) (lf 9371927876426256826426) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354318991) (lf 3506485) (lf 9003083042754686468110) (lf 927837191354318991)) (node (lf 1491124) (lf 8043465042451602014224) (lf 1491124) (lf 1491124)) (node (lf 5436465229) (lf 8855355976573503766558) (lf 5436465229) (lf 5436465229)) (node (lf 13503521126143666798638) (lf 1157507576733286408) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14563877001) (lf 3228003) (lf 8560181047596826542106) (lf 14563877001)) (node (lf 12416622761) (lf 7379454317788934766616) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 8855220876281263800364) (lf 122609976631447) (lf 122609976631447)) (node (lf 139654621749462) (lf 1157554856941944858) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 87421577519247) (lf 918841536031588368) (lf 9224263840848648126502) (lf 87421577519247)) (node (lf 516157) (lf 9150539907251877609496) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 9298086850338686091310) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527069) (lf 1157559257941311558) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 15944059559941) (lf 3408153) (lf 1044912086343778316) (lf 15944059559941)) (node (lf 103915460010125) (lf 918841538850160698) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486246157188972620) (lf 9298239962830412316700) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 1117024664621220008) (lf 9298086866831360507980) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114910844559503) (lf 3227973) (lf 10066886678) (lf 114910844559503)) (node (lf 1482917) (lf 8043555114444149587984) (lf 1482917) (lf 1482917)) (node (lf 14027432081) (lf 9372026940224896368670) (lf 14027432081) (lf 14027432081)) (node (lf 1144045712696787118) (lf 1157507577001721868) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10404369013426501148682) (lf 3375473) (lf 8781397866791225835556) (lf 10404369013426501148682)) (node (lf 12819325083) (lf 6862972505321892069400) (lf 12819325083) (lf 12819325083)) (node (lf 5973401625) (lf 7896044227642150830124) (lf 5973401625) (lf 5973401625)) (node (lf 136905775325369) (lf 1157560355171254308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319071) (lf 954870333587488792) (lf 134153707094086) (lf 1319071)) (node (lf 1548465) (lf 7600770212876601507868) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 7896107282434980642868) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711704186097745982) (lf 1126035157578367094) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 112711552868493) (lf 3408159) (lf 8560027918612425900046) (lf 112711552868493)) (node (lf 105015105872015) (lf 1135019264605519907) (lf 105015105872015) (lf 105015105872015)) (node (lf 129757137731789) (lf 7600833264370896437278) (lf 129757137731789) (lf 129757137731789)) (node (lf 59930564993069) (lf 9150666037728258162766) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14228553884) (lf 3244363) (lf 9076861016248450646038) (lf 14228553884)) (node (lf 11437260579666835849238) (lf 9298239956233342550032) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 51132995625029) (lf 7379517376979811090472) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445818464106941382832) (lf 1157516373229092878) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1286173) (lf 3408249) (lf 1125990074983940132) (lf 1286173)) (node (lf 12685107381) (lf 7379517368183718068248) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 8855364991469339918380) (lf 16711884953) (lf 16711884953)) (node (lf 13946306040904549089338) (lf 13288874054) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 11544101029) (lf 900827138461597726) (lf 135255768875116) (lf 11544101029)) (node (lf 1459212463857270853) (lf 6862963500321660567580) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 9372080995515052818484) (lf 14966972575) (lf 14966972575)) (node (lf 2105599) (lf 90169080578056) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 141839281766404) (lf 3187075) (lf 91268592222216) (lf 141839281766404)) (node (lf 10846928735012546469922) (lf 981891931754414110) (lf 135256305746036) (lf 10846928735012546469922)) (node (lf 47834058006599) (lf 9297933718055750565916) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 9371846809433940754486) (lf 761945) (lf 761945))) (node (node (lf 918828892453707914) (lf 3195173) (lf 91268994875406) (lf 918828892453707914)) (node (lf 1071961176731410598) (lf 963886874261880867) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1062970472298815628) (lf 7822203200455068467230) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13429788193594314408012) (lf 9298140914424935563348) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 47832447049751) (lf 3391821) (lf 738675005847797786) (lf 47832447049751)) (node (lf 16577405111) (lf 6420169582758764707864) (lf 16577405111) (lf 16577405111)) (node (lf 12544308438262711230532) (lf 7379535391378320605224) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528305913909) (lf 1157533965415399438) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020239958042) (lf 3539321) (lf 8707809048879858073636) (lf 10478164998020239958042)) (node (lf 12685058205) (lf 8043600154838469885976) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978075) (lf 9298239971626505338924) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067163835) (lf 15570108449) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 78074720927756) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 927848737165393964) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 7600896313666168111132) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 7600977394952135344186) (lf 1777873) (lf 1777873))) (node (node (lf 96216999387275) (lf 3375405) (lf 1098956382189158414) (lf 96216999387275)) (node (lf 11879702673) (lf 1135039060579942512) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 9150422816960100646942) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080994218401956012) (lf 9372081028500401651824) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 31337759301641) (lf 3391835) (lf 127553684439066) (lf 31337759301641)) (node (lf 8120639543) (lf 7822131139562495524888) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 8043708250025619996712) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 1071945232067444758) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870927) (lf 3441023) (lf 135251071254566) (lf 34636696870927)) (node (lf 12819325111) (lf 9371846792941266337816) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867162) (lf 8855337970971087274030) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 68727732019261) (lf 141301337702468) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1006739467) (lf 3440913) (lf 9395798028) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 900827139937992756) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044953874766045320) (lf 8855355975473992138780) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621357445551554600) (lf 9150503904843137646664) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 44531361898509) (lf 3506491) (lf 7305604289999667413014) (lf 44531361898509)) (node (lf 1387141674337476644) (lf 7600761199080276983824) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 7583965261) (lf 8855364983772758523934) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 1157533965012746248) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50029859676187) (lf 3211625) (lf 8781596019677272358938) (lf 50029859676187)) (node (lf 16711622809) (lf 8043537104443686584344) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 7600869300864496861228) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 1157516374705487908) (lf 2039929) (lf 2039929))) (node (node (lf 122606218043535) (lf 1143993478645309456) (lf 14093533252) (lf 122606218043535)) (node (lf 499761) (lf 9372026936926361485336) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 9150666020136072118318) (lf 14832853197) (lf 14832853197)) (node (lf 9445872510601273245884) (lf 1157555961688080488) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 81000833945388945089052676) (lf 3162395) (lf 5682272792713718054926) (lf 81000833945388945089052676)) (node (lf 1062952877965025420) (lf 1116994970222805027) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679437) (lf 6641584558137745408030) (lf 1679437) (lf 1679437)) (node (lf 8255299691) (lf 8855419052257054507084) (lf 8255299691) (lf 8255299691))) (node (node (lf 7674638256168252850316) (lf 3211591) (lf 130851950936086) (lf 7674638256168252850316)) (node (lf 12685058213) (lf 8043591143241168617488) (lf 12685058213) (lf 12685058213)) (node (lf 50033618231379) (lf 8043555127638289121320) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 17248124940) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 120407060603019) (lf 3506545) (lf 127554355527716) (lf 120407060603019)) (node (lf 1548349) (lf 7895990173451506008088) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 9150485875051465343020) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 1157540564095877158) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 319523) (lf 1143997876691820568) (lf 130855977467986) (lf 319523)) (node (lf 2105529) (lf 9150296715071022415900) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 8043699249423435006004) (lf 8523604047) (lf 8523604047)) (node (lf 140204578824383) (lf 5534662808028219293704) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 108860778528776) (lf 2483101701)) (node (lf 1324087980348203042) (lf 1144001175226703902) (lf 1071965570347876420) (lf 1324087980348203042)) (node (lf 179226167279687) (lf 7527055294175667142684) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056857) (lf 9371900852629469298742) (lf 1056857) (lf 1056857))) (node (node (lf 43432789811215) (lf 3326245) (lf 108861181181966) (lf 43432789811215)) (node (lf 1071961176664227982) (lf 1144030866671910996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731143) (lf 7379508364282998194206) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091627) (lf 9372081013107238862932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1252047979033067543) (lf 3162451) (lf 8707601877799440515098) (lf 1252047979033067543)) (node (lf 16577454263) (lf 7895909108658213191704) (lf 16577454263) (lf 16577454263)) (node (lf 14832804051) (lf 7896044225443127574568) (lf 14832804051) (lf 14832804051)) (node (lf 1675407238955171892) (lf 1157559254183215118) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12684861595) (lf 3244411) (lf 9076861023945032040484) (lf 12684861595)) (node (lf 16980091037) (lf 7379535382582227583000) (lf 16980091037) (lf 16980091037)) (node (lf 6107586587) (lf 7379508373079091216430) (lf 6107586587) (lf 6107586587)) (node (lf 140204578660539) (lf 17248911468) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 9740205152083657170948) (lf 3293449) (lf 6125012663782550487052) (lf 9740205152083657170948)) (node (lf 92919941079177) (lf 1135001672419213347) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 8855274910680699322396) (lf 128107132035271) (lf 128107132035271)) (node (lf 1712289) (lf 9371864826031473524794) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 3506477) (lf 8707754993589701623822) (lf 113811198713999)) (node (lf 16174686381) (lf 1144050653250650147) (lf 16174686381) (lf 16174686381)) (node (lf 1071978771065200838) (lf 7600959365160463040542) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 69826572574827) (lf 141302814277665) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330573028833030774792) (lf 3440993) (lf 135250265948186) (lf 10330573028833030774792)) (node (lf 3825541145) (lf 9150296712871999160344) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 9372026945722454507560) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537923153974) (lf 1125988427595989014) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52228882882575) (lf 136352529055779) (lf 1044926379994939430) (lf 52228882882575)) (node (lf 12819292335) (lf 7896134288639582126104) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 8043699246124900122670) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 141303619682372) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 122891) (lf 3162391) (lf 129751768203276) (lf 122891)) (node (lf 1417261) (lf 1116991671687872547) (lf 1417261) (lf 1417261)) (node (lf 7181393997) (lf 9371873816738053865500) (lf 7181393997) (lf 7181393997)) (node (lf 132506789159081) (lf 9371873840927309676616) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907429036952849072140) (lf 3440961) (lf 738672806824542230) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 7822131135164449013776) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965201) (lf 8043735266125826129950) (lf 7583965201) (lf 7583965201)) (node (lf 140203773485231) (lf 1071945231127920648) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 50029859659787) (lf 3244397) (lf 9003083049351756234778) (lf 50029859659787)) (node (lf 1414164371881811994) (lf 9371702677753190219800) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 9076798002144061571222) (lf 6863008545114027376684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 17248321572) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8191210140627843104910) (lf 878297595049787416) (lf 16375513156) (lf 8191210140627843104910)) (node (lf 96718788214909369626001440) (lf 6346391615862070296604) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 9372080992216517935150) (lf 16980353237) (lf 16980353237)) (node (lf 69827243663455) (lf 1157562558757945448) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 95117487743115) (lf 3326235) (lf 7305586271203111387150) (lf 95117487743115)) (node (lf 61026049777679) (lf 954873085252239432) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315497029) (lf 7527028273677414498334) (lf 7315497029) (lf 7315497029)) (node (lf 16846266603) (lf 9298239989218691383372) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295474329) (lf 3342663) (lf 1071939182068793366) (lf 14295474329)) (node (lf 1499191) (lf 8043618164838932889616) (lf 1499191) (lf 1499191)) (node (lf 185823505596499) (lf 8043564134837543878696) (lf 185823505596499) (lf 185823505596499)) (node (lf 132507192107217) (lf 1157552656979132428) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120409073901723) (lf 3277173) (lf 135250937036836) (lf 120409073901723)) (node (lf 8389107771) (lf 9297942723055982067736) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 8855355984270085161004) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 1157559255793827878) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10773132750418941878306) (lf 878304192388087836) (lf 129757942218856) (lf 10773132750418941878306)) (node (lf 9445588753034933305504) (lf 6420223628153316507676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 8043708256622689763380) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099197104318) (lf 8781289765007005958152) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 4630814725) (lf 3318163) (lf 130851011411976) (lf 4630814725)) (node (lf 12215189671) (lf 927848736896958504) (lf 1126030756914511940) (lf 12215189671)) (node (lf 113263121064130) (lf 7600869292068403839004) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827033) (lf 9372026953419035902006) (lf 1827033) (lf 1827033))) (node (node (lf 43433863536651) (lf 3260711) (lf 130851414065166) (lf 43433863536651)) (node (lf 3288703017) (lf 1144031961552699427) (lf 3288703017) (lf 3288703017)) (node (lf 7449731087) (lf 9371765731446508404766) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639725) (lf 9372081014206750490710) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782161559) (lf 3293523) (lf 7305658335394219212826) (lf 118209782161559)) (node (lf 105015642742935) (lf 6346391613663047041048) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854716114) (lf 7822320299542938452008) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664330421) (lf 10066599958) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861581) (lf 3416479) (lf 9224480012531250675748) (lf 12684861581)) (node (lf 4228341791) (lf 7527172385566955733016) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 8043618181331607306286) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052860663316666) (lf 16375513121) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 110512261177481) (lf 3293453) (lf 6125057699778824273932) (lf 110512261177481)) (node (lf 101716168335497) (lf 918841538044854318) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 7896107269240841109532) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 8855419042361449857082) (lf 1925315) (lf 1925315))) (node (node (lf 783713206245908618) (lf 3522863) (lf 9003074035555431710734) (lf 783713206245908618)) (node (lf 12550856885) (lf 5829855753602429288464) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092566125265038) (lf 9150485867354883948574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 137449759055994) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 101715094462601) (lf 3539297) (lf 1107970178647883802) (lf 101715094462601)) (node (lf 12416639145) (lf 6641584554839210524696) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415255) (lf 6862972516317008347180) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672183) (lf 17248239642) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550798358) (lf 878294295977984016) (lf 7748524314949199642662) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 9298086838244058185752) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 8043708253324154880046) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245805) (lf 1062958374515998790) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10403045515) (lf 3293463) (lf 137448349712396) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 1144014369366392867) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107553803) (lf 9150566931048665137180) (lf 6107553803) (lf 6107553803)) (node (lf 131957033337000) (lf 9372062992111659581512) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 97316511015053) (lf 3547567) (lf 9076536757075279380502) (lf 97316511015053)) (node (lf 12685058213) (lf 6862963493724590800912) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 9298140884738121613342) (lf 14027448465) (lf 14027448465)) (node (lf 1144046262788374702) (lf 1107974028146950152) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10404368998033204142090) (lf 3244399) (lf 747687702660694052) (lf 10404368998033204142090)) (node (lf 12685107355) (lf 7600833261072361553944) (lf 12685107355) (lf 12685107355)) (node (lf 1777753) (lf 7527109346167288709164) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 1157552658589745188) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270365) (lf 900827138058944536) (lf 127556637229126) (lf 270365)) (node (lf 1564833) (lf 6862900449926877265948) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 8043618184630142189620) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634747998) (lf 1157559260625666158) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 112711552835723) (lf 3473693) (lf 84671925010446) (lf 112711552835723)) (node (lf 97318524477583) (lf 963882483530252364) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114897932) (lf 6862963501421172195358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 9372081008709192351820) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14228357272) (lf 3539273) (lf 8781541974282720559126) (lf 14228357272)) (node (lf 34638307581975) (lf 8043708236831480463376) (lf 34638307581975) (lf 34638307581975)) (node (lf 119860996235458) (lf 7822230227550390878248) (lf 119860996235458) (lf 119860996235458)) (node (lf 132507057856689) (lf 1157560353560641548) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 981886983952629915) (lf 3277175) (lf 1044925280483311652) (lf 981886983952629915)) (node (lf 4094009373) (lf 7600869289869380583448) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 7822347323339725979692) (lf 14564368537) (lf 14564368537)) (node (lf 13946306041455445885018) (lf 1318980) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 99517413531813) (lf 878300893987373086) (lf 137454523727976) (lf 99517413531813)) (node (lf 42336097181701) (lf 7600815248872875294748) (lf 42336097181701) (lf 42336097181701)) (node (lf 17114587351) (lf 9298140896832749518900) (lf 17114587351) (lf 17114587351)) (node (lf 1056893) (lf 84671522357256) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 40133315338245) (lf 3449251) (lf 1044909887320522760) (lf 40133315338245)) (node (lf 57727112241189) (lf 1144021519011135528) (lf 9224471024023693590598) (lf 57727112241189)) (node (lf 44535120453701) (lf 8043600157037493141532) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 7896107285733515526202) (lf 1810649) (lf 1810649))) (node (node (lf 9961593105863934074890) (lf 3424553) (lf 891790796243107854) (lf 9961593105863934074890)) (node (lf 7583703081) (lf 1135026961187029027) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 7822257243650597011486) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057627309) (lf 9372063002007264231514) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117659959230615) (lf 3359063) (lf 9224119719063502241818) (lf 117659959230615)) (node (lf 9076653869361651826838) (lf 6862900447727854010392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 7600977385056530694184) (lf 65426781003847) (lf 65426781003847)) (node (lf 138554908508340) (lf 1044923634303172630) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1302559) (lf 3539325) (lf 127554489745446) (lf 1302559)) (node (lf 8523341879) (lf 8043681219631762702360) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066907) (lf 7600959373956556062766) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 16778215457) (lf 2072701) (lf 2072701)))) (node (node (node (lf 109962438246537) (lf 3244303) (lf 7748371178268217606156) (lf 109962438246537)) (node (lf 128104984289417) (lf 963877534318641198) (lf 128104984289417) (lf 128104984289417)) (node (lf 972891882211819656) (lf 7600977378459460927516) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642281) (lf 9298239979323086733370) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837191354310794) (lf 3359031) (lf 9224443971639603740686) (lf 927837191354310794)) (node (lf 1523892) (lf 5829873768000938803216) (lf 1523892) (lf 1523892)) (node (lf 5436465225) (lf 9298077834343338311710) (lf 5436465225) (lf 5436465225)) (node (lf 13503584176538449985582) (lf 9127075848) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 119309428007049) (lf 3260771) (lf 8707755000186771390490) (lf 119309428007049)) (node (lf 12416622745) (lf 7527028270378879615000) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 9297942734051098345516) (lf 135804116164807) (lf 135804116164807)) (node (lf 139654621749430) (lf 1157559254988521498) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 105014032031895) (lf 927848735286345744) (lf 8707809049979369701414) (lf 105014032031895)) (node (lf 516153) (lf 8043744270026546003992) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 9371873826633658515502) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527037) (lf 1157552661676752978) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 24740957921293) (lf 3424537) (lf 1098955282677530636) (lf 24740957921293)) (node (lf 130303739076749) (lf 927848738104918074) (lf 130303739076749) (lf 130303739076749)) (node (lf 1486237360290627594) (lf 9372026939125384740892) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1925227) (lf 9371873843126332932172) (lf 1925227) (lf 1925227))) (node (node (lf 97316510998665) (lf 3260741) (lf 108861718052886) (lf 97316510998665)) (node (lf 16443154597) (lf 9371720687753653223440) (lf 16443154597) (lf 16443154597)) (node (lf 16174948553) (lf 9372080983420424912926) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 738678858970333196) (lf 1974385) (lf 1974385))) (node (node (lf 87421711769739) (lf 3408241) (lf 9224119724561060380708) (lf 87421711769739)) (node (lf 16845889723) (lf 7379481339386699038744) (lf 16845889723) (lf 16845889723)) (node (lf 5973385289) (lf 8043618180232095678508) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360920) (lf 11140382753) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319069) (lf 963877532842246168) (lf 135253218738246) (lf 1319069)) (node (lf 1548449) (lf 7822131141761518780444) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 8043681235024925491252) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711701987074490430) (lf 6051162634893771505672) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 112711552966797) (lf 3473695) (lf 8781388847497343172622) (lf 112711552966797)) (node (lf 131404458746023) (lf 1144026468625399884) (lf 131404458746023) (lf 131404458746023)) (node (lf 120960239378572) (lf 8043555122140730982430) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727060930637) (lf 9298239990318203011150) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3260747) (lf 9003083047152732979222) (lf 1237015)) (node (lf 11437512784544570728486) (lf 9372026932528314974224) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327135158341) (lf 7822239234749645635624) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818463007429755056) (lf 9529729038) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 33537051025421) (lf 3424633) (lf 7748524313849688014884) (lf 33537051025421)) (node (lf 12685107373) (lf 7527091320773662916632) (lf 12685107373) (lf 12685107373)) (node (lf 9150562459341049888920) (lf 9371873825534146887724) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204713140459) (lf 17248600134) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 12080971941) (lf 918841536971112478) (lf 137454792163436) (lf 12080971941)) (node (lf 1459208065542299652) (lf 7379472334386467536924) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587295) (lf 8043618185729653817398) (lf 17114587295) (lf 17114587295)) (node (lf 2105597) (lf 738665110243147784) (lf 2105597) (lf 2105597)))))))
set_option maxRecDepth 524288 in
private def p40615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224e16e80f490ab07842bd814085e307840a04207840e05f407f8011001e0064178481383ba0eac0e442f19eee46648b082dd057a03f407a830305e11f7e93c889286a323f44894207840e007400d81a1131605f407f800d001e00641a8460ba46623ea28ec37b25610d46772905520720b7415e80fd01ea0c1c178c577028109b64ba883e840f007400d81a1131605f40a180ff0192032c0ed80c101160044006800f0002081c137826d0122215417883510a3a119422f866508ce170423b8089120a24244138821134221dc0c583c906da0dec3ec815d10d2202c428810905de0b0430591ff04be45c2305c35f0f121e3c5e58cdf03c20722178c00d000219ac954846506da23ec47f880b102621444c8810b02120bc430592b1104e1ddc4d087f50bc61f7a28ec01d0036262c0be81db01820044006800106a2119422f866508ce170423b8083120e2424004881d104224b443b818b07920db40ae88691016214408581090a320bbc73d851b8a3a146c3094351801a000447d88ff1016204c428886d06a121562c0858f0b262152950c2dd0579215600e801b1316007c00892b7081a23ac40988550216042428c82ef25414ade00891d1238a471c953c3f10a7e13e21a8c15d02120db41a8860b1346230a4c5c00305f64a9a17bc6710c71081e00e81a1000600044c582f7003a006c0d0820705f60bbc0088003092e164c10588971026215408585192543474c8e6852923a139ee27c91e723da47ac294c7e10e890bde0ed80c9003a006c0d082070006000417b85291317028c41f880f112a082a17bc2f7001a000c000820b1126202c434815d06da182c41388c30cd60d42294c01d0342000c000852906da4a8220ac3f1082914a600e81a100060004950800d03b6032400e801b040e182c41389a1123e230c17882f725620bec00183511cf6127424d820b1126225c40588131222262c42a877702161fd41e788cd103a21cc0c586070b7a14a273dc20705ee0bec00192b50eee39ec4c552b58fea179c3ef52a1a5420572959c7f50fbd182e43888cb0c154ac63fb85c3079e062c46692af932e21ca956c7fb0dd24a7e1e7896312ca2342305c60b253d4aae12f8200a55300040ae886d102623fc23252a782122154409889704194a964cb895ea54725d44c752a19cf621a294fc2f105ee0f3a94ec9a3123d24364d1890c929b26244a6529b85da080294cd26b041524ee49d86348a5313b4294460b8c16062a103c003040e042494bc897252b256442a52938ffe34fc6d9529184de3c0249ec20310061ffc3fe86230c360fac1ec893d0ce21e4c36a86d7050a02cc2d383f3001523b649488eca4b34964232480d901a001a947d25710d5205e0038815902e205240dc81b11354a3644d84112517206c47752899016239c208483d931a20f2943c541024549a62489268a50b079c40188010ca6195420e821b081a082c476892911314a0e33888030ffa1b52940c51f24ff104493ec4ef24f7239c93cc98d122149a63328db691fb25d447e493d8ffe1ff449e92690f2549de201880791b2201c402c805000d49d600b81f4a4e7198431a488f9036223a938d247121d48d6003923503e9083e0f3820e922f24a448b493f927e18d2937c63509da24fe49f926d92b22452934d2690c46186c2d3526b8c6a224c4c6893a841f09bc1075269927a494a933c21f0419499649f8634a4c726244424833931220ca930c665249d497e91c88fca4bb20043ff85110e31496e2319259800e23f492bc9751019495606a80530175384e40087ff05be1c6a6dbcdb708c934fe40187ff1c2634fa929c3f30c7124064948900a4a311bc231524f9b6e118a73dc80b1126082a6dbce7911f924f63ff87fd0cde36dc3cb8f8f0cbe39ec49e880f11fa160479b805108c649362378f78a49748dc47d524991f2491e4c488d89f7b20043fe853f0e79384e40187ff0d061a146e44d3f9a7e19fc69e4db78cde1e446db8f37248a384a73dc65f1cf5384e02887fd10021cfc10183d907d60a1c32f81e71f323e747ca8f8f0c6a24ec49e880b101e224c47e8e13248e3b9c239846308c23ef42478f7f247a3c6c17d820ca48f18dc9234e139006200410d86551f161b843a48e13040a371a923cf9503ce082c137922d1e01491640087ff24870b8438d5235910a262440252318c6e48b6029800a9cf7079c31a4db78cbe18dc15b8db71e6e080c1f383d901fe0c7c17787fd10021cf428c8e7b0a7e3e142c792309cf7079c4018801246a205c44c820d043619540ff922c9b6f0adc32f863703ce36dc78d8fd709f248f428c8f951efe39ec31a8411248324ec91bc98d11cd3f5e79b8fbd8b1e3e1273dc48f1efd39e64078dc1927a18d26dbc7ff10021c6c10183d907d60a1c316861b246e12bc73c8dc11b6e3ef42478fd69cf3186c31684af1f2a200c3fe8f7f091e39ec35a8e78a47f1cf418a854ca46f3cdc32f863704060f9c1ec9237063e48c491ec6370a8213e291dc6830d0a3a62918c05103ce18d449e893f101e204c47e891508ca48c424485190835370640087ff1b8148e64ba893ca46f0c5478d4dc19b82370c3828d92a46b3dfc4768411091e3e52919c98d112548c62778f84a45f079c7b1522d9f16087c7a7522b83ce083a914c3eb07ce084412252278c5a18a4912c4130879) (ReplayFast.packedGroup 6 0x4c4a0e4c1db0196032400e801b0342081c0e4808b01fe050c1e992c107762c54405c33d0a0b0cdc15e43c987264b921ddc3db0642050c008800f00020cfc1a18339068e2f346348c6718ea03bc63887070ac20be41b8836918c60554282886918de202c2dc885125c6042a17cc7f9059e22e440e88cd12fa0f3c17c875283930eec97783d907aa0f440d0801b0032003c006801103b6032c064801d003e050c1038c7903922c0c0ef8b21162a03cc59388a7162e4bcc591890b06f20f2459885d70339242e2dc9303165a137c32786ff0cea242a1e4d2f30032003c00680110036007c0ed80cb019200740a181a1040e31e40e48b03162a4bbc1dd88a7033203cc5938b230b722c5c07f800107920dac1bc8b1f02aa2cc41d683a910d22ccc58c880b01222144592810b0bc64c4c59585ef0f1216a2979c1a100360064007800d0022076c06580c9003a007c0a1820718f2072458192ef07a2077c4e59300914f06844e581f7260e40ea282c1df0baa01fc0ce43bb8032003c006801103b6032c064801d0036007c0a181a1040e31e40e48b2101fe4bbc58d93051632024459283d907aa0f4458181df162a0eec58b83710a0a2cb445392f3033a17442ea8b2726062c8a282c64f040209321ddd2ef07a2068400d8019001e003400881db0196032400e801f0286081c63c81c91606077c9848b27077606742d785cb0baa175c5958b2316624c2c3fb8709261a1dc43d88999103e24742c785048777068400d81c90032003c006801103b6032c064801d003e050c1038c7926122c9c59080ff25de4c1458c8091164a134c1ec8b0303be00040cc807f164616e4985930d06924c3c59983bb0fea0bbc0848851101621a40ab85df26262ca42b685f50c614c4e2ac84e70c261404988c92d1237265c48d530f89a60f641c883b30bf62c7431892e50af21fe4597530d8722000458f8155074e0eb44348b1d1666202c19187f510a20f3c08588d30ab2178c499c8231266184a982c3a9260a2c7a985c5b925de0e440e48019001e003400881db0196032400e801b003e050c0d0820718f203fc00083c906d22c7c0aa83a7075a0ea44348b1d16662c64405809110a2042c2ac85e30e56184c495882713424acc3ed86670b264aa2984d2ef07a2068400d8019001e003400881db0196032400e801f0286081c63c81c91606077c4e585d1033a4c1e039800aa60b0e441d783b7163a2ccc97ec7f525c94bbe0d0801b0032003c006801103b6032c064801d003e050c1038c7903922c0c977838703be2c544e580f3164e4bec58b88ab07de0acc59692fd26062c8c980c5d526020672981c5b90d06242a980c07500154bfe30b84b0a5fb006400d801f01fe007458a8b03070e077c1f782a516320acc596800f0022272c07992fb162e2c9c000836b06f22c7c0aa8b3110d2175c40588510216146417082dd0f8e1f0c27a866f0f121e0c5958b3309ce1ad436b918891571ffc400880316622cbc59685bb06f21c0c2b086810a0e095c48e898111554bee1c382ab03ee3d42977c1a100360064007800d0022076c06580c9003a007c0a1820718f2072458192ef0716065c100903a9217095c23b88af126a242a977c1db0192006c0d082070032003c00680110196007400f814318f2072458d92ef1606077c5908b1501fe0fbc15582b3054a2c5c5968b1906e21fec0488b25114e4bcc0ce85af0ba217542eb8b2716462cc4384868504ae1ed4456896513354bce0ef819925e5229e3fd8371001a003c00085d90bde17ec2fa8b2b16662ca41d186b525f60424428880b10d205543ba82530fba4bd445352fb86461cac97cc3cf25664bde46592f593462682979c4d30c624bc62b980faa5df003c00087f30ffa1ffc4008b3316622cbc1ba8705065a0b3c45c881d119a0f3c1cc839f02aa0424975c869257b26344284cb98fe61ff43ff880116662cc459783a3195b0dd41968b0d8e0a4b9a0e4c019001e003400881db0196032400e801b003e050c0d0820718f203fc04581dd0392072c1d883b507724af41c885f90bfa32b465c87f525ca2c3497692eb166a02445a052ed96be02445cc52eb87aa006c007801905ba0934328874322de4ba6393872b1781462e2c7918aa5cb0da419183cf25ca0b1a65ccb7101222ee2656cb5b01222e02586cb5901222dda583cb0701222c3263cc0ff0116078417885570c2e187c31485770af615f42b881cb18da32cc6588cb717b21fe40768c8f0e0e0cb497092e30b7216ec6568cb9071e0fbc0ce839100fe31e41b892e7859e0f3c972c8b9132e2332971c7f90a0e246c40e892d12fa184c2928752a5c30aac63c8371059e22ec40f88ab04a54b7e2bc87649ea70574489886b92ea21aa7a8cf531ea20fba96ec17d01e94b6e1af92d986160b0296bc1f720754b563288766a5a72cc43828b2ea5a319bc3534ee185560e140fb8ee11dbe0fba967c2ab070a07dc13152cd83c20bc431483eea597062c16788752593260445d52c7867a03d2962c6970c714b0e1c282ab07dd4b060ee81c8a57f19bc31c52bd87ae022c0e583ab076a185c2fe82f1172202445ae52bb90f20f3c41188d2a5732d3442a8d1c9ec33d847b183eea56f0ce407a527987e2002a171c2e31cf708b40ff490581ea241407e4b199906215458c498b85ba0afa482c57705e1)) (q (ReplayFast.packedGroup 6 0x94e0c283e307a60c8410381c90036007406481db01160034129839b162a2c1404681ad011e2cd45a08c6510a20dcc59b83351879319626983e707c61fd43fc87fb169e2d2c5a486d317df192c37e439b8642022c19f8339068e0e6c1f183d318790e6e0ed839b011a06b46758bef06a633c21cdcbcd18ce31d46348c6506e61fe41cd8850983b06b41a9c3730ff22142129c18506864b1a0c2c207039203fc00f801b003a032c0ed800d0032094c0c28b3d18da2fcc17881af0aae15dc2be8d171a3616f43fc8c1c830b094c10381c901fe006c00e80cb03b60044006800f0032215458a808d011e2cd40c28b4085cf0ea41f7418589a603fc42a8b0506a603d407b8d0f167e17040c288771042242423b867520760b9c0fe82a304cd2cee16e81fe86a703fc42a8b3b00aa0d4c07b4caf8bea104c2584b3b81fe215407a892585ba441a1a9c57309a649e421f4253840e072400f801b0192076c045800d001e094c6578b3b164202340d681af011e2d7c5cc8b0b13ae03d4641892507a20f641db83a9075e0d4a492c9251dc22d4a641c0550015318e2f786309677094c65782071676006400680110036007c07f8c6300aa003c81d82dd1905318e045817302ea0ea46318b639a022d8a59dcc83195e0044006800f167534362f686308dff200c26f86fe967703046868b3a9aab3ba477583ee9a63186c30e83ee9a1f173423f4c638bde318a686cb57055607dc1c28f509a0f17bc26983d907ae171c31884b5096210cc13f824a9a07200c37f4d018122023c58c4cff89b249e42f784b098770edc1d483af18752d8e592808d16c533ee46683ce995f072400891209907094c07a4b5b8dc21af25a6c107170124961528377030621c44398827103a268446682850516084435686d316fa2e9c3fa92b305ea0f3a28dcb1d011a2d6a129c207039203fc00f808b00220034007801905e2185c31385770af615c41298b4d0a36320c492451b81fa146c1d4817300aa2cea5a6d10705ba03f2129c01901fe0bc42bb862903c2081c0e4801f01820044006800f04a603f49618b571699320e1f884b0969b0044006800f16770b7481d425385e215ec2bb80c101162cec07e82530a352cee17885710af615dc31486270c2e078407e92c3206602040048925883212c228dc51b0122023c641451b995e02346cf4253854a4b341739106840f072407f801f0036007406480cb03b6022c008800d001e00640ee820704a60c841e992c103a217642f985f90bfe146c0b0815f124a2d3c5a38b4516761fd41cc8775169a0cec19a8b4b166e1c941b48cf98fb631be97b83ce969b2d3c3fa8b4517fe2d0c59c83c901e62cda492c1db067a0cdc61d800b0c32185c1f8843e8a3703fc04581dd07a607442ff85f90be618542ec83e707b6076c9638b05169e2d1c5a287f50b6e2ffc0c28b4310e221cc413881d124a24b4309851b0ab616545a587690eda31bc5a6425384a60ec41d582c099ef07dc1264c6389a649e425848c3831a41821a9cb0b174e2e3c5be87f506da060c4388873104e207446188cd079e0c9c5d183530ed21dd43b78b9f174a1c4c2e487c29877318c5d34253840e077407f801f0036007406581db0116004400c92c103a2185c30c861b0be617e42fe85ff04a6057c0b082bf18762d3c5a38b450fea2ffc0798b4298770e1c1f780ff054a4bb41608c3b0e7a0c7c11a800b07e21112638c6730c71094e07f808b03ba07442ff85f90be6186c30a85d9040e072400d801d0196076c008800d18e2094c5828b4f168e2d143fa85b717fe06145a1887110e6209c40e8925125a184c28d855b0b2a2d2c3b487750eda1c5459d8b4d06fa1f0a129c00f001a032400d80ff0392081c638808b258207740e8861b0bfa004496181db04a603049618b5707de0b9c81d4b5780aa0202583c6510e8a1d92129c2a5160e2d5c1bb818310ee2084456825296af2d440488b569877194422283f118752f263fa87f9179133d6412893698e3081c07a4c6f8e221f0a631c7f5058d30ee328841b08890b1e5be8b7507922e3a103c1dd039203fc00f801d0192032c0ed808b002200340078019040e0c841e983e3067e0d0c19c8347258207442f985f90bfa17fc61d82c702c203bc6318c6f0792340c6808bff19fd31be6878d1117fe3432631ccfb19ee2ffc67c42c7803a0724045800d001e0b1c61ec217050930ee3fa87f91a6130de40f897e983b0614280c61310e6265c49642c783b6140460e8373030621d440f88bb058d30765fb809117dd1406675809119e9081e0ee80ff05e2155c30b861f0c5215dc2bd857d0ae2072c0e8839107560ec41da83b90a02058c0768c1d186e081c3fa87f91cad081e61d85b1040e37749728e029877377c9728e04986f39446ed8e010ff24b9260ece230ff2387470f8e2117ff16c41034501872214046838d1b19fa2fcc1b687f9064e214695d81828a0303f41c88501183a30f461b8c3b18461ca43fa832710a207dc5ff836b079e094c466890b932e22a2428c74322f514061ea8851030621cc43a8877103a207c410892d123a22b445381f7121616f428082531aca359c3fc851a9217094c6b148a78432090a428c3d507a20f141b6837b06ee387470f8e231c4a35542de92e303ee1c0412192db0f850eee2d785cb0ba22cac59382078bb6) (q (ReplayFast.packedGroup 6 0x76c1738387064606b40d783670aae185c30f86290ada15e42b983bb054a0fbc1db83a9075e1d0c428880f13be2e145e18b9325d22d341a98bbe901f0edc1d787431792041c40789d5171a2e243928352877702340ed89cf16ce2db45b287f917fe0f245b44367811e06bc0d680ff03b6022c1b383bb0fe61ffc40080f311862d845da8bb7175a0e6e2b0839a91872dac40087fd0e86230c5c28bc325d2319a461c8010ffa041c5c68b890e4a318c89b48519706041c5dd43bb854a0e1c0ef80ff07de0edc1d483af07762f244288b6117722e445c08bb50e4e0c9c0798bad0ac22d345d885cb0bda18c426c84df17522ecc2dc8613125624b44978827103a207c4d0890712fe4acc634847690a30e1c0ef82a507de0edc07f83a9075e0eec5e48b0d09a60be4079880f170a2f045e18b9317762efc2b092e91699203e0838b8317fe2e1a1ddc65125aa1c5458387650e021c4c5b08723176e2ee45c88bad0fee21421b3c1af011a03fc0ed808b16c6203c5b380f316ca15641b387f30ffe20045b78b6d07371c0c2dd86132622141a1b3c4d305f22da45ff87f70ff22dbc5b6871325a90c8e1c381df03b6022c4e583bb054a2dac58e83230c2e187c314856d0af215cc1f78b29165e2c9c1db87f90e522ffc3a18b2b06a7230c1a9432396d62c744e88b2516c22ca41cd8b2f0e520d9c1918b2893a32dac58e82a513a21fcc3fe87ff1002200c5998b31165e2cb42f3839f064e1c9c35992b31342209c465895d079e1ba41bc863b19ee2c5a4e8cb6b163a0a941c381df07de0e441db83a916662c7c2f38b0516462cbc39380f3164e15844e88b4d1656172c6864b4d8fea16c43ba851b8c26146c3ed4b238fea194496a87150eca1c043898b270e462cc4428c36f0ede16ec4284b05870e077c15283ef076e2ccc5b58b1d16521cac5838b0493a3179c3fa84d909be2c8c59685b90d6622ae30992b30a374bd449543bb9396076c0458b630776185c30f856d0af215cc5948b2f164e1fe45ff8b2b0793002c0b383528777134c4078b2907762cbc3fc80f3164e2ffc59582f907b222ac97d8b168777134c40092d50e2a0be43898b2716562cc43fb8bfe86cf1ff43a18c6686472cbc3fc84d305f22cac5ff80f3164d0be60ef8b8a85cf0064007800d0022032c064801d0036007c103818504a607240ed808b077606b40d7808f0a3627442ab86290ada15e42b98b73161a2dac15281df169a2e145e08bbb06461fe438383c905f22e4c1b382e6969b0a940ef810717122e0c3fc832d16f21c1c5ff83ef25c62e1c2dc8d0716fd2c365d78b6b1699274615280ff13a22c342698b5916c22dac5bd4b618bea104c5b083f30a992dee0ef8b7b170a2f043fc83c917260e041d483ef0ffa1d0c5e1872718cd2dee0838b8916f22dec3fe8b8d0e861c94633cf4118c7063477b4b7b83be0fbc1db83a9171a2dec3928c67170e2e2e2e58c6296f30cb43fc8367071e0f3c5c588cd0e0a2dde40e8b1991720b3a586c2a503be2dac5c0832316ee2c645da87f907922e441c083ef0ffe2c345db4b77876e0ea45dc92fd172127464e88b7716c22dce5bc810716e62dae1d78c7896c3134c2fa8413096e2d76368863896b30a94400865116322fcc3b283b7075e1d1228dc08d01fe076c0458b6316b2134c28d85570c3e15b42bc857316ce2db45b287f9065a1c1c5ff92e316d216e45b08b5188fe01d467f451b89a602340d781ad03b6022c1cd8b6d0ff20cb44078b67020e146c5ae8b510ffe2dbc586c37516192d460ef8b510c612d762e585d116d22ffc5b24b518ab60cb43fc85ef0bf62da45b8872518ce2d7461e82ab05662d445b58371079e232c46688cf104e207440f89a1115225fc959825718d31b843aa4c67865a1fe4633480f89a632ba1cdc4d307350eee00c800f001a004406580c9003a006c00f8207030a094c0e481db01162c6c1dd826b054a4c1463c8b1d101e2c64597480f830a077c103801b0192076c00780010ff20cb41e48c69163e028c1c0883f07de203c3ff88531662042c1ba87050ab60be263cc2a518eb08441424c69865a1fe40ef83c9163e0e041f787fd0ffe200c5998b31165a0e7c39383750d66307663792b49633077c400865107de0934585c38b04010eee07f81db16c60eec58c48518fb61ec44d089a313250eee97881df163632e44288b2f0ff2134c5f98b29161630741dd8630983b0cb43fc85d90bde17ec5958b330e4a0e8c60e8c3d163e319e1b4877519f130f60ef8381074e0fba60ec3a3065a1fe415582b3162e2cb41b886b525f12fce2698413087d2c2e58d81df1972214459787f9065a134c594855b16162c9c38392e317fe16bc6318b2a96172cbc58e8b290e52134c0ef85d10c6217ec582c743118644da428c4d30af20e6e328844684a703fc0ed82f110aa03b407785570c2e187c313857d0ae2094c046839b054a0afc1c083a925990e6e0ed8da11b4628d46c78da90e0e0cb43fc92e317fe16e46d28d9d06a6063423f435389ea169a129c0ff05e215c42be80ef01da21540be8cb3196231e46478cb70e0e063c19687f925c22ffc9668cb5072205a464c836925cd061610381c9003e006c00e80c903b600340c2832104a60e6c59e8c6d17e60cfc1a381ad19e60d4c68d439b86420cf41a1834516ea2c845858c1d1745) (ReplayFast.packedGroup 6 0x188c7e286810cfe354c705848700b601f403f8ae918421b94199832d171a2d0e0788dd094b31ff470786230c5a22b43fe87ff1c36200c70b84931c0e296423e8e0a967b200c400865294b319fc1fa8faa89271ff459e8e0b0926006431683ed07d629640758b4515d1296624980190c5218b421f8a590ffa200c70b87ff1c362cf4705867f09260064456862d07da0fac02a8053003e3cf40748f0b192e2ba40d0808f1e4a38342098122967b22b459cc62d0c4611f252cc7fd14b2002a372c7ff0ffa386c1bd85c31006385c26782a103b6200470c87f307da1d5c4be897f103a207c4398847125e06240678613028606a4045801f192d14964568a5907d60f8459b8266892718b431486e50c76111c3fe88031c2e200470c86e50c7e341431d88ad0ffe386c3f98b3d167200e401b8b8d15d207642b484cf1686382c2df867f168a016c06988471092212c40f88211046217c4988967025a184c37384931c1a489c70887430a4a3f4a5a2c7fd1006385c3ff8e1b0cfe22b41f583e11de2018c1338d5296871ff44018e1710023864372863f1a0a00dc5748039171a2ce459e88ad0c5a188c24187fd1006385c26788011c3215a40ec805b164b034c423881f10be04ba0d8c0ff0ffe1ff470d87f30c360fb41ec85c306f6184c0c483cf0362050c0e68c968dcb22b43fe88031c2e1ffc70d862d0c461b94340867f1aa6382c243805b00fa01fc5748c2103b60a842e1837b164a211440e887303152cde03b800a964b016c03e8ae903b62cda372c8ad0ffa200470c88031c2e1ffc70d87f31d9a3f1421b8b3d0dca258440f897f16722c9470787030ac21d5a592c7fd100238644568ecd16723f1421b88031c2e2cf43728961103e227c7d58fb9083a13ec592855b0ad22e3401c8d050452005c2078b4188022cfe92388e496730cc41998d0500722e32592c8ad1d9a3f1421b87fd1006385c59e86e512c2207c4bf885f1d62200470c87ff1c361fcc3ab87550e0a2ce46e8812d16491b9645687fd1006385c3f9862d0c46186c37586e5098e130426786ad1c163834574848701aa12da59ec29f0542341401b8ae8967303fc39188ad0ffa18a430d8fc5086e3ee42a985271c212cde26780d2966b0a8426786ea96670dd43da4b2d86f6170c3ab87b512fa2ca64cb8994964b03c45c64b238c5a0fb41f5807d01d52c8638185610b761d5c281891b12f92c7640088030ca92c5e4468b1592522382586c82510c922b63fe88ad14b218e24e6c81d11720b2a456c6750ffa200470c87ff1c361fcc4e681e9115a3744100870506ea0cb434c82cf1c1622ec2df881f13321ed2456c9cd1c2622b43fe88011c32200c70b87ff1c3618b47cc87031c1e343c35581f71a0a1954583c63f1f152c1632989d58c7a3e2a4e8c7051f31273633783e107b20b041b289070ffa296464148ad80b619d43fe88011c32200c70b87ff1c3607a412f8d5304020a6c1bc8257115a208443b8f990e06383c07880f3171a30840ec89a18b86062a492c01707fe236631a88d9122b262449c49078ffe200c316862307d60f84131847f0d55230e1b182c09137013c230485180ae05ea414c8030ffe19b4351480f800e24544ac881090170d8c0b9441b931220a21e4c89b2516103a1ddc54104a50e6e02b800a86cf1ff42fd863086a7172c0b3819c864319343b342f9855607dc12142e785ce0dbc1b58c0685cf2ff41bc8c3284a70fc420d420789b210fa0e4c5010315061630d84b0803f0f6430d81ce803b007c00d801d0196076c04580110032081c0c281c906420f9c129880b162a2cf4046808f166a2d0463284d305ce2d0c17c85570c3e15b42bc8b451696041c5ff8b39168e0cd459b870725c616e45a88b3e85cf134c1f381df0ba215cc31885f5168a041c59c83e307a60c0c14242c782ca002a129c33903f30cfc15e41c9830a081c0e480ff003e006c00e80c90196076c0458011001a003c00c8253058e2c5459e808d035a06bc0478b35168207e417387f30ffe200495c8b4b01e60e6c5a142e7939a0b9c0798b4305f2185c30f856d168a2ffc1e48b4683f303fc59b81f90fe61ffc40092b9195a2d2a0fccb3d09a6273417381f905f2185c191cb5d09690be65a184d305f22fcc5a38bff168907e659e857303f10b9e3fc8b4b09a61fd43fd8b4f16921b4c1548bee83f32cf426981df0ba218c42fa8b45020e2ce41d782e707de0a8c0fc9107031a40ea173c38b03f2063c88342c783be03fc0ed808b05e2215407680ef0aae185c31386290afa15c46368cf31a2e346c68c808d011e1c1c196810719da34549718cfd0b760ebc68e838f07de12d436982790e7a0c7a129c18503be081c0e4801f0036007406480cb03b6022c008800d001e006412982e713ae2c8404681ad035e023c5af8b99054a0b1c1c3835307de0c8c1db83a9075e155c5d38b8f16fa041c5ce856b0ade2e6c5d18727169a2e7c492816700150d4e3f987ff10022e945d180f307362e6a191c387054a077c1f783a9075e2df40838b9d0bea2e3c0ef80f3173624940c8863109aa13445d08b9706462d4c0c692d686470dac98142c7854a077c5ba8c3b058e0fbc3f987ff10022e946568ba2858f30ec1528381071e2e943fb8c75058d0b9e00c800f001a004406580c9003a006c00f8207030a094c0ef81c901fe)))) (q (q (ReplayFast.packedGroup 6 0x1b960d08f088cbb01e432e89610dc919764b087fd0ffe39dc4018e71081335d43408f8e86f3102414dd2410c6901e640087fd1cea200c73880791a4618fc7c588011006195403cc65d00b607a43fe88011cea1ffc73b88031ce21fcc03c8e4b0aca132c31e82571aea07dc6f4870506ea0cb43ab8b7712f9095e14d868106f2095c37592a5115101e632e805b03d21ff43ff8e77100639c403c8019006e2bd40ed82a1099e034c422881d115226846f481f71aea1a041bc825693431ff403c8039175600dc57a88011cea1ffc73b8705168501e632e87fd100239d43ff8e7700f21c143818de91cc607dc079862d07da0fac044808700a603a203cc65d00b607a440087fd1cea1ffc73b862d07da0fac4d08af501d2014c03c8c4b010e170c1bd81f71bd20cb4583c1d7259501e632e89610ffa1ffc73b88031ce201e458349a192c21ff43ff8e77100639c44d081f71aea1a041768fd09343200c3fe8e71099e0a840ed865d00b607a44008e750ffe39dc3f98de906ea0cb45a18bab059e22e445d881d103e21144668875019e0f3c5a289a118952d1604588010ffe1ff41f6818d01de007c3908cc1034e3cfa5a1c8010ffa39d42b4832d0ffe39dc1ba88031ce2133c15081db0cba016c0f487f30c360fb41ec82cf11722074422885d119a033c09583cf011603fc0d681d1198119764b083eb07c2099c32e4b198ad204ba32ec65d0ffa200c73889610ffe39dc583cd750d024a6c7e8465d8ffa200473a88031ce22c1c31e8e4b0c7e348c58c8af512c21ffc73b87050e0637a473181f71aea19745a24b198c5a0fb41f5803701d52c1e4b088010ffa39d43ff8e77100639c45838de916862d1c0fb8b191aea312c3408fd101e61c0c7314b4792c20fac1f0826703f92d0e3fe8b0705da37a258cc7fd160e37a458c89610ffe39dc4018e710c5a0fb41f581f7047a35d4075865d15e92c8e401880104621952583c96110021ff473a87ff1cee1c145838e131fa12c1e3fe87ff1cee25844018e7107d60f845834b1987c225841f587fd100639c43ff8e771f8a2c1e34082671ae92ba649c863493a318d492f846092c320043fe8e75100639c43ff86ab12c227449678655160e348a4e8c7ff0ffa200473a8e771bd22d0c4e848ad915a1aaa4b0c8030ffa200473a8e7100b6258400c8ae916462c646f4832d16863f24759863d0c7e392c691803700722bd45d582a1099e15a45924b4390021ffc38d4b1980b61ffc401896100322ba433a87fd10022d0c351866f0e322c645a2c0f318952d0e02d87ff10061aac4b0801915d22c8c3fe8a7f100239d473b8e7107da3f24759863d0c7e392c69180370072002c57a8bab00aa014c03982a10666007c79f8f0f189614740d38cc095d320043fe8e750ffe39dc38287031bd2398c07980f118962eac0eb85c306f6062c2b48333025e2966439899710b9258640087fd1cea1ffc73b89610e0a2ba46f449618ffe200c355825f10021ff473a8e7107d60f9c591824d1a4618fc7e486a30cde1c6c7e7896100aa2962591c7ff10061aac02d86750ffa39c43f9862d0c360fac1ec863b0d4620a43378b19189601e457a81db0542133c37589671046212c067808b051612d46da80911cbd2c663fe87ff1cee1fcc311861b07c20f640eb85c306f61ed44ce882310f206240a183650b5238bc0a58e6a92c31ffc40186ab0cea20043fe8e751cee39c43f98331053e18fc4b080791896170c1bd8b2d0f6a18344cd86eb12ff20844b1496190021ff473a88031ce218fc14f83310cea1fcc57a8083099e1bac4b0881f12fe1d5c2b080f31cc52ba63fe87ff1cee200473a87031cc603cc625837b0cea170c3f981d700b6062c43c8823133a1ecc53f8c8314b31da43fe87ff1cee188c30d83e107b20d942d48e2f0ee239aa456c3eb07c2098a372c3eb07c2099232ec17d049e1a0402f80891de1149640188010caa00e432944939d8e3b142118eca8363200c40087ff0ffa1fcc70d8e171c32124c70384cb0aca18f43728b8d03b20ccc2928d5305361a043758961103e217c09781b100b61ff43728b8d0926381c31683ed07d6006401180eb15d106c63fe88031c2e124c70384cb1002386431e87ff1c3614946a986810fe60a6c3758963104224c44688961103e217c4af881d10e62d144568fd10e0a37443728b8d0666076452c856501e604ac0d88c208a4b1ff44018e17100238642498e070c7a22b43ff8e1b07d60f8458c87051ba21494705867f1f8a0994401880103ee1972292c7fd0a492c663fe86e5171a2d144018e17115a1ffc70d862d0c463f4433f8e0b16322d1c2434b198ffa1b945c684931c0e00640118b2315d11b9652c87fd1006385c4008e190926381c31e8565115a1ffc70d87f307d60f845a48b4301e203bc6e88c2106ea0cb43ab86e512fa09a440e81e916312d0e52c87fd100238643ff8b431c352d265a28a590ffa200c70b88011c3222b43ff8e1b1aa61a047e88b438e0a2d0a5a2c8031002124c3298b44968f016c3fe88031c2e200470c84931c0e18f42b284cb0fe60ccc3ab897f103e1b940ec8847184201e457482a101a51b9602d87fd1006385c4008e190926381c31e85650ffe386c3f98b2d0dca19fc574807d1c152d163808a590ffa200c70b88011c32124c703863d0aca22b43ff8e1b0c5a) (q (ReplayFast.packedGroup 6 0x3a940648e930ab6031446687ff1d4e0dec0eb87f3079e2e0c3a987290362044c66e8397056e3902062c8030ffa0f2c14e82991a5e36243fe880110063a943f98b83026203143ab40c98ffa200c03c8dfb12fa23343ff8ea706f6075c00f88011d4a1fcc31683ed07d6045408b8cdd03620c9c1ce83cf170604c407880eb1d1a2bfc2b0829d05321d5c6978d89018b18ec5b94079919a21f442e87ff0ffa200c753837b03ae007c4008ea50fe618b41f683eb0e0a0cb40d98bc700f2180c2ad85651d2639545c08115022e33740d8839d079e06ec04580e715fe032440187fd0c520f9c1e0829d018a34bc0dd803919ba045417840c98ffa200c4008ea500f2159472a855b1d26180c42e81b3178e0cb4466887d0ffe3a9c1bd81d7003e1fcc76e8115022e33740d8839d079e06ec14e80c91a5e00e475c40798ffa20044018ea5065a1ffc75387050fe625f43ab885d03662f1c14b87ff0ffa200c75388011d4a1c1403c8b81a48a3caa03cc7fd1006007c31683ed07d604c40758aff00c22db403c4b218c52111a14bc63b0ffa20044018ea5065a1ffc753870506f6170c00f83eb07ce3b74583813103d23ae412682231a5d06ce19681d70ad204aa00fc7ff0ffa200c75388011d4a016c0d98bc703b215a4199801f052e2e32413c1d90b862d1a14bc7fd10062aac00587ff0ffa200c75388011d4a209c6fd870500e601d46c486ab0cba491414b401f90061ff40d98bc7171e33740818e9301fe1ffc75388011d4a209c6fd8705003e2aac314861b113a153c00592dd18be01cc03a8d890d56497414b865c913b20043fe83130e7d209e41387fd1002200c75281b3178e0ccc2b481d900b61ffc7538aab05ba2e5c0058053113a04bc42e885f103a207c4398847168e317c039806d00ea362457f865d05321324069489d90061ff431683ed07d60f9c00c824d01d234bc0108afe904f1ff440088031d4a06cc5e38333155618ec170800b00aa22744138e8c913b1ffc3fe88031d4e200475287f30c46186c3818b211e7e13942c785a71d35209e4008803003e194c42688270ffa18b41f583ed15560b84005805301d22bfc5cb8b8f19ba3a940d98bc7066615a40ec805b0ffe3a9c3f986290c4603cc28b8c5f06f62d1c439881d10ba04ac0818e93082613c47408e9b09862e02413c7fd100618b41f583ed15560b84005805301d22bfc5cb8b8f19ba200475281b3178e15a40ec805b0ffe3a9c3f9861b104e12c474085e9011e184c787892d0e06207444e8e8c97332184450c96511412d7e0ec8b5e972f1ffc3fe88031d4e170c2dd8c5f01e63a325c9c3cf025a233c5c8c98110bd2e3e5a987fd10062aac0054b8d98be170c5a38a5902552e2e46783ce96a70fb40298b52803f1ff44018aab0016200c3ff87fd07da0fac1ec805300aa2e2c142801f1b9633740468aff00e201bc32e86ab168a3e3a5c5c7ff0ffa200c75386230c360f841ec805300aa3bf449e83650b523c545c4ce410ee23a6a0c2c8030ffa18b40c286da964b07645924b8790be26044234b859d1a03cc6fd489d81e621cc5a38c5e904f1ff4401862d07d60fb40748aff0c36130c2588e80836706cc40187fd1556002c0298055113a317c5c19245104d2e0e3ff87fd10063a9c4008ea50e061c1474680f11bf52d3e4d188be904f1ffc3fe88031d4e0dec2e183ed003e337407f88011d4a1fcc311861b1e7e3c3c0a381a71d3616a43b4893d0f623dbc4c98311104e06c445f832705f906ce1f583e707c20f640d992cc913b1ffc3fe88031d4e200444e8ea48367200c3fe8aab00160fb43ff87fd10063a9c4008ea50c360f6402981d119ba06cc62f889d81de2d3c03a80731d1a19743558d890e060a5e3428fd083670754029801900b61ffc3fe88031d4e200475287f307d60f642e1837b168e21cc40e889d119a2e0c6c481b31a5e0cc414b83cf07420e741cb8dcb036239041428203056e08940f58dfa83671ff440088031d4a00e40198e5515fe0a640d94b838ffe1ff44018ea70b86075402d8b4710e62074422805300320fac1f083d900de01dc57f865d0992034c149829d1b9634bc1458285045e20a413241b390061ff43ff8ea70b8613343f9856503ae24b430985e51d262334422837b0c520f9c06980cf0032008c0d98bc7079e0bc4193811703612e060eb81470bc21406280818896ff04bc4c28b7d926a218a5bdcf791efe108c7c54b798cda1b525bbc11705e12d1e1bd818a96671c145994493968e124c7d284271f512dd641181d910c604ba5b9c3eb07ce33da454c63f11512dbe43d892a96db18b45b4c62308fd2d9e3098b6590be26044974b6389f603da410c821109121ee4d1887a82db05b40054b618cda1b5a5afc12f14b2062a4b9c98d12e52d7611781fe902320440034b5990021ff439f4b5380aa007a5a4c131023d2d1e2498429168d2d1640187ff0ffa2d145a48ea696a311bc7d84b4f90021ffc07780ed0e412d363ff87fd10023aa44018ea70c5a18a42238e590c7a008c7654b4b90021ffc3fe8ea90e523a5a5a4c6831b192d1640187fd16892d1e2128fb4968b19fc3428d889687200c400862d0c5210fc329496188062c5c0f9484d9006200411d865488132094426407987d601e43fe89610ffe39dc4018e7107c209a420449a1843a3da2454c0211d95) (ReplayFast.packedGroup 6 0x218c452893512ce2094373474f8ffa1ffc24988011d52007c432863f1a6600e45e5822f1602076c03d829f00321fcc1f583d90ea21d3c0978b2510c6217c49a898112ce211c06888a50dce1ab41468dcf04de3d8a452c05b059d21963fe87ff1602076c249807b053e00640f488011d52007c3f988650d5a1ba44b1896912ca235c43088a510f223de699803917960ccc58c4879866208a2432c46d092610dc1f583d90c1a08bc14582148c1b3f1c78487ff0ffa0fac1ec860d1ed1124e00c846d080a1ffc3fe88011d52007c3f983eb07b23964265863d0aca10ac47a893512ce2cf47848493160200fc150822f0dd23da4412c6ad0c1b09bc4be4493967a1ffc3fe8e5907da18b41f580e70926126623687ff0ffa2acc24c84188927007c3ff87fd10023aa431e92450c52188c7d4851709263a3a24cc46d167a007c3ff87fd10023aa472c863d1566150400586e51e41124e3ff87fd15660fd43068e7688db1ff43ff862d08da200c4008629087e3964329849288db007c3fe87ff10023aa4236863d1cb218b4314863b087911b63ff87fd10023aa4236887908da24743fe87ff104a2c040ed8019093224d443188011d522194699803916322f2a432c21b163912663fe87ff104a2c04236891d00f60a7c00c88011d52007c3f988a312ce1ba43568499040608ec6998331044d209623680190ffe1ff44008ea907da18b41f580e7006e00d46998bcb06621ff43ff88651cee2004754856900b62acc005806d00de31846c685c1104921963ff87fd15661836038800a80fb16f45af407b80321ffc3fe88011d52007c1f6862d07d6183430484cf098e2c0473b80e7006e00d403e807b00b634cc5e58d8d18c20cc4412c37716bd0a7e00f87ff0ffa0a7c1508d33006e2c02236c7ff0ffa27542368824893318b430d83eb07b22652236cb3d0ffe1ff44008ea90fe60ccc72c85650032275407f81d9025a007c265886511ae23dc21589370c5a186c784846d0c2612642588e8488db007c3ff87fd1cb2132c00c88011d52159407f81d9066604b443288d711ee10b40928ab307da18b41f5803d0016039c038846d1ced27563ff87fd1cb200641f6861b07b2074466f8acb17962cf44ea8f2095971ffc3fe861b07b20fb40e88cdf1006200448e865b047600cc5808f010ffe1ff41f583d9155702341428dce923b1ffc3fe861b0c5a3c2448e8fb493ab07543ff87fd10023aa42b2801f0c7a1fcc314861b0666040c74b85530e462dfc3aa4995896e0a34466497d851a373a48ec4b109223a12466c7ff0ffa3a1400f8dcf0d6e1ffc3fe8e851006373c36d80911e1922ee4b388b9926a212a456c2a1099e033a454c8010ffa1cf2441cb01115234ca372c7ff0ffa2d4c02a805319be1b9479d487d8b4e3cec2c78ea090f30cc41998d3310e700e45e5485d93aa3962412c1311795208e70d87430e51207e3ff87fd1566002a40ec5c3168e20743da41b390061ffc0d9865c8e531ffc3fe8b4b0e523a5a40ec99d0f3324d443c4729820a3cb2064c0c918b630d40a88bea8193032465581471c790b1e17082be852f209444140cba53e1baa064c14b028a336203cc0791596019456f407980c2018c604401fa48a0f8400f862307da1ff4401807918be03240ce87ff1d4e2aac00582c7059e0d4c7208fd11d361dc47ed866f0f3103263fe880300f2317c3ff8ea710023a943818705170901e600f87ff0ffa200c75388011d4a18b41f683eb07ce0f841ec807901fe032407592cd15fe2f1c065865d00c23ae40108d2f248a3bd43828dfb259e06ce3558b451de1032e316801f16d103263ff87fd10063a9c1bd85c310023a9400c81b31d1a032c0648bc70ad21ca2064c0cb0ffe1ff44018ea706f6170c0eb801f10023a943f9862d0c460fac1f08b8301e237ec0c3887510f2207c41188bb133a03243da81e90cea09a414b40cb80f203fc40187fd0c46186c1f683d90286073466e8145028e390474d85a90f22032a0d9c07901fe1ffc3fe88031d4e0dec2e188011d4a1fcc311861b07da0f643818561103a050c0e68cdd028e3a6c2d485a70ed213943d88999103e06ca40ec7fd1002200c75285610ffe3a9c381837b0b86075c00f87f30c5a188c0c3887510f2207c411891d133a141c3da847f0cba491423a8ef48e53075c199812f14b2061a193c6290c36105c2a641b3923a140a065c7fd10062aac31c40798ffa200c00f83eb07c2032c03c82631b1101e63ff87fd10063a9c2e181d700f220744398995168e0c9c00f8aab0c5a0fb41f5824f00be2bfc07381b300150c9e065801f10061ff41f583e10cba0c9c1348d89168a0194778432781961ffc401801f11590b3e33a862d0c460fac1f08267052f120c5a2865c83671ffc3fe88031d4e0dec2e1801f0fe618b4311861b07c20f6402b84830cea1a943d9866f0b520d945c440cb83d201e440e88b90ffe1ff44018ea706f6200475280c905ba37ea064c705065a0b3a062c1d7031501e63fe880303ae2004752885d00f22f1c2b48333025501e63fe880300f237ec0628b8305c23caa062c01f0ffa200c31683ed07d6031457f813101d503163fe880110063a940648e930ab624b443e87ff1d4e170c0eb801f0fe603141df83270362044c0988cdd0bca184c0dd80cb018e3ae2062c97d0ffa200c03c8dfb1002))) (q (ReplayFast.packedGroup 6 0x1eca198c66d0db90b3e1fa84c508ed0b163098b6f03750a7e3128615075607340b5c16b001506ce2ae81030255062e0ed80610b82062a0d7c1d706ee017c0c54155800e4a3c0aa41ad87e6144427b4183866615a43098b65025500960c1802500a6207a0c1c6230c5a11fc01287ff0ffa2acc1f6862307d60f8473b818304ce36340d9806518c20e6c0ce4183803e1ff43ff8e77098e060c4008ea910060fac1f086750d56098c0d68b01035e00dc11e885c835f1ffc3fe88011d52007c4018d330caa18fc0d741ad83060064012808b0ffe1ff44008ea9003e1fcc0ed82a101a2212c424893512ca259c4308b350c7a18fc47b8e5883071ffc3fe88011d52007c1f6862d0c520fac1f080eb16022db473b81ad04ce060c2238e590c7a06be7d484711ddd06b63fe87ff1cee363403181b2830718ec3fe87ff16da39dc31683eb07da03ac58081db004a022c00f87f30cea2cd44b38935109622b42388f7882830f24106407b86220af2012cf0108da1ffc3fe8ab310020fb431686290c360fac1f383d9004a01ec21b80e91602060c0a081ad039e04540898e1b0e862d2c76c80c319063bda0d6c46d004a01ec21b83ed0ffa1ffc31683eb01d22c041ec8cdf011a373c14287ff0ffa337c012846d0c5a0fac1f6807b086e03a4580808f1d0a104c1f3862903060504091808d1b9e084458e41838ffa1ffc31683eb07da11b4012807b086e03a458083310c52186c1f383d9179606b43a780211a66090c44e818303a2153c66f8729011a386c1088dce83070cc41f383eb08da009403d84370ffa1ffc5e5862d07da03a458081ad0e9e008469982430406030c4008ea90ad20ccc0ed861b07b203fc188812b1c36046c42d885f039e268c4c08143117e21d417e83bd0726060c721816118c106b63ff87fd10023aa45e58569066611b4012807b086e007c31683eb07da03a458084cf0542076c31d87f30c3606b407f83bb0256218c49a8967092506b63fe87ff0c5a0fac1f6846d004a01ec21b80e91602186c1f383d903a2337c046808f1b9e3a142098e971152040c3948ebd1c36008418f82111a6501ee012833108da1ffc3fe88011d52007c1f6861b07d60f9c1ec81ad0c7e34cc126803700722c045e5807b03a2337c046808f1b9e3a149148413104501ee00f833107d60f9c12687fd0ffe00dc580829f00f600644008ea900722f2c2b48333164a22943f981db025e218c49a89670dce1ab412283d906220a2c10c41ad804a0cc43ff87fd07da18a41f583e71eae06b45e581af1d96050412682c5134234ca0d6c7ff0ffa2004754856903590b1619892451f921ffc3fe88011d520fac1f3889d06223f2c10b874b049a06b443941af866211b43ff88030c5a188c1f583e102623c8493c86e5059e098c23f86ab1f8906b60d7801900f606b20d7c3310ffe1ff44008ea9003e0fb431683eb07ce03a41268882835b1ffc3fe88011d520ccc1988f571d5e1074558801f0fe63b2c097829f10c63ea449a80171146259c37586e90d5a18349398203128224e411389291312238444283ff0d0607c2012c46d080a1ffc3fe88011d52007c72c84cb0c7a1594012842b11e625944308b3d1d5e06b45e58333025d06b63fe87ff035a37f400f88011d52396431e8025167a3abc76584cb0aca11b4202842b11e2260449787f307da186c1ec813101e203b40e88f211d1e318466f81af0b7a184a0d6c025003e1ffc3fe88011d52396431e8b3d1d960cc475792451f923d5c265856508da101421588f312ca218447a893511a62acc3f983ed0c5a186c1f583d9065a0b140978bcb0262002c0e88f210dca337c0d680e7079e0a8458044938dd21ab425a40258ffe1ff472c83311002200c1f6862d07d60f9c00c80e916020094699865304990cc63ff87fd10023aa4559801f07da18b4311861b07d60cc40748b01092614b472c8b3d0c7a3c240618eef0932320c43e8fbe8a5b14b40928493248a1ffc3fe88011d52200c20e88cd0caa086c4328f0f1e0a004401788311192238c200870705ba37f2432c803119a200432a8865083a14b409287ff0ffa2acc00584930c5a0fac1f6833101d22c040f483d9018624745a98aab19bd247610d92450ffe1ff44008ea907ce0f647758ef5002200bc41888c911c60ffc20084670e0e06cc7708dfc919b18b41988b2090cb18b419886291646111a412cf0f1e121d24788452d8ffe1ff4249862d07d60fb419880e916022f2c0108d330a5a08c45a6452d8ffa1ffc31683eb07da0cc40748b0103b614b407f88011d5215a4199812b10c624d44b38493004234cc00f84cf05421fcc30d83e707b2092c31d86e90d5a0a3425a88cc8a5b124c3fe87ff0c5a0fac1f6833101d22c040ed846d080a18a430d83e707b205040e88bcb19be008c0108e591a6614b42098e85119a023c77d810118ea386a296c7ff0ffa20047548569066649141f383d91d2e040c2f28f2b0256216c4d1891f0a5a1c8c3a48b4b1e42386c591831e8e9f3b149228ed50ffe1ff431486231d92145c27f8e8e89273b0c198c1e90ffe1ff44008ea9003e0064249829f0e9e00dc01a8d33179618fc198887903b215a45cc812e8e9f124c03d829f003249143ff87fd10023aa400f87f307d60f6458081db10ca18fc6998039045e2f2c3a78f6f066615a40978b251e1e) (q (ReplayFast.packedGroup 6 0x32de5c2897899670a6c2074cb188de2742657c8d9178d32b632b8653068a325e2b78762991f16042774c79802e003c8044c758846103a636c7310e5a1fd41cf8b990fb931a606a803e98cf04c40204c65884e103a631c22f03f51c363a4870c98c32e1431a4c5f8922118492584109877103c61ad27b09d530860878c09a52a2042603c011102d2ffe0de80b686c30d6415f435b86b60d82172c2e51cf50d861b083ee97e715f407d4bef84f22f2e115821497930ec40e84bc788de00441ff40c3818601a25e1c41d081d2f06212840e977f0b845c44bb989aa2ee25c6cb8d082d2ee61598d02976f003c0f84bb58a3212241294bb38b1e105c20c84890a322ec6232835113012ebe1408214975b10745d5c489082d2ea61888218974f0c441604ba58622230a5d1c8dd12821a325d0c01303e12e7e4b98730973b13fc2754b9b826203da5ccc93313552e5e3cf86df0d0d22ce4598818971f06340434b8d891211825c4c363057d2e1648b84ea9707202491b840e97030d442314b6d89d649c42014b3380aa2db2596c3f119052c1e2398460932f118492483fc931b0d8c46182ef12b126263e4872c9303163c2774975822605da4b7c491082125ae373896592fe24b24acc73309de1f242c0879c87db0e141f641c983ae07220c1c1d9030520760eb881c929f0dcc58349478fee2cb249ac1d7256101f62b1807c84af1fdc12b451d83ae1472372c5630dc906ce0ec81b2859f16e416743c98fee0f22494c7f916650c86400832091eb0cf496148d790024b523abc7f90ead1d563fc87548313075c0c4418783ae061a3edc7f50fb51f763fa87dc8faf1fd43eb47d98fea1f623a9c7f90ea51ebe3fb87ae83e307940f841f583ca07d20f9c1e503e507be0f281ee81a7076c06940cf83b6033a375c7fb0dd504be0ec812e82570764095412983b204a2096c1d902591ec63fb87b08f6b1fdc3da47ad8fee1eb23d9c7f70f651b9e3fd86e6916f235c45b48c9926a23d2440c9351101001e464800690df232443748599192216241cc8c9107120c6464883090af24a442b4837925220da417c929105d24264b2890891672594459492193022482460c9811181249e4cb8926918b265c462494592b225ba436c95910d925064ba894e906b25d441a4937931a251a415c98d105524c64c4896a925f26244a24635928218d2309c9370c2524b64988612925724bc30948d3925a184a468c92b0c250f3e46983ce903323441e740079032001a404c809000d06d60ea81b4836f07540db41b983aa06e2068c1db01a108360f3820c8413079c104420b83ce082a0ddc1d5037504562fc8114899717bc265460d8ffa1832249c7ff09252dfe40092de8a5b1ffc296449983c61262456c1db11592cd63fd8b3496e715cc103435383be0d4a17cc33d05f12dbe26c8d0e81d7078c07540e983c603a2073c1e301cd06760ef819c83a307740e841cd83ba073237ec8030df91bee40186fa8df3200c37c44f587e613d2279c3f309e510661f88418882f0fc420b44f787e613da27cc3f309f11f1e3ff87c68ecf20043b347f18ffa1fc23b2c8010ec91d8e40087628ec320043b0475f90021d7a0e5c1dd0395073e0ee81ce8fdf1ff43f747ed8ffa1fb23e2c7ff0f891f0e3ff87c28f831ffc3e048cf879e233c44fc981113d23561e7861319ea23525b6c18d02f1232e46583ce96d30f3c46b88d496cb06f405c4b538956094a5a6c05301aa0212590c1bd10a1255e0f392669153015c45444b98a3e2c82259c6352472255a147c4b90c3212ca144c28907aa0a3a374c04d0dd12d2e0288b4788de49825a1c6230c5a11f47858f0508de1d3a4d1c04f24d121364268b42917f199c45f48b1934622c25a2d237110d05060f381409643163493f4b1990021ff4314861b1631250e33387cb128521064948840963b149c2084b19a47e1cfa57dcccd011a2bea580c7490e612bfe2088af98e6223ac4bbc95912ed2b860f29274932325644c84adf95c2023c6454acb87c20f6449e83649567125c2488fba922b3d8c1378f9491cf2634473840c910b18d448a888492c307944b04aab8b1a164c79c49d590061ffc00f8e990ede38da4d0c66124c9265620886bd12fa23a24c7d28d24551d0e40187fd0e8524fe49f88e892fb25d44ab49638b1e4a024aad23311b5250e3be8e79131d20560038815113124fe4ba89570d7d24e631a8007102a250248fce831b761ad473e491d8622048a439c80310021ffc43948f7837a048a479c41111e3001c473898d1011238649f84ee919b49ac10648bf8f961afa454c1bd017d229647d86bf110726344aa487d928618d2439cea31a5a190c72948658eea1dc401248638ffe1974716876d1c51217e69e86b31a7521766af876f1b05212e35d86b7003d21260f39298907f023c0488c889047200c3fe8ccd198e1ad4642481f9cd2399c3408d6c8e9f197440187ff1cb61d2e3598d690d023972038cb5310061ffc6dc8cc71cfe023457c807100de396c3428d7c8e87367c72786b51c991ca63a48f988dd30684051800724ae20fa372c1d7065e04ba306c5f10fe1110e18682c10756046a220c4410c4e110a296c38f0f89132e26884b0898f1fec374411583c204540e8449989c2039a249c7170b9e1f0a236c7ff06821c4c3b143ed87de0b4413143c986f6) (ReplayFast.packedGroup 6 0x1ff4311861b1dda139474d866f1d653a6e74d8fa29ddb3a6c7768fa29ddf200c3fe8b789ddb3e14775c66f24a53b2e1778ec585860af2759c7950f260d8c2d34eb18362200c3fe83eb07b20a1c142866d09561b5274dcf9d1d8a19ac0d888030ffa18b430d8e9b0f963e5433686d51d620a043a184b09d6312241f583d9050a48bc255863516e23dfa74dc7490362200c40087fd07d60f6455792650c6a24ec4bb88ed126e1cbc32482ef04363a6c33686d50912085c14284ab081a3dfa74dc3eb07b2085c1434e8f990616a2546c1e5002e2a32742c66d0c71371674d86e69b8730d42084dbf8e921cb26cac1a1014535061ff8c8b962e07d25b8c8ed08192d664c8877c960b09bc1054adf89fe13a2546c8d908011d0e1f88638836306c43a183f11a8106c674781b11f29247e7ce8fbd0b4913063ff89d50d6a370c6cb41b18cd61da43a188010ffa06c47de8eeb16b106c6758876907b20f8454683650e863a3c2608e2f1f7a1da41ec83e106ca18b430d84b50776074456f82b7043206c457d891f1dfa3c4417d8efa95f70fc431683eb1d092b7e30d83d903a218b41f583e7057a0c7c10a84171e02247c01b80e8923f1ff448f8adf1b7d247e3fe884b15f513063b483d907c22a341b28ecb056e188c30d85a50e860fc41cd87431d1e19d43fe862d0c52188c30d84b504a613042a783131609130648f8025003e1ff43f98311022e04647598b71191637146ca8dbf03b215a42f485b512521304770cb2911a53b2e31187690c3616941ec83e1151a0d943a183f11d1e1ff43168219073612d4582ceb31b8a36fc596847f08921972546c66b0e8620043fe8a8d1f7a2d6439e83131f0a14649178ee0951b0b047ce8f79003e19ac40188010ffe0bbc5468f990e32384c27d8f4f03ca005c932863512ee2c543978401083a2c12546c2ef1f3a3de433587690e86200c4008ecb1f16194c21b841d1d86004415f8eef151a3e142c68eec951b13d454684f69ddf3de427d840105ba2c547a781e50c692a3601287fd0a3213c42098733123e25dc3818a8d24c93bb63808f790ffa18a4311861b0b4a3e1428b84ff1d11370e35a8dc29a8318e43378fa2923f350440188010ffa247a775c73d062614647d1922f24ca49b47c28ee98b1a13ba770c58d11c13b2e7658f9c9dbb1acc6e44ecb90021ff43a487cb0e5e2abc763c97724c93b169228f989d7b079c6e04dc38ede370a061c04701853ae600b81f09d670fac1f383e107b24a447b04eb18f963e72357c6af0c693abe97a92b29d53221c919820c9d4324dc32447439d1e1d0c7ca491595662452483c46111cf239c47d47438e863a844834ea7892e123c7834ea587d60f9c1f083d91efe3c047b08915922a4a12483c80110061954329862d0c5210fc11e89069d43200440187430ca618b4747861b095e3a9c92a8ea525223a847bf4ea59d4a3a4a753c62d0c5210fa752c84d0e8520c641888ee9d43123c942485f90061ff442f4e9b92fe26a26e6c22f0429371e4238db1972204ba5bacb75079d36ae0b8800a9a83212c40188010ffa371c3598dcc8e873504314862d087a3a3c30d84af0e8535f63598db09a833a3c7ca485f9afa217c6a04da787d60f9c1f083d91dde3bb42118d549afb212c40187fd1afa1ad46bf474396f6200c3fe87431096369c3598daa8e531ca47ce4e97967e1032749c3eb07ce0f841ec8f609d1f200c3fe8b608ea30a84267837b0b86075c4ce89670f661ed437386eb0ea21f441e74e8d86761d92742cc8301cd3a0e0ed892d125620845c880d1079604ba740c19d070e03ea73ec5d10702067273dc5c50b5108e611c82169cf30aa437d4c49997e05146244e7785120a2c15282169ceb0ed40e74e718ae615ac20a4e6b9e063c143184e638b4613da72fc41d0cad396e05f80b9054e03aa72cc7470e61395e24784609cab3c8478f83ee907320e44814e538f6239465948cfa9c9f11bc20184631c9b13ec2c084f69c970bec1064e438a32390627d84f49c7b0fcc6414e2f87e60e6a712c38505460fba711c79f1c31387e3ce87950b92363a70ec7490c91386e27f870e9c331d243854e1785ae0d82708c2af0df5383e11e81fe9c1b25dc44b4e0b84360bbc1064e078f5616d446a4e05826200f2701c51f081d380626a84169bfb08c410a4c6f98de1f726fdc429178d377e47e84629bbb122428c84149bb70b7c15e4dd1976a26026e7c4eb1b97107428c84189b7714642084db980223fea6dac90112f136962a083bb0832134c6d24da988de100a6d2c41909f210cc6994da3901a345447e8b8c9b4313dc27a852f1a65367e3cd8795076618326cec5b10805363e1c487c69b1b0cec3b14d89894210bc20b4d6787fe2c5c0f84d63885e10cc69984f909ee14e428686309aa7143c27b4b8d883a2e3269ec5810a3213e2699c5970b3a18c2697c2fb12ad34b64a68ae89a3b24645ce4d1b81ae020268cc4eb1226243c47e924708c22eb41fe4d17883a105a68ac80707fd343e24888ed082134360c981729a0f064c0bc4d0586c62cca680c4d50df533fe1a884ec99fb1f243994cf984f233d611a821499e705d40ef81950c612ec62c78bb099e31d1c32a4ceda4920ffa675c33311a92ede10e8bb685370a6c66fc48f08213376247840a998f003c40b4cc191020f3a65cd24b08c9))))) (q (q (q (ReplayFast.packedGroup 6 0x200c3ff881e9ac3253447c4d5587d60f9c1f083d91ac211cc6aa846f1ac306c47d584711de1345e480888c910b079438288849a27079400b8885910a07ca674c58f09d9336e02884649957005c1ff48bf986e24aa259c4b3117d317620e8400978b13fc200472d9d8e1cb25c7c055171d2ece01288030ffe3b746de4bab831a03f25bdc01f0cfe0092390c2c309f61c825adc1a1009a05749758110967b079c935820e91c3148c4704b39a4c62b8257ec7a11f312bee0c68174955732846498105163d2a9e3b68caa93471a0c3408e2c91cf144427a48658cca27423a7c1b10c5a188c1f583e104ce120c77384730e9e3e52343c4971f291916473889a86f302a4777862d0c4606c423e86290c7610f43438f99249a06c440188010ffe0fac1f08e451c92391c32287050c7e35841bc8dd88d0f06c47c780a90c7606c440188010ffe18b4314862307d60f84343847d1ef210f42378e451c8e358431f82651a2607dc38d46878c7618b4314843d015206c4316862308fa3de4237864590061ffc72286811c910de64928d12830b1c941bc40a98d0e06147d185650151190e0288665176502a67ca8eef01521074316861b082e12d440088030dc22a8c5d586651b8224ec4be893716b61914135821b042a3a4c1f8839b127915961f882f68153190c05486870aca061420e8fa30b021ffc3fe879710ca3ef41b1893d1e62163c7b3486590ca24f47b88e130e923ac2432c3f10c5a186c20b8865073612d2321c687083a105c0c2863d015218ec1f583e7048a190c40183e1036209946748fa30f9a1a1c316861b10ca12d402992790d0d219640187fd07d60f642558671050a1b5a193c65f0c7102a60548b3c864706c41f583e1056e002c100805304cd02a6193841d0d0e0fc420b818510061ff4316861b064600f405480d5096a219436b40a987d618b407380a9001521ce39187da86470c9c20e868707e2105c316861b007a02bc1914327883a1a1c1f88417064e086400580b30c711f367c78f4f04a23b9a280c0610a010c9e20e8687083215942c087cd10021ffc38d832690cb19c47d146d18c460f840298057033902ce316861b0da202cc25a47cd822e18a430d80f109ee22742a7472983622ce2344c04500151a1e31d8b7a8acb3bbc332924d0c7a107431d85650c6a240422e8489082e2dea2b2c1b1100618b4311847d14f50c9e44e8728830b06c440187f30c5a188c30d87691dda007c7778663030a1dbc3b687a50f4e0c9c343856508fa399c53d8e2b0b5218d40b4816f028624046238cbd0bd6075c927845d009612fc28046878362200c400862d0c4611f473643279ef211bc77741859dde198c776801f0ed2107440188010ffe1ff43f986230c363a8c5528aa70aca06142d28e9910ca177c5558ae91c7e050c4a686870d1213142d987cd0e4621cc62e816119b60c9c39e487383ae0ddc0328500864f1fcc316861b03aa0e9449988d1135621ec95981b9036e1ab404580ff096a0c9a3e6c8030ffe188c3b4861b0b4a3a642d98aab0286007c2ef88011d461fcc3148b510f9a1c9c3928e151d22153c07f811702322f1466d81d9036e209614b8612830b1ffc4018eed154e18e431d8eef083a21cc4d18769036218b431183eb07c20f643398da71c7e0d944128e3d04ce120c6c381851cdd20963ff880110063a8c20e861b07d60f9c1ec8afd049a384c20c84170a8212ac36881d115f620947358dc895fb050c40187ff003e107430d83d90032106420b854109561b440e88afb1b92336c57e83a30bd6133404682931a2d369e0d887ff10063bb455386390ed219cc31d8eef083a21cc4008ea313462a9433186230c360f644328ae91d3225342d486870d12119c1278da70832105c759854109561b4438c81d115f64a4c4128e6b99b6023457e4da7883a21cc0c2ce3d1c5e1ffc40088031d46007c31683eb07b20614073828515fa08440318e150e4e3bda4d1c7ff10062a9c55286630ed220043fe862d0c52188c30d8fbd0e7a18e477e8e3f10ca2ba474c894d1d661a1c74583f51f4a11cc4d18da7246239aa77ec8010ffa1cfc0d883eb07ce0f841ec8365113a0adc12282011c7a099a77dc51909dd3bb677681b11f1e18f434087a10cfe3e640d888010c5a188c1f583e11c26099423e8d708e5b1f2c3964eed8c7a06c440087ff0c5a188c7768eef0d0611f47394ef58b1a3e12776ceed1ddf06c47c74eed90021ffc556866b249a34b6696868c924b07dc13241b1924a06c4761c66d0e853ac67b7893d1fb53a6e00b84029a2f06e4068887f904221fa414c21f041506c60d88925105218b430d84b5016649e259ecf7908523b0a414cd1710512c6611781fc924b24945bd8828924b20a420e8b3c90532c647c581b104d6200c40087ff0c5a18a41f583d90caa194c10d8925109a10fc143823d0cda3bbc41486a50912119c1278e9b1ace3d1c9428f549d3721347d292851ec9249674d84671d622c8c40188010ca610dc32a821b0ffe249432f86a5049e3bb47bc49259d36119c7bc8eb116463d3c0f289249acf005c6b34eed9d863d3c0088d669d37200440186551d622c8c10d87ff0d561a8c127865f1ef23d3c0f288851d712c667768e9b24a62c62776ce9b03620fac1ec866d113a0a1a759c6230c3613c42d24b19913a3ac458c4e9b8ffe) (q (ReplayFast.packedGroup 6 0x18b430d84b503622d0c78644c18ffe06840388681199511a606a803c86f303fc30d83d903a2073402b80a885f3007c7d141878f32061a12bc82110ed02a693c8294804b18b431181b11dde11f448f401f852a06c431686230cd611f431484c1003e19743e58fd31f7a156c7e08f590b1a0794292401f852a1da41f886230c36355474782951aaa06c426083f1003e164c6d3401f83620a5405484c11f56200c4008653086e3b340088629083a195410d866b003e2c8c7ac8ad9154206c440087ff0ffa1f2c31a8ae9004a3a7c58a9263110a10040f987211fa1007e14a80a91aaa06c42608fab08d211c431488031002194c21b86550c761da43fe83eb07ce090c0f4855b1fa61f2c00f802504ae384c6c2886305f20de415f455b89820a547de8e1310c5130631486ad0c5a188c0d8829508fa0fac3b4861b07b2247c3e5881f0ab62d446aa8fbd0b4a2acc2c68287122a13022adc81f0c5218b431181b1052a02a423e891f0f96200c4008653083a195410d866b0ed2186c2ad889d0b5216947de8fb11ee2213446d88dd246623f4105884b08b9156e40f86290c5a188c0d88295015211f448f87d10f9e1ab440188010ca61ffc3f983eb07b216142c9876d1cde39cc35a86e30d6636cc72e828d016a104c0458cbf1cca07540dc855b1049227648f86ad10060fac1ec8e670d6a0a1c6d7481f8c5218b431181b1015211f448f87cb1646207c44e8f5c923f2dec32e481f81522c8c316862303620a5423e87690c360fac1f0881f04ca247c383c8030ffe1c1c6b68d830cfe360240fc1e50c5218b431181b1052a02a423e88031002194c20e84370ffe163454f8fbd1d922acc7d38bc7103e197254fc1e50c5218b431181b1015211f440188010ca610743ff8b511f621974655881f8eda2c543578e6e8e0f093c40187ff2476207a314cf790e0e3bbc23786290c5a188c0d8829508fa1da43ff861b1f3a3ef42d28afd1f0918a67bc8801100602a432a83eb0ca60a5421b83e70c52090c777862d0c4606c423e841d0cd61ffc3fe846f0cba1c1c53e8e730e4e1c9431a8e091cca2c54108841319561b6c7ad49d583ca2362383c62907d63bbc23787a11f3218b431181b108fa19743b687690c360f84132881f24ba1692314ceef052a02a440188010ca6107421b866b1646384c65786290e0e27543d08ed516aa3dba4eac62d0c4606c414a80a908fa11bc32e872310062004329841d086e19ac3ff83e707b229f473987270e4a18d47048e65162a0c7c5e383fd0a823b5427f8ec88e0f200440180a90caa086c32982950cd61ffc3fe8faf1eca1e840f3802512762124919826b041a1b6c395872713a918a670980a916463bbc316862303620a5423e88031002194c21b86550ed21ffc314861b153e3ec47d78fbd0f42169428b8fa70b1a39a474c8e9d1d0e1a0c3838d8305f237da54fc0a90c76200c40086530caa086c20e862d0c4606c423e8eef1c2611bc54f862d0c4606c414a80a908fa200c4008653086e1da43ff861b1db23b547de87a10b4a3b2457ec58d1cd12a7e2378011178e236c415802f005a2bf440188010ffe39bc54f8e72995f19ac7d68ed11eda2d560f38cae953f0ccc2b484cf05421d54263897f130523360f388cc90c706c47e0858d0c461da430d85a51f5618b423e87ff0ffa18a47e8851709fe39847448e871aaa1dbc48a8e32815306c47c780a9153e218a565c22104152a7e92e8f9881530a544318fbd1f1602a433588010ffe1e847ce8749155a24ec9328937128a192470c821b058607fc0d888010ffe0fac1f082651e9e07ac6c549d588263a52431c1b11f1e2b2c31187690c36169433581b10c5a3e142c6891513aa2a7c33f847d10c52a7e14a87ff153e4934292cdc111fa4994936852508b92a860d887fd15412b2e31187690c3616940d88ef515963e3a550c1e715423dac3e58ad9913a3f4a565c1b10c5a188c2418d5503620fac1f08267103d2ace0d88fc108de3e9a48ac29507e20f841ec8c8306c9213614a8fbd07fe005471e8ef68a4b122477d825286f30f841ec8e3d06c90a561bc8f8b0a4a38b414a4525909a080c40187fd0c5a186c1f583d909620a1436d8e1515663a9214ac3e107d606c4132884d04060de440188010c5a188c1f3808b0a4a385432a8e450486006423e8b4d1aaa1f3469c8ad90cba35bc14a86b5099e131c45d80d08a4b21341bc826b1c7e213410183eb07b20a1c40187fd09121b5431b852516aa0e6c565452586f23e2c48a884d0c46186c7178acb0b5214925aac91506f2188c30d85a51f1614961f083eb036209944268203100620043ff87f30c5a188c1f386551c8a090c292847d169a35543e68ad916aa35b432e8d571ae235cc6b781db09860a842b483330bba16d41cc836f11a92456426837910061ff448a92830ce21b5c13584891c7f3e2c9428f7e922b245471f884d127a015c10183790c5a186c1f583d9095e0a1c05d8f8b1c8b200c40083eb07ce195432980370485245642682030c5a186c25892831c2a3dfc48a8f0095673a9c5598f0c9c7f0de47c58e2d9006200431686290caa194c11e843e909b38541f583e707c20f644268f609c2b0de47c54dd980ae2d926e4ce3b028a31626cac04d1b2936f62a084f89b4f320c79e48638ffe1974734876f10c5361e0a38c7a903f) (ReplayFast.packedGroup 6 0x3a260f181dd01713a1e10e8d669cff1d6438d4e738f4234b2737cf7d084a3b026a0c0171a8139b60958b91171506e61de83bf03720312735c37b0f6139a627d80f88f1b1e343f74e6786b21e52540c4d7150135f619e8d7c898317142f684c09ccb16442774e5d86ae0c8a72bc437082d394e15e8e4986fa0b02723c49111e5391619a81fe9c7f010401d856d09c20d4a716c6691cad38ae00482b1054a02ea712c2a5055219525c3c2a1099e131a2aac3330ad204b45c380d08aa3155430b85509c330fc430f8621087938562b6854a9c2702341d081ba9c130fc426984b09bef0fc430c8617087936ce19b82a50422092a409cdf70582204c1d581cf0a7a36ca6fbc3b11566073c6d9c5f309f136be10c8217057a0b041d482a5067a36b616d83229b4f15cc2b584189b4b16ac2d485ef0a72094a12ec6150c4212d212cc25904ba0c8a6d0c4eb1b3749c42004d99876617dc39d87f09b171f341294d878712124a6c1cb151295360612986d90db619c43a74a7b94f6380437e46ff8dfe38046814d7d866a085a6b9c52109d535c60c681729adf0c5c10c4d6d89aa1be26b1c22f1bfa07fc58c8d57842e0ebc19a801e9aab105c129856d0a9d34fe22384189a670ee42ff81ce99e713ec07d4ccb8b921f124f1c4d701d527164e289e314352ab6118833b042d2a0615380af01cd290621183fe947313fc48f46b78d6e28e452086bb150128e635a86b314712a163d08749155929162f8878f0fd91ade5428aa90d6e291265fc5fb197b0ecc3f64caf8daa1b7463fc2a91a0531f6370868a98f717e473a4c779dc21ec2624c58d09d9311e41588db080130f621483fe954b15ac2a94a7d8bf2073a437c86f120529ee26f86fc944b08bc5124a2f85020862512c1fd070a07fa242c4d109691206242862109011a0e3418a7b144a1a0453e4683954a1a0c33f8a2e954b28ac3428aa497731cfc3a2856f0ecd20ee20d883a976710941ff4b7b8686046a5aac749110b22143244b178b1a2c5a5a8c51f1761233e426810e844b233c1124b43847608524a4c97712912c8e24b8464962f119457ec35109dd278e01089e295b30cdc54f4ab3876204642fc81d0954317f42ff86dc953f0aac1bf832294b308c432c49d583c60784117803a934707947a5893d83be0784449491f880649c427649158a4249fa47ac1e303c200ea46bc6a50d4e0e242e987c2913b135436582a90df92216476894a90c7137c37c485f8bf2072a42cc1110822213642c88ee90971f8439e48258dae1b745dc821490470eac2f9816f0399207e335859308c9200e39c8d8c900315bc3b247ff870a1ff61bf82be8c23181c30786110ede0e6472947f38a8613d23e8c34511ad1f3e4858254865b0cb438287528e9f17dc3a747cd817a02ec2fc81190762015c0e6474f87661cec3f6474b8d261b1437d472b8df61ca617b87c48e43065c07a41b994b204aa063c8811266031c0dc47078afa1d9a371c6ed0db11b462e385cd09ed1a1e0438083055a03a232ec50f0c6303f407b833f05e118b637686a68c5320f495e80a3176a044200fc01f1c49188e00f8d628c37007c6d24525803e33ca1f7c01f1b410fb600f8d3286b7007c1ad43eb803e0fb21f0c01f11e90f6600f8c3c86a7007c3184323803e0fba09cc13908d10be639586be852b372466b41b1828e30ca0b3c047102d02c66cc8d9b0eda365a038c01708022c5c0f940258912103200fc2f9052a0fc4005807100a6355414a83f1001601c402b863907d60f840d8805304ce1b447778729003e00941dd923d01621e441918f36804b0a541f8800b00e2015c1f583e10362014c1338eef0e52188c01240718a4a0a541f8800b0e52007c777862d0c360fac1ec84b505160d4c49e807102ce247c35a86b31b5a19fc5d94353852a2cb41a94071803e0fac1ec828b127a01c40b3cba91ed901c602c83d90c360fac145862d096a3bbc0b380711e01007e00f8f1a8a3717ac1d2851a87cf0e943ee437989fe2db2054c9d50805007e00f80a882cb4bd43ee40b3988a32ec0a28e28804b186c2d38fd70e0d007e14a802506f2059400f82f90166015c2b283538c5a186c25a8f011dde1a1c3a740b387d60f840d882670c5a188c2418eef01663cdc6aa832390061ffc1918353134638aa1a9c8030ffe31243408cbd028a311a191cd571802051463d40b38a4a016449e83eb07c206c4133862d0c46120c777829507e218e43c88707064602cc79b83eb07c206c4133862d0c46120c1f38d5506a50f9e1f583e10362099c316862309063bbc40187ff1f2a0f9c3428683089239fa1f3c8030ffe1d2c65e8147188d0c8e79b83eb07c206c41338eef0c5a188c2418707052a0fc41f383d91dce3d84239821906a60c8c3e643539b0e300200fc01f06a614947d1455b979e31fc0a58c768a4b159414a435386a63e52260c4f10b4d0d4e02983eb07b20a2c316861b096a01541bc816710463c040d08f3682cf125c780416586f200947778295036218b430d83eb07c20f6417c80a90da205941a9816700ea01cc2b284b505163cdc7ca885f0a4a13045a14525909634fc2ad41658da20de40128eef052a1ffc3fe862307d60f841ec879702ca067403a80730e0e15941458f370a4a11247ca855b9006212c6be45258c5a186c25a8eef0a4a06842608c7c8a4b))) (q (ReplayFast.packedGroup 6 0x74c31783e9020a1e5c0648fd50602340c3b287671f9a315439187010dc20a843ec89a5135a2ca45b487b1065616ec60c852b8e2a3142180c0b103be078c56481851db6008c0108c390ca22fe20c2c1e303c23a54328803a820f010c0108eda820b1e7c30e83d7020a1fc43f686710f3504160ee81df17c621740f087370e6a307c09081011e3102c630e81dd03be0f5c0f0876901621fb40c287370e6a0484180852b10ba04140a28c53183e041c78c410583ba07840908c9519a2041478c452b83ba0784090862507be1da43e281e303a6077c31783e919462bbc71d8c2d172a38d46ff87f70b860dec083855d0bca0c941ce8f230f423ca43ac8d031c6e0a8426788d486031da430e83d70fda1c8c3f7862507be1f140ee81d303c2161c2c8858b06020f0c0d887f70f46051c3d28aab1942157449589210a551e8e3fb81dd03c204840f181d303be2f5c5618c1b18560404192839d0aba14ac7918923253a1e9c58688cb11a20334096430183ba077c3d14185816218941ef87690f8a07740ef818506021e8e0a8814b0ee22fa2180c7690c3a0f5c3f687230fde078c0ef8c0b06021e8c3d281471586133c2618c2f0d8e309a3d1c3c30ad20ccc31283df0ed21f140d887f70b16161c0f181d303be18bc1f4876b126618ec4c28d030ea61e8c46a8b09028e2b0c1508c2e9613078c0ee8acd05423292180c62507be1da43e281b1078618741eb87ef0d5a1fb43918b090601302e0ee81df194e051c61841b183ba077c0d84b0983c6077c3d2814707422b0c60684cf0d9230ba3d2c1e303ba2b3426784c3194a1b1c64e43c383ba077c0f08b09028e2c7a180c3c1077e0f0c2c5858703ba074c0ef862f07d215a43b589330c7626144b38d030ea61e843738ca5028e30ba0c2c7690c3a0f5c05887ef0d5a1fb4391862507be1f140f181dd03a618bc1f481e1030a340c60587a519462bbc71d8b951c7238dc3fb837b066615a415084cf06022c345b481a302551e960f181dd03a60d2c1a6885d028a335466b8ad10f4a334a605c1e303a6077c0f08c2d18b2315c5648b1118aa0d2c1a687a58fee0ccc2b482a1099e2da4180c98712d21d4c3d086e6830b1da430e83d701621fb439187ef0c4a0f7c3e281dd03be18ec0c2834b069a1e94180898398ae051466a430190ba1c8c0f181d303be1fe419985690eaa25ec4c18987169e25fc5b48e830ed63c2c0a285e90bca06945648c4d18a60c0414986d30e76302a785c6ad03c607745688b870526334c3648c889d071ab40f181dd165605145688b870986334c3638cc496571ab40f181df15922e1c2618c550d8e31323d2c62507be1da43e281dd03be22fc62c87a51f1922fe0a285c319ad21760ee81df03c22cac0a28b108ed71fe41998569117e1d520c2c6ad03c607740e981df03c2328c5778e3b185a2e5471c87f70b860ccc2b48755130626144bf8b871c6e1b1c71885e9098624ca058c62507be1da43e281e303ba077c31783e903c203243fa8f071a62328c5778e3b185a2e542f585c31e16061414c82a1053a0a4c42e8e371a2202c47088d030c9a193c3658e391c4238c42b48023099a023c741418583be30b431283df0ed21f1471d85c306f6077465185eb074a07845ca81e315de1fd40e9862f07d23c3c1e78b69135a261c95987231e2238dc681863b030a38e43258e21099a159c46a418583be30b431283df0ed21f1471d85c30ed6077465185eb03c22e540f18aef0fea268c0e987250ad238d44998757099a130c3d08e21030a38c42098fb69e23074c5b4896903c22e540f18aef0c560f942678b8711aa18ec2b487651c713c3e0ee8ca30bd60e940f08b9503c62bbc3fa862b07ca074c197832506660cac6888dff1c72375c7868e37099e3c3c3b28eed0e461ce471992b31c6a15645cc4f0f8c7619442638e2112ce159c4994f0d8c5e0fa43268d029e1718941ef87690f8a07740ef80c91e0e34c46168e3b06f6328c2f583a503c62bbc3fa862f07d21ab437d8e370d6a0a8426780b103c22e540f18aef03ba328c0e983e907ae0a1c145808b198237fc1088d1100420cbc784c0d110422062660c101064a33040dd4f0783ba077c3ba876f052934c60ee81df0eda06c60d88ca885770c4c15e83130ce21f8415d873f118614a41a08d311e0e1e4c1af85ed0c720fcc2d382190c4a09e41914d318fc20c4c39f8713042e0c4c3f0873f0a5215bc3b386711e0e0d7c15d8a2f064208d431c86d5064634c41f8862f09613c1e18982c085770d64733838905753c1619a831e9e073b74477840c9e030d5c15f4efd888e137c26c86aa9a7f3b6469f4efb83b20754290810a9def21ac0ab4cb3884632ca2b0c5610e061d4a0b1c1631deb172c0ce4ef18fda0bdc3f84eef823217e40e64eed86821c543b34ee7809a001a76ec1e7000d2ec60288bb09db3106426982528cf719ec3874ed5834204221c6c38d0546098a768c66f0f393b3673285911ea53b2633787b70f350b5e16b82be926f24dc4434bb380222eca763c49724b13ace48184649d6313ec07e45ff8bfe1fb2753c2bf066a0b0256cc3a704022b640ff4ea587fe112c2064ea38cc22ba274fc35f061e0b0274ed28912212e861288ba09d331f8436a4e9583c6078401e4e9389fe366c56f4e918a320472747c00114713a2e20e821b0cb1) (q (ReplayFast.packedGroup 6 0x1bec3728dc906f6170c35681e1172a08a471c8569066609a40f18aef0162074c39480c90bd61f744d589ad12662da426182931c621b2c6cb47298c5e0fa437d81e315de077465181d30f4e1b1c6cb8e31052617a426188d487cf17ac1f346e587be1894394460f83c204145ca82291c7215a4199826903be30b40f18aef03ba328c0e983df0c4a0fa415084cf030637243e2860f03560dcc1bb817f1bae357c5928021124a3442307ca6303ba328c0ef83a504e603220d5c1ab099e0a8446a83cf030222e45be88ad034204aa0d5c2a10355060e150856906660dec0c181ab83560694736418386f6170c26782a10ad20ccc46a81a3030508a6134810514c607845ca81df185a078c57781dd194602c431583e503a60f7c3128c5904520cbc192832b1a2237fc6eb8f0d173238dc06484cf0bd6183c3e387630fa237243918e210b86159c28d460f83c22e540ef8c2d03ba328c0e987010e2a1c4c7198dc90b7a158c63b4269820a298c0ee8ca30162077c3fa87f71d6e03241398dc88453041471a8c590c1e07845ca81df185a078c57781dd194602c431583e503a60f7c31283e9079e33ec5c588b916fa3354594889f1c421e8c68880210dca38cc3a587c70ece372431d864b0b860f241148e3703d2133c34080d31abe016c13447a3820a38d462c860f03c62bbc0588f0d0f46133c71b4e3594c6077465181df074a0e740648b991bfd31660ef8105185a077465183df0c4a0dcc1bd8dd718b237223d1c1e1172a077c61681e315de0774651862b03a60f3c67d8b7d1652335471087d10e9638cc2de85630f46235266acb7d0ace24823a5c7010e2237242e187b08c1f078c577829d054234447868e36820b02c40f181dd03a6077c42e8105028a0db45038ad10e96180c30786070ac615742b38569199e334465a8cd511421cd406488b112f62da414e82a118e6248c669497b8c560774197832b18e6324438a87d0916318ac1f281dd135a267c3ed87230ec61c04388897a8e6b18741eb87351de122860ee8a0703be0e4c1cc8c9510f32e64064474b83ba04140a281e315a2281c1b6885d03a6077c3a58c7300420a7419788b1019238d466987fb099e1ea41c98c951732335431f8b25065e0a7401081dd03be0f7c1f4805b00be156c097826910c207a445088788f530cbc3d44e3583c6077456881d30c5e0fa437d86c70f4e331405e8c89098620fc1ca8ead1e1122c642e832f03c607740a28ad106da074c3fa83990f511d2e0ee8105028a078c5688a0710ba02c40e981df07be1894458874b077e0c94199832b192a33546488f0d19a6133c5cc80c90fa61c8c39c8cd10bc61f6c4d58933117e316638987c68fa707740ef8145140e2e6406481e315a2133c1b6862b07ca074c23687651b1a22fc66b87970c761c047ee87b1133626744bf89330fa62e1a5ccc61d07ae1cdc778474b820a05140ee8a070162077c3a5839507260e646448c95019208445958b750d9e2e6462bc61d07ae1e6c3f64b998fc23e825bac3e907ae0a1a595c3df0c4a2aae13987c48f4f18bc1f486c90df51d2e08281451162078c0ee8ad10162074c0ef83df0c5e18941f487a705320a4c150855b1912334c3a586fb12461ab436586c9196a3314064879d099a179c3e287dd117e2e624bdc7b119ad141e097818b0a0e006c68a49238c5e0fa43278d029243008c09748b183ba1fec3fc8cd31e1a33523d3c1dd020a051450383df0c5e18941f487a70ff61fdc669872b19ad1e9e08281dd028a078c568836d03a6077c3178625079e1e640c587a686031484277410583be0f7c31281e1020a31643e383010fb31c4c38880f88f53008414e8b74860318941ef81df020a31643e283010efe077c3aac9f10c710c060ef83e90c5e041462c885d18ae0ccc2b483011a06315431283df0f8a1e7433885619f263e243708f8c8603077c62b87f90c4a0f7c3e287c70e0207745f1839703c62b244f881d30c5e0fa431d82f70eae1bec4c38c5505422da41b58369180a3064492865484e71dfc31c410583ba077c5f1839703c62b2442e862f0f3e0dbc0828c57066615a418087970ac218ec139829905260a846028c1118aa1b2470842738f3e1e5c2b483330fee077c0f18ac903ba2f8c30e81d307ae2da4465898712d222c43aa87230fe21ab459592ad18aa1b1c3648c4d1822023c139456186661fdc0ef81e31592074c31783e91a0631541508b69133e077c31780b103ba18942b087b30b7e1e9e23e80b28ac3077c1f4862f1a0631540ee867f0ac202ca3d1c1a502551586317862508f90c063fb81df03c62b240ee8be3016218740e9862f07d20f5c7ea83010fda03242f585610c76340c62a82a10dc231ba2b0c1dd03be2f8c2f587f703c62b240e9856118aa0a842678b6911aa261c3d487568ac307740ef8be30bd61fdc0f18ac903a618bc1f486fb0d5a1f744d389ab135a30dc5b4875705261ea460889330d96130c62643018fee077c0f18ac9016207740e9862f0e460c0431d875512f6261c97a8b6905320a4c1508c051822315470886c90d5a1f6406443018e4602c47ea87f703be078c564862b03ba074c317862507d2340c7e68c550dc20a845b489ad130e1f643a9856101921c04628851705821cec27c410586de1fdc3cf81dd03be2f8c1cb81e315922174058862b07ca) (ReplayFast.packedGroup 6 0xdbc2da87f703c62afc0f08b03016218ac1f281d31266184c4ce8b0d0f621c041048bd9004609a45f38f0d0ec6010c76d87e10f2d09a60ee81e103be2c0c199812e841306140ee81df03c62afc0f08b030412248c5f38bcd06660084097418583ba07840ef8b030ace15a45ec820917cd052608381dd020a05440a581df13da18bc1f486fb0dca2fa41b787f70d5a078c55f81e1160602c40e98605098613345ee8bd904d21b2c10480c917a22f9c1cc8293066631ba083c1050162078c0ee81d303be0f7c317862507d20f0c08389fb17ae2b34283818518160ccc0a48605099e130c6528c9d0df609a4365872b0d5a032464081b107460a4c1bd8c6e829304141e18185181615a4199850703ba077c0838bd70b6e078c56681d3090e03242ef8613161a0524490860f193200844918c6a829304141e18185181615a40e981dd03be041c5eb85b70a0e121c06485df1266259c4ce89ab0c260ccc0a481e3159a02c44d183df0c4a3294307801b102e1d443a586ad0d9e1f743eb87c5077a1d243d881b08ea31abc5c3474b83ba078c0838acd020a0f0c0ef8bd7030a302c19985690a0e16dc0e984870192177c309860f0036329449981490162268c1ef86250e961f143ce865f12711d2e0ee81df019206c43cb87510dc23f62243c1050786061460585690666141c0ee81df020e2f5c0a485b703c62b3405889a30c3a074c1ef862f0c4a0fa41eb83751266184c4c2899d090e1bec3f88ca50e46183c3a9801b0e021f1c0d883c90cee24e2243c507020a0f0c0c28c0b0ad207740ef810717ae16dc0e983750c2610240f18acd0e9632743b587a719020a4c0488487019d1dae0ee81070d5a141c08283c3030a302c2b481df17ae16dc0e983750c2624cc4b383330292078c56689a3194a2c24373860f0036199449c474b83ba041c4fd87298d9a18e2307cb0d025d0dd62c4810484d318bc1f486c70df5061628381dd020e27ec08281df04d20dd40c285db0bbe328439a80c88a0f077408389fb0162077c3fa87f71d6e03241398ca886eb077408381df17ae27ec08283c30c560f942b1855d0ace327c6508c990e6a03241048b09090e141c3b287671dda1ce43888c8d192606c41ba832b073e24d2283c20916120774652826903c62b341f483d70c7619446358021065e034c42388b9113e259c11384c704061ab435a82871901121e0ee81e3159a077c5eb862f0c4a016c03084871935082631783e9041109a60ee81e3159a18bc1f484cf099a329464c82098c96340a0c2c10503ba077c0838bd70b6e078c56683c303a618bc1f4893311a6184c4ce92af12362c340c28ca51a063c343258c6b19320cbc4904185820a07740ef810717ae05242db83c301620f7c3178625030a1c043e381b1079219fc64d882700b6121a0c2c1dd03c62b340ef8bd713460f7c3128e6b19521f1c3888713193e323419583731242141a083c10503be0f7c31281e1030a1f1c08387d91815041e0ef8105028e041c61785e103ba09a406487f50c4a0f7c0c287c70e020f0c19985690412183c2b0420983c6077c5618c2f099e074c31786250c761d5c4c289330b6611f461241858c1e078c0ef8105028e2b0c0838c2f099e0a840ee826901921fd410485e1078602c40e981b10f2e16d47ea8fd90dc23f340c28c0b066615a446a89330f5626143ab418583c6077c56181851db6008c0108c230ca22fc2307c1e303be04140a38ac3020e30bc26782a103ba09a406487f5041217841e180b10c560f940e983df0c4a1ab43ee89a9135625fc263863b0d9e1f140d885b5126615a4605860f0ecd1b3e338879c8c1f1c044d28b291356074c0ef85b50f6224cc1ba856318261c54614410783ba077c13480c90fea08240f18105028e2b0c4f785e1078602c431783e903c21bec68186ad0c761b943ee81b10f2e269c4d589ad0b6a3f5461b860f18163c34325810717e1183e0f181df1586074c19985690eae24cc3d584c316d2309c14986cb181909a60f181df020a051c56189ef0162077431783e904d230bc37d87a70d8e303405e808d05ee3c4a134c20903be04140a389ef078602c430e81dd07ae0784134860f0d9e302c5cc8735183604840808f2f0fc23bc2367c6ad03c6077c0a38ac3181a023426782a10ff6053c2f083c31346074c2b486cf1266234430988b512ce21ec2048275098e384c068863f0202083400d88148d9f077c1ef86250b6a30cc39487c48c1f04140a381df041218741eb860e84d3082408281470c3a077c1eb82690c1f1fc43f787230c1e302c36785b518661ca63bf82288d9f04141e185690666078c0ef81471586133c15087fb041217840e983df0c4a0fa43b588d5126618fc4c28bf10ea61c043e381b105ce0dd44928c128c1f18741eb87f103c6077c0a38ac3099e0a843fd89ef0bc20f0c1f281dd03a60f7c31283e903c22e6439a8c1b024230ac08083251e46157479386e11caa1d643e38f291c0e06c2134c1470d9e08a60ef89ef0c7108260f181df020a051c56189ef029e0f0c05889a303ba0f041d281a703460e841ce80c9181a306c3d38b99185e302c26785550042006c40b8bf111322cac108820916ea3dcc36787e118ad04160ee81df020a328c3078e3704520e941d080c90f4e365a114c1df020a30b40ee8ca314c618bc1f4860f1c6e)))) (q (q (ReplayFast.packedGroup 6 0x298c76487170e9603220bfc1b9104e078c57781e1172a07746518a630ac202c433a81d303be0f34192833306561a0435a8dd7173203242f5817f0e261c5414a8e330b86158c3da881d133a017c03089331abe02cc267869f1c6d05fe0f08b9506661ad41978d110796298c058862b07ca0f7c3128321257e38dc3e1817f052906e605883df0c4a1c040dc8e3b0f8619bc40a41b983c62bbc45a8d5f00be0a640f08b9503ba328c2b085c312461ad42b483330a3a068c0dc49238e02078c57788b51abe0a640bf8e370fee209c0f08b950ac218ac1f281d30ece38d4190864b1a2238841978cd5079d22d6380882703c62bbc0f08b9503ba328c2b080b10c560f9444f82950fee170c45683cb053a0a846888e3706421a7c35a8e290ad2132403080c5039221d40d28b91025522b644f829503c62bbc0ee8ca301621874317817f1c6e1a7c71484c900c222b441080cf011602340478d971c621b2c25a48ad83c62bbc058889f052a05fc71b869f1c52209c43b818a82ff170c3fb882703c62bbc0f08b9503ba328c5318561016219d431583e503a6077c0c184cf0d6a1d9c71a863b166a259c4b4897f11722da40bf83251a221a043e88b991c4203242b385eb1259227e41381e315de02c434e86a11c6e38a403085c1113e21dc062489f83c62bbc26782a1016219d430e862f104225fc45686e70116125c35684b51c61209e1bb837b1c76357c0588697102b298c31c47b18f6a132477040cb8542133c06547ab8d3634c23d3c4cf12ca2cd23a9c5610f4602c476487010cea07740ef81e113de1c5c06487d903ba077c5eb83a50bc2078c56183c30c560f940f081b11a6216d43d6899313364bd44bf87db0fba1c8c35687650c762cd4617864d0c961d4c5f847a381623b2438085610cea18ac1f281e303ba077c0f0814b02a22afc4f68b030e2e03243ba85df07321dfc5f4836f0f5e264c4cd92f512fe1f6c3ee87230d5a1d9431d8b3517ca1934325875317991dfe0f081df0fb11dc60ee81df0ac202c476489f10e2e03245f1839710ba1c040e9834b1e0e1c4c60c832b139a33ea3a8c1dd03be31540a28cd2804f07740ef85610c3a0f5c3f680c90c560f943b2885d0162078c0f086ed0c9a192c021876b0ea200840138af08ed707740ef8bf9028a31ca3a5c74b0ed505fe010832f01a605fc5b4476b8c560f943b281e315de07845ca80b10dda19343258d110ea7010c01087519db63b5c3e58ece8e9718bc1f487590e573a1437e47178c3a0f5c372ce850fdd1ad62b086b51c710a562b081dd03be0a52367c3990fb51ad60ee81df13051a062b081dd03be37fc6498147183519fe498870e8cef4afc058461195ba0184602456183ba077c0bb8f348a0f12246db44c78cda1bb436b449385421b9a243c2a1099e25aa1dec56919d50dd63e58732865b0afc24984f6816307740ef817701623cd212bc25701a509ce11e81fc84d31d6432941858eb219520a4cafd08c5041e3318e72820b04143b8876f19b104165538ca2816318ac1f281e303ba074c0ef83df0c4a07840588105020e05440a58b03157e05245f287fb0542133c1ba81850d5a09a406486cf07321f143ee8be9134a26a497a85b506de2ca44bf88d10f62131c2b487010c761d9c5f34269830a1ab41ba81df020a041c0a881e303ba052c55f814917ca133c3fd89ed03a60f7c312826704d22e1c4b389330b6a2aac5f44269820a041c0a8814b04ce06141ba81df03c6077455f814917ca133c15087fb03c22c0c058862b07ca074c1ef862507d218ec13487230fc21f147ea8be90b6a0dbc34088d3125624cc2ad8b29186e1ec4380876717ce0ccc31f832d079e2f345e9839303ee2f54189824484d3077c0ee89ed0c3a0f5c17b87ec841336c4495418583be0414083815103ba052c0a48be501620f7c3178625030a1f1c5f482090f2e3f5433f847d17b508260ef8105020e05440ee814b04122f4c31283df0f8e2fa41b785b506ea078c55f814917ca133c15087fb03c22c0c05881d30c5e0fa413388d3125a2ca441087b30cfe1a045ed855b0906099402d81f701a600845e64209820e077408281510296077c31283df0f8e2fa41b785b506ea078c55f814917ca133c15087fb13da0784581861d03a60f5c19582090fe21c8c133892b11aa30dc1c9832d17aa2e645f3426783be07744f681e1160615742b48be10e6a2f9a104c105020e05440ee81df029618941ef87c717d205245f281530162268c06487971faa3f6433b867f0d6627420c2c37503be0414083815103c607740a58abf02922f9426782a10ff627b40f08b030162074c380818517d216d41b787b1133a24cc2b1855d0ad22f7c5f08be70e2a1cd45e980c9065618420c2c70106ea077c082810702a2078c0ee814b157e05245f284cf0ff6078458181d3030a1c4c38b8be717be0ccc2b485b1125630dc3ab863b0ac1061631283df06ea077c082810702a2078c0ee814b157e05245f282a10ff6078458180b103a618bc1f483d717a60da4195818501920e641e78b69117226b43ee86b517a20a2c04588ad00b6120c1338bdb00c6156a0c2c1df03ba18941ef87c513da09ca0a4c105020e052c0a881dd03be18bc1f486fb0292177c2ee80c90d8e2f720a4c105020e05440a58185029207740ef89ed0c5e0fa437d86e517d2) (q (ReplayFast.packedGroup 6 0x30b40ee8be3072e27c405881d302fe06041e7836b258a30120c0c1df004e27c405892bf1d6d05fe0f081df004e2c444f883250656307c60c8b99035502ce0a281df004e30b42b081dd17c605341cb81e315920a540bf86010b7e060405980c90f2e062c1a680d1108606e497a8872869b07840ef8b1103c62b244d18023003606ee68a8fb2837306040ef8027185a0a541b787f703ba2f8c1cb81e1162202c433a862b07ca074c42288b916520f3c3d783330e021d8c35a418b83ba077c0138be303c62b241f483d701160234608828b004e077c0ee8be303c62b240478c4d011a30442b080b3019206040a28c2d016219d435686cb07ce37143a840b383be07740138be303c62b244f8861d07ae062c62680b3011a304436986770fdd02ce01381df0316313414a817f0b7631440ee85610b7e02cc3008c2d06de1fdc0a28be3072e078458881e3159227c40e98cc1183e2e6435a833310320f3c410888101a206ec00c8023020630e4629841316e5062e0ef8027052a05fc2dd8c5103ba15842df80b30c0230b41b787f7028a2f8c1cb81e11622078c56489f103a6023c6608c1f17321ad4199881910420344067802300b62dbc61c4181852a07740ef8027185a27c42b080b10c3a0f5c3b4876f0dca03220bfc1df004e30b414a836f0fee05140ee8be3072e078458881e3159227c42b081d302fe1dbc0648181189a023c2f48cc1077a307c5cc86b483031da430e83d703ba077c2b08295004e30b43b780c90fde27c4394417f83be009c616836f0fee05140ee8be3072e078458889f10ac202c433a862b07ca074c3d98993133a267c97a8b69064a0ccc1958c1f0d6a30645cc80c90bd61f6c49987230ac614ac3b1414583be009c61681dd03c62b244f885610162132426780b30ea21a4431c410581921b1c3f740278ac202c433a81dd02fe21740a281050302009c1df834d11421ad42b4818b052a22fc1e48999172204bc2b0817f028a07740f18ad110ba04140c08027077e02c433a834d031622fc14a83c9133a335465a899b12fe0e546448393192a00640108c731b6618ec3278b350ea1062e2b0817f10ba05140828181004e228435a856903ba077c1cc80c9072a32241c98c9503c62b441b680b10cea18740e9862f03161d4426781b90ab61a8465d80610b820f2c4b388b91266033c24a808b198a1b4c25a43cb83c6077456884cf07d20f5c37584930c7e1ab4639825584220a1a0dcc4cf00be0954457890b1172257c06986eb0032008431d8db318e5062e0ee81e315a2077c34d869d197602240308ee48303078c0ee856102fe051456880b103be1fec3fb875119ae1a6c34e8cbb01120184755410583c607742b0817f028a2b44058861d03be0f5c14c82930542156c64487510d261a7408286c90f361fba082c1e303ba15840bf814515a20a843a880b103be0a642ad869f19761a7445f829506da19d408283c9133a1e640c5402783ba15840bf8145140e0db442e81d303be0f7c31280270c06181c2ae85630ad2159c6688ccf0d6a32d439a897b01922da445887691e0e1c443e1402783ba15840bf8145140e2174058867503be060419283330656325435a8c91173203240d58295117e1e5c78383c9133a264c97a81b90bc6334439c80270fa61d420dcc1e303ba15840bf814515a2074c49984cf0fb61d443918026835702c41ef86250e26060e76887c28303078c0ee856102fe0514568836d10ba02c433a862b03a6077c317881916d233ec1e7897f133e4abc5be8cd5196a060c3d481810356235445f85c1016604bc34d80190ea2111c31d80ca835715840bf814503ba31cc65a81e315a20db405886750c5e0fa430081ab0dce1d4432786fd03720a543d981050d8e1b2441f8cc48373078c0ee856102fe051456880b103be1a740d7855a8357022c0ee856102fe051430e862f0d5a127425a8cc48303074c0bf836d19f6060c5b4899f103225fc41081e303ba15840a28ad1016219d430e81df07ae0604067860100be01842ad80b30d421a7c14a87510f66124c3b481050d5a1fba0c1c1e303ba15840bf814515a20db4058867503be132426780b30ea21a7c2ad805f0f9d05fe2b080b103c607740e981df0c5e0fa40f08a6319462e545778827037205fc1e586b50ff215a40c18ec90e2e03241d281ab1c6e0f3431d872a8303206446a88210302033a0c1c1e1172a0f2c35a87f903c62bbc0ee8ca314c6158405881d307be189428e8e37030638ec3a5d2bf0f8514760ee8ca314c61584058861d03be0f5c28e83a5074203246cb86c90b874afc3f7451d83c22e541e586b50ad21fe40bf81b9104e078c57780b10cea074c0ef862f07d20f3431d86fd0a3a2da4456899f1abe017c77980890d360a542e187b48a3b07845ca83cb0d6a15a43fc81b9104e078c57781dd19461584058867503a6077c14c82931abe365c44f869f0d920a5471480c90b861ed426485eb1dc10f363fc8675128e1d5c71d89870d3a2da414c8d5e879705fc0dc882703c62bbc0f08b950ac202c433a862b07ca074c71a83cb1d6a1d9c31d80cb1c6e0c843258d110086008476943cb8ac238d40bf81b9104e078c57781e1172a07746518a63016219d40e981df1d921c5c06487f5079638dc15081ab16d2181c2b1899f1c661ed43888e3a879707740ef85610162) (ReplayFast.packedGroup 6 0x74c1eb84870d5a170a0bfc5610b12009a0a2c62f07d21b1c37e412987921d2c0d840b3804e158405886750c560f940f181dd03a6077c0f080b3028e16dc0a58acd163e27ec653814502fe1f443b38321193218ec0948ca50ace1fec59a896719aa24cc19285df10f21a020bfc145004e1584059814703ba052c65389fb0b6e02c433a81df0c5e0fa43808ec90e2e1dfc06481b10bbe34c41bd87b513264bd40bf83c116121f7432686ad0df905fe38080b30ac2009c0a5814703ba329c3bf81b106f616dc05886750f6a266c4bf899325ea077c76489fb0e2e032469885df028a078c566862b07ca05fc1df87db0e461d9431d864d02521bac652417f8e0202cc2b080270296051c0ee8ca70efe06c41bd85b7016219d43da899f03be3b244fd871701921fd40a281d316d205fc1cf868082ff1fd40ee89fb03a60fa41eb8b69074632041088e85050d051601385610166051c0ee814b194e27ec0f08b1f03c62b3405881df18d600840a28ec90e2e1dfc0648d3111ea3b6a0a2c561004e02cc0a581e103ba051c58f81e3159a008414e8ca713f602c433a862b07ca077c3b38129028a034c02f80610ab6326c34c8638828b07740f18acd07ca18ac3b381290c76078458f8021053a0cbc42388b91722259c3758ca50c96062c64c4129899e1334652864b193102ce0138561016219d431583e503c6077c0bf8753028a1d9c059818107862b0c09481a5099e1334617864b184506960f181df15862fc4010829d034a0342094c1e303be2b0c5f88021065e07745eb83e50c561d9c31d8675011606840478c27035230bc59a896716fa04a20d4c61d03c618bc0f0864b0dda010c25b8ebb0a9210620d2c1e303be2b0c5f88021053a0cbc1f2862b0ece18ec42388b91722259c3758c2f0c96308c0c5c567025d06061f2862b004e1d4c3b3863b028a1c8c2b080b103c607740ef81e102a22afc4f68b0303022f34197829d0042062c5f2864b0dda010c5ec8ecf0ace13340d288a3044e06a46e380d08353080c0ee81df07d20f5c045826f051a2f420d2c1df03c6077455f84cd03c22c0c2b3861d0c5e22e446480d10856022c202849b096e2f720c5c1dd03c2077c2b0802702a22c0c0f18abf004202c433a8b3512ba259c97a818b04ce03243ba86ce83172df4197812e81671584013817f07ca18ac3a987670c7602c433a81dd03be02cc3e881a502a227b40c541a59346078c0ee81d303be0f0c5618bd7185e308c0a785e10ff60a842678b350ace008c4b388b9119224cc069842d0b6616c400a927683170f9431580270ea61d9c31d8561016219d44d181e303ba074c0ef81e102a6054455f8b0317ca2f643fd82a1099e2cd42b3802312ce25fc45c88c901a610b400a800711c6060449685b31b390606013856103ba077c2ef85db01921cd45f0417f83ba077c605815117cd0516013862b07ca1d4c3b140b3804e18ac1f281df016630c43a983208167009c2b0862b07ca07740ef815117ce1e8c19040278162009c059856103be30b40f18ac905421d4414c8c050d261d52095c1a103522d9c09640b383ba077c0138be303c22c440f18ac9185a1584059818101160684046808f182231340d2817f078a0da460c81ab0d6a15a409580b103be009c0598181011607745f181e315920234608808f189a0694616817f06d230640d586b50ac20dac602869d0ea2032414a81a9028a0e5c33a885b10c24bd44bf834b0dd618fc3b5417f83ba077c2b08027016606040458be303c62b240468c11011e31340d280c90fea0a540d481a1185a0e5c0f08b110c560f940e9818b069a1ad40bf88cb17164bd45c887db025a1c8c2b187630e2231421a6c56906662e4a0d2c3e907ae1b4c145418b852a077c01381dd17c6078c5648561016630b40a6839703c22c444f880b11346074c010802300362fe461c881703161ad43fc833303490d2e0ef83e907ae1f6c3ee87270d5a307c108828c852b077c0f18027159207745f181810ac206840598c2d029a0e5c0f08b1113e202c44d181d307be18943b4834b0f861c5c06487f50ee61dc435a856906662e2c5c881b902590606059814503be009c616856103ba2f8c0a6839703c22c440f18ac913e202c44d181d307be18940c0876906961f0c38b80c90fea1dcc3b886b50666206441080d10373006c49c418183be009c616856103ba2f8c0a681e11622078c56489a30302008400d8bf9102e22340dc836b06d230140f88c1903ee3d2a0dcc1e103be009c58880b303c62b240c0802117f2008c61c818b0d6a0ccc3fc8c2d0ac207745f189a3029a006c40b839713e202c40e981a591962e2c97a8c37257e07840ef802716222fe461c818b0d6a0ccc2b4894b185a07745f1839713e2158405889a307be18943e187010e2e1d5c06485eb0fba1abc323418b83c2077c31587d90fa10606059814503be009c61681dd17c60e5c0f18ac9016218ac1f281d301a222e40c0818b0d6a1d8c0bf846d1d92306475b8369079d062e0ef81e3004e2b240a280d1117202cc61681dd17c60e5c0f08b11016218ac30e81d30ff20ccc2aa83cf01fe040c1b58c53180a153c34b92528303077c0f1802715920514068884325ea22e461681dd17c60e5c0f08b110ac21c8c0c086b50aaa040408181a5183e314c3ed873b0191060605981df004e))) (q (ReplayFast.packedGroup 6 0x2cc2b080270036052c0ee81e103be054458183330ad2078c55f87f9016219d40e987750bbe0e640658be90b6a0dbc3d9899d133e24cc5b484c9099e0a645ed8be50d3e156a065c01b0732009c2ef8775016615840a581dd03c2077c0a88b030666078c55f87f9016219d431581d30c5e03342d98bdb0d361a845f2855b05420dac0658b690c7618f44d68bd90fba1f6c3598725087a2f742098be0819b02c42b080270036052c0a881290732177c3ba87c9016607740f081df16060ccc2b481530ff2074c1ef810517b2234430992f5161a1f743ed87230e4a2f8406681dd03c2077c58181e3157e268c315861d0a96153c20980ff17ba04b435c81b88253077c0f181dd157e13242678bdb0d362f92082c01b0732009c2ef87750f9202cc2b0814b03ba07840ef815116060ccc2b481e3157e1fe4058862b0c3a074c1ef8023099a234430992f5161a1f6c09687230e4a03fc5f0854f019b3b44196401b81661fe401385610162078c0ee81d303be0f0c2b48333020a3b2400d81470b6e2b344fd87170192177c0c0802703ba077c2b080b1020a3b2400d814713f61c5c06485df03c62b342db870101660f0c2b487f90cea074c0668467099201844998593133a3be43d68089258a06c2066c0270ac2006c0a381dd03be02c40828ec913f61c5c06485df03c62b342db80b307860ccc2b487f90cea326c066818b03ba078c56681d3194a133c10440cd83ba32640f18acd0ad21fe4315862f0032008463581a5088d006e05881051d92158401383c31346078c0ee81df15862f5c0a781290046006c06685b30b0e06ea066c0270ac207740ef8bd71346078c56183c30252006c0a788170046008405881051d9227bc38b80c9074a178438080b3066615a43fc867503a603340958985130e24cc5b484c9099e3094617869f0d360b9a095c94b066615a43fc89a303a61d5c32386af090d03360ef81e31586158401383c30252008c611802117e207745eb80b1020a3b244f7871701920e942f080b30ad21fe40e982a1052603346178c0d11a2193c5a78144825307740ef85610162041476489ef0e2e03240138bd70bc2078c561870101660f0c19985690ff219d40e98129025630bc09783c705322ff434f869d184a1ec40d8412f83be074c1e181e3158607745eb85e1025630bc1d28183099205fc3d58c2482570a8426781828253158405881051d92009c2c38583035a3f0a082c1df004e15840948147016204142da85b30362309434a8228820b078c0ef80270ac204a40a38ac3020a30bc26782a10bc2053c05983c3066615a43fc80b10cea268c0e981ab090e1e9c468861317e218ec5a78409025e04ac00d8145181a1ac449c412b825603420a2c0270ac202cc1e1833307ca0fa400c824b1b66080c340810105f904be0598561004e0f0c2b481e303be04a40a38ac3020a30bc26787f90bc2074c3098409016219d43d3863b066606ac5f882a1034e0e841ce80d1181a1a0400c8db2820b078c0ef80270ac204a40a38ac30bc202cc1e183330ad21fe4058861d03ba074c1eb8227020a2fc40a2861312661024586899d025e2ff414c81a9184a1a6c0d181b105ce1da43b688d501920e843f786c9181904be11381e303be2b0c1e183330ad219d41f283e90d3a06c44948c1303ee04bc00c8023049a193c61141a983c6077c561862b0c5e0a6403180d30032008c611864f088d068e113867503be1a7c34d82e70f6606c20a2c0270ac204a40a381df020a2fc40f18ac301660f0c19987f90162077426484c3099a30946138c230d3e193c5fe8145053203241d281a902fd04160588561004e051c11381e303be2b0c2f080b307860ccc2b487f90c3a07740e983d7035613242618c25184e1a6c0d881a30ed21db408241a3828e077c0f18ac303a60f0c2f0822703561324612869b03621a7c1738021053a19d40bf87b3034626645c8812c844f077c2da85b303621a6c61241ab80420a740c1c12b0c261024068417f83c6077c561867503a618242648c250d3e1a6c17381b116d2267c3d941298166158401383c3066615a405881e303ba077c5668bd70b6e05fc63580210252060c26484cf193632940c5c69f0ab60ddc02f8b5e825307740bf8c6b03c62b3405980270ac202c430e83d70252132426787a5193632943f786910d361e6a094c3c303ba078c566802103be2f5c2db89fb066615a43fc867503a60f7c312860f133e184c2c5812882ff07744fd81e3159a158405881df0c5e0fa40bf8b0905320a4c2ad8c810d3e326c264818303161b2437e417f804e07740ef8bd70b6e078c56680b30ac20f0c19985690ff202c433a81d302fe03242ef8181193206940d481830992133c2618c9b194a327434f869b113a156c0d88c8106ee1ecc1d18e508307158401381dd03be03240d485df17ae16dc05983c30ad21fe4058867503a60f7c3128933133a0f240c181b083530f7c31287690f8634c20d2c1dd03c62b340e9863b0c9e06920c0c023099a08220bfc02703ba077c5eb85b713f6078c56680b30ac20f0c19985690ff202c433a81d302fe060431d818b034b1e9c652418b8c3a0f5c37685c2830307744fd81e3159a18ac0e9862f07d2060465286fd028a1ab43d286c9193a23443098c81121a2c343078091093e248400c8405088a32620c0c6750c3a) (q (ReplayFast.packedGroup 6 0x3aa40f849d59d1a1c724e6c7f10f25181e30381f0933f17dc3f749658cca238c4818964933b01340d0899b1021228e02681a1114620423b9c2c30ee51ebe00a87ae93374a540884999a4ca25dc1ba498393aa260a4cbc04f210d0a5e14b89ac93271d6438e498f8eb21cf24c3c59308c5260e5128dcd045e2c6410b81ff05460ebc6be832292ff12ac72b496588de01444b2497d9bfa08c40ff8d5703f925ee6be801e92d70eb43f84969809e42424b3c4ab05023604517477f83ce1dfa4b2cb8d07fd257e2388e9a92bb0c242c5464188ea0944320494783ce49da051c26f014524d600a903e9257037c1914929802210a468a48d18c3211f223dc01711a111e623c847a825319840944925849e2112491c66910f924862378665121524362338caa895312a425183529163199423781e51161242e58a8901171a32aa1e7c001162a245c1e7840291eb014489446b98d72100a478c669092e36da46cc66923f123460f28938919319a431a48bf89fe4802259c667096522e644c820c914311bc45048b581aa020a3b6cb5309560a045178baf115e1db43e648b1802e368a457cb5309560a045178baf0f9a00dc20b48ad8b1e2d2a451c86d02b9228668c85190832094c20e8489132d227e2918cb71601227648b89788a6714cc21a8418912b0ebc142488b9232238c444cdcf080122062918c6090f301442c7866524a114b6028852c90e701442488ee71d65218619d876690bb0eac0e643798a420de2423c491197225ba094c6e10251115e29089390c6a23b448b86e508ae13ba422c4671699210e22a84ee907f14844c0482784762eba40fc4911761207627f8c6082ff24444879237248e05fa40cc4230d61205647886b0900f01442c78b81100713fc67447fb920638b2012c02524a91e9e0d087a68ff32be409547f78bfa07323eec4891b751f663f0879c8fa713fc6b947d18092001a3e7c6b124f635ca3dad039002a45823d9c4230f63148427f8c350d611ebe024881680d31dc403447ad875e1b5a3d5c83d01391ea624d826f0dd11e9e29381108f4b226491547a391b229023ccc21d0f1f3aa40f9472d884a1cb209ec13d08d11dfe02689388ee71e7c3044771818200fa373c4890dcd1db615887248ed7035404047558f42386a3a9c2c303e51d4629b884a8e97148493e86b08e77109421190128e6b13fc054472d9d2e2eca395c0111ff91ca621190028e4b085410c833704991c5e01e803b083a086c6b346418c6a37045748b151282498c655868b0c823ae2303c6070d151c3e18e82168e0f13fc8b044958a42125235ac42509fe1ad2377c42508190d362c780510699051e2118e97028d04a635e812910511bae15383228dcf09ac92a46e58a421042371c21b175d1b4e2908e9d1ae51b3e40381808d930ed40e646c788ce247a35ccddf11b91ad62008b3f0d63148420746978606086223dc47b06a51a4e32580f68d2317bc73d468580a241da340c131169231ec08d467d831a03da33dc66511b119e615782b5010919de1c28264853719a414d464b867e15c4178464783be078c040463f875208d4191463d9ae600442128d9a8c27199484a460f8f421dea304c1f50d1a181e4a088888c07087c84943bd802e0ef22ffc315118517ae21280708bd3322c74d45db91de103a2e1c6270aa516fe11d82168b770e9c2d64133826204cc08b821704320a9412645b586122dec10b45ad875208622d5c7e10f25162e11b82168b1317cc0e545878f861aaa2c1c3b503a115a6287819901f9158625086ef1b0115760f081df01e9156e15380e8886714bc219841884c3098412d83228a5b163c231452b86260af2292c1e510fa005c249451d8862105a28dc669212d12de84b86672139127e1a482be893b10cc29a841888bb11bc22e4487843e121a24ac49312322602249c051000d121e17d820d1c1a2c02236c5310a1613d2228c41b11ca103a222cb3f1c0510b62118e970801062e211818a88571d1c4254409886e10621f3c58f00a2496a1e7c45109d90f3667f8462879701445c143c992aa10021e3c66508de02a21dec3c7077a100c47188df111e251433d81f4877b19f433c81f5077a1c3a1e3c01703ca499443e80a9128a223c387868503e90f1676e887c878719ac84e43c1889e114c1a643bd928a222a1d0c58d0cd649ba1cec21f084601c21c9d09d0cc642521bdce710a2d0d3640784ec818f076c063434b8cd23b1a199c6670e590cbe0ed87a8865b0e9c72e4325809e391a190c1d50a350bf63328cb085cf015429240a9802e02a214ec05116a10a560f289a085270794663428d809e317a097c2a1025d092619b8e448187003406140cd8e260332123c24907c6091a133c6711d3108a633686e2844f014440f4209868a0c82058c3ad016106ee1d88eee837315d477641b1877217fa0d5c9d51ac506a61a38706834f15bc40141a5875a29120d1c5d70a59062e27f81839c06147c61a4181802210a4200417f881a112c1fe415389ae039a0a7c6ed0ca9051e2118caa828b126c137898e825f133c06788bb092504b62d686150b5504ae293840e825325f444a4105862a0af2066c38906821f0c30f8766819717243e140c985460a12059c25f03f902c63c780278be21fba00dc1dd03be158405980c9004e006c0a8814b016227b495f87168167) (ReplayFast.packedGroup 6 0xac45c480410f8615cc6c6835303821c0a3b7c3dd07b20afa0f6c06f02623c5a0b5cb0b06450566390892a821b01bc1888f1682130ab401d406f85de0434022815900de3024084406f9eea005c7a482dd00dd05660f381e51ebe260c7a4410d80663e040ec82ef021a49e47bd89831eea3bec2908f49002e4a540f28c2111d6013c66f88191dfe3e444138f86821b00cc7c082ef02124af4488810d1f2e49e47bd87d31ee9043617082ef00663e047af8109252a225c47581e703b2074c93c82bf1ef62b647ba820d0a423d24358821b12de005c20e8eff184200fc06a804b1dc501be0ff821b045e3d7c0849295112e0832019c2ef02d63ccc0ac82d305b200cc037810d01e63bd427b410d83b2075c0e981db03aa2c0c55a83b110260364191406f87e632d40ec81d703aa03c409884f509ee3c5c28c8581021a4bac0ab403385ba3d240f28f3307e607640eb81db03aa48b477f88130ede2c0c55f80f1026200cc27a8f17179a002c28c899d00de07b45e7476f87e607640ed81d501da2cc20acc16b1e660fcc17782bf0692056427a84f701fa03ec28c858107023bd4098922d1e2e2d6c77f415982d62c6c15f83a71e66075c0e981db03aa0bbc28785111eea3e5c0ac84f90a32069c3b783830f8e219c5978e7d193627ac55f813b02620c8c78b80d9133a3bfa597c3f303b2076c0ea8b2f01de2cc655b806d00152cbe0eb81d303b6075407a8abf027624aa433c015002e3b8c9558f4882b33dd415f834907e63ccc65a81d903ae07542c0815910d2219c95e8833165e3bfc5988bd301ea04c476a8f1697a7142c0ec81d303b607541c080ef06ca2adc07083ec96630fcc7998cb51eea07540eb82bf069205644338833165e3bfc7718e7d002a03d44f5813111463c5a597c3f303ae076c9168ee3002a32a40334b1b857e0fcc0dd881309f213d491688231cfa05b609880f482d70fcc0b682bf1e022e246d581ad09f213dc6a98f97034e1f0c0b5876f83ae075438180ef17a62fa43828be68e0707640ea92d3163505b61f981d903aa0b6417082b71f2e2acc2d180cb1f3e05b43b780f301da13d45938b31034e1c0c597476f83b2075c0ea8b0317ae2fa4078876f09ea1d3c5f54ab3856e13e427b80f302ee05e402b8ab2996b01240268ee3245a3bfa658c50d09ed325619c8c9496ef0ce45bb4ca988e23dd20a3c1e5002e108c0a3840d246e3c0c229893a994f0e2c64d4bcb84ee2f2a652c7b70cde3b243ca85f10b8a169a651c3071411328613f8d6e993f0af415f833707b100be4178b15005e30342004c9d8a2213dc27a89930bda30cc2a94c9b81ea03ec2e8819c99330c4410b4c958ae22dda649c5c50be20d4a648c0e5047e10e40214a45809a2912646cc8d0b1e164c9094c8da27216348994a0f941e444c2c6910a941f164c8c54a0b85b20ae24fcc9f914161c9c5074c8b8616084a644cc892382164c88c4c898b1a163c88f46cb89aa1b2c73c47f3862a1d12090c7f30a860c5408280f10241282616982bc94030c4c3a246b3941e28043598a0899030b0478282be8a9f15442a7856d082d232e0b983b105811fde05b87f701750da61b488ca98f7138c37e4c778bae0672639c2d90645232e19488ca98d70c44109422583ca079c11249ad8bfa02b40e548b7916e26b262fc1310239316615a80e698af073405e4c55857a314e56c82be98730ebc154832292eb230c1b18974986f10dc11e8c668b5719c42d54c35886200fc26b841698672fcc38e4c31809611c42314c2f866a0cec38d452d8cca46821a8c98106a214b25e3c5ef06a519ee33d8bc6985710bc700865298534734137919898470bb40ff4c1f808e40e2478c04f11e1211e02788468f53079c3d443218fea0c824b0c01712c1236633288d8983719947274c138b0205ea608c18d01e930360928cf298170fc4916456192ce2ebc2b086ff85661bfa5f8c66f0e852f963db8792921b10744864be3809a423a5f0c4fb058603ea5efc4370cb12f7626f8e1097b7068483d4bd9846a389410a4bd59cae102421b823b0bea19642b7854e9633395c21b823b16312b465688af897a31bb43294139887604e25ccc51f17212e563db86a495f348dc919840d15f2082a5c9c4ff18752e4600b8da0971b18d41e78938971719a48c14b8385da383a5a0c423168220625c0c4fb0e3d2df6211821f02812dee3a3865896eb07fc100822d04b12dce0259048821307540ec810896cf136c5b34b698cb22d9e15986fa96bf23b448b86b107f235ca5a8c3f5080e117a3e8c0150fa12d3e3ac87188c1f198c30740b3847a02ca5a5c66b23c12cd6290858d091e49fa555c58f00a249bc555924e9657147c2478bb09653123c25c47778f961dda592c58f19b52c7e107907696330854540803e915f163c48c89031ba2336a2b0c4ab16a628bc14088af082e15b42b08446962319a48734b0d89c2111a584c66b21d92bf6376865695f3086c72f4af18cd2479a56ec58f0cd249ba4ccc66713312b4636f86bc959b1db4376896695871edc38f4629834218a2283c635122e141a555c3fb1271141e4c0858f00a2141a553c66b23d929160d0815c944b19ac90449fb8cd647fa342c04f0d09222e27f888a911313fc44445078a32141c12949f184be2d324f7c4ff24dd0d2e027834a93db19ac334910083e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c3f8848f0dbe2652010c6830d6e079410a827922d60a9c15487d5026603941778311062643340fc81e522de268c3f886570caa458c2bc84370ec63ff431191710f96279c50e8021138d1fc629386570caa10743a387f88fab0c2c58d46b7934625f2138c5791b19049e56e812704e208ac5bb86b68efb13e427b856b0bea154a3a6ca9314aa1c9c54b46b785ba1ada31fc7c10f8e165c31f46b784e208ac0fd463f8b9e13da138c2dd057a0afc09983d901ca03d2093cadd0266049c13883130a5606943b642718eca2004112c57509e906961898682824f04cc4d18127062614ac39f82c106fa0eb435b412795ba04cc4d181a5024e1df43b6417186221db2093c1e515ba18fc8b481a522ce0a441ea81e522de3d347a4813301ca268c3418311056e4334093821504f2007c15482a722d607e43708a6515522a8c5158a1b138a1f543a6836b0449049e14881e51e9a3d2415282b3055608cc7fe817103ce27945338a43154628b409383950dc20dac45982708c7f0fcc742863e8efb0c2c639476d8266268c593463f834a18fc16085ad05820df409989a30d6f0c8c341c217054a086231fc1e522ce06940f2830b03f245ac8b783f30c7e1f2c95f91708c7f07940b88aae890708cc0ddc277042906960f2813313460afc15e807b074e43340d291630906122420b82530c7e2e241b0910503760c8c3598bf10d051ace13c821505663602341c1e522d607e443186b70d6609dc5ed463f83ca459c3f881e5034a458c8b791670e8607948b882bf0cda45a431f8383119d18fe0f2871b150a45b2241c1e5034a458c03d90cd057a0afc1d3834922de459c09989a30eda1df48b887f10cda45a431f91051e020cb413c8215153e0acc6c084a1119e1a0c3688e3d0905233e3e08ccb19621f123f8c1e522e20af415f83a722de45ac0fc87cb155e1d248b685110e391df60f291670f0e19bc338871b22d245ac8b686e10e922a0c6b68aa28edb07940d2874322c518fe0f28633044e164c47f886d132229143be907b0f961db48b5442d80be253a0d2c1e500f643348b791670a4e0694216460d87060d920d2c1e5034a124483d41a587e618e424482bd057e01ec09989a30c1a0a045d782f70cda18fc36d81a50e9e13e231fc3a705660cb4681861909c6315a306c1e5091e45aa216c2bd05de07940018aff0e9245b438e84fb085a45820fcc7f10c1a17dc27c41018202295a0b8c74905c245b2099c30314110396072830303f1039646789a301ca05c4188807b05820df4099863f04312c3e1d483228267233c0b8807b05ba04cc4678171161e01ea467c5710aee13d20b8c0e5024a268c0f282f1045e08cc01c823b219a459c0b88519119e0af4593c2c105b22a562dd8322919f268c0f282ef06160c4c087832322de215c16c8979057e2c041ec916d0a2203f20b8c4f5083203c4288852b057a36345ad40e5824a268c10b830b06220c4c5938b310aee0bc4288850f1b1a233c27c80e504a63b645e340e581ca0fcc00582bf09f205c44d18a9506460d941f6843916b607ec5bbc2a304292d6e0f2916322de43348b691670a4e1d2454940e587e6002c15f84f902e2268c01f8419152a0c8c1b280e507d92a560f2838306fe318c8b1916f219a45b42938a9515261c1452648cf87e6002c15f831105de268c28c8b77119e00fc5ad8214919f079420e81ff22c64334467840e96b70d2418882ef134607940f680a706b20dfc1ab8c63219a441483d91710b262d6a5bbc539186a0d4a598cb27057e085c1898311134613dc27a85ed0ae22ddc2a980fd042a0e042e581ed06a62cbe218803e964f085c189831105de04944d181e501e213dc27a85ed0a3215c42a982dd05b20b848b790cd22da043c42b89791602459c5bb8215086e07b401f4b1b85820ea46454b0f81e213d256ec1e522ca0b7456e4b0b875235ba581ca9f04012b760f29165157b268c62a4abb846207fa501c56d244903ae15880ea93d71bf47428d0293bf15ac2e78352936319bc3388d0092570ec408f81ca91730e243e1489789a211fc24085d30d49219e433921d0b2644ea433c58f0b1a450a413c2a70db5203e0e7861503391bae0af81ce8d5318dc35286a90baa136c23f41ed875e1baa0e9c2ad04c5059e501800a81e727f4005406f89c63162019c06f1e2e04c4079803309f6056617080fa806701bc78b813102b23e6c0378f1706223d7c0f68ee303a63d2400981e500663e0417788270232203c28f8f7b08123e1c10f81671dfe06f45a98f3315ba3e420b3c1671171203e0ec89df101d209e0ec81d5023a272c28c880f801613ac022880e8e0706f4748438b88323dea0e9c1d301e60b7e16f8c5283db01bc78b830d060a03cc0198f810262074c08681d903b6075455b89b1190648b479981cf0be6163c55e415980de0c5478b410d81be36b40ac410987160c8c155810881e73e5c0198f8101e613fc7ba40f3821a3d7c0378f1700663e040ec81d703a6075418a8305061a3e6c413870303da0b7416c8f4906460ac4020841d10ce046459380f31605219e16181d903ae219c7bd851f161e03cc5dd486788123e1c7ba821f00e1209e0378f17026200cc0ec81d703b600f455a8abb0ae61dbe2e885168e0701bc78b8315061a0c147cb81d303da03ec07a81590ba21dbc191819d01ca) (q (ReplayFast.packedGroup 6 0x22023f8c00312451f5600189ee8f47000c470476d800626723a6c00311e11c8600188c88e3b000c43946418006190222bc00308ad1c5e00187a28e0b000c91a46e980063b9a367c00310291ade00186ce87cf000c1f3434d80060d32249c0030925125600184948797000c1e546b1800632ca083c003020d0f0600183c08d5f000c6964699800624e2192c00306490d2e001834a8ca3000c937464b80063a8a31ac0031b6d18ce00189a08c57000c432462380063182259c00309650cce00183328bc3000c92745678006250a2b1c0030d5d11ae0018da287cb000c4e842fd80060bf21ebc00310110ede001880486df000c406434f80062042195c00310f90b460019264859b000c574425f80063702117c0030c69079e001893a83cb000c40b40078006001a0eec0030dd105ae00188f282ab000c0aa415180064982097c49b0821049e0018c0681f3000c45140e5884a01de0018d148037006c315861d03ba0f7c31783d701c900860019276800b093c233862f0c4a11f423f867504be1a6434f807700423d2c93c805b03c6077431c800501f2049c14080b6824f1ab4317862b087e18740f181dd096239bc4fe89bb14e629b4047812e81f3187431783e907ae12bc744828b042a086c7378d6681cb0b9c1b240218c4a18bc23f847d0d3e097c2338f4b049e0f941ef83e907ae00841218f611d823a1c214841d0cae3e22010c24f000b078c0f087168007001400181e503ce45540108303068a085a010c00301ca07948b781e722aa0084093916301f214642918419219a2dfc3288c9881f3079c0f29155000603e4072916f0e8e008415e807b05de188c8664127800603e407281e522de3d347a481e722aa1d1c01084e5080a147c0938701057a01ec17790cd0aa21cc457f8a4d12f223b442b89170d62044408784ef09d6159c25f85e1065616c449988bd0599049e07c80e50ec604062ba8bf281f303940f2916f00420d04170916d192e1d8c2ba85790832458c28f8707150d03964d181e503ce328c07c9155062614ac16082d905a203e40f281e7034a4552001c00301c903e616e89a3057e328c15e83a701f103960f381e522aa001616e8abc8007000c16e82e3134607fc1008005057216ec54f4005845e08ac16e82e3062205ac482400383ca0014072852b22de0084080916d057e0af403d83a705de0c0c866852322c2079403d90cd0042268c001871d0e3613ec1c184eb0646244448792bd248e043c2008125083a049c32c9167030201047fe412783ca08cc11a8ffd0302459a080c0e5057a0794072852b22de1d248b381e50a5645bc18890cd06160c0c17789a317b20c8c8b081e506c245c40108523000613fc5b684eb1222243c95e8973248e043c1ba8401024a45ac20e872117a240e423a916881cb268c0f282d305b20b848b680e506160c4c191916f0e922f648b340e583ca0b848b682d905a6268c09380e505821cfc1d681a5064503960f2916f0e92459c2df81e5219a008429189a3018e1a0c10c8323076e09fc96d874d13f245ac8b8864b0f960404072412785b20b4c4d1868304920c8a002c127149e0b4c16e82d9000a0542124c2c107aa0ea42218c6b0262229a0a8c1e703ca45544d1868304320c8c1d482c0818f1a0c10c83b50645001652782dd03ca0b848b68f4d1e92079c8aa89af0042001400182ef06220c4c15b90cd22de299c291873112f225c441b8857122e24c4087811109de13ac3858125072e05442f084fb0ac616c41b79105069e03dc64188c702fa40e449980c708d6019a093c2c3024e092407a8ec50672079c0f29155057e0e9c0ff81e703ca45544d18b028493049c16189a304920b8c07e80f50aee18cc15c81ff0402260c54f8b0b05e118ce161831116ba0bc2124c2c30a56049c01081e522de3b141778311219a148c398897910ae245c08784eb024a39a2093c2c3057a0b0c093852b03ca09248b7802105de0c4486685230c471cc44bc8857122e043c60684ea85a32c3c10c42498586049c1718249045607fa124c9a302d60ae41c08a9482d70c2c4d1816a824f0b0c0f281e7157a4552010c12703ce0794010915505a2092415e412783ce00840f2915505ba079c0f2802122aa049c4d180f9057d05c623886b8824f079c0f2802122aa4a840f3802103ca45541d3898a81f32c0c0ff40e593a6279439389e680432b744d18133024e008411a80e506460c2c3b682bc81cb008411a813301ca0b6415f82bd07b203d2010c133134607943ea86b700420c8c3fc86230866085410b817120f60a048b581f903ca1fe48b7813301ca0b6415f836107b20e0c8b880f90f9614445588a5122da1d8c3828aae8c532a0402141718c460854135821713461f5409980210646079435b817107e6022c1458e8522d20b6404582ef03ca43344d18323000a0afc1b08f0106920e0c8b89105258206843148a0d10d21e84522916d0b0206b2311c6b703ca458c3198623042918ce0f286b722c6268c3ea813300420c8c3fc8171219a2ebc83d87f10c651fe61898e490a5505c60b8807a8c6707948b7917120f60fcc742916922c6149c0f28633051a211c23985810b2640e4882835700aa341a3f8c1e50c660d841ac8671057605c41c4879b22de43342c08527108d188e13586b703ca18cc8b5821705de0c4418990cd22de) (ReplayFast.packedGroup 6 0xecc10c4a678846299a5a3c46f168d19461fd865097b3014c68d48f791521f7447b4b2387e60bda452c669114a1eaa43fc62725fd1eae027866916450d6e3d583d681af014c0de80d706460d6c68640d780a609ec06b80b6834b328c2958313034a0b0455582188f1b14fc366c4f90bf713d41298ed90bde17146d38352836f094c3a285fb075a1b343c640d38cce08ba011c0230206034c43f81b682d30e040b48c768a0313242804bd78bde13441a94bd38af21d8a5e7c7591326173c38d4bcd90e613aa5e3c27704252eee1e883dd0509183e33182d11322183a5d9c04d0342148476640af815e156a5c6c7491d42079a5c3c4970cd211c444d4b7f856e367a5bcc66b0b261782016c02d04152dd605b8a87017d0ed66b78317076a046a5b6c13116d92dc65e08b3f17652db6020803b09c210f256ec17515ba05e25b2c66508de1c5a5b1c48f16e21c825adc48f05f92d6610f8646968f124431549318b32354a43dc9310599216e74080f6805b02440164397857e3a9c00f41b383660e5c2f2810310b621ec0db4b3182260742593c2b3066e0c8a45bc5df0fea075c1b688b684af06bc02f82568c9b0acc32689ea96371f8433886d6916f1dd46374275a56622dc13a4b1786be1e741d982c08d4f0f441ee828a871b1a8c1c686a690df21bc0ad4b0f874e2792585c383064522ee1f985f10b4903465c388bb01a12c1e0048b64800b00146ed4b038cae194c1528aff868a0c8a413c5e7097e24ca2dec2b5104d16de0278634839301840e445b38b6e16cc62085b1188916ce2d985b918a116de2de85c10b6e3982574c3470afa0bc256ec3ab03a12b662e684d906a52af62be83470ec5034626780d09567458c8ec825120912ac68eb91d90dc2476a557c26f21392aae1be83a906452aa618889e68b5b08040ff82b90b5a2792551c58d0bc12a7e009866904a211cc3708606952f0ebc4bd4a958dda2de2549c8a71c052a1e26b80ea950b004400a8fde95072d641684a818af2134c1a94a73a386088c8ae4a6d837a046a278c4f10e3d1ca680087291ffd29ae1b6837706e6350a4a7c1eb129d299e453840c94cb079c91b83c5089a103252bc4a106a524ae00b91d0839f24ac0e74a55802e36a2528c2ab0d490a861509104949f45242c69152854340c4128912881a30a8406845a38b46230c5598b88948717bc1294073826203d40398ca6823b06f408e4a2d8242150c4e3816f09f10eee1dd8dbd0a82186c24e85ef0d223b642cc8352935b17cc2fc84f8914348ac94b81109127199c59e4237846608dc19147d98ce21f62348c4f50d2213e2074c437007d039e1ed833d193501b624485fd015a135c4d68d33039e39d41e983d507620eac07480e7169204c428c8a2d008a01b407a80f7098212c425a82c309f6277c2a0841304321e5c020821b1126091426389fb148627ec4509145229a29362c686349143228464686349143228452649fb8cca27ea526cd1305fa461a521cbb122ca471c1e391e4945b49e426b84b0945712446e14a1d88460ff250dc4d309be099a16fca6b0c71001600282de92f700144bd41ed800a07b24efc00513bd28360028c389413001464940c7800a031a084c00502110436002810c93fb00145ba4479800a11e2254c00509510986002826084b3001412c432d800a0cb24fcc0051c7d27be0028ad893cf00146d749e5800a2a7a00fc005003d186e002861a87df00141f743ed800a0fb21adc00506b50fae00283ea86cf00141b343e1800a0f821a9c00506a50c8e0028322879b3a3c27f83cc93a7013c00346b580221ad20a4c66b0b1a05224e8c8c306c60bbc67e879c938f0c5416049c580ae071472d428d8a3e0a324d7c4031347491c166493d8cd218d2426c491113518be29083248c4b199434c455d914e1b920f0c48f044d077e2c6846280e32134088401b884601da002cf7700e200140088ec0800b1894317801b08fe3ddc00281e103be03dc27d804503c7119c010407183c607847bb803d0076086c20e81df127a157407b82c309f601c47a549998cc208ba4a1c51105c21c7a00dcf77133200544a181e303be006a4d0c52102d526664cc84710096077c0f08b630041267623880209287005c4a1499983c6077c00d8ee4932b164c07c498b802a00824bec521114525c629188a2928724f476f493b83423bdc1b749398cd62c5a478c21b04d623c2494c41d00ed20d627d8dc280cf019c41a836e924711bc23549078096199458347a583ca1e920f7c21f03dd23ce20d83b691e3231c10548e1892e23263348b24918f48cc1eb48b391d625dc58048ada4da0b42453d23703cd191e00b81f2800b078c0ef8647000a020a451c87309dd006e00d80889103003c10e8817902e07ca2f5c4ff0bd521f6334848f120d21ce00389188f231e4431c4869843610740a045db800e176a0a8c47302a121962d2817490c7119447e836e903b2c041f4c97705a10f7e206800711dd006e49e881d07d20f7c131826503c6077c041800900aa4afc00d461d8922103200dc61d0c4a16a400d481d800a3dda40bc1e51119000e0018b468cf7000c33d429b80060a6a40ac003103920460018b8c8fa3000c3e8480d800626623d7c0030f5d0f1600183c48a0f000c28343a180060e82404c0031555201600189289003000c45647f98006))) (q (ReplayFast.packedGroup 6 0x10b22d6cd85089235fa2c1cc4f1a52151e194894e8a2b151c3b2861f0c721a3c68186f907ba19c428a454787c6340c29ac68f0c7105963fa839902ca0da228ace850f8913ce2e986950f890e961d287da89e30c441c544d78ada15bc5e844a794822cfc63a445180961782226c21f0f1d10d62ba81b908373a3415e440d87e63a121dac66f17c90e2e15e819905810d6e3a0873f075a267a0ccc37d0b761a0c0cc431785b20d82184c3e3192e32b41598658853321ec38642578532095a0cccd7d0645057e3c484f0821b0c4c461408189a6138405c40678eb21d0429b854706a500ae21b900c8053019c0148f8109ea020420e8f7500563afc00881d903b613ec0cc40b58bfa02d42c1402b80563dec03380291f020204218843509f213d42e28a4306a502060158f7b0832019e7ba802b1ef600a47c085411e2e14641f981d903ae076c0ea8067000200540858ee310a64a54641826d10d648b47998eff02ae027422a82d080cf00ac7bd80291f02150478b851903b207540859295166d00ae0ec806701023afc00081db1eea1094015882f045e116441840818102019e0868ebf1eea019c00b8f4900664a82033c31700ce057c77f406780ce0c247714317821a3afc0198f75062e108c7c385bf1ebe10740338ee30912124477f925511e231a218bc3d7246e10340338ee309223bfc184c0291f020bae1f9922c821b3dd40ec81db002204320dfc42500223a9420584650a32160420084fb09e50436212810c833704c408d40679eea00540eb81db00cd057e0ed81d506b50436479802a805300a47ba40e78cd62932057c2e306220b742d640a1894e295a039c5cd06a500de239862a806319ac2488a4c805300dc75f801107163c5c0ec81db01ce00a47af80731ef60fc420c8253083a12240868f97014200c4416826d11fa02bc77f8b531f2219a4592839b1e6502be0ed81d50d120272050c4891d7e07640ed81d50436085c10a8c2306120c5c13580af1e92088c7c3849d02be3bfc015883b0141057e0eb81db03aa02d413b84a9157e066c191410d802207640ed84ff033101ce1c58f1700523d7c07380371d7e00440ec81db084a01cc28f802b1f3620ac417831d0e1e236c4a5821b021a2f147cb410d8e821d1c3ac86491f0d00a601b8ebf00220e2c78b81d903b6057c7cb81bf1e920874014882b0836236c1eb88e5021a3dec21286ef089a32aa086c15f1f2e00dc08641bf802207640ed8c23043600a441583d7008a06fc93c8f7a837f076400881db0052106c472882f1132082c377826b012e122477f88a900a23cca0afc0371d7e00440ec81db09fe057c7bd84250333311c015415f806e3afc00883f100160114003888a81cf00dc75f80110a3201cc7bd83f101ce04347cb84ff09d624643448006821b3afc00881d903b604346118f49043a00a4415882f110e22640acc64702a73b2c106411985de0af2086cebf07e207640ed821b005220ac19381e681cf0e2c78b80370a3201cc7bd8f5f07e23afc00880e710563152073c1d903b60754014802b0436107410b8215082e325408c8ab7015f135c0574073806e3afc00881d903b61094228802a806f0e2c78b8131006e13ec27f89b301f500de1c58f1700662d240988519006e3dec2758911121e48dc92380731e92039c5e1804081cf08f463a8f8680e70e2c78b80331692146401b8f7b00e63a6a056c2e1020901ce6e1844b0c4501b63ac82690e7e138c1dc835306460bac5e7403780660e2c78b8b4902be01cc1c58f170a8a00cc098811b015a00dc4fc851502b100de01981310236151429a83f100da00dc01e80a5001500de0ec81d703b610c401b8353156a06642ea8ee308e22ae2036c0330262046c2a2853503b2075c0ed806d086200dc1a98ab5033606640c8880f01ce0f541da824480db04c401e82b1082e01b45968152815b04c421b8e57007a0104056806d047e09040a981bf0219057e0398f4907163c5c0198f9709fe057c28c85350a9213ac5c8890f083a498c098811b007a01043af821b047e395c32380ad00da0b0c608815282bf00cc5a4407387163c5c1f8800b006630dc5a481310a6a152408d875f05da4a6c07a815f00e51d7e7cd8f8709ca07640eb8f970ebe13fc3a48bbd0ede2c4a1c5c1d703aa0e2c7a4884f0002005477187d31ef60fc46418f330b1e055c43580051226200c7cb47d3909e004475f838b1e9207640ea852102164a5495e88eb122220643e98f8717063e5a59bc3f1001601141a7484f87163d2459b8ebf109e3dec1f88b3b18ab1a241eb4b3b83b2076c415802904362cea628c2e105790e2e1c58c511d7d0e2e00b884f07163dea427c1d903b607542908425021600ac20d884e8717005c1c583d718a7011493c438b802e07640ed81d510564af4015810b083a109428c838a98a3005c59bc1d903aa00cc04083d7000e4af448c88e3021614847bd8889057a26ce1708f968103075c0ed8045009e01440258eff1e663b8c06a818d010226cc59b808280cf11c40334c3989fe0e8244ac67104ce1b741548894906307640ed8011005620c43774c2197d6004400a8fe105c60b744fe830b0b5930360cb890498131fac18c8bb8980f199480a4bf385ba0afc4f782bc97d7004400b8ffc8a570b742954be98bda16a25f3c3a7076205ca5edc27f104a) (q (ReplayFast.packedGroup 6 0x6dc31c41678622015c0de85b502ce0b041ae8323178e09dc15880b682cf063c1ab817282cb163c1a541638d2613d20a5c2d505b60c8a081c2e10a2203ea080c46f0799033602980d50fed030e471888f11b648cc0ac408d809601e623883e480d70a941d7825480c706345ab406181721b2405d405f9066491c035840302fa3ac2019c25108e6030a011c0230202017c01183f307e210f403080f3006600fc07d8189020a2ba2019c02308360ad463d814b0c2a018c1c180330f861f143ad87e903f60e9c1d487450bea0cc2019c14b0bb2017c1f980f300c20fc421e8063019a008c04682010c6e1da403c878902061edc63f8d030df232bc10a8aa105220f8c15a86ad0bea1d9401f872302c605940198a6e82cb00fc10a86370346059c51182df142a28d44dd8a7514e20dc419481db099215640b241678abe061c0b384c5099a26f20d1c5b90b6229e20c3c3f1143e07ac51841678fea1f5c19089ab136a076c4994163948e292c5248a5313ee157c26285b90641040e02f83f30205052e02f83530bae0fcc079802301f9040e0798023035203ea079c7110b9e145a066c5d304e901860468023068a0acc10481870eca07ec37e827f00c20862046c2af0d3a340a03cc7e30fca1d941f186fc80c7008c15f40618676008c1598d0303f61a7418c818680670fc451481eb1431008e02f83f1001218dc1c48341019a06e438981a303521d9c30f86170aae15bc2bc8d8f0d361a7401980f700f22ee418782b706461e743788679095e058c01181d503b2272a011c7230ed207f407b863717720adc3ce8009061e0c8c33c8163020628341f985a70286023415a829100461f6c4d587f50cea0184079814b146a28f451d8a370b72209a011ca9914ea28c44f48a7f1392284403184c90045052e3fa86bb144e276c4df8a1706d60cba079ca2114b629745348a5f14c226e4031814a811b0efc04683a3072a29a2046ca3f1466273c0d989f480c32ee418783230de2283415b8a01008201840da83a3073228ca03cc7370f060b02030c0f700821c8c3b483f3001218dc5dc8a010fe60c3c15b8a0d06461e7415a86f10cf2169c0b1814301e6023403c816700c229ba046c9f3136e0234509416787e2059a0dac3f114ea287c0b3c07903ad00ce2ab86170c3e1c8c3b483f307e218dc15986fd06461ab43f0852907220ebc1d38c0906360ec436e879d049621fc2d380330116050c079c0f30207040c54c85e51421040e30286010642178c50240f380120a5c07981031512059c54781b513b903ce0048a7101e629d40da89d6820716e426283f505922a6450889e902063c7416242c98fea22aa14bca7713b227fc53f81b582060e9414b81b484eb1a6c23e41eb83d6075a110c2b3048907ee68187bf0645052e25f87f50bce052a0ebc1c90e5210a4212918083933ffc8bb822122ad06be453812a83470d043898760831315f41a38764830f0d14100824482cb1fd41d185e311a9052e2dc855f125a242416740cf843a087c809407980f229cc8054079843a087c8124065a2ca1c1c8b64061a31245e427f919080bf01841ee83e300be1d9c30f85350f8d017e02f87b705ee1be2030c05f05ee1bf202fc05f0a6a340c1ee87c080bf033428a87230e021c444f5864d0c720f5414883dd055e0aa415a868f09e607ec37c81a319961ab436086c300f21fd4030805f1a7235146008ce31ad20e8c0eb83730652307202fc7f50b661c8c06785df00ca0d940a182bd0e72017c6078c41158a30fc62183a303b6059202fc1d706ee061c0a58ad300be06220c3c7f51b2237946f18ae31bc20e8c0b2c559098622aa0a5c377065207ac164818711790196032814a819f16cc6228de71a4210b45794065819e01920a5cdd31a1230942168aea819f1fd41cc8775256a269497a88c502962fd40e48c1480cb347c61f8de11c4e0ca41cc88b680c316cc0fd872300c205940328449035e2bb46ea8c27019e342a0d7c4490bbe1fd41cc87752566269497a88c502960b2c0e48c1682970dac0a5835480cb09d403283990746365a032c7f5256a269403292af185a06bc577427595ee31346f78d27019f018c2a340659352208497a84bd019e07245fc8ad500ca33ba067c4bd18322b9c6c9806580ca024406741c983d63d241b441658fea1c8c0b28c051abe35346738d7b03ae0e642f38eaf06d1059639185df02ca1ce40e48ad71ab2353c6708d3701220e7c10282748393177c1cc92b3134e23042248d4719ca34ec6a88329040a0bfa0b2c5df0fea07241cc877502ca4acc4d289270b2a11246bc84e71aed07266ae8ad717fa356c2ac84c914d607220b2c5df0eea052c5fd8bed1582076c0b24061811216cc0fd872306ca050c15e87390a0201842d685df0b06112460145838fea075c2c18d351a8e352c6a483a3097a156445545ad980a35342c1c3730311018603084490c210186601806115b51406280806500c62b242248ac68a031fd481c85830b5a30646f98df515ce075c1bb85590bc614022d6c7f50bbe112460b8ded1bd62b940eb83770ab214022c1c37103d60624165cbf908922fda0c4c18910e221d497a92c905960efc19492b3256a178c69240798b6601e46918c4b0d2a37a203cc0790b5a1c342c1844918b6151c695470d9bf211246f8469595ea35d4216c32903d6) (ReplayFast.packedGroup 6 0x5c325822f248e24046298c1a90c33bac892485d843a23323a9cff7220a445415e84c585861312153d2db054d175e11d843715f909c628f8bc0829f2bf4138814e8a93052c15f41878a92061a29bc51f084e2d546324241919a0cac177888f0ea60af2036c0df047e00ea033cb490a32066c036841d08722e4403384fb169e175c5cd406d969217e429b813104d2319c01e82b3048201b2427ce05109e319a2a2ce0518ce1514427c2b1066e09122a2d2791692066c2a280a490772f146c18e1c906704c418f45d389f60b844c9447f8ba611fa418c475135d1e2e21286ea8e7b08740f382cd2466498c174c20d1d960ba2013c3f3004e18e43c5898e824313e427a80b1062a0484294873c82db05b418f482f884a0dc22ecc30b0bb120b670e89370c8d209e91b9233081e3a2c10645318a6214f42d88131192120865e08b4505d11cc6168815912ee086c5bd87308c0b18141708c9c90330bbc628480f9c2e0c8a402c8c7041d06060c0895515951fe625484168feb14fc47345fb8a8217ec6de4041857a0afc1d3831f066e0ce402047f180822af432c47ef99be123c49f47e997a22a543a389888d63108c3588c3b172619ac33284fb2222444c048910e8fc7165c658451d86a6028428e47db892e0bf2299c66505a10ea61f9853f254e14cc31c878b07511f5e3f0884b0aea0ea23e9cbb511450f261068423079106762bb8573007901ce268807280eb175403a819c8f8b0c8c11a831e8f8319ac2c684508f7f123c04640b9838a02e2254c52f095115ee2bd83528f4b1074546479989f60d3202fc2c300bd1e5e21883528f1345948668dbd22c51cf64d68e7a87531cf44308744871f0e3c63b424d849a0f4c73b424b8752092c1b2456d875e1b6a1d6c3ad0fdd0d9e26983668ab715cc2b684f482c7172c0b144dd89ba156a21ec4d908791c3e6df87490e1d1e0e1a08c968eef165c6a9453d86a60fb429e84f88c0b04c4081433b9c5a492c66f41d7920618120e4c1d703920cec11191ae8dff193c37f4775802e24d23b9c25120950ffe4d183fe8edf1dbc009800d1ffd1dbe81d800f1fc50cee10e81c885d3087432342c5a04e0b1483d422b845608b44fe82e90645069e0d3833b17a610623b3c9930ee62d3a38fc9e719f20c0c185832302960afc1c1871e8ecb0aac57f47618a3e25ba3afc9ad10b91d6e10f81588e6f044c05b472f89fe1fe2394c4ff113d1c4e17d8527116631d2388c64d046d1c3e4a4864882b30b34195926310360562386c4d108fd1c1e335832a8dfb13fc2918bcc8df31eec73346eb89fe2e62364c66b08f51b065ce889d16011aee28c8e4106e11ade027849107bd02960988e0500820ac4052824507a60cf437580f48d5b03ec07a8da70edd1a7620e83548d3714e42868352863b0c745a44499843e0bec3c742a78296177a053c0410076029c15384988b67199452a846f1745009e27a84f907e618e44c780270eb214243608a090872194a1e8c3d107ba0d642d987970ce207e231fc7d90b560d6431f46958a3e08bc48b8e648d2708cc5e3468f8e9e32fc129464d85b23c02316c491097118462368b6c89cf139c22f43fd8cca11bc1178b1507f918164718c1a8c030b0c7118b7e8bef0ea458545e9867a2aaa2f3c33f003d179602b80be84870cdc121454d8ada15322cac3d50b290266336862c812f08dc10a409580aa35c2049c0931142044442c9295012e0d3a049c09311de104404c80950f49024e40d8edd012648aa2f1c74907d21cba2efc361057a176618183228b73123c58e45b385821e6c15f8389066a0c8a2d8c31706460b4c18282bc8b5b108c1ef459585621fda0e5c85f039617f4129458393a61fc22bec55323c915e63328b248adf163c3a6444988920a4c44645598cca141a2abc97324da25622a9c6650655151e007900c87570eac05b4535892622ba28ac58d0591144e32c8b670ca514065b4865289e730a4846416382c603f2266c46f1b520ffc0dcc4fb083a06e2013c759131e1d041d9802689931c6c38f85751d191316007879884870a94108824289871d640c2865909be10fa25ec04b08e2201222ec423143a390c20744498446003c0f9442d89fe28aa214c04d1275106e652809084930c3412444038a2630ca0d1c66903450f360288b78877f013c5a340e5802203921dcc49711490e963358aa2874718644e2439f8cce1dda1ccc051130d0e56332845c87230d7446541db867a076a079c57501e50dde1d88b3086e7005c54242ed85da27ba1b8c01708010dae2698a0286d30cdc58743558956105a1a3c5c717ad0d162b98ad8865f005c2f4432980221ada190c7590e320e244c9431b8622047a18cc5210d610bfe15e80f102350b7e58b89cc859f0934123833704310b2e26e847c859322b427742c584a2425214bc5f50bee1b5213ac25123f1095626a865683f702e425681fa84970f741434209a246147c892420787da13e20fdc4a506a507de2fb896a83d70ea400f41db855633da0ecc3f1040d01fe1c283e103ee00241ea83ad0772098c03f817281230b84561408f811e024464341d78392407c10f900883ab126c33388a7082106e65a78b9704d106de29f8414836b005400d41b38cc231f2058c315138e150c05887448347123c65c8cde831317b42a9861f0b51061e1f88315138e)))) (q (q (ReplayFast.packedGroup 6 0x123617784c486d3123c2ae435b8b1a25f20dbc35b058105b6306848d036e13940b68369220e323489c91350cd60b4493681e72466255c77482ef0a321d143e48a8306920b021b4c60d091a0da2306c60d22411fee33586988c1b06dc246860d02d91fa62c687d48c1b183488247a594ca32aa306c01709ca1fa430687a48fd3183432388708f4b227c527478590e63122345c04f006106de8909125036e123434547679dba1fea345d1050d160816894825f11fa0b34923801707e622f410246df800e075a102c82d183506de0b69105036e0814892840d224e448c895848f028d08163c69124836f05b42469105036e191c3b382050dda19b41669263248e1cd415e82bf05de0c3c466836504360dfc36f473585860f3c46b4205a24a191c1f9863903ce22f40ac9233224644ac39a848f040a0ff23b3c16d091a183616382e118a239fc187860c836f191c892853f09ea1a4427d87a5036d123689091050ece12343c28017224e1fa400b88a08fd322ac47a83c48f0b222c246c48d0eae44123b3c16d091a44143ab80170ece22ac00b825f045e250458a84cd22511d9e89485f922591d5e3ab88ae8e371d643db841b0e360d7c16a475789f613fc048912c8dd713fc4a345f98cca13fc2d9c9a31b5113f617082c70f0e39fa25cc4fb06e104862a18120891b449425c8eeb07e60bdc246912111560fcc23791232256123c43d44b98f1a05b2246ceeb225110862378665002e1d9c27d85b3065e1e7c1618e7e883f0fcc31c8511035a1e145a743fd91062b42052c84f03362d242fc80a487030cac447821d001e2174179cecb03e505b6890816d225d0a862118752841319ac117890105a249b416692470b1a11bc1ca8cab080e3ba20b6c20905421394882816d223e322433583c7222e0fc443a822f22362404618902f181641d43a68e85223905b68828209054221840b682f3078e19ac383881b227a087c72590c7059a498c5ac82c30e7a3fe409880fb09f60e82179d14b2286087c211851f0dd6050440c915282db0bcc1e3816d07020ff21e3c66b10210e0633582d124da079c4b9858d02da448c25c851f152612242478adf083a1fa48a7416d8cd61cf47fb8c51058e0b841d3836507b60e040b642f3a286191c28f8f451e8618ec0f38a93246e25cc20e8421083e104466f8489091a45443f4914d078e13fc27e8c6d12661d1c4c2882705e61d5a430d10504120a8443091310cd6005c89388cb843e0902462c4710096242a430c8612261230620488b78a323ba2438c7d522592186629866b0e7a039c2448e571fed204628f851485430a8489747f18846005c3a9ca650e2d1cc612786df95fa243404c469d88de2132345c66b0cca453233dc4250cf50a8610482a1222a0da61b482ef220a191c3f84369a20a449c8988707111e3b145ac42a184120da488a868b224a0bbc8828647226244a438383c703ce0b34117881b09f625cc923894d12020a8417784f50d3a14641ba912a8d17449488291310e0e206c177864707e61d4a1b4c36922290f3e1278ae086d30da41e7887122090f3e89291050c8e0cac0f3923307e60af41618e85117a18e41e7873486d3441439882fb06d10a868919129041a11bc10d821d195621347fb841d20ee195c63486df05421a2a3a9c6391d0a22f439ac811246240c234ec01708de306c655869d0d091cc63238753081210dc28c87308c8f19ac89843cf911e191c10291312256448c24784b286d31cd48924209a242218410483cf06d24412452c2c308990da617788b706d22292430c20910c20f3a45ec47108a239340544861a20a0bbc43088b7916e445224fc2c3093d22de45587f183ce48cc4ab91268e6b17ec86243698f6e4afc26483f3056e106a0dac471009606d2104c3cf0e6a4484897910506d20bbc33284e5222a079c1178973116e448c10487f0916f0fc4344892086d344141b488a4916713fc457c0170d61229600b912d113f13fc358436986d244a23f8ce59104d1cd689091250fe244144308b2307e644a4891912b0e6a012c416473588de38b419d88f90a32491c39a84f490f70f94046882d8d0a48b481843698cde3bac04887b708360e9c617835906461bdc5ca86a306d209845b7865690232c7c89547f98ff210623f8c3f1257e222a1e7c3cf225d1ac640883c10042116c48f43cf879e445444f87f10d6220b44529120905b227c3f886b122420af41619123105a0af4161809109f60e7489346b1a20e4434884851f0d611fc644f91050fe221ea1fed13f07fa450243dd1052242314443d48ab8cca44a23f8d121057a0b04161835f05aa448c28f88210a3e44b47fb86eb1a3a1074447864704361fc216ac66f01220b540a587150dee2e5432a8261259d229600b9129224e22865b29122905b449c891912d043e108c416489fa24244144308871802e449489482bd0cca11bc117815905860cac58a8901043608744478cab18363fdc570841d0d0a31a4150473589f62952275c21f11990f3e8908c5110e22fc443d83ce87fb19942378734879f443c888866509fe0b4411783fd24da0f3c20e84eb1bba0bf244ec471131521ee15e82c3225244b41dec4ff077921c6438912110f6222e88291290cca21d643a822e90f73bac2b2914690e34484430887090eb11bc629890a90e319a489291052252) (q (ReplayFast.packedGroup 6 0xeec21b84090a5e14fc29c877700820d4c1708783185514c62ac83a98a6217d4091814310260ea2324c20f0c161eaa1d4c04d129e190c32487f50751192687191f505f615944cf41cf9b7a150409886430b3a073a321c54118bd17d6298804d12a914c60918143040614c41dd8eeb086e395c204852f0a7e14e43bb9279014214f61a9805901d21214070823f007a0c5c020826501da0222298c531238911b63bb83f3001611b402c853d087203847024531809a0fcc36f92bf23b10ee63bb8131088614c462f41238772048c2f7c0172119133641f87df1c950ee61dc893b02450ee609184cd001e005c10184910b1e0ee448a927f250214640a191cd201a43748e8813118be2d243f081cf0bfa22522d5c4911229158e3f086710fb21e542e487c6899b048c26685650ab100ae01586432395156600b91c4899b0ee400b91cc898b15648e543b98b1e238413784970cd223ec48083b91106158c35e41238bea048c848402385de48ac1358b1b0dba135401184b10bde16aa1dbc6650999048e09183b70bea01444a791e30d6e1074192851900a20f5c9198edd12b6101432486710fc21314294898f04360bbc183830f15fa48ac1358b1b0dba1bcc37a84b1064618541b08d8f1ccd1926192851909222bc432491e721c209bc35f87c90fe5048e2fa8051024621fa08cc21f111a226408c81f290ff253c8f14123876e17d402881228f333a1426382290fca21fc704834117a10be61378491246e48cc441896f05f2083a091cedd07ae240c4ad91eb024647948e3869d8cca1a72091c6b7083a0c9428c92330922050c49987990dda2bf457c821b04d6083426390e105de34cc091479995e2479c13782f9128d1cc610d87308beb0edc3cc85f4936b01441e245f5936a014476e8919092a26041e285190a3617d483549b580a2163c46a909a8f331e641db49b38b1e1c7221dc66f08750ff624d826f07f91e66374890311de013419284910ec21adc2c788e10a321484592845f07820fd48e691d121ba17d618a8528876f0edc02887990c4a4792074ce57081203a42fa80e109691e661db8bf123a901b6098844300da16c21dbc3b70f32184c4acc0510d311e661db857997e2423a1dbc3b70af21e644ac49a78702404a3ccc04d000e240c47081e51132269c3cc887923911e662b292228af31e640268007120626cc43c85790cca122472b8381201926ce0268007120623841f882f723f11e660268007120612e68ec887923890ede1db804d03ca22644d3804d069e49b43cc91c9100647ca1dbcbf1009a001c481834f24da0edc92381e5111a238433791c523b612e440186ed0436477475c824f172912e68e291db10062bf48ee841d097126c633486988ecb2bf43b28bd093572e1c33488fd1d79017e02f83b6935319a423d47998f320242444c0150d3115fe6558e9b083a13ec2bf448d8a4221621e4cb89091a230a1cec21f07923b2c1ce47a991124652032c4fb0122019221dc14b0de22e5209ec43b0279192684887a923cd10ae21586488a8f005c2a342e9911a22641744119858604644ab48a585de22924d3c21f12ae3b2c40b48819132083417782bd058622024d2c0cf130900b600b821d0dde109401649338a4e24ca4cfc94723e1017e02f870480df00fc037865a931740348e689372119262600b801320b9261e10f8985802e054a419c31705c20b1c6288c9b06be0ce441949738b0225c24b5ce150085259e330864092b32f8c4aad1d7129f087c0a9c1e5102e22640a9494985861c12370c01304a21b843308606928f0134402493f96720b3249dc017238d24de007821d118e2c1249ac0170026411a499c2fb0ed924b623d91c4906b147c41a8090924f19a41b444358f6e024421a9242893f127c0fa4921884e2d8a25cc4b901211ef64a181ad058e1ef41c18cca8f7b250c0d688e70f7a2fa2487c47100961d9a427c51f109d243645386ee91af13d446b84f69217012c81848f3892e12ca1a0c7631b1a0d0415e48f18a3e0c9228ac5210a29235e28c85810345235628f88a2916f149c450cd0f045d2056177838a8eaf14643664309861226c2344c0130d31191e00388ef076e491c2118ea50d3108160b681a5040a1a24882912102da1d5c89780170c8e147c1178457102a245c77490cb1552454a3abc16d0eae228489748ab84ee33d2450c017115613c428f822f11da09c43b0881508ae43248338ff309060a9a344d10522461a24890488b809e1f4e3e9886290f7039c1178489122e22dc12946cb84762d0c21b8e570d96195a439c58d0f451bfe1aa89670dfe2eba438c47108d51a2643882050d121a14323822f122e21d4898468987e21a24323822f122e242c238887310eb039c5da8ee890e7302c81a434b8b1a0d2a438c3f117e21a24455822f124244a2102c2052249218633289228d93013c3644205a24208141f991050d12191c23d485d82d634f4431484f914e337a416c04f0d311f6e02787da904f0b640cb85690a3a24123e6c04f08f508167759105224222ac10244a981421aca06ec5390a5e0d4c254827701ba1f320d7c425035d1c7e11d8bde8d37362421986cd0d361c7a408cb9f03cd1f76177880c8f0b0d4c21787f88e8b123c073460d89fe1e120b6c16d2229131691992370fc219c4106820b05de09ac29487dd0db9) (ReplayFast.packedGroup 6 0x25fc72b84370812471c0fbc4a30ff214fc1f785971962173c0fb8309195907de3c981f70f35151e8e2807981260814028802b0a8e25fc72b8c0b091201e477588d90ab21b7c82745478056024c8ea83f3245a2c8c2a3407995e2014403c904a8ab3001c4818471186239340104547a3b6412429ac669117914ce0498017238a13f6605893489cf014476e88e3120623bc2c783c516a23a92265c27b0fed131628f84b9915a26020aec31702b90c0628f852121e105766518e9f019a09ec191406d8262110c2d8823f01b200ea015c205012605740078017062e01b401583012389101e91690288603163c0078017000224d486e900d0a42068c8e683010e9649fc936841d091214cc92a91cb05061bb4581402b97e200aa036c00f002e24d4036900c82bb08140ae8407097205ac8e244b997e2472c3328534880f163c028840709720f0446a84fb09fe1894262849521d113161708091132647f2203c20317e2101c249891912ca200c8fd44b98b1e014427290df092625c448c890323be200c25c871b23b9101e62882c70e860d7c3c384fd185e0c7a0b5c49521b9057610280930b1e014420384c511aa0dbc43591d1138e0c541a4815d033e066c0b5900c898b47145f884c4880f163c0288407078205ac4c2862509f613fc10d82d50262110c01d80d90b61101e2c78051080e139c5f884cb09d3000c8fd44e7a3ba132e27f834c880f314418685b1080e2fc42b288d90a0d101e380858f10024764091866f0f6e1bdc27d86c70d450f0648f8edd0782218c48c88e309d2101c1b8449d821e4a54168445b8aba4372226c45b08b24a021dec19f18250ece248804f0d62001c35b832512060fd427342d5a02a024480c4123a3ba02448ec40c998ce382c5a44093824608145c488c305de0b0c04980c9028b087c106889124c607bc1278b8911860cd40078017126a403402a8317031a018c1c880df0645032604980172392024c091820506c6230c0078017126a4034682806d012a16845e440938192048c10288c305de2e24161844d2126048c1028b8911860bbc16185a3089a478c091820511860bbc5c482c3089a0d8c0a2809321c6271c47891f4828b048c0a2820511860bbc5c482c3089a15948eb4145840a230c1778b8905861134027880523e1032609182050b4603240a29091024608141b19095211a17e41639098828b048c102836311862e2410182d50192048c10285a3028a42440648123040a0d8c28d9097091e15740f3906b246e271c66f851f213505162bc80c9824608142d18363009e0324248814509960ecc8f282fd238d0ece16383170ac60ecc33282f9240e17e48e843b3a3f6472c8fe830f8a3e10b217cc8a70ec10516091820506c6230c5c48203028a0b5674286ed05aa0ecc18787d91636099c2d08bbb1c122c0a0a2c123040a032420285a304060a2414781450cde12448f3826f147618e20a2c66f0922013c1028363134205144e3863921ce09bc51d41459712230c1b182d5028a473417c91d0828b230c17783c9028a147c80d920321d601b44d59054828b10b40a292008193013c091820511862e242d1836301920ef48ea91e51162471a1dec123040a2e2446183630192132c3388123040a0d8c5c48559058e387c3f387e50fc219c45c488c3066a0b0c1b18203063e0ef424e8d8906a6166c0c885470f350ef68ee83bd23891566338874323b1132e46c882c8193080c5f885db0dda0b541d9830f0fb2099c58d80c9099602621d9cbf10ab21e6216ac66f05aa1edc1d987948bb72fc417791db0b8319a459e455996d6053a049c5210125151e2e7897501ed14f62c780510a63123c49e44bb80a226c21cec48f1191046608c88ed073911b6212800f000e176c47183a98a323904417416b801e08740a1c1e51101048e1d4812302d6050c02883f30976117c0f290a51d0a11b225dc05107e6117c0f286df09763a14309822e89773bac85a439d873a390c63a446da1461994117445f891e19a442e4143824605ac0a18eeb001e014484686df2129050e0a183a982d617ba0a1c16b0246050c0288eeb1fd61b7c7f6414382d6050c1d492790aca011428d894f08f642820afc1ad11ce0b1c170815e8753050c0b583a8877301444a741438286048c409877702d6080c1dc845f24f2159421b8e5708123bac29c852f0a7e14f222fc3f3213e014436f90af1d0a26c48584429918e392a1d4c051129e42b20b5c16b0a8e0ea217cc66905f2079a1d4c12302d60ea4775804d126e2c8c4c586df23f10ea60268eeb04af403436f9014839f4afc8e5416b839e048c0a1881302d6005c24884290752050c409840507e6080c86e81a105ee095a214c491062e050c409840507e6080c236860521ba068412b8e852396199421491d10c7e158c2c08349255110a629382fb10b1095e147828909e632120b5c1230286204c12b83a9092201344a7816b10ba438c28c8669126613d447391f10fae47d212bc019028611b4248804d07e63b741a783d702d62174481886d107a146427a84f90a1616041f6845f097614c40d08a45085202741a485c1057e095c4a445318cca2c4474290e4875310141f9820318be002c0cd86110a3202941778868839f0ea429881230aca050c0e78559002e080c27991c91052226442090dd239a125c6ca45598406))) (q (ReplayFast.packedGroup 6 0x1884353828b05460fbe3e18efc842308442098cad0d861d0a108c4170422193c3a186c5042908466c082110ca90f26880876d217d0e3e1858303071d0ee618583a907720afc45c86ab12f60f8410a41db86160ea4223862109b2137c1dc82bf11723bf44bd81db04290f0636685390a5e10c4498835287730c0c1ab832d0f861aac1558b76875319cc3a1438f8cae1f1416d8f0085930b241a942398ec6363411c42c983221972148c5d115b905762eb86ca829f035418b86710fc205745c48363029e018c17085630d421e52110c32304f61bc458d4143805645aa049c02b22dd01d6015916080d300ac8b2404985de0502015c09300d2050c024822100564722024c07500d20fcc01580930232032403a80690b46081401580490232117c36f91f1081a47ba034c069127601a4015822123c501d603a83f301260a4400984fd030d0a46110829080eb024c148806923aa302c825801300e90a4616485a3040a024c01591d700a2302c8268013239211c42ac80770cd210741484379a45a411a08cc01702310b561c09010859301a401591e280c32c3429c806085230d548f841a3809641320a2c66524290326916904c814b148425c406980d2024c05280c90a420514461836305de255c44c8857122e04440cf8c8f10a1051603480c90a4202941108001043e03fc04982050b1e068c266800f002e24d480691cd02ba4742064c0a50a660882052c02b071e02940158093092a08145c488c306c60b0c1778521239220843c79013043603248268c69083a1ec416391f28193472423882c706f247ca052c02b01260324052820500ae49e48eb40c9802e2624605920c814b124c48191c910f2475c5f891ee8103147c164406980d203240408221014a005c86e40a580d203240408221014a2e2446182c305de0512052c0690192020404980a505aa0884007900d00d203240408093014a0884272802b001e022c49a922d01aa04c42348443007637dc70c85b10566169c1488e2b13c2270c54d8a81099e155454e42218772088216ac01705aa0882040c02b01020e3e00b91c8810300ac871802b2392024c052802b05aa08141e4808120250b5602883c109ce228a040c40500ae2e2446183631d4e06f416182ef061a2c84405878f0b420e1c10d8323209a0e6c06c807918d22c1c04084ae8193004c025894f019108861028b89114a230a064c02b21c600ac8e4804b00d200ac23889a5012600ac10180c9026247c422185b107c6036413d803b007a088420e8b1b195611148fa4187a45a4122034c53300d102962c0858f040a0d8c590406980d200ac04991c52392302c82380758096253a034c0690056029403a91d7030e438a052c02b012602941f88187080e438c238821f257e438c87285650dc2439a052cca3062e3a7c191872321be403c1f78131062a0364102803d023e31442c7841d0a323a4c8ee406980d201d410e802b0126475c605904d0096261203ac3c9040a01444c34069812601a403a836300ae49e486f83a9209101d610280690056024c101807507e2302c2038fe120aa41342a28833043e107441d905280eb163c02890df23be475c80790490262087c2348003083a476441d843523b901a6015809300ea015c5c482c324f211c48eb8069043e258203ac471005608142c7891f147213ec03480752026116416a4075809608142c7847100b60c5c0158203106649e487491f309d202940988b9b043e19bc20e844310b63bd41c780751ace16c430a82df049e1bc4355406980d2475c22cc6650c81017e33491cc8057024c02f8e2f00550cee29c878483ef012c2ac413d92fe395c21b81f680bf017c0078017201a024c015805f027a24d202fc05f067600ac1e4900c8677017c015833b07924042229c45908a61cb220dc3f107350fbe46191df062a437a19dc33b079200aa19dc33b00550ea60de809486772e24170889f2031099e1c881cf84c22f64191414f80ae063445a4123831a2e6a034c4fb09fe048a02fc09300562e240e782e1027a017c8259047113e414a02fc057001618dc09e8b8905c201b446182c300960bbc02f91c708e21e3c10d814f15c23504446841d106e01a20a7d1c7049e1dcc8f281e3029e479a0f1c6690f7d017e025805f21ba14844d088a308aa0f120a7c14f0dda026444b826680bf11c4025805f00421d9c12884ff2402078c8fd41cf8056024c02b92790676412409ecb8900ae34140c6813d01aa166c2d0839116ae020c1a983e1039d0cee02b927923aa2e24170805724f2471402584710dd647720e7c4d918d101e64618b89066a0c3406b402b812601e4015893b02870fcc916893480f301e40a1820500a2001c1f98553039d01e60a18079040a014436f845f1dd62c8c8fc430991da2c541d48bc085d3087417440c99c5a21f419d88fb083a146491980c8828700ac8e3820500560144003857d00a2079444c814307de078c376830887df01440f28af1045d050e20d87b702860d7c1ac86f702960c8c61782bc86130b0c15e82ef24560834135821b1636053a0f1c00711c61c143988816828719bc04887b709f6078c3514079861201e410283ef043a01440a143ef9dd60144603869886130c2401591c7005608145f88051000e25948f24309840a0c2459184bb23b50c2601591d480f300ac04980790a8e) (q (ReplayFast.packedGroup 6 0xf062ce83170eee07b42b28e3d1026190c3c686cd0a5e0fb421880e10082105c01e803f01da121404482ab1dd609920f6c6cd07164b6c29785390606025c11b835303da2cba1ddced90ac634fa1c9c85f0b1213e21b7d08d002e41ea1a0c4e700dd0b7e8ab80132085095633291ca82b345f400790228287050c0ac424197d607ce806800f22c1028e63c80a283af41e400b9088801b003481080151fc90036006801120c105667f080152019050e0069046814736e48ab406f97e601ba050c9a3080101be050806f005641ec0ac80a100de028c0a180a300de168c40980a10056139420290cd0f124a1c2c082ef0c91050e01585fb21a9028e050806f0b4608140d0804f06de09b405181590285028e027849701450566591806f8f1a01ba081c66b23a501be16f907b05be426c08182df00de05642c384b701420fc4195825f0702223c47e81d70a8236f427a858109f617141e0859f03e611942be8489082a156c1a984311fd507ce641838283af0284101907120e63f9c10f8b8d03e61074161804082b3040c16f806f096e028417d86031199040e16f806f01420eec081908320fe421483482fb0eae2032081c06f05be028425b83810482086c7f484091cae10dc29c8255096901be05082030bf6040c2fd82df014201bc0ac908321024214834907d0cd60bec3ab881c82b30b7c050806f03ae430c859866b043e056485441d785be028403785fb03ae41b485590a105f619ac27541d785be02840378ec307261d6c849406f85be41ec03782df213501be16f83f11d0a0e4c2fd80a103ae41b4851838105f6154c4668feb0926086c21b82050866320c1a0806e83af0fc47428c5305be001c38381d72175040e3de82c718a2040c1ae8339063d084686a821121b10f26334866b24090f062a08dbd09ea133473d43a993f61a621c7c66b24150b7e1f882de859f0b3c13790ee8713314c34c43298a222eaa16fc32710590b6e334866b23250a2e025899c847319ac8b84211892e05b613784b2814305b43c6858717e6084405082390d9a14e4297838b0f1a0b6c337828b059208cc61a83ed06a6111416f42c986060c2c267832307122dfa145c2390f1a02841c582ef0d9a14642fd828b059243ac588881d21d10b2614582390d9a0e2c64a82110f1a168c102805101420bbc28c853f0a36128416490811fe211245f0832885b7084411c85a3040a02841c582ef0d9a14642fd878d11b20a2c16d90e9103a43aa16dc38b05de1b3428c878d0a7e4264164c81d21350a2e11c82110d9a168c102838b05de14642fd816d071d08465f9828b014208e41c582ef0d9a14642fd878d0422081416d82c90a7e0ea2164c2c921350ee6155821485b719a433583c885170b6c050823902da2fcc14543a9875243aa145c6cd071614e414583c1082e12d4242825d09aa0ee2145c6cd07160c2c29c852f05160fbc20b428b896a121412e84d505150ea640e90ff101a440a1c1c04b009e409a16dc0a107510b2640e90bd101a4302050c2390d9a14bc1c5816d0592028415387e3095102861f88e850f1a0e2c366852f1d1a0c0c18580a105b60afc1c184c88143233c19187190d66143405042c987e20bdc164432d97de203a164cec317e608e41c5878d04220b24196868505de1b3428c8598894342a440e90a6865b0b245f9868513f608e4108820510c20cb202cd279104e016213cc32304f2025a196c38b05de1b3428c85fb0f1a0cb429f84a08b37013c8464599800e27ec8e8881d0e0e4862164c2c90471128687e881d21f50cb685c881d216d0b5e181830b17de0cb416b832285930e2c181830b0d9a14e429785fb0c9a0c8c35982790942025c1644555857e180416042398472155484345958cca16ca11cc5650471161e28888e70a5e314417089d48afb18d41668489248e317420a45798cd646a22b1c6170969156633591f68aab160c8d145478cbe1a620b6cbf302d91516238839882db18ec108816d0a8a155430d854710c243722aaceeb0c3643922a2c5450a8e1b7c2d182050a7e42322a3c0510b4608122a2ceeb212a168c102853f8d9a0e2c28c82ef0ed90f7645890e482db18ec1088eeb0a7e05b402891a123320f74843453f9cc613ec8d09199210e11bc0278020852318541484027804e13e2299c015106113f619b87c489d30a942ca4249815e0922222c6150889139e49a87b4899f4b6c2ef44cd8bda290a25dc05112150486516812086e70dcc3b744b9802230f21ccc66b0731128e15285e8805707a4015402f802200ba19dc52f067510be02789a887bb1ba40eb42cfa1e243bc47990f284230844167919e871f424c3b690e2859f0b3c1f9909323920e3c74291ee871f013c36f42cf87160bbc366878d0a3247dc8f8880d23e908461088239a10e46a402787fa84230b3c1c584330f1a1b3434d823904210b3e167820507ba42741c582ef0d9a14643c6838e87bb1b3428c838b05de1db43c683bb21da439c40690ea871f426c4069096859f0e2c36685390f1a0eec16786cd0a7210cc1dd842f086e0b22167c417096a13541c78cac8523166414884f685170b3c353828b0546161a167c215059e0f74155858688b3098c36884450d550fbe1f783a884c71ffc13082630546025a222c5c913be13da1f7c4470c42111410a82cf05560f741f74445888e) (ReplayFast.packedGroup 6 0x163c14e87d522de0f46056916c8777458433483bb020a17fc17091710fd245b21ddc6690775052e0a582bc8783148440f43bb909e45ba1ccc04b207106de15e81b705861d1c385436fa45a40f21aac22f11da2c5422e415f82be1ef2058c543016213e21a0c0c101050cee48b8874866319ac80e432d9fc2320c7fb41d78b1a013c4b841818302482c0eb9054864f163444542fb80962222167c05103c909be641820481df1bb4077809884db2dd410a425d959a1bfa0f6cc0b212103a60f680e883b719a40ed424d89ce1a62108c1db2071075e2c6847103ae372c0a442078b1a1f4a0f6c4090b7e1ce438f41db809621c20c8c19101f9072602581ec837745a401591fe82c7014c2e385cb116905762c780510bc219443bf41178cca4792074c00d081210dc72b815d17aa16fc11d8b43022e03a431441459d0a45a209ec66922d500362fd800c812719ac334921680eb19a40a24059802e005481b403580ea4662006c78d001a00d4366833b027a003401a86cd067624c45f982051816016413691a703924742006cbf300b200d4605800d0376024c8b79055241619ac45e400d82c606ec02c8035181600348d385610302415490184710cd211aa0b1c059037600d46058163234e38bc10281c9a2de139c82a8493005611c44818399241506ee02c91d08303012c82a4163840e097206ec04b208103264cd834e80c3012c823405997e6058c06480dd0b0e00d460581c916a61464101856503760d542ad844709be12ac02c853906e60cb406781db00c20d743f686d50cbe0e02030c55b088e188429c84e1006a16a4030875f09ee011405e84fb085209ac0c090e283b73fd4809848720310726064813d019200d460580dd07e2076c27c84cd073616a4015832d040607241b9802b048a10a486741db8a3200d460580dd03760cb4015826f079222f20ddc075059d037606e8163819200d4366833b027b143c0b18d52824f0e2c18184fd03760c8a030c0350a5e018206ec035024e45548b386cd0ac20e2c28c916b05de19a440e880d22da03748b84127806a032409e81271816161c1268525040a24c410886cd0ac20e2c3fc852f03b509362bc85610791049e09e80c90b46049c10240dd8fc603741534127806a09340938561200e467c25e9040824f049c80b9051097a47c2093c669045e014445e81271fc109366058034827b00d48cc91c90d9a0e2c2b0851905de4734334881d0b0e473a064c03518160934064897f0812395c28c813d09120c9c16d9161207243348b5917108e2012c17d84611b6a0dd2193c409006a04f428c897f18160fc4198826f064e22f2137d057205209bc8284331a39a474c86e826f85f62032064c24d006a302c13780c9065b139c81c804b08e200d4131866922d624a41aa40c9805600d460583f10192156458480350056005c101849905860af415f83a7063e0f6c717836481930cac40d88bd205234bc064426f849a09bc167d1c921ba458410f82fb02062332137c075049b00d4605824d1cae1224136904123320fc431c865f011909b601a8c0b1631098e2388015135e3934228424d849a081c131919922aa09b42bc88bc84db159429a91a284c700d4126820718164102103c0350d9a0e2c566848314f6081c29c83030616188422c424d87e20934005425d806a0fc4366838b09061584103830306161884222832318e2165c1e8424d806a302c1f8824d04ba0d5417b841d040e15e46a98581233241040ebc01503ad0976126803500ae081460588d923324104238825d079a22f48af425d8eee081a126c0350e86158410387770ce50916025903a82e300540b84211a332410445e9154840f1b3429c852f006a1e5c3fc41ed802a21c20ebc47119da30c207bc5930acd03be23f86a481c30b8c19640c58776094a053c26f0cce212204bd11519064102044cbd30ca901ce053821480df1a0c126821680b30b04640874f0ad900d65f9834117e601bc01a8beb00de00d40f940418e5607ca01acbf300de38f402088130c86081402c80350d9a14bc29c851d1aa6143c2e585690b0203dc169812500e60222047d0f1002e435a044d0dd002e4332039c6cd0a321e34037807303ae0f0c04482fb093902268418017215101ce366852f0a72147431085190f1a00041f881a10216214c136886b11fa29141a482c119021a3c1ea83af00e6395c742848913f61192039c001048a01cc24484130ee20272039cd810662340a01ac0591c7a204c321878d0d9a14bc29c803509ee354c1f68352806b1b3429c851907e201641448041079201bc71e82051026190c3c6805b0b0239ec2d485af0b96097407b8417024a00d4638867506de01cc86d82cf002e084486b407380020684085885310d623f4522815708c611941b6848b018a21dc484847707f6023c56740599c7a204c32186cd071614bc29c830b060601cc02c827880e70e2c181830b0d9a14e4297804107e2025c27b8d5306a610c4070841718e200f4039826301de022204bc38b06161b3429c8e3d1b4a39ec36885cb0ad2097407b82d9082e00d404b8a970111010671e88130c861e3418b877703da081c297853906a610c402082dd1c7a204c321878d062e1ddc0f682070a7214bc1a984310082038401e80f1078213da103c78d09ea142c10383ed8862038402080f10079))))) (q (q (q (ReplayFast.packedGroup 6 0x148c33280d3104a1f241f4873281a7071c5d780d300e1071e0d2808100e2071c33782b30592476c8ef91dd23ae19a439082d1122e2514278855521be0d8c29189812245071e0d2808104e201c48ed91df23b2198414a926d12ee13c486f852307361e8a040c07125b606940408281145e2ebc27881c7035e084c1118369240e47d487587b323a1071e0408071038e19c4140882509e206941b491fd23ea43ac332831923a10da63e48a2f05de147c399897912ee23b448b82d1108610420e3c071038e020211bc31704f1088e33886d70df22c9a109c4f10ce22ebc51781a525b622ac37684fd099e1eec1c286a4838f2ebc069ca2f09e2069496d831709f902060d2827100e20da433782b305920204901920723ea034c49390ea81a7069496d8ba700f60d6416180ab2036088c2f591d0810301c41b4827109e2020400b805f0a3e19bc11782d1098a245c4bb898d040902060408205098a12545884081856619bc16481a507de0204069805f162219a45a091f081570c440d28693046e0c8c109833f0b6a047c0e380ab12d50da60d2807111b20eec901822f06d22404875839d174a08121ddc07111b2147c11782d1122e25dc277839b8b020e6c4c0820487370e6c31b89d087730c5c19142c9834a22ac164838a84e309c48b142b3834a0a9c455843484e301c40588281145e2ebc15d84f105de45bc866851f04e206bc8b0916d0d6a1b047fe8b4322cd09c68b4866522c2094e1fd8456835f19c415387b70de229420c7c1b31ac238b20c0c48523aa23648f391e5238e123c166801708de1efc9238b650e5a32ac82591e3202210741f640d380be19a445f4081845e23b40408369091e118486e4081a406405c13891cc80e301c404080d3181608148f6904b079a11c48e340d381a601c40408205154e06041408a2f175e1a5c188830b048a0144344904a830347b48ea841723cd034e8b2808180e2034c0408071034a06041408a2f175e1a5c10283110616063c122825323c2437c8ef81af2091094e028801704a616444be83c721d5094e00b849521d9091602980cd09d20c8c16c8c0c831f08148b18239219a0fec24a4181834a01c404083c9031e08142c881810792069434a83bb2405063e0408071034a0f24102843710ce48843d187d521f22aa490f4181a3be476c2b387d506920b1c8ee416ba3be159c8ed408180e20204069c25d088a0812040c1a500e204b4040820501a60a0451783110aa232340c091c5062206941808a91245a19ac188818f002605aa0c7c69520c10606908921b21e6040c14e84950912004c0ac925520c5034e0d283c9030247140d280d28303484490b8b2b2435020603881a5141e02042238a2f0622458c11c8515219902068cb918504720202069d1cd16524742038c1a502ce0d6c1f7807104ba094c1e4848901a60604046904a8303471c069c1a507de059c1ad807104a6122412e83c9031e091415980d303020f2443940d3a1ce40a446280d285670f240469056848b063c1ad8167034a45c4866916f207206be2918148831f09741e4835b07de0dcc23f91d280e301c40c78aa723aa059c0d283ef21c240440d791ea831f471c038c167034a15441ad83ef048a0ee403890df08620a045d78459043606c40c784410e4a477c15982ab0a461b5c3368481156635ac75c8d65111a0fd45c24431a092476c02589a880e30d6c1f78167034a01c42188281175e116410d81b1031e1c9415986db0dae122432f866d0aba0b3493190e51d7209448144431886214840a48b3520a10526238804b029110c60d2843080e3116c1408a2f08b20bbc0cf807088b70f2422d83c908ee1efc9024477924e419222dd02d0f7e44021f7c483071619342ec43b9a38a06940b3835b23a60ee45d7828108b206c40c7872505661b6c36b84890cbe116a1dcc3b9166a47321dcd0ef165243c2038d20b21da407428f807104e109161ad8245088e28bc5d7830b0e210d6e02b818d07220e2c3268303064609dc1dc8bd8848b06940b38373088e0a045d78459036209140c7872505661b6c36b84890cbe458c2ae83ee831f28bc1858baf02ce069427e82d9031e11da122d173219e45f4122835a890b02c48bf447fa08e012c103447785021a5c48244618dde3fd222ec5312389116602b85e5016e2a1c10a44478162458a222c3c90a0d10de29e92048867163c46a4431a1d643b459490e68853035401d43bd99e22042044c0890cad0e8e29180c9077a25c2129c2530746153a037c31100de2ea220ac3d30829105e02885930a6110561f183050295104e237872c872b123c4cc890107291026034915a877701443a240b1816245aa124c423014106fe477890311c606fa058c3bb016245841f9824920f6013c5ad92bf22d10926247916107e64afc8b482fd009648b481c40b1a2c20b6c8b880b1219a092483d840922de126c533916703ce06941fe91548813149c0ea42498776458416d848f07e648b4046903882db004421280a183ce48dc2078e43014102c68b883bb016245bc124907b093613c40b6915484930eec8b083f304924554916903909ce243a124c1670491100627b8aa509f10926188807b0582394c169824906c90eee8b591650776249c86643fb96be08ba1f7ca6721a50eee1dd916487db08ec63443bb891e19a48b083bb220a) (q (ReplayFast.packedGroup 6 0x333466182ef0e4e0af41608cc90f061c543c884f6818b00cc06480c516461b2400691e0819303140198017001a049a062c03300eb00348e2406f86220bfa019c03321220694019806f23d501ce06f806280df01d4037852700e6005c19240758066034a037c06f006601cc0278aa708f501be019806f0aca4752037c03315e21f34039403380ea01cc00b806f012600cc064409388ae11344b88455134101be03780758066024a037c1a50066426c019806f07861e8c2c6909c80df00cc84d806f212e19c43a1908e80df00cc03986690f4608bc2c0858f040a423c1b188c51666409a019c1a500e6005c037862f006613c4875406f806601cc0378017034a01d490581af23bd01d615d86710e86477a019c073002e23c4039803300ea04940628073006601d4092804f07e23a141c5831107b9049600b812503ae4782092c3f1002e013c0d78e8513f6248c8ff407589e201d486f8565006501d601980730aca01d4461836317120bbc1618017009e0e8c382800900aa4afc5594075806613c439180730aca01d2074c52307ae155c1a7406f806601cc00b806f23be476c189834b02ca0b048f080c786c60812037c3f1034a480c02781af0cd2482c235846f257e47f2019c03300e6005c03780e9024d01be03980c7018a01cc1f8806f21ce19a41178507118a08146419028818f005c093801707e2031c1e48388818f148c00b838b05de1db41028c8317120b0c02789a90e0a414495f8274808f1a045d44033806601cc02380c589e2437a023c047079203141888ba9042e39dc10d85bb05720b0c68940c5818e439a023c4f117e2439c3ed90e4806701cc01980ff0e46005c1e483a9002e013c10389a9240900ce039804700662fc421791da8067148c07f8017024a197c019838b05de03141538235042a0aa41de40c58a461c8c0d38c2b0a0210745c884ff085e4802023c07302b219bc00b838b105a01cc00b852305de1db41028363024e0fc40628c831b320cb43ce804712e505660398017024a197c4164125802e03fc3a1803281a713c487040c9834a426a03ac01723be448c86f804d0342148c37e80750191024e278906a80eb20648ee4073a38e42340d2807507be004c00780730126124408180d3024a0be4830810f20410496646820525022ec4810831b21e1034e24880010a420f0449c820502b2034c087c055031a0e2c32683910675024e03983df000201d424880e701260562039c3df001e01d4039867109e20c04248810f0ec24a0447585810b1e25dc4e88204821f08dc810408f892216ac2468581033e05dc0bd838700aa09e41b9407387be01d403984f100be0be4047407380ea0eec1ef83e9040a230c1b18b8925b60bbc18184910b5625bc246858111d6067c0bb929502f60e1c0878055064604941b9823300e50fa602f83c087bf01d4278830106490eee28f91d087730f24450407580ea471218dc51902620c6a03ac075238d0cee181827880eb01d41dc81f3046e040c19d4237a5b60e2c1818236877301d41dc80e903e50ee60d2806f00ea471c1dc805f06770fc4117833b1906141c102433b80020cec06943b9a3a2004c02f83f10a0e08145c488c319060bbc4c4902b05c2148c40e905e80eb423403a91c4875347848ef81d721bd0e761ab8a0a821b19ac027887a80eb043403a804f07e23a141d4410d80ea0f2441640c7809e125c07390ec80df01bc5d483110b161a9c063819a80eb01d42b291c48067475486f900f23b2476c0b2804f092e0814019810d06c6230c82491df05de01541d14075a38a2fc402780750d3108461089170873730848b04031809e45c40189164871b433458e916e86d319948b442c98cca0aca049c0170126485c42789270536486c16490f2865b19a482843218922258a18ec3c312b10b2628c831c8567124402788a11a7a18d2138c6f304d1097614d8d3d0a6109163ac87190642233a111c58d0cd6218a109c44b07bd08462488226838f124442e4033920e20e401941b38cda1bb41c641af8b1a19ac445419781be0a8c0314181802e004c82c4173832e0c8a093c58323b5034e00b801320c50206006916280f706f40b9407180e201ec5f880808157268c25c4081834a02048f28081015601c403d825d11b2479c8e38c0b08de005c3b9904b118a22344a881f503660b0c8f188ab099d02ae8b28081815601ec040825d11b2472c11788c51816413a055c07125b60e2c18180ab09060ee2055c07b181601ec12e807101020e2c18192db07e202ac18b832304ee085410d82b11b16122406988d9024e47c43209050824f192c400808d248e0cb46fd904c81a747348e48a9f208d02ae03884f125b60c5c093408180f6097446c91611816139c108407b80e20204069807b050228bc5d782bb042613c41858223043606bc3e491d523d6471c8f190e123d2108c293870e80f702048ea91e700e2034c33781a5059247ac8f1848f12421c8480888ed00f62c74870407ba5b62e9c03d83590155034e040807101a60a045178baf05761a5c278830b22ca47548f290e123d6149c8e3818108de2dc425390111686478a0c0c0170026416c1ad824481a70604040c08100e206940e38a2f175e13c417780d3042606bc8ef90df238a475c39491dc81a7071c51782ef00e213c43388281034a02048ef91d921be) (ReplayFast.packedGroup 6 0x6e5f9916722c640e41cc916109ce006a119c23317e64594175802284672fcc81c916517e6098c8b040ef8cda03ba110c27b0db10836011801506dd081e0c6864d0722081c16992b70579081e482832305860f3c5ec41ad80e606345c7808301be08320b4c2c705c2250c28881ad02d203f20afc353087209c209dc2e10652057a039c07305a604ec608411d840e0472101cbf30406091c2208a1484330b1c1708ca31cfe086413d85f684331bb411484c7179e0d9c1344217862e328c74f8220839f014c0c68391039d084610f82f309d501ce326818d07220c8c1308072840f1bb43368206841b099433b87fc840f135c14b854a83bb077416041f9825a058c03b85a483bb394c0ee402583ce233491b9233043648ac634826b083a00920efc2e1193e03d20eec1f903ba04dc0ef41f985060eaa0efc365064609ec5ff41dd888629b41b241db977e0c5c19180d90995075e1a980db03f5073e651864d031a073a0e5c66b03bd06fe25580be8373491c4a683b680931d643a887e11096130c39f8519043601220d7c48f082502e6212864708a61d4a03bc05501aa12b405c40219dba008403b89530371069e029876a82f7471c02f817b2389063e1af87e70f5a0b020bdd1d12242050414e417786be0c34160417188e6063a0b7c04b0a66393400141658f42198c33f82cc82bb0d74160415980c20f120abc4bb1c5e0e0a0a8c2b32119052e24885b68293124424b920e8217042c8ea40c98b1a032200dc471003505161bc908c8283123c8e6403189221a641f283f7006104be06a8062824f09640fe411188461f8408882ef0a521cfc28c8747110a31d2088c20d0282224428c892f0855043e18084ee821b19948f7410ba38e479433d9010820319948ec40ff805603a65f9802281a7012c0a840c9809605c2063c6690fdd026e3328100811f0034200407180a622d202cc05905bd01be006877c806701c400e4023a0f601bc0118032808f083c30588e08047008c023916280fb0044358404780fa011c334856522d501f603e84e7105901f6596820502ba4582023d171021a458c011c04700464592018c8a70c39008e00e9155006201f40118491018e026c027849105f2023a063c369013720d48b7408fa2f60bf48c74023806201f405887e1011e16ac0118369219a02441da87f30bfe1302047c5810b1e031c3ec40238fc219c40278491080a119442388fb0a3248cc4258529131e008a040c22f11da103c1fc86228063011c00e8031081200c4040916122da0c3c8b7408181621f84248916122da13fc21686d30a321fcc8664031808e00c203ec491009e039c8b8406fa2ca011e006916322c20fcc0588491009e0bf40a24033a2aa0076019907b003a00cc8b2804700660202023c03322c200cc02380d280bb0b64191404780660694023806f01fe02c4248804f040a0e3402e88e9184223f411b821080df168c11c88b722dd017624886e903ba16b4477805d04d62c745a1918c80bb23bc0df8b1d2009011e0199165003b0694019907b006645bc272806f0066007402383210409011e09388c305de0d8c7538b8925b6034c047862e803b13940378033019200748b0804700ba308403e81d7230901f661081af22e10176023852300ba46140a4810f2079017611c83f11906307c1264047a2c208e40238c2100ba434419390d880bb308465083110d06052c8b8916d009e1832023d0cd19420c444ae839d04f1007627280c90066081400e823922c2017461080470a0e434202ec03309ca032411c8a0f1116458a00ec033040a0134064812d141e03fc29181a112e213bc4888913107a4af44358111021629140ab82ef05ea0db48b181cb043209ac6ca809b0912017400e8d5500fa18546678c5106f503260378033019208dc27890cd22c2308446182ef06c619c402780e8819301bc019823709e243341cd80c8824f08e417c40d389e24332037c06f006641ea037c0330162458c01983f101a6320c037918922ea40fc3ba81da80df0fc4641803324f2011403782db049901be273806e81a700cc8b2803322d615bc10240c98a46081440a876c808f0c44023406f87e2320c60f8ba511860d8c17782c7219a001c48c88e300de1ea48bd406f8a8e03a2019c06f006603242d183c3211a22f471e9026819300cc102806f024e0c740648b2301a5049e03785ee81a7425c342845e81930034847406f834a01ba062c01703e501be01984f1018a03242d1806f16120aca037c06f006603141f98127025e146429384f509f213ec2c0804f0922119447c924723a22954069412f824e2284062412780de032401985a307e6049674289fa819300cc03780c5040a0324278840d05924392064c04d07e6032428c852709f2160424881251256218a092c66501a73a148fe40c98342124440a885880df00cc062806f0b4603241e480d30a322282069c311058213e40b7891c8193032487380c9018a00cc03785a313da034c28c84f90b02013c298406f8066204c06480c500de0812069c8a7025d01be069804d00de005c22f406f809a437403788d681a713c487340c9834a031401980c90b460f2415940c9806603240628205009a474400b845f2405032606280330a4e12444b788eb252a032429383b881930034147852701fe0fcc2d192db072608140fc81a10f4e))) (q (ReplayFast.packedGroup 6 0x22a44f18bfe81170c24174406d91b201b40458613175e28bc19b89fb0cbe02b45e580c9101d02b633280ad209e012c46c806d0116184c37f8101007600cc0688368815b199446c806d0116184c37f810113f600ec056803306d2168c47a80d188da0952056c66511b201b404586130dfe04045d7821b050227ec01d865f019208c40568825021a2c8c8fd87e1022e14dc8fe406d80da14b2064c27f1bfa2f6a056c2e50456049a045c8d90116007407089fa8127109410980e480db27ec5f9802b06d101a61e98305026e047c53e811a807b02c45c5403b8cbe035c5f9809300560da4011808b007618ec3348ffd22d62c8c37682f722ca063c0049161007a01a48b6806d18a21edc61781da80d31c0427f8069033a145c2e6812280d32a2c06889c0807b036c06c80d501de074c1f58360807700ec06b809317e600ac011836922c60034605811109ce458403286b08077035c0498bf30056008c1b480b11ffa085c064802b080a2fcc8b0842300460da48b780ad219a05dc21a85b1026245b406c818b007600f4034821b0556156c21e85a3040a38745a6894b0f5e40e2056c02b17e645bc064916106d21c4c21a916c8127024c4fd840d0791024e553810301ae0f2419889fb01263b0c5a54093880a2fcc11c8017079227ec056838f0a3e024c5848131088603cc51284ff031610b41a685590786047410240f38262147c1e48bf3047227ec32f82e1057a0b1c20a80fb01ea0bbc27d83d902122df40c186f10d4a156420e80f30ca502b65f98239002e27ec1e48159144a02b41708403057a2c24177862f0a422df41e182190ab105665f988b30471053e8f88423239904e680d9013201e4064808818b2019035e06b814f02b219a419890170272038696d80e082b323644fd8237180d05464c18032829f197c4c19253006504e6775803281af46642bc86652342053c8ce809101ae037444e904081af19948d0812f01ae3b0c8cd40d78cca468409790072332053c8ce80d7233e04e484383b3002e02cc0114139825e401c0a7919d01ae467c2bc8665234246640488139083a2bf411e88af22a904e606b919f0af219948d0919901221f3c86d813902a244540bf8ce882a3035402981bd1bb201dc0fd84a502c60b9a06bc5790cca46848cc809108461f3c86d8151210e014c06a815911b6237c91b926d19d244545ff8dd90506122406b840b026e1c0a0acc423143a0dc423389f122a90546211861d11ca23ac923926d09da113c50e414f825e0fcc3328e85234104be33491a2812313ec27f8091234902ee02b80ba824b00cc8aa407d80ca01f2091c7b90d4504861f881248233072c42691d482232fcc034410b802e0832064cbf30056459a040c0810d3103165f9916081872fcc8b1802b23c1020628f8080809319ac0644039a36e46fc8d683bf2115009e288841f04890086025825102e1006e00d80490042009c01c86ed018a005c5f9889f08f6013c02882050186073c84740c3802e042c0c282690436107406187a48217073c84c40c5804a009a01cc027004a005c0158bf3113e11ec0278051040a00e406291d903720b32062c02b018a042c2e983a0821747fc84e810b08410316062820907024052062c02b203a47fc10e842508de02e60618caa807347ec8ee82092411009601591d3238a1a2c1178381211a245c8068053004a035477482ef0a42077486e402797e6139c01386ed0232227c23d804b20a61cf40c282691fc208fc01c81de804f2fcc273802b0232009c02584710f8218948ff4027a092415c104904e8043012400d80b917e603140108e85081a00248e380170d3201440398204804303145f9802b004e47948e3846f002e04442108021049e01444b481a7031a0812088d1c7002e11bc8f691e90d320f340838969040a042e127812e804f04840858245004e1434284853b02bd042e1f9922d00b6042c23d8045009e1a1484a909d21320a442378107049e06b41658062821747141f982b302890316062840d05a90316062810b17e60144102804f008a04841958381111e40341038fe8818b2fcc0628153043a095c80840b98172012c1c184bb1c5e412a05ccbf30499012600d8049017204440a78bf30d32014410281231196475a091c02b024647dc15091d282470e84465845709f6048c871414f8056000400b91c923a6471410f868b01ce2124373908c82232fcc273811082332fcc273815882231a6446581a281732fcc06288cb134d012600d8049017247548f187f1238d02e61f9922d0172475c8e2908f043e005c0278152817302e48e49093002e013c0e340b982320542024c01b17e6139c05c804923c6412c0da91c680932fcc2738049043e41340fb91c8817341248e281f723a901260a981a30232018200dc23300362fcc01180b922c601248b081110fc208d43ea916d0eb21cfc18a814e846b16042c787d906c64412088cbf322c245c461c916d015a094c866404997e6458c05c8ffd02221f848b08041084a227c8b687590092263c39f90cd0a32325431e83cb09f619f4882411197e63ff48b8858d22c2109461c874b046902e65f983990499006e119801b17e6459c8b1811117e63ff48b08041017104465f991670046091c17b91610222086c63484291c32286c6fb857a848f459c8b89161063230e411ac3d12199) (q (ReplayFast.packedGroup 6 0x27947158131016e2d342fe8469068a03ea06bc01f014a0f540188009057a035c1f084e91c5608fc0688b4906d611a206bc3e307aa10a406881eb02620332068c0ed034d032606a80090e6e0332052c0a5057a02b60568339066e10a2056c3a707b20c8c1bf81a6814b0354004837d01362aac1d5832281370cfc19e8428803f007c03bc3f302a2467200fc01f00ed00fe004803e80ff003c02883e7124a1c1200fc00f07e6054400f90db00620294102401f8062081400f807787e605441f8919a803f003c160830d138e0afc19a83f302a2019c8d9829d091212448439255003e147c422835080cf003c404403f875e0ec405b403187e60544018919907e6054401883f12336003c01f8023002e0fcc0a88031210e019c03b862f05f2436c8d385ff2352163403f91a105c2026c8d2407f801201ca03bc3f302a200c48ce4067807e0fcc0a88031210e008c00b83f302a22e241f983f1233a02e4317810521b500c601f80ff004601dc018806709120fc402784970922476c8f0800f07e60fc48ea858d238a005c465800323ae08a48ec4067801e122407f83f307e2423c848908d213a123c00b82091196425c84a8229212500c6007803f01fe008c1f983f10062423c848908d213a051c00b83c71872424c22b909b213241ac18a8066806300fc07f807f009e00fc07f802307e60fc400b803123aa088c8f04031801e013c018407f87e60fc48e291c70d16474a038c00f01fe093c056804f07e60fc40388491238a47845708d17023101c612780ad00e2107403f40ad801e24fc846407f801e093c1f983f11136013c47d88f9246e498c0f78ae1238a471c8e4828d12de0ff431586e523a214648e691cb21ba1fcc3f5876480e3003c1f88d41238a1914846403f801e01dc31b83f302a20fc400480d524aa02dc2fe81c300fe0f8c056836302c201c45ec846709a2093c1558261055e12bc01f847d0dae10741a2819103620b0c00d91991a820492056c07f00ee002406a80b7038649540c680ac816b003c00d40ad87c600240bc807117b2171c268826108f901fe03b800901aa02dc0e1807f057e3a9c1918193070a069a03fc0770012035405b81c324aa17f45ff863707e60fc41b1835702c20c8c03881a709a2099425784790d3e1b5c09f81b108d20c1c3ae854d0e8101de31b83f302a2002405680c907c60f6c7538285050e0d8c03b81f901ae0994068807102ea11e434f81bd016a04fc36a842900fe1412068c0ad07e605441f18285050e01dc7538009032a034206bc0ad07e605441f18285050e01dc06a8ea7001202145ab85d501a305840eb813f0852128c64f40c9815a0fcc0a88197050a0c8c1ab8193072e069a05cd19b234e18b48d440ad875e057204cc6270ec62962049c00f0e5d02464c1801c8117003c1ff407d801e079a03dc00f05990106007822e807701ec33a803b008242645f983f3213a01f41e68107040a320c162407d88de423203dc00d07e6423c84a8e85212e09741c18c830d0901b60d5801c80cb325c112876280bf2fcc00e4041801e2fcc011908d08f60fcc1c18051000a09ba01ec00f127d00ee006908f007600744c1803d091e0974007859b121a3fa201ec03b003a0fcc95f8b23130642947f7867b216900ee07f9086806b003c12440198d32003e00c8669001e00345a58b2323b5003e007801923aa19ac8f68bf100d9003e00784e5005b2fcc019400f801e00648cd85790aca04ba00cc03b0032004401a4019805a040c02f8019005a017c0708102805b003c8cc4019964600ca007c03d005a0064015803b001e040c212845301161b3c553403d803200ac1e48121169500b600c802b005a2c2200ccbf300da010401e840d00310106006801997e601b401d80190472459403280410d62458201ac03508a600ea03cc0c3233500d6049803a805b13c401683c9025e00ac5f9813c805b00b401a8bf3047100d6016806d00762c8c5f9916100fa4592016c06d006a00b4278803b03d2003c102807900562c8c8cc919d208211c42c78091123d01e6278810300f215e201acbf309e201ec01a810280f713c403d812f0af201b404c840d2339026601d8011013101ee01d80110cd619a45f9802d00da01e48828239004645ac028922d1816085c1f980c322de10cc8b2407980760044335802d00560874898805102a50116175801c805b2fcc016802300ae49e45f9802d004601ec11c803b003200f41b1817700f20e5c056402d817200ac01d807b049e2edc4439233105648dc446800f0cbe079402280c90786040c01687431695032605c803b043a01ec1278bb7110e48cc105826b246e003c0f882ef00560f240de88f7037e2d2a056c057015a0ab45ff40b997e603448aa803b17e6034403d824f00da003c2bc8b8906c6168c0bb8ea70586467413081f5208222348cc8b150122257a04cc06d01221ac203dc07b07922e9404c802b025d02665f9803d0836008a03dcbf30132008c03d82388133026401580c88133026432f874281332fcc01d80d10af208740368b4b01ae02642338103084a02e206bc03b16961564213821d0032197c101863881a3059c00e40c980da2e945c485a302ee17fc8ce843b00da00ec8cc91a7234a1e2c5f8919a80f705dc1b1806d0cbe015c03c8b2100f616c413d86f100161b5c3c086a8815b) (ReplayFast.packedGroup 6 0x10c23c89ad0b3e05d2021c2d905a601540c680c307220c8c04184670cfa143c2d184fb01b601c417091a50586011c23e80e309b22d5c12782ab0086028c8aa832f236246d43d080d0818719f406780810185033e16c82d3008e063402a85cd171e020c1c8826104c9030e33e82d905a6063402a80c304ce0b8416c82d3031a015428b83910c4e0c8c23e8082818719f4170851701b601c40238023132e19f416c82d30586063402a86270aea15cc34380a308ce11f41c882610646018c15882b50cb6030c8048449235d030e33e85750ad6011c011807101b6421c4cb84fb00b615fc06b88dd11fa03e45968121236d01c6023818d00aa38f408c864d072204ac16182d305c20c8c041846700e219f427d85cd0a2e189c2ba857308fa01cc130806317b20ac415a80230cb6033c4b040719c7a193402a818d0722046409582d3064603c40388bd9010203fc06186310c3e185c2d28adc818738f408c812b05c20634326805507220b4c191807117b2011c01180830102119c08985810202030c80c8e8f2021044e03880810c9a01540c6839105a60c8c03180e3026a2cb421f82e117b203fc0238023056a0ac404184dd166605d415b81c10962002c31b86d90cae0eb45dc8101027101c6078864d00aa06341c882d30646020c23382c3008e096c04a88c30226185430f85c700e1044e2338055031a0e44326804708fa186431385a500e305d408981bd004601c40054113825a074204ac0f1031a0adc59980950b8e17cc089847d1792189c096c03f0c61020e0c68055010504ae02a818d0722193415e8c1106720c8c095808381060ab45c7412b80aa0634093817517122eac2e285a50c3230443268391057a0ce419184fb008e119c23e826117b202a40114127857a304419c8bab0aee0afc023805502260bc4001803f053e06b403988d106ed046671e91c7008e458401591d30b1a0154093908d023249e48e24127808e458401f80ef8202403206dc04706b60072059c06b00ce467408390070fa2410401f810d210d026e0839006812f466c02088ed0c7646640c58423233a03bc09581070436436c308900680ff016c06e847100fe0e9407991a90b1e2efc88a407fa34a0fc427f80ed002a036c04b4001a33a469427f800100fe2872000d19d234a13fc8cf80ed0002005c008801522aa401c8208e0f04e6000c05982c3049e468404d91a905ee2d6c8d1409b8eaa1e844b689410135048e006919a824316048228d050b1a46f208fc66d0dda1cd208ec59f038a2142007c00f0421046e00782fa8233003c0a540ab801e02aa08bc00f03910446007816e821b003c1594109801e0d52050c00f0141041e007816c820b003c2994103801e22f2080c00f070103ee007829881f3003c42640f5801e178a079c00f08a10236007808c81df003c5c640ed801e26ba072c00f07890386007850681bf003c30340db801e201a06bc00f0d710356007871681a3003c30440cd801e1aba054c00f015103260078ebc8187003c2f040ad801e0b42052c00f04bd027600784628137003c3464087801e1dea042c00f0ef102060018c8280ff003c4d1406b801e0caa034c13b02d1011e02a818d05ba07fc6088201068609641ae8be7057100fe001922c8063002c001cbf3000500260048afa804b124424b91ba803f0a241f8828f210e13cc0a48a3a803702c48ac4003801e0fcc0a883f1001200c400f8003004a01a402380d5007e1fdc18f801b088e00ac06a803f07e605440358287049610a415180d1057d011e007820507e60fc401180ff025a01fc4338047074e0ec45318a07029a24b2023c3f107e603fc433812d05de4b0418f8a07008e068403b909e808f003c1f983f120de43d4023801b21ed01fe011820501fe0fcc03b8c8d211a471c2d590dc80ef003c29240698006007c018820505820d240348077004603fc028808707e6474c84691c71766437203bc2c1057a002405284e907aa10a406685e701a101a601882c106920af41618003003e08141f983f1238a47548b1801700fe0fc48e280c321be423c00b8994804b0b4c1ed83e307a6007c01882bd057e02b407f8364800700c40018069060a026c15e4003803e00c410283f3004a4594015800f07e647b42c98051238e17840018467010a4792012c00f0062007c10283f100a200948b1844722c2006c03b916e804b003c018820500a2007c1f8802b010247148e9802500361d148e64025801e0fc41f9802502f5021e007847a8103003c00b89b480ef003c040401f801e00c4102801f00ee008c1f98151210e0274034808706920fc42c780c92356124438e9281255246cc0cf8315033503260078087009a0d241f9815107e2005c4d980c908ce11bc8dc8085801204c422180848193003c2c784630d7223fc27d886d02b605f45cd408787e605441f88009235a46dc00b80c8810b0984042808701be05ca064c00f0922013438e80071912240c1ac835f11361a741918467237e19e413092d0813b003c843804d06920fcc1f8800921b6068406491ad236e005c248849302aa0f5c481817d107a226c04e8467068103261f8834921b6003c2c783c101f2005c8d54077801e007c1a48031040a02941ea807701ae0adc06d842901920a8c5a681a708ce05f4028858f10de118a06dc3e307aa035400484e9054a)))) (q (q (ReplayFast.packedGroup 6 0x7f2013c027034a0e2c17780270042010c185830317e60074455805d099d010e013830b17e600348ef91e123b6006c8ec80270042458c00e8295115620344c8851909f21604022839f06921e842a491dc804f006c00691d923b601e48cd876917e6458c01391df0c96498c080900f00860bbc40688930a32423c27c803f0b02038c559849f0089010e013800d233601e43b491df23b60324951801b23b21f2c1608349008a02142c087a109ee14448ee40278042006c013800d23362fcc8b180790ed2476c00d91d923ba18cc3d0807d02022514919900f036e0bbc107908f007e412405191c48043008400683f323ae4714021805523362fcc011810b001d015602f8043804200341f98187004200348e291d700364764558805b002a11d4021919b17e6458c559821f01bd010e0068021003647648e2847523b6475c4b380ab22c6260c807402181b2015c02a801b07e607a4021801d239647340108378808747340369199043e010c053908c808703fc84e80950086126c094406d80360fcc8e59199043e01ec9318ba106f1015e8e4805580ae01b402a83f3245a0efc849406d80ae046c826405780aa11bc084405597e602c400d91f923de108c02088ed162a1aec66e404397e6006c0dd4035819e1a4200dc40d00ae0034036806f006a467c04b91a5000a035c00d403580ea0244037804300da026c03a8eeb007e260c27384f107160bbc05080ad006a053c4bb91f700aa438a037c06d00ae01bc07881a523ea026c021842316c501b602180db00ae01b4037807500860694040809f20a901be03791a280db031c02180b70a4e03c4278806d21cd03c602180db81ae03665f980b081af026c02b80d7008501b602180c7016e149c04d807507e613c403681e3080d031e03a805700863bac8d492050102027c82b40b78086026c03a8057016e468c04081ab20a2040c05840b780ea02dc021809b00ea015c40681d505de00ec160803f069241042b380150b0213dc27d828a816f1f742df409b80ea015c0218eeb2332474c0d291d1081a47343e5809b09e22d0c86e826b0a4e031a04dc057233206948e88eeb23a610348e6807323921f2c8e780f50e920bbc19982bd0a320b0c07884f480eb103404d8075034a010c8e691d109e24374293829a8137010c03a81a500fa48dc083901b202e13c42dc80f880eb015c021809b233101be0d2920280af010c02b806f00862fcc20680b1014a23f40808eeb007e405c80e81e100123fda037cbf309ce01bc71780da80df010c02bc10d0075010e02181130086038c00c404380862fcc006916307e601ac080900f007e00ec00480752246042c374404397e6010a022c00d02d64782021c123008a048c0d2805700860afc1a48bf3040a1034775800d23c2477c07b91da80870b64091807300864b3c5f9806e8087015c5f9801d1dd6010c278838b1afa01bc18580fb164e0c8c06586ab056202f4368870c80df007410a8d7d01f5015e099864d17e600740b38057022a069419180fb00de0afc08280b701b209b2082c9ad1046023a037c2151dd62fcc00e806f034a0adc08e8cbd02ce045400692cf164e0ac405d810516c212ba082ceeb001a041426884f51b0e1aaa037c16700ae06941608693178e0ac45ba80bb104601ba08ac35d25b100e64c18038822700345b941058c32170a059c00d0166466a07dc27704fa0c8a071cbf3001a0fcc085818101c503e60838ff481e313ec07d40eda5460292071c00d22e5036e25d801881af041c0868103200e00ec01f904081a303948d040cf801a062403740cd817a032e4d681cc801f01ac447800e818700fc01d40c18012081205cc5951c9a0e52051c01700f6498c1288475020a07d438480cc813f012c12e409989be1bea031c063001a1ab200fc01f046202245ee80991c21007e00f8aad17ba296204ec03f210d007e116801e809b013400c406380c60bc204ac0ff155d020e5f98204810300fc0364073858e3144176803307e605a4916801c80c721542b8841880b32fcc01580b080ab149c1ba404d80120162023c04d0031010e6c380cb09ed00f627f80ec8073050c00c403196e60062012ce2f0039007e5568654801719b4110400980120094608818d00aa19341c882bd06720c8a004ce3d004a2eac04185cd08ce0f8c1ea8c110aee13ec5c4807101b6011c0c68055001600c40518127001216041a385a51176186423e826100c62f642de899701ae007a012c18d00aa0b4c16c83910646020c1ea8e3d0086063402a80250c3e189c30b8135007207445ec825b08f900e630b861f10162192012c04301e2063402a802502ea00e401f81bd0c6100e606d807105a60b8402180f11c7a00946828055031a05d459982b705b20f54023811500e6020459681c1001611e431b81d9007a18842588039012a1bd458186d8812b0eb428987f30ec500e684381a900721d0405c403d8c6e11e401183d505860d4c16584d109b62d5c12785e70db200f400f407380aa06340ba8b330c622b74001829f00e62342012c0431c7a02542f88619068e171c2c083d508ce036c03882e1234a0b4c023818d00aa11f403982610146018c5ec8b2d018216f48438997004a027447d883d013e13cc51c919c812b171c2d28479012a230a021c2d905a6063402a867d0186142c1c883230106) (q (ReplayFast.packedGroup 5 0xac004904b08e200547c1802900d6023407980a90116223c24485dd0b0a13ec20e84bf0abe234c48d85030e02028c8f2811723aa108c24891e321221bb408f8afd0016327c07e4017800a00248258471002a078c046808b175a4752006c005001a005c041801f238e46748f38bf322ca029401588fd23da089c2a281e1092e412c0f691d4803f020c006801f00ce473200fcbf30106163c028801f00ce45843a6908d181624d400c401f8106163c028806708b9005e002802c801b00140068017233a445400ec0672331005e002801d001a005c0928005080a01cc29580af05ba2d7455d80410272245c00f9121238e163c087401f8e7600bc371805e803b00140068017024a008400e801f2241008600291d5233a01cc05782dd05c62d74031401d800a04940339115034a01cc057912f225a024c8624017800a07a4019820500ee4662006c00517e6081400684e70482016c001803f01fe008c00b91c723a6051400e801f81c2471200ec005238e101431680b523a1006e03b91c4801b01ac5f9820500a23b72002c005021a0032002c00500750036002800d211e007400691c5002e006c03491dd0146412400480472245006e00d800d23b2001400d810d21290076074800585d62fcc002801d207204448b0401d85d6007449a80e505d638bc25d400580362fcc8b482eb0036413c00980050096034200ec2eb00420016002838b003a0b5c012801d87160c2c00284f1034a006c0658bf3003a2ebc1408027006a02f4158801f008a2d0c68186db0e9e1fb42f884f8804f2c8c002c00505820af40cc8027006e016400288c3057a0b7410280b3233100de0028c51006e009c1f98bf300860904086825d00ae014a01bc055006e00ec013804f04b900de02a801b17e6009c1f9803f09ce01741bc91cb0282018401b405d804e006c05c809f209d01565f9802701624734081810d00a9010e00d91f9240a480400282bd05860b041a481651c9a183a002c00500860174013801b2342468c8cc81af200d0176021802717e602c412080ef00af009c00d8107202a02e480b4043804e0fcc02191cd021a0974029c04b0289010e013804305de006c02991f902220efc02ac0c320a1014e00d85c1013e00ec01f815716b6413a021c027000a006c8d0919900420efc04e4021803646848cc8111208100160398004803f188430c85a9011d00160d2830300ca0084002801d11560c2c278801b003e08ec0214045817a02fc02980ea8087019419180210036007c12180430a02194c26a84e30c9a0332021c00d0ab610fc26984e10c3202ec62b401f8112026432c40058042006c1188005003e) (ReplayFast.packedGroup 3 0x21c3cf82e117020e8400540018002002c0068bf30012139c007801522c20184823802b23a6163402087c101ce034c48b84670912472c149900d118247140a081b30451003e5f9800909ce003c004801597e6227c8b69053005611c400a400f97e6139c8b0800f23910006002800d00024664004803300c200e2000c00b001a00140048bf30066139c820847100fe00048cd8bbf05c203548d4919f00920f1c27d8993234d00060028001208201fc8cd4015802a1f0401e92088017001400691c70012412c238800b233a00cc16e8b5d1576404405591e2801700148e3800d17e6459401591ed000a005c8f38bf322ca))) (q (ReplayFast.packedGroup 2 0x1c0288071040900260f48011001200741024009801207a4026400980120372008c0052339003e5f99163001e41240098030801f2fcc008800f22e500465f9801b0181003e0208bf3004600fc800801100120b3c884400d97e6139a000c001001a00245df800f0236415a007c00b0b1a0004163834901da) (q (ReplayFast.packedGroup 1 0x62001c00b000a07a401980090056000c00091d28007000402d80ad24da001c0018145009e1a2c77480e7176a003a003c00503d200cc004806b03e6) (ReplayFast.packedGroup 0 0x203140018005000600040304005801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40615 : (runProg 6 (evenMask 217) (s40615,get4 s40615 0) p40615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h85 h89 h98 h101 h114 h115 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s40615 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u112 (R u96 Z3309 96) 112),Z6797,(R u1 Z4 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4221,(R (R Z7682 u21 21) u85 85),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5093,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z5665,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3465,Z7092,(R Z294 u66 66)⟩,⟨Z1193,Z4633,Z1193,Z1193⟩,⟨(R (R Z1973 u98 98) u101 101),Z5224,(R (R Z1973 u98 98) u101 101),(R (R Z1973 u98 98) u101 101)⟩,⟨Z2749,Z5834,Z2749,Z2749⟩⟩,⟨⟨Z518,Z3668,Z7394,Z518⟩,⟨(R Z1383 u25 25),Z4903,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2158 u10 10),Z5357,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2946,(R (R Z6124 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z680,Z3861,Z7533,Z680⟩,⟨(R u96 Z1548 96),Z4994,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,Z5499,Z2295,Z2295⟩,⟨Z3134,(R (R Z6465 u21 21) u85 85),Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z158,Z3335,(R Z6846 u98 98),Z158⟩,⟨Z999,Z4328,Z7796,Z999⟩,⟨Z1820,Z5137,Z1820,Z1820⟩,⟨(R u112 Z2478 112),Z5712,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z325 u3 3),Z3512,(R Z7131 u98 98),(R Z325 u3 3)⟩,⟨(R u32 Z1221 32),Z4705,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2009,Z5262,Z2009,Z2009⟩,⟨Z2780,Z5868,Z2780,Z2780⟩⟩,⟨⟨(R Z563 u67 67),Z3719,(R (R (R Z7424 u21 21) u85 85) u98 98),(R Z563 u67 67)⟩,⟨Z1413,Z4927,Z1413,Z1413⟩,⟨Z2204,Z5385,Z2204,Z2204⟩,⟨(R Z2998 u114 114),Z6272,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z735,Z3880,(R (R Z7573 u21 21) u85 85),Z735⟩,⟨(R u32 Z1580 32),Z5017,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2337,Z5544,Z2337,Z2337⟩,⟨Z3163,(R (R Z6490 u21 21) u85 85),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3388,(R (R Z6959 u21 21) u85 85),(R (R Z191 u66 66) u67 67)⟩,⟨Z1035,Z4405,Z1035,Z1035⟩,⟨(R Z1867 u98 98),Z5158,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2647,Z5749,Z2647,Z2647⟩⟩,⟨⟨Z353,Z3575,Z7171,Z353⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4753,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2038 48),Z5284,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2815,(R (R Z5982 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z616,Z3773,Z7458,Z616⟩,⟨(R u96 Z1452 96),Z4944,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z5430,Z2230,Z2230⟩,⟨(R (R Z3049 u115 115) u121 121),Z6344,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z763,Z4024,Z7617,Z763⟩,⟨(R u32 Z1629 32),Z5044,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z5578,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3206,Z6636,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z262,Z3436,(R Z6999 u98 98),Z262⟩,⟨Z1141,Z4528,Z1141,Z1141⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5192,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u49 Z2682 49),Z5797,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,Z3639,(R (R Z7336 u21 21) u85 85),Z392⟩,⟨(R u89 (R u74 Z1343 74) 89),Z4825,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2074 112),Z5316,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2841,Z6048,Z2841,Z2841⟩⟩,⟨⟨Z647,Z3828,(R (R (R Z7502 u21 21) u85 85) u98 98),Z647⟩,⟨Z1508,Z4970,Z1508,Z1508⟩,⟨(R u48 Z2254 48),Z5464,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3100,(R (R Z6402 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4104,(R (R Z7659 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5067,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),Z5617,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3248,(R (R Z6719 u21 21) u85 85),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3319,(R Z6808 u98 98),(R u65 Z30 65)⟩,⟨(R Z958 u51 51),Z4237,(R (R Z7686 u21 21) u85 85),(R Z958 u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5101,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z5678,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3491,(R Z7097 u98 98),(R Z299 u66 66)⟩,⟨(R Z1197 u85 85),Z4652,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1977,Z5230,Z1977,Z1977⟩,⟨(R Z2756 u50 50),Z5846,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3675,Z7402,(R (R Z533 u3 3) u9 9)⟩,⟨Z1394,Z4910,Z1394,Z1394⟩,⟨Z2165,Z5364,Z2165,Z2165⟩,⟨Z2965,Z6148,Z2965,Z2965⟩⟩,⟨⟨Z695,Z3866,Z7548,Z695⟩,⟨(R u96 Z1558 96),Z4999,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2310 37),Z5505,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3141,(R (R Z6470 u21 21) u85 85),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3351,(R (R Z6920 u21 21) u85 85),(R Z162 u3 3)⟩,⟨Z1015,Z4344,Z1015,Z1015⟩,⟨Z1834,Z5141,Z1834,Z1834⟩,⟨(R u112 Z2482 112),Z5720,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z330,Z3528,(R Z7135 u98 98),Z330⟩,⟨(R u96 Z1236 96),Z4717,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z5266,Z2021,Z2021⟩,⟨(R Z2785 u114 114),Z5872,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z586 u10 10),Z3756,(R (R Z7429 u21 21) u85 85),(R Z586 u10 10)⟩,⟨(R u32 Z1424 32),Z4931,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2210,Z5396,Z2210,Z2210⟩,⟨Z3009,Z6282,Z3009,Z3009⟩⟩,⟨⟨Z739,Z3884,(R (R Z7577 u21 21) u85 85),Z739⟩,⟨(R u96 Z1600 96),Z5021,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2345 u101 101),Z5548,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3175,(R Z6548 u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3395,(R (R Z6973 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1039,Z4436,Z1039,Z1039⟩,⟨(R u37 Z1873 37),Z5163,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2652 u50 50) u51 51),Z5759,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z359,Z3613,Z7304,Z359⟩,⟨(R Z1329 u25 25),Z4763,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2045 48),Z5289,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2822,Z6004,Z2822,Z2822⟩⟩,⟨⟨Z627,Z3797,Z7471,Z627⟩,⟨Z1466,Z4948,Z1466,Z1466⟩,⟨Z2235,Z5436,Z2235,Z2235⟩,⟨Z3054,(R (R Z6353 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z771,Z4048,(R (R (R Z7646 u21 21) u85 85) u98 98),Z771⟩,⟨(R u32 Z1635 32),Z5055,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2377 112),Z5582,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3211,Z6664,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z270,Z3443,Z7054,Z270⟩,⟨Z1147,Z4552,Z1147,Z1147⟩,⟨(R u37 Z1925 37),Z5196,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u49 (R u37 Z2693 37) 49),Z5809,(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩⟩,⟨⟨Z404,Z3645,(R (R Z7340 u21 21) u85 85),Z404⟩,⟨Z1351,Z4848,Z1351,Z1351⟩,⟨(R (R Z2105 u9 9) u33 33),Z5323,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2865,(R Z6062 u98 98),Z2865,Z2865⟩⟩,⟨⟨Z654,Z3832,(R (R Z7507 u21 21) u85 85),Z654⟩,⟨(R u32 Z1520 32),Z4974,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2261 48),Z5473,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,Z6428,Z3105,Z3105⟩⟩,⟨⟨Z883,Z4120,(R (R Z7670 u21 21) u85 85),Z883⟩,⟨(R u96 Z1655 96),Z5071,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z5624,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3254,(R (R Z6736 u21 21) u85 85),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3323,(R (R Z6822 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z967,Z4252,(R Z7740 u98 98),Z967⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5110,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z5697,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z310,Z3498,(R (R Z7111 u21 21) u85 85),Z310⟩,⟨Z1201,Z4676,Z1201,Z1201⟩,⟨(R u37 Z1990 37),Z5242,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2763,Z5858,Z2763,Z2763⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3699,Z7408,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1400 89),Z4916,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u74 Z2172 74),Z5368,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2984,Z6164,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z704 74),Z3870,Z7561,(R u74 Z704 74)⟩,⟨Z1572,Z5004,Z1572,Z1572⟩,⟨Z2314,Z5512,Z2314,Z2314⟩,⟨Z3151,(R (R Z6477 u21 21) u85 85),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z167,Z3359,(R (R Z6934 u21 21) u85 85),Z167⟩,⟨Z1019,Z4368,Z1019,Z1019⟩,⟨Z1851,Z5145,Z1851,Z1851⟩,⟨(R u112 Z2487 112),Z5727,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z341,Z3536,Z7141,Z341⟩,⟨(R u96 Z1244 96),Z4729,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2025 u101 101),Z5270,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2791,Z5934,Z2791,Z2791⟩⟩,⟨⟨(R u74 Z593 74),Z3761,(R (R Z7433 u21 21) u85 85),(R u74 Z593 74)⟩,⟨(R u32 Z1431 32),Z4935,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,Z5416,Z2219,Z2219⟩,⟨(R (R Z3023 u51 51) u57 57),Z6300,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z743,Z3976,(R Z7592 u98 98),Z743⟩,⟨(R u96 Z1604 96),Z5031,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z5555,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3181,(R Z6564 u98 98),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3424,(R (R Z6978 u21 21) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,Z4465,Z1114,Z1114⟩,⟨(R u37 Z1880 37),Z5173,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2674,Z5771,Z2674,Z2674⟩⟩,⟨⟨Z378,Z3617,Z7311,Z378⟩,⟨(R u89 Z1335 89),Z4779,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2058 112),Z5298,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2829,Z6016,Z2829,Z2829⟩⟩,⟨⟨Z634,Z3816,Z7485,Z634⟩,⟨(R (R Z1488 u21 21) u25 25),Z4952,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2239,Z5446,Z2239,Z2239⟩,⟨Z3067,(R Z6362 u98 98),Z3067,Z3067⟩⟩,⟨⟨Z775,Z4072,(R (R (R Z7650 u21 21) u85 85) u98 98),Z775⟩,⟨(R u96 Z1643 96),Z5059,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z5597,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3226,Z6680,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z277,Z3451,Z7062,Z277⟩,⟨(R Z1170 u21 21),Z4568,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1931 37),Z5201,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u113 Z2718 113),Z5813,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3654,(R Z7360 u98 98),(R u74 Z501 74)⟩,⟨Z1368,Z4863,Z1368,Z1368⟩,⟨Z2110,Z5337,Z2110,Z2110⟩,⟨Z2870,Z6084,Z2870,Z2870⟩⟩,⟨⟨Z664,Z3850,(R (R Z7511 u21 21) u85 85),Z664⟩,⟨(R u32 Z1530 32),Z4978,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),Z5478,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3115,Z6444,Z3115,Z3115⟩⟩,⟨⟨(R Z906 u50 50),Z4172,(R (R Z7674 u21 21) u85 85),(R Z906 u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5077,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2430 112),Z5631,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3262,Z6745,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3327,(R (R Z6826 u21 21) u85 85),Z141⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4288,(R Z7767 u98 98),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5122,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),Z5706,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z320,Z3505,(R (R Z7115 u21 21) u85 85),Z320⟩,⟨(R u32 Z1215 32),Z4692,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1995,Z5258,Z1995,Z1995⟩,⟨Z2770,Z5864,Z2770,Z2770⟩⟩,⟨⟨Z557,Z3706,Z7416,Z557⟩,⟨Z1404,Z4923,Z1404,Z1404⟩,⟨Z2189,Z5376,Z2189,Z2189⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6246 u21 21) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z715 74),Z3876,(R (R (R Z7568 u21 21) u85 85) u98 98),(R u74 Z715 74)⟩,⟨(R u32 Z1576 32),Z5013,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2328,Z5540,Z2328,Z2328⟩,⟨Z3155,(R (R Z6484 u21 21) u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z187,Z3380,(R (R Z6947 u21 21) u85 85),Z187⟩,⟨Z1024,Z4389,Z1024,Z1024⟩,⟨Z1863,Z5152,Z1863,Z1863⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),Z5744,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121)⟩⟩,⟨⟨(R Z348 u67 67),Z3564,Z7165,(R Z348 u67 67)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4742,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2029 u101 101),Z5275,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2801,Z5956,Z2801,Z2801⟩⟩,⟨⟨Z600,Z3765,(R Z7452 u98 98),Z600⟩,⟨(R u96 Z1445 96),Z4940,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,Z5422,Z2226,Z2226⟩,⟨Z3035,Z6324,Z3035,Z3035⟩⟩,⟨⟨Z748,Z4008,Z7600,Z748⟩,⟨(R u96 Z1608 96),Z5035,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),Z5562,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3192,Z6584,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3430,(R Z6992 u98 98),(R (R Z244 u85 85) u101 101)⟩,⟨Z1133,Z4512,Z1133,Z1133⟩,⟨(R u37 Z1887 37),Z5185,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R (R Z2678 u114 114) u115 115),Z5788,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z385,Z3632,Z7319,Z385⟩,⟨(R u89 (R u74 Z1339 74) 89),Z4804,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u112 Z2067 112),Z5306,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2836 u115 115),Z6024,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z642,Z3823,Z7492,Z642⟩,⟨(R u89 Z1499 89),Z4966,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2243 48),Z5456,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3080,Z6384,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4088,(R (R Z7655 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z5063,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2401,Z5608,Z2401,Z2401⟩,⟨Z3233,Z6698,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z287,Z3456,Z7082,Z287⟩,⟨Z1181,Z4604,Z1181,Z1181⟩,⟨Z1966,Z5212,Z1966,Z1966⟩,⟨Z2742,Z5828,Z2742,Z2742⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3661,Z7369,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1379,Z4879,Z1379,Z1379⟩,⟨(R (R Z2135 u73 73) u121 121),Z5346,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2887,Z6098,Z2887,Z2887⟩⟩,⟨⟨(R Z669 u73 73),Z3856,(R Z7527 u98 98),(R Z669 u73 73)⟩,⟨(R u32 Z1534 32),Z4985,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),Z5482,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3127 u57 57),(R (R (R Z6456 u21 21) u85 85) u98 98),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4205,(R (R Z7678 u21 21) u85 85),(R (R Z930 u66 66) u81 81)⟩,⟨Z1727,Z5083,Z1727,Z1727⟩,⟨(R u112 Z2434 112),Z5646,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6784,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u112 (R u96 Z3310 96) 112),Z6800,(R u1 Z6 1)⟩,⟨Z936,Z4228,(R (R Z7683 u21 21) u85 85),Z936⟩,⟨(R (R Z1737 u33 33) u50 50),Z5094,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z5666,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3467,Z7093,(R Z295 u66 66)⟩,⟨Z1194,Z4637,Z1194,Z1194⟩,⟨(R Z1974 u101 101),Z5225,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2750,Z5836,Z2750,Z2750⟩⟩,⟨⟨Z519,Z3670,Z7396,Z519⟩,⟨(R u89 Z1388 89),Z4904,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2159 u10 10),Z5358,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2958,(R Z6130 u98 98),Z2958,Z2958⟩⟩,⟨⟨(R Z692 u10 10),Z3862,Z7535,(R Z692 u10 10)⟩,⟨(R u96 Z1549 96),Z4995,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2302,Z5501,Z2302,Z2302⟩,⟨Z3135,(R (R Z6467 u21 21) u85 85),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z159,Z3337,(R Z6847 u98 98),Z159⟩,⟨Z1005,Z4332,Z7833,Z1005⟩,⟨Z1821,Z5138,Z1821,Z1821⟩,⟨(R u112 Z2479 112),Z5714,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3514,(R Z7132 u98 98),(R Z326 u3 3)⟩,⟨(R u96 Z1229 96),Z4709,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z5263,Z2010,Z2010⟩,⟨(R Z2781 u114 114),Z5869,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3724,(R (R Z7425 u21 21) u85 85),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1414 32),Z4928,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,Z5389,Z2205,Z2205⟩,⟨Z2999,Z6274,Z2999,Z2999⟩⟩,⟨⟨Z736,Z3881,(R (R Z7574 u21 21) u85 85),Z736⟩,⟨(R u32 Z1581 32),Z5018,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,Z5545,Z2340,Z2340⟩,⟨Z3165,(R (R Z6492 u21 21) u85 85),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3392,(R Z6961 u98 98),(R Z192 u67 67)⟩,⟨Z1036,Z4409,Z1036,Z1036⟩,⟨(R Z1868 u98 98),Z5159,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2648,Z5752,Z2648,Z2648⟩⟩,⟨⟨Z354,Z3589,Z7172,Z354⟩,⟨Z1307,Z4757,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z5286,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2816,(R (R Z5984 u21 21) u85 85),Z2816,Z2816⟩⟩,⟨⟨Z618,Z3774,Z7460,Z618⟩,⟨(R u96 Z1456 96),Z4945,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2231,Z5432,Z2231,Z2231⟩,⟨(R Z3050 u115 115),Z6345,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z764,Z4032,Z7619,Z764⟩,⟨(R u32 Z1631 32),Z5046,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2364 48),Z5579,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3207,Z6650,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z263,Z3437,(R Z7000 u98 98),Z263⟩,⟨(R Z1142 u85 85),Z4536,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5193,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u49 Z2686 49),Z5801,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z395,Z3641,(R (R Z7337 u21 21) u85 85),Z395⟩,⟨(R u74 Z1347 74),Z4829,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2076 112),Z5318,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2843,(R (R Z6053 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨Z648,Z3829,(R (R Z7503 u21 21) u85 85),Z648⟩,⟨(R u89 Z1511 89),Z4971,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2255 48),Z5466,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,(R (R Z6404 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4105,(R (R Z7667 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5068,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z5618,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3249,(R Z6721 u98 98),Z3249,Z3249⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3320,Z6814,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R (R Z959 u3 3) u51 51),Z4241,(R (R Z7687 u21 21) u85 85),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5103,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2463 48),Z5679,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z300,Z3493,Z7100,Z300⟩,⟨(R Z1198 u85 85),Z4660,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1981 37),Z5234,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R Z2757 u50 50),Z5848,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3677,Z7404,(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1397 89),Z4911,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2166 74),Z5365,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6152,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z3867,Z7551,(R Z697 u10 10)⟩,⟨(R u96 Z1559 96),Z5000,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,Z5506,Z2311,Z2311⟩,⟨Z3145,(R (R Z6472 u21 21) u85 85),Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3352,(R Z6922 u98 98),(R Z163 u3 3)⟩,⟨Z1016,Z4353,Z1016,Z1016⟩,⟨Z1843,Z5142,Z1843,Z1843⟩,⟨(R u112 Z2483 112),Z5721,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z334,Z3530,(R Z7136 u98 98),Z334⟩,⟨(R u96 Z1238 96),Z4720,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2022,Z5267,Z2022,Z2022⟩,⟨(R Z2786 u114 114),Z5879,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z588 u10 10),Z3758,(R (R Z7430 u21 21) u85 85),(R Z588 u10 10)⟩,⟨(R u32 Z1425 32),Z4932,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,Z5411,Z2212,Z2212⟩,⟨Z3018,Z6284,Z3018,Z3018⟩⟩,⟨⟨Z740,Z3885,(R Z7588 u98 98),Z740⟩,⟨(R u96 Z1601 96),Z5028,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2346 u101 101),Z5550,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3176,(R Z6552 u98 98),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3397,(R (R Z6975 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1040,Z4444,Z1040,Z1040⟩,⟨(R u37 Z1874 37),Z5164,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2671,Z5760,Z2671,Z2671⟩⟩,⟨⟨Z360,Z3614,Z7306,Z360⟩,⟨(R (R Z1330 u10 10) u25 25),Z4767,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2047 48),Z5290,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2823,Z6008,Z2823,Z2823⟩⟩,⟨⟨Z628,Z3799,Z7478,Z628⟩,⟨Z1476,Z4949,Z1476,Z1476⟩,⟨Z2236,Z5437,Z2236,Z2236⟩,⟨Z3055,(R (R Z6354 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z772,Z4056,(R (R (R Z7647 u21 21) u85 85) u98 98),Z772⟩,⟨(R u32 Z1636 32),Z5056,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),Z5583,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3222,Z6668,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z272,Z3445,(R (R Z7056 u21 21) u85 85),Z272⟩,⟨Z1148,Z4556,Z1148,Z1148⟩,⟨(R u37 Z1928 37),Z5197,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z5810,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z405,Z3647,(R (R Z7341 u21 21) u85 85),Z405⟩,⟨(R u74 Z1352 74),Z4850,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5327,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2866,(R Z6064 u98 98),Z2866,Z2866⟩⟩,⟨⟨Z658,Z3842,(R (R Z7508 u21 21) u85 85),Z658⟩,⟨(R u32 Z1521 32),Z4975,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2269 112),Z5475,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3107,Z6432,Z3107,Z3107⟩⟩,⟨⟨Z894,Z4121,(R (R Z7671 u21 21) u85 85),Z894⟩,⟨(R u96 Z1656 96),Z5072,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z5625,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3255,(R Z6738 u98 98),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3324,(R (R Z6823 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z4260,(R Z7753 u98 98),(R (R Z984 u81 81) u115 115)⟩,⟨Z1796,Z5116,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z5702,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z314,Z3500,(R (R Z7112 u21 21) u85 85),Z314⟩,⟨(R u32 Z1209 32),Z4681,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u37 Z1991 37),Z5247,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2764,Z5859,Z2764,Z2764⟩⟩,⟨⟨Z544,Z3701,Z7410,Z544⟩,⟨(R u89 Z1401 89),Z4918,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2178 74),Z5373,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2985,Z6166,Z2985,Z2985⟩⟩,⟨⟨Z705,Z3873,Z7563,Z705⟩,⟨(R u32 Z1573 32),Z5006,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u37 Z2315 37),Z5516,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R Z3152 u121 121),(R (R Z6478 u21 21) u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z184,Z3372,(R Z6936 u98 98),Z184⟩,⟨Z1021,Z4380,Z1021,Z1021⟩,⟨Z1852,Z5146,Z1852,Z1852⟩,⟨(R u49 Z2501 49),Z5733,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z342,Z3540,Z7161,Z342⟩,⟨(R u96 Z1245 96),Z4732,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2026 u101 101),Z5271,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2795,Z5942,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z594 74),Z3762,(R Z7446 u98 98),(R u74 Z594 74)⟩,⟨(R u32 Z1432 32),Z4936,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,Z5417,Z2223,Z2223⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6301 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z744,Z3980,(R Z7595 u98 98),Z744⟩,⟨(R u96 Z1605 96),Z5032,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z5557,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3182,(R Z6566 u98 98),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3425,(R (R Z6979 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R Z1116 u21 21),Z4468,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1881 37),Z5178,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2675 u114 114) u115 115),Z5784,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z379,Z3618,Z7314,Z379⟩,⟨(R u89 (R u74 Z1336 74) 89),Z4790,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u112 Z2061 112),Z5303,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2833,Z6018,Z2833,Z2833⟩⟩,⟨⟨Z638,Z3817,Z7487,Z638⟩,⟨(R Z1489 u25 25),Z4956,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2240,Z5453,Z2240,Z2240⟩,⟨Z3075,(R Z6364 u98 98),Z3075,Z3075⟩⟩,⟨⟨Z777,Z4073,(R (R (R Z7651 u21 21) u85 85) u98 98),Z777⟩,⟨(R u96 Z1644 96),Z5060,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z5599,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3228,Z6684,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z281,Z3452,Z7065,Z281⟩,⟨(R Z1172 u21 21),Z4576,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1934 37),Z5203,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R Z2731 u85 85) u101 101),Z5814,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩⟩,⟨⟨(R u74 Z504 74),Z3656,(R Z7361 u98 98),(R u74 Z504 74)⟩,⟨Z1369,Z4871,Z1369,Z1369⟩,⟨(R Z2130 u121 121),Z5342,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2872,Z6090,Z2872,Z2872⟩⟩,⟨⟨(R Z665 u73 73),Z3852,(R Z7522 u98 98),(R Z665 u73 73)⟩,⟨(R u32 Z1531 32),Z4979,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),Z5479,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3120,Z6446,Z3120,Z3120⟩⟩,⟨⟨(R Z907 u50 50),Z4192,(R (R Z7675 u21 21) u85 85),(R Z907 u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5078,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),Z5633,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3264,Z6764,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3328,(R (R Z6827 u21 21) u85 85),Z152⟩,⟨Z989,Z4297,(R Z7768 u98 98),Z989⟩,⟨(R (R Z1817 u67 67) u115 115),Z5127,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),Z5707,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3506,(R (R Z7116 u21 21) u85 85),(R Z321 u3 3)⟩,⟨(R u32 Z1216 32),Z4696,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,Z5259,Z1996,Z1996⟩,⟨Z2774,Z5865,Z2774,Z2774⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3708,Z7418,(R (R Z559 u67 67) u73 73)⟩,⟨Z1405,Z4924,Z1405,Z1405⟩,⟨Z2193,Z5379,Z2193,Z2193⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6248 u21 21) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z716 74),Z3877,(R (R Z7569 u21 21) u85 85),(R u74 Z716 74)⟩,⟨(R u32 Z1577 32),Z5014,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2331,Z5541,Z2331,Z2331⟩,⟨(R Z3156 u121 121),(R (R Z6485 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3382,(R Z6949 u98 98),(R (R Z188 u66 66) u67 67)⟩,⟨Z1025,Z4392,Z1025,Z1025⟩,⟨Z1864,Z5154,Z1864,Z1864⟩,⟨Z2628,Z5745,Z2628,Z2628⟩⟩,⟨⟨(R Z349 u67 67),Z3566,Z7166,(R Z349 u67 67)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4744,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2030,Z5280,Z2030,Z2030⟩,⟨Z2807,Z5966,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z605 74),Z3767,Z7454,(R u74 Z605 74)⟩,⟨(R u96 Z1446 96),Z4941,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z5423,Z2227,Z2227⟩,⟨Z3044,Z6328,Z3044,Z3044⟩⟩,⟨⟨Z749,Z4012,Z7601,Z749⟩,⟨Z1624,Z5036,Z1624,Z1624⟩,⟨(R u48 Z2360 48),Z5563,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3193,Z6588,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z247,Z3432,(R Z6994 u98 98),Z247⟩,⟨Z1137,Z4516,Z1137,Z1137⟩,⟨(R u37 Z1891 37),Z5186,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R Z2679 u115 115),Z5792,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z386,Z3633,(R (R Z7320 u21 21) u85 85),Z386⟩,⟨(R u89 Z1340 89),Z4805,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2070 112),Z5308,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2838 u115 115),Z6026,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z643 u9 9),Z3825,Z7494,(R Z643 u9 9)⟩,⟨Z1502,Z4967,Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z5457,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3082,Z6388,Z3082,Z3082⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4092,(R (R Z7656 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z5064,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),Z5610,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3234,Z6708,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z288,Z3460,(R (R Z7083 u21 21) u85 85),Z288⟩,⟨Z1184,Z4605,Z1184,Z1184⟩,⟨Z1970,Z5213,Z1970,Z1970⟩,⟨Z2743,Z5831,Z2743,Z2743⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3663,Z7389,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1380,Z4882,Z1380,Z1380⟩,⟨Z2136,Z5347,Z2136,Z2136⟩,⟨Z2890,Z6108,Z2890,Z2890⟩⟩,⟨⟨(R Z670 u73 73),Z3858,(R Z7529 u98 98),(R Z670 u73 73)⟩,⟨(R u32 Z1535 32),Z4991,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),Z5483,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3130 u57 57),(R (R Z6457 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4212,(R (R Z7679 u21 21) u85 85),(R (R Z931 u81 81) u114 114)⟩,⟨Z1730,Z5089,Z1730,Z1730⟩,⟨(R u112 Z2435 112),Z5649,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6793,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3317,Z6804,(R u1 Z13 1)⟩,⟨Z941,Z4232,(R (R Z7684 u21 21) u85 85),Z941⟩,⟨Z1765,Z5097,Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z5667,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3488,Z7094,(R Z296 u66 66)⟩,⟨(R Z1195 u85 85),Z4645,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z1975 u98 98) u101 101),Z5227,(R (R Z1975 u98 98) u101 101),(R (R Z1975 u98 98) u101 101)⟩,⟨Z2754,Z5837,Z2754,Z2754⟩⟩,⟨⟨Z522,Z3671,(R (R Z7399 u21 21) u85 85),Z522⟩,⟨(R u89 Z1389 89),Z4905,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2161 u10 10),Z5362,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2959,(R Z6132 u98 98),Z2959,Z2959⟩⟩,⟨⟨(R Z693 u10 10),Z3863,Z7538,(R Z693 u10 10)⟩,⟨(R u96 Z1556 96),Z4996,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2303 37),Z5502,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3139,(R (R Z6468 u21 21) u85 85),Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z160,Z3339,Z6870,Z160⟩,⟨Z1010,Z4333,Z1010,Z1010⟩,⟨Z1822,Z5139,Z1822,Z1822⟩,⟨(R u112 Z2480 112),Z5715,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z328,Z3515,(R Z7133 u98 98),Z328⟩,⟨(R u96 Z1232 96),Z4713,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2013,Z5264,Z2013,Z2013⟩,⟨(R Z2782 u114 114),Z5870,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z565,Z3733,(R (R Z7427 u21 21) u85 85),Z565⟩,⟨(R u32 Z1419 32),Z4929,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2208,Z5391,Z2208,Z2208⟩,⟨Z3005,Z6276,Z3005,Z3005⟩⟩,⟨⟨Z737,Z3882,(R (R Z7575 u21 21) u85 85),Z737⟩,⟨(R u32 Z1582 32),Z5019,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2342 u101 101),Z5546,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3166,(R Z6536 u98 98),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z194,Z3393,Z6962,Z194⟩,⟨Z1037,Z4417,Z1037,Z1037⟩,⟨Z1869,Z5160,Z1869,Z1869⟩,⟨(R (R Z2650 u50 50) u51 51),Z5757,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z356,Z3591,(R (R Z7295 u21 21) u85 85),Z356⟩,⟨Z1325,Z4759,Z1325,Z1325⟩,⟨(R u48 Z2041 48),Z5287,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2817,(R Z5992 u98 98),Z2817,Z2817⟩⟩,⟨⟨Z621,Z3793,Z7469,Z621⟩,⟨(R u96 Z1457 96),Z4946,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,Z5434,Z2233,Z2233⟩,⟨(R (R Z3051 u115 115) u121 121),Z6347,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z765,Z4033,(R (R (R Z7643 u21 21) u85 85) u98 98),Z765⟩,⟨(R u32 Z1632 32),Z5052,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z5580,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3208,Z6656,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z267,Z3439,Z7033,Z267⟩,⟨(R Z1143 u85 85),Z4537,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5194,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u49 (R u37 Z2687 37) 49),Z5805,(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩⟩,⟨⟨Z398,Z3642,(R (R Z7338 u21 21) u85 85),Z398⟩,⟨Z1348,Z4830,Z1348,Z1348⟩,⟨Z2083,Z5319,Z2083,Z2083⟩,⟨Z2862,(R (R Z6054 u21 21) u85 85),Z2862,Z2862⟩⟩,⟨⟨Z652,Z3830,(R (R Z7505 u21 21) u85 85),Z652⟩,⟨(R Z1516 u85 85),Z4972,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2259 48),Z5467,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,(R Z6412 u98 98),Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4109,(R (R Z7668 u21 21) u85 85),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1653 96),Z5069,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z5619,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3251,Z6729,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3321,(R (R (R Z6819 u21 21) u85 85) u98 98),(R u1 Z36 1)⟩,⟨(R (R Z960 u3 3) u51 51),Z4245,(R Z7735 u98 98),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5104,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z5686,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z308,Z3495,(R (R (R Z7108 u21 21) u85 85) u98 98),Z308⟩,⟨Z1199,Z4669,Z1199,Z1199⟩,⟨(R u37 Z1988 37),Z5236,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R Z2759 u50 50),Z5849,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z535 u9 9),Z3680,Z7405,(R Z535 u9 9)⟩,⟨(R u89 Z1398 89),Z4913,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2168,Z5366,Z2168,Z2168⟩,⟨(R (R Z2970 u50 50) u57 57),Z6156,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z3868,Z7555,(R u74 Z702 74)⟩,⟨(R u96 Z1560 96),Z5001,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 Z2312 37),Z5508,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3146,(R (R Z6474 u21 21) u85 85),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3353,Z6931,(R Z164 u3 3)⟩,⟨Z1017,Z4357,Z1017,Z1017⟩,⟨Z1844,Z5143,Z1844,Z1844⟩,⟨(R u112 Z2484 112),Z5723,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z335,Z3531,Z7139,Z335⟩,⟨(R u96 Z1241 96),Z4721,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2023,Z5268,Z2023,Z2023⟩,⟨Z2787,Z5883,Z2787,Z2787⟩⟩,⟨⟨Z590,Z3759,(R (R Z7431 u21 21) u85 85),Z590⟩,⟨(R u32 Z1426 32),Z4933,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,Z5413,Z2214,Z2214⟩,⟨(R (R Z3020 u51 51) u57 57),Z6288,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z741,Z3886,(R Z7590 u98 98),Z741⟩,⟨(R u96 Z1602 96),Z5029,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2347 u101 101),Z5551,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3179,(R Z6556 u98 98),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3399,(R (R Z6976 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1041,Z4445,Z1041,Z1041⟩,⟨(R u37 Z1875 37),Z5167,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2672,Z5764,Z2672,Z2672⟩⟩,⟨⟨Z372,Z3615,(R (R Z7308 u21 21) u85 85),Z372⟩,⟨(R (R Z1331 u10 10) u25 25),Z4773,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u48 Z2048 48),Z5291,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2827,Z6012,Z2827,Z2827⟩⟩,⟨⟨Z632,Z3810,Z7482,Z632⟩,⟨Z1482,Z4950,Z1482,Z1482⟩,⟨Z2237,Z5438,Z2237,Z2237⟩,⟨Z3061,(R (R Z6355 u21 21) u85 85),Z3061,Z3061⟩⟩,⟨⟨Z773,Z4060,(R (R (R Z7648 u21 21) u85 85) u98 98),Z773⟩,⟨(R u32 Z1638 32),Z5057,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2385 112),Z5585,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3224,Z6670,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z275,Z3446,(R Z7058 u98 98),Z275⟩,⟨Z1165,Z4560,Z1165,Z1165⟩,⟨(R u37 Z1929 37),Z5198,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u113 Z2708 113),Z5811,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3649,(R (R Z7342 u21 21) u85 85),(R u74 Z497 74)⟩,⟨(R u74 Z1353 74),Z4851,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5330,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2867,Z6068,Z2867,Z2867⟩⟩,⟨⟨Z659,Z3845,(R (R Z7509 u21 21) u85 85),Z659⟩,⟨(R u32 Z1522 32),Z4976,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),Z5476,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,Z6436,Z3108,Z3108⟩⟩,⟨⟨Z895,Z4124,(R (R Z7672 u21 21) u85 85),Z895⟩,⟨(R u96 Z1657 96),Z5073,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),Z5626,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3260,Z6743,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3325,(R (R Z6824 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4276,(R Z7759 u98 98),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1812 u115 115),Z5118,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2472 112),Z5703,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z315,Z3501,(R (R Z7113 u21 21) u85 85),Z315⟩,⟨(R u32 Z1210 32),Z4685,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1992 37),Z5253,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2768,Z5860,Z2768,Z2768⟩⟩,⟨⟨Z545,Z3703,(R (R Z7411 u21 21) u85 85),Z545⟩,⟨(R u89 Z1402 89),Z4921,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u74 Z2181 74),Z5374,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2988,Z6168,Z2988,Z2988⟩⟩,⟨⟨Z706,Z3874,Z7564,Z706⟩,⟨(R u32 Z1574 32),Z5007,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,Z5520,Z2318,Z2318⟩,⟨(R Z3153 u121 121),(R (R Z6480 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z185,Z3375,Z6945,Z185⟩,⟨Z1022,Z4384,Z1022,Z1022⟩,⟨Z1853,Z5147,Z1853,Z1853⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z5738,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z346,Z3542,Z7163,Z346⟩,⟨(R u96 Z1247 96),Z4733,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2027 u101 101),Z5272,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2796,Z5943,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z595 74),Z3763,(R Z7447 u98 98),(R u74 Z595 74)⟩,⟨(R u96 Z1440 96),Z4938,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2224,Z5418,Z2224,Z2224⟩,⟨Z3031,(R (R Z6302 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z746,Z3984,(R Z7596 u98 98),Z746⟩,⟨(R u96 Z1606 96),Z5033,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z5558,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3184,Z6580,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3427,(R (R Z6980 u21 21) u85 85),(R u65 Z225 65)⟩,⟨(R Z1119 u21 21),Z4489,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1885 37),Z5183,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2676 u114 114) u115 115),Z5785,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z380,Z3619,Z7316,Z380⟩,⟨(R u89 Z1337 89),Z4794,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2064 112),Z5304,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2834 u115 115),Z6020,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z639 u9 9),Z3820,(R (R Z7489 u21 21) u85 85),(R Z639 u9 9)⟩,⟨(R Z1490 u21 21),Z4957,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2241,Z5454,Z2241,Z2241⟩,⟨Z3077,Z6368,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4076,(R (R Z7653 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z5061,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z5600,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3229,Z6686,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z282,Z3454,Z7069,Z282⟩,⟨Z1173,Z4588,Z1173,Z1173⟩,⟨Z1943,Z5205,Z1943,Z1943⟩,⟨Z2734,Z5815,Z2734,Z2734⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3658,Z7363,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1370,Z4875,Z1370,Z1370⟩,⟨(R (R Z2133 u73 73) u121 121),Z5344,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2873,Z6092,Z2873,Z2873⟩⟩,⟨⟨(R Z666 u73 73),Z3854,(R Z7524 u98 98),(R Z666 u73 73)⟩,⟨(R u32 Z1532 32),Z4981,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),Z5480,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3121,(R (R (R Z6453 u21 21) u85 85) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R Z908 u50 50),Z4200,(R (R Z7676 u21 21) u85 85),(R Z908 u50 50)⟩,⟨Z1723,Z5079,Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z5638,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6767 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3331,(R (R Z6828 u21 21) u85 85),Z153⟩,⟨Z992,Z4309,Z7781,Z992⟩,⟨Z1818,Z5128,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z5710,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3509,(R (R Z7117 u21 21) u85 85),(R Z322 u3 3)⟩,⟨(R u32 Z1218 32),Z4700,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1997,Z5260,Z1997,Z1997⟩,⟨Z2775,Z5866,Z2775,Z2775⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3710,Z7419,(R (R Z560 u67 67) u73 73)⟩,⟨Z1406,Z4925,Z1406,Z1406⟩,⟨Z2202,Z5380,Z2202,Z2202⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6255 u98 98),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z721,Z3878,(R (R Z7571 u21 21) u85 85),Z721⟩,⟨(R u32 Z1578 32),Z5015,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,Z5542,Z2333,Z2333⟩,⟨(R Z3157 u121 121),(R (R Z6488 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3384,Z6950,(R (R Z189 u66 66) u67 67)⟩,⟨Z1031,Z4396,Z1031,Z1031⟩,⟨(R Z1865 u98 98),Z5156,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2645,Z5746,Z2645,Z2645⟩⟩,⟨⟨(R Z351 u67 67),Z3569,Z7167,(R Z351 u67 67)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4746,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2032 48),Z5281,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2810 u51 51),Z5968,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u74 Z606 74),Z3769,Z7455,(R u74 Z606 74)⟩,⟨(R u96 Z1450 96),Z4942,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2228,Z5427,Z2228,Z2228⟩,⟨(R (R Z3046 u115 115) u121 121),Z6332,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z761,Z4016,Z7604,Z761⟩,⟨(R u32 Z1627 32),Z5039,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),Z5564,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3201,Z6592,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z258,Z3433,(R Z6995 u98 98),Z258⟩,⟨Z1138,Z4520,Z1138,Z1138⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5188,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R Z2680 u114 114),Z5794,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z389,Z3635,(R (R (R Z7333 u21 21) u85 85) u98 98),Z389⟩,⟨(R u89 (R u74 Z1341 74) 89),Z4808,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2071 112),Z5309,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2839 u115 115),Z6040,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z644 u9 9),Z3826,Z7497,(R Z644 u9 9)⟩,⟨(R u89 Z1504 89),Z4968,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2249 48),Z5458,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3088,Z6396,Z3088,Z3088⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4096,(R (R Z7657 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z5065,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z5611,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3235,Z6710,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z289,Z3462,Z7089,Z289⟩,⟨Z1191,Z4613,Z1191,Z1191⟩,⟨(R (R Z1971 u98 98) u101 101),Z5214,(R (R Z1971 u98 98) u101 101),(R (R Z1971 u98 98) u101 101)⟩,⟨Z2744,Z5832,Z2744,Z2744⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3665,Z7390,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1381 u25 25),Z4899,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2141,Z5353,Z2141,Z2141⟩,⟨Z2891,Z6120,Z2891,Z2891⟩⟩,⟨⟨Z671,Z3859,(R Z7530 u98 98),Z671⟩,⟨(R u96 Z1546 96),Z4992,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z5484,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3131 u57 57),(R (R Z6458 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4216,(R (R Z7680 u21 21) u85 85),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5091,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z5652,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6794 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3318,(R (R Z6806 u21 21) u85 85),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R Z957 u3 3),Z4236,(R (R Z7685 u21 21) u85 85),(R Z957 u3 3)⟩,⟨Z1770,Z5100,Z1770,Z1770⟩,⟨(R u48 Z2461 48),Z5671,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3489,(R (R Z7095 u21 21) u85 85),(R Z298 u66 66)⟩,⟨(R Z1196 u85 85),Z4649,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z1976 u98 98),Z5228,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2755 u50 50),Z5845,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z531,Z3672,(R Z7401 u98 98),Z531⟩,⟨(R u89 Z1390 89),Z4907,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2162 u10 10),Z5363,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2962,Z6136,Z2962,Z2962⟩⟩,⟨⟨(R Z694 u10 10),Z3864,Z7547,(R Z694 u10 10)⟩,⟨(R u96 Z1557 96),Z4997,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2305,Z5504,Z2305,Z2305⟩,⟨Z3140,(R (R Z6469 u21 21) u85 85),Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z161,Z3341,(R (R Z6889 u21 21) u85 85),Z161⟩,⟨Z1014,Z4340,Z1014,Z1014⟩,⟨Z1828,Z5140,Z1828,Z1828⟩,⟨(R u112 Z2481 112),Z5717,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z329,Z3527,(R Z7134 u98 98),Z329⟩,⟨(R u96 Z1235 96),Z4716,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,Z5265,Z2020,Z2020⟩,⟨(R Z2783 u114 114),Z5871,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z573,Z3735,(R (R Z7428 u21 21) u85 85),Z573⟩,⟨(R u32 Z1420 32),Z4930,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,Z5392,Z2209,Z2209⟩,⟨Z3006,Z6278,Z3006,Z3006⟩⟩,⟨⟨Z738,Z3883,(R (R Z7576 u21 21) u85 85),Z738⟩,⟨(R u96 Z1599 96),Z5020,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2343 u101 101),Z5547,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3167,(R Z6544 u98 98),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3394,(R (R (R Z6972 u21 21) u85 85) u98 98),(R u1 Z195 1)⟩,⟨Z1038,Z4432,Z1038,Z1038⟩,⟨(R Z1870 u98 98),Z5161,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z5758,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z357,Z3595,Z7298,Z357⟩,⟨(R (R Z1328 u10 10) u25 25),Z4760,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u48 Z2044 48),Z5288,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2821,Z5996,Z2821,Z2821⟩⟩,⟨⟨Z622,Z3794,Z7470,Z622⟩,⟨(R u96 Z1458 96),Z4947,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,Z5435,Z2234,Z2234⟩,⟨Z3052,Z6352,Z3052,Z3052⟩⟩,⟨⟨Z768,Z4045,(R (R (R Z7645 u21 21) u85 85) u98 98),Z768⟩,⟨(R u32 Z1633 32),Z5053,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z5581,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3210,Z6660,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z269,Z3441,Z7053,Z269⟩,⟨(R Z1145 u85 85),Z4541,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1924,Z5195,Z1924,Z1924⟩,⟨(R u49 Z2692 49),Z5807,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z403,Z3644,(R (R Z7339 u21 21) u85 85),Z403⟩,⟨(R u74 Z1350 74),Z4833,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2084,Z5322,Z2084,Z2084⟩,⟨Z2864,(R (R Z6056 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨Z653,Z3831,(R (R Z7506 u21 21) u85 85),Z653⟩,⟨Z1519,Z4973,Z1519,Z1519⟩,⟨(R u48 Z2260 48),Z5470,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,Z6424,Z3104,Z3104⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4117,(R (R Z7669 u21 21) u85 85),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1654 96),Z5070,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z5620,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3252,Z6732,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3322,(R (R Z6820 u21 21) u85 85),(R u1 Z38 1)⟩,⟨(R (R Z962 u3 3) u51 51),Z4249,(R Z7737 u98 98),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5106,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z5692,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z309,Z3496,(R (R Z7109 u21 21) u85 85),Z309⟩,⟨(R Z1200 u85 85),Z4672,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1989 37),Z5237,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2762,Z5852,Z2762,Z2762⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3697,Z7406,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1399 89),Z4915,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2169 74),Z5367,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6160,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z3869,Z7559,(R u74 Z703 74)⟩,⟨(R u96 Z1561 96),Z5002,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u37 Z2313 37),Z5511,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3147,(R (R Z6476 u21 21) u85 85),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3357,Z6933,(R Z165 u3 3)⟩,⟨Z1018,Z4361,Z1018,Z1018⟩,⟨Z1850,Z5144,Z1850,Z1850⟩,⟨(R u112 Z2485 112),Z5724,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z3533,Z7140,Z336⟩,⟨(R u96 Z1242 96),Z4725,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2024 u101 101),Z5269,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2789,Z5930,Z2789,Z2789⟩⟩,⟨⟨(R Z591 u10 10),Z3760,(R (R Z7432 u21 21) u85 85),(R Z591 u10 10)⟩,⟨(R u32 Z1430 32),Z4934,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,Z5414,Z2217,Z2217⟩,⟨(R (R Z3021 u51 51) u57 57),Z6290,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z742,Z3962,(R Z7591 u98 98),Z742⟩,⟨(R u96 Z1603 96),Z5030,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z5554,Z2348,Z2348⟩,⟨Z3180,(R Z6560 u98 98),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3422,(R (R Z6977 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z4457,Z1095,Z1095⟩,⟨(R u37 Z1879 37),Z5171,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2673,Z5767,Z2673,Z2673⟩⟩,⟨⟨Z377,Z3616,(R Z7310 u98 98),Z377⟩,⟨(R Z1333 u10 10),Z4777,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2050 48),Z5293,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2828,Z6014,Z2828,Z2828⟩⟩,⟨⟨Z633,Z3813,Z7483,Z633⟩,⟨(R (R Z1487 u21 21) u25 25),Z4951,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2238,Z5443,Z2238,Z2238⟩,⟨Z3066,(R (R Z6356 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨Z774,Z4068,(R (R (R Z7649 u21 21) u85 85) u98 98),Z774⟩,⟨(R u32 Z1642 32),Z5058,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z5586,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3225,Z6672,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z276,Z3449,Z7059,Z276⟩,⟨Z1167,Z4564,Z1167,Z1167⟩,⟨(R u37 Z1930 37),Z5199,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R u113 Z2712 113),Z5812,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3651,(R Z7358 u98 98),(R u74 Z498 74)⟩,⟨Z1360,Z4854,Z1360,Z1360⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5335,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2869,Z6080,Z2869,Z2869⟩⟩,⟨⟨Z660,Z3847,(R (R Z7510 u21 21) u85 85),Z660⟩,⟨(R u32 Z1523 32),Z4977,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),Z5477,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,Z6440,Z3109,Z3109⟩⟩,⟨⟨(R Z905 u50 50),Z4148,(R (R Z7673 u21 21) u85 85),(R Z905 u50 50)⟩,⟨(R u96 Z1658 96),Z5074,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),Z5627,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3261,Z6744,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3326,(R (R Z6825 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4284,(R Z7765 u98 98),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5119,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),Z5704,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z316,Z3503,(R (R Z7114 u21 21) u85 85),Z316⟩,⟨(R u32 Z1212 32),Z4689,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 Z1993 37),Z5257,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2769,Z5862,Z2769,Z2769⟩⟩,⟨⟨Z548,Z3704,Z7414,Z548⟩,⟨Z1403,Z4922,Z1403,Z1403⟩,⟨(R Z2183 u98 98),Z5375,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2991,(R (R Z6245 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z714 74),Z3875,Z7566,(R u74 Z714 74)⟩,⟨(R u32 Z1575 32),Z5012,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,Z5537,Z2327,Z2327⟩,⟨(R Z3154 u121 121),(R (R Z6481 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z186,Z3378,Z6946,Z186⟩,⟨Z1023,Z4388,Z1023,Z1023⟩,⟨Z1854,Z5151,Z1854,Z1854⟩,⟨(R u113 Z2516 113),Z5743,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3543,Z7164,(R Z347 u67 67)⟩,⟨(R u89 Z1281 89),Z4734,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2028,Z5274,Z2028,Z2028⟩,⟨Z2797,Z5951,Z2797,Z2797⟩⟩,⟨⟨Z599,Z3764,(R Z7451 u98 98),Z599⟩,⟨(R u96 Z1444 96),Z4939,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2225,Z5420,Z2225,Z2225⟩,⟨Z3032,(R (R Z6304 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z747,Z3988,Z7598,Z747⟩,⟨(R u96 Z1607 96),Z5034,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),Z5561,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3189,Z6582,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3428,(R (R Z6981 u21 21) u85 85),(R u65 Z231 65)⟩,⟨Z1121,Z4509,Z1121,Z1121⟩,⟨(R u37 Z1886 37),Z5184,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R Z2677 u114 114) u115 115),Z5787,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z382,Z3620,Z7318,Z382⟩,⟨(R u89 Z1338 89),Z4802,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2065 112),Z5305,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2835 u115 115),Z6022,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z640 u9 9),Z3821,(R Z7491 u98 98),(R Z640 u9 9)⟩,⟨(R u89 Z1498 89),Z4958,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2242,Z5455,Z2242,Z2242⟩,⟨Z3078,Z6380,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4084,(R (R Z7654 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5062,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z5603,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3232,Z6692,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z283,Z3455,(R (R Z7070 u21 21) u85 85),Z283⟩,⟨Z1180,Z4600,Z1180,Z1180⟩,⟨Z1950,Z5211,Z1950,Z1950⟩,⟨Z2736,Z5816,Z2736,Z2736⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3660,Z7366,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1377,Z4878,Z1377,Z1377⟩,⟨(R (R Z2134 u73 73) u121 121),Z5345,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2879,Z6096,Z2879,Z2879⟩⟩,⟨⟨(R Z667 u73 73),Z3855,(R Z7525 u98 98),(R Z667 u73 73)⟩,⟨(R u32 Z1533 32),Z4983,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),Z5481,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3126 u57 57),(R (R (R Z6454 u21 21) u85 85) u98 98),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z920,Z4204,(R (R Z7677 u21 21) u85 85),Z920⟩,⟨Z1725,Z5080,Z1725,Z1725⟩,⟨(R u112 Z2433 112),Z5645,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6781 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3333,(R Z6842 u98 98),Z154⟩,⟨Z993,Z4312,Z7795,Z993⟩,⟨Z1819,Z5133,Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z5711,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3510,(R Z7128 u98 98),(R Z323 u3 3)⟩,⟨(R u32 Z1219 32),Z4701,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2002,Z5261,Z2002,Z2002⟩,⟨Z2776,Z5867,Z2776,Z2776⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3716,Z7422,(R (R Z562 u67 67) u73 73)⟩,⟨Z1411,Z4926,Z1411,Z1411⟩,⟨Z2203,Z5382,Z2203,Z2203⟩,⟨(R (R Z2997 u114 114) u121 121),Z6270,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z724,Z3879,(R (R Z7572 u21 21) u85 85),Z724⟩,⟨(R u32 Z1579 32),Z5016,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2334,Z5543,Z2334,Z2334⟩,⟨Z3158,(R (R Z6489 u21 21) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3385,Z6952,(R (R Z190 u66 66) u67 67)⟩,⟨Z1034,Z4400,Z1034,Z1034⟩,⟨(R Z1866 u98 98),Z5157,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2646,Z5748,Z2646,Z2646⟩⟩,⟨⟨(R Z352 u67 67),Z3572,Z7169,(R Z352 u67 67)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4751,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2035 48),Z5283,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2813 u51 51),(R (R Z5981 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z611,Z3771,Z7456,Z611⟩,⟨(R u96 Z1451 96),Z4943,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2229,Z5429,Z2229,Z2229⟩,⟨(R (R Z3047 u115 115) u121 121),Z6340,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z762,Z4020,Z7613,Z762⟩,⟨(R u32 Z1628 32),Z5042,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z5565,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3202,Z6632,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z261,Z3434,(R Z6998 u98 98),Z261⟩,⟨Z1140,Z4524,Z1140,Z1140⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5189,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2681,Z5795,Z2681,Z2681⟩⟩,⟨⟨Z391,Z3637,(R (R Z7334 u21 21) u85 85),Z391⟩,⟨(R u89 Z1342 89),Z4812,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2073 112),Z5312,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,Z6046,Z2840,Z2840⟩⟩,⟨⟨Z646,Z3827,Z7500,Z646⟩,⟨(R u89 Z1505 89),Z4969,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2253 48),Z5459,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3099,(R (R Z6401 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4100,(R (R Z7658 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5066,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),Z5612,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3236,Z6717,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z293,Z3464,Z7091,Z293⟩,⟨Z1192,Z4620,Z1192,Z1192⟩,⟨(R (R Z1972 u98 98) u101 101),Z5217,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨Z2748,Z5833,Z2748,Z2748⟩⟩,⟨⟨Z512,Z3666,Z7392,Z512⟩,⟨(R Z1382 u25 25),Z4900,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2144,Z5356,Z2144,Z2144⟩,⟨Z2892,(R (R Z6121 u21 21) u85 85),Z2892,Z2892⟩⟩,⟨⟨Z679,Z3860,Z7532,Z679⟩,⟨(R u96 Z1547 96),Z4993,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2292,Z5487,Z2292,Z2292⟩,⟨Z3133,(R (R Z6460 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4220,(R (R Z7681 u21 21) u85 85),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5092,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z5658,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6796 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40615 ok40615)
