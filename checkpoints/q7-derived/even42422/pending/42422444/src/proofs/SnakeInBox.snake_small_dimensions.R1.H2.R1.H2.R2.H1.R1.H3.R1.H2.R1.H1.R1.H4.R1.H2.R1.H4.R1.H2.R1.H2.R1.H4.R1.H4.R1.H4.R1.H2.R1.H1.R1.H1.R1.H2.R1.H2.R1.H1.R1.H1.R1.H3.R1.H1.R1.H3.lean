import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s42133 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391773) (lf 9224479997138087886856) (lf 90117)) (node (lf 133053122248883) (lf 1117005965339246659) (lf 8560199075189475590194) (lf 133053122248883)) (node (lf 61028197523471) (lf 7822239234749645635624) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 141302814277644) (lf 1941613) (lf 1941613))) (node (node (lf 113811198713999) (lf 3195211) (lf 945866977925742604) (lf 113811198713999)) (node (lf 12685107379) (lf 7527109330774125920272) (lf 9076897071433748742214) (lf 12685107379)) (node (lf 64327672045637) (lf 7822320302841473335342) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 130850541649956) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698373277) (lf 3539313) (lf 8707773007988211138574) (lf 14698373277)) (node (lf 2105533) (lf 7600833261072361553944) (lf 2105533) (lf 2105533)) (node (lf 16711885015) (lf 9298122885732774887482) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 1157552660871446598) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959808045) (lf 900827138327379996) (lf 1098976173398310948) (lf 3959808045)) (node (lf 128107132035269) (lf 7527055294175667142684) (lf 128107132035269) (lf 128107132035269)) (node (lf 6376054815) (lf 9298239996915272777818) (lf 6376054815) (lf 6376054815)) (node (lf 140204578824383) (lf 1125974681820692488) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 22541666230281) (lf 3506473) (lf 882787994900283404) (lf 22541666230281)) (node (lf 16443154611) (lf 1117024657037197379) (lf 9076870038840868192306) (lf 16443154611)) (node (lf 131405532684431) (lf 8855364989270316662824) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930401964) (lf 801729253887852558) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82209907429036952849072136) (lf 3375445) (lf 1108015258624950284) (lf 82209907429036952849072136)) (node (lf 4094009373) (lf 9372062961325334003728) (lf 9224444004624952574026) (lf 4094009373)) (node (lf 14832804037) (lf 9150566940944269787182) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576181) (lf 891810591411847218) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1810589) (lf 3219847) (lf 1044917583901655062) (lf 1810589)) (node (lf 1728707) (lf 7379508360984463310872) (lf 1728707) (lf 1728707)) (node (lf 12765570287955625001034) (lf 9298113886230101524552) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 140204713140443) (lf 1071967772794011722) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 90673421238059478307602444) (lf 1080956277062393896) (lf 1071965570347876388) (lf 90673421238059478307602444)) (node (lf 12175202411205714526218) (lf 6715371534432717832222) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 761945) (lf 141303753916449) (lf 761945) (lf 761945)) (node (lf 2105585) (lf 9224047651573859532808) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1006739467) (lf 3309875) (lf 129749620129804) (lf 1006739467)) (node (lf 12819292339) (lf 7600743184681767469072) (lf 9224281871739832057924) (lf 12819292339)) (node (lf 5436416017) (lf 8855247897879028072492) (lf 5436416017) (lf 5436416017)) (node (lf 140203773255855) (lf 88520752660502) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 116560313417880) (lf 3473761) (lf 1044913185855143950) (lf 116560313417880)) (node (lf 8523341883) (lf 6420178589958019465240) (lf 9224480052113669275756) (lf 8523341883)) (node (lf 135804250415315) (lf 8855419039062914973748) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537923154006) (lf 891820483057057825) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 270361) (lf 3539327) (lf 8707745990788493377558) (lf 270361)) (node (lf 1630279) (lf 7600959361861928157208) (lf 1630279) (lf 1630279)) (node (lf 14698569931) (lf 8855401037858544992332) (lf 14698569931) (lf 14698569931)) (node (lf 68727732019261) (lf 1157559258746617938) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 16040583343) (lf 819750794189783086) (lf 1126015363751493668) (lf 16040583343)) (node (lf 59928551710789) (lf 7822320294045380313118) (lf 59928551710789) (lf 59928551710789)) (node (lf 1712289) (lf 1157536164036034568) (lf 1712289) (lf 1712289)) (node (lf 3514795) (lf 8560090965708674318344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217805837) (lf 3178821) (lf 909834881834975244) (lf 42334217805837)) (node (lf 12416639145) (lf 6420241635954756255760) (lf 8707773038774536716358) (lf 12416639145)) (node (lf 1522266157712302146) (lf 9150666019036560490540) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 132507192107241) (lf 108856349065249) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386419859607) (lf 3178861) (lf 7748515294555805351950) (lf 963870386419859607)) (node (lf 516157) (lf 6641584554839210524696) (lf 516157) (lf 516157)) (node (lf 9076798002144061571222) (lf 9371927874227233570870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 1157555959272161348) (lf 2039929) (lf 2039929))) (node (node (lf 1425576) (lf 1143993478645571600) (lf 9224281846451064619030) (lf 1425576)) (node (lf 57729796874309) (lf 8043744270026546003992) (lf 57729796874309) (lf 57729796874309)) (node (lf 14832853197) (lf 9372062995410194464846) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 1157560360539963508) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 16174686383) (lf 963877535123947578) (lf 7453367409167124955186) (lf 16174686383)) (node (lf 8707854109071898132676) (lf 9298275992726942973982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 10804822028) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326223) (lf 9224263824355973709832) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597579) (lf 3522845) (lf 882783596853706764) (lf 1597579)) (node (lf 64325255864371) (lf 1080980466318344259) (lf 9076707909254282559538) (lf 64325255864371)) (node (lf 114912858300559) (lf 8043618178033072422952) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 130852689133580) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764490) (lf 3342667) (lf 1107996566926999564) (lf 927828394321764490)) (node (lf 138001528610995) (lf 7600977371862391160848) (lf 8781596046065551425610) (lf 138001528610995)) (node (lf 12544308438262711230532) (lf 9150485876150976970798) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9224480056519836713138) (lf 134149076582436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 102265185861770) (lf 3211639) (lf 9224281842053018107918) (lf 102265185861770)) (node (lf 1450145) (lf 6862972505321892069400) (lf 1450145) (lf 1450145)) (node (lf 14564368537) (lf 9371927876426256826426) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 1157559257941311558) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 163831125229578) (lf 1080949679992627228) (lf 909834881834975268) (lf 163831125229578)) (node (lf 128106595131529) (lf 9371846795140289593372) (lf 128106595131529) (lf 128106595131529)) (node (lf 14967070935) (lf 9372081016405773746266) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106302) (lf 7305550239107557474312) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740205152083120300036) (lf 3260715) (lf 1044917583901540364) (lf 9740205152083120300036)) (node (lf 1499191) (lf 1144046259834699888) (lf 8560181070686570725444) (lf 1499191)) (node (lf 8781587041621250719886) (lf 8043744278822639026216) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826572574767) (lf 1157533965415399438) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936836693155233928) (lf 3539285) (lf 1126034055449444364) (lf 936836693155233928)) (node (lf 12685107357) (lf 6346382606463792283672) (lf 9003056058540317540434) (lf 12685107357)) (node (lf 48934106587207) (lf 9298239972726016966702) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641074869) (lf 945853789087875122) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960966121102950414) (lf 3342715) (lf 1107967979624366102) (lf 10551960966121102950414)) (node (lf 46734143692805) (lf 7379517368183718068248) (lf 46734143692805) (lf 46734143692805)) (node (lf 121510733439179) (lf 9298122893429356281928) (lf 121510733439179) (lf 121510733439179)) (node (lf 138004481663163) (lf 1107996569813041226) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 129754989985965) (lf 837764093187670060) (lf 945866977925742628) (lf 129754989985965)) (node (lf 113813212455051) (lf 9150341752166807830558) (lf 113813212455051) (lf 113813212455051)) (node (lf 1827033) (lf 1157503178686709768) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 909801896485879816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033287691) (lf 3424565) (lf 137447141048332) (lf 5033287691)) (node (lf 12819292311) (lf 7600761199080276983824) (lf 9002956971651933814852) (lf 12819292311)) (node (lf 16174948559) (lf 7600977387255553949740) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788145326) (lf 945844442500841494) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47832447000599) (lf 3162467) (lf 1107963581577854990) (lf 47832447000599)) (node (lf 8523341871) (lf 7379409281792660979736) (lf 8523341871) (lf 8523341871)) (node (lf 122609976631495) (lf 9372080995515052818484) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775538359) (lf 909834887673495620) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1319065) (lf 819734301515366416) (lf 9224254824853300346902) (lf 1319065)) (node (lf 1468220762355195970) (lf 9298059816646293913624) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810525) (lf 9150666036628746534988) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 1157554862176436328) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3288719401) (lf 981880382318731310) (lf 1108013059601661988) (lf 3288719401)) (node (lf 59928820162629) (lf 7600977379558972555294) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925315) (lf 1157552656710696968) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 9224173752363426136072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171471) (lf 3342661) (lf 1071964470836232204) (lf 1171471)) (node (lf 12416622745) (lf 7895981161854204739600) (lf 9224281872839343685702) (lf 12416622745)) (node (lf 133605361361107) (lf 9372062976718496792620) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507057856721) (lf 111061479538724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573028833030774806) (lf 3211631) (lf 9076680867865308987406) (lf 10330573028833030774806)) (node (lf 499745) (lf 7527028270378879615000) (lf 499745) (lf 499745)) (node (lf 1777753) (lf 9372080996614564446262) (lf 1777753) (lf 1777753)) (node (lf 66528440295513) (lf 1157560357318737988) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57727649128485) (lf 878294296514854936) (lf 9002956946363166375958) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 9371927857734559154200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980353237) (lf 9298239993616737894484) (lf 16980353237) (lf 16980353237)) (node (lf 69827243728991) (lf 675614712372756488) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 11879653521) (lf 1080973869248479299) (lf 8781532982476628590642) (lf 11879653521)) (node (lf 1062970472097464516) (lf 7600833269868454576168) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136355549880520) (lf 107756703195148) (lf 136355549880520) (lf 136355549880520)) (node (lf 3162391) (lf 8781559980984648679432) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 4630585349) (lf 3522847) (lf 1044913185854963724) (lf 4630585349)) (node (lf 64325524299813) (lf 1080981571400237142) (lf 9224317890641246437426) (lf 64325524299813)) (node (lf 122609439695047) (lf 7600959370658021179432) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441399271468) (lf 141303753916428) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1187857) (lf 3490125) (lf 1071972167417741324) (lf 1187857)) (node (lf 1548349) (lf 9371873810140984098832) (lf 8781695125257353756746) (lf 1548349)) (node (lf 14832804051) (lf 8855364992568851546158) (lf 14832804051) (lf 14832804051)) (node (lf 66528305913909) (lf 137449758998564) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119859250970762) (lf 3309943) (lf 9076861011850404134926) (lf 119859250970762)) (node (lf 1597507) (lf 7822203197156533583896) (lf 1597507) (lf 1597507)) (node (lf 9150562459341049888920) (lf 9372062984415078187066) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827377979483) (lf 945866977925742625) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7315267629) (lf 783713201077731358) (lf 1071964470836232228) (lf 7315267629)) (node (lf 7969930299079227113608) (lf 8855401011470265925660) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 14967038159) (lf 9372081032898448162936) (lf 14967038159) (lf 14967038159)) (node (lf 2105473) (lf 675614713312362504) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261177481) (lf 3440941) (lf 1107967979624251404) (lf 110512261177481)) (node (lf 65424633258007) (lf 1144050657881211000) (lf 9076689904751377694788) (lf 65424633258007)) (node (lf 1712209) (lf 9298239969427482083368) (lf 1712209) (lf 1712209)) (node (lf 1648386740367253550) (lf 1044923633766301710) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 12147990681) (lf 3440987) (lf 7305586271203111387150) (lf 12147990681)) (node (lf 16980091061) (lf 7526974227183351070744) (lf 9076861049233799479378) (lf 16980091061)) (node (lf 52232641470487) (lf 7379517383576880857140) (lf 52232641470487) (lf 52232641470487)) (node (lf 1117027414004367540) (lf 1062947379399721010) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10671546511) (lf 3441021) (lf 7453286328980669349910) (lf 10671546511)) (node (lf 11953832472922519257092) (lf 7896026202248525037592) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14832853195) (lf 9298239987019668127816) (lf 14832853195) (lf 14832853195)) (node (lf 9372081034554964132026) (lf 1157562556744679498) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7449485359) (lf 963877534184423468) (lf 1098989367538040868) (lf 7449485359)) (node (lf 8043708269824413548682) (lf 7379481342685233922078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1810649) (lf 74775448027144) (lf 1810649) (lf 1810649)) (node (lf 3285391) (lf 1071931485487136776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1663115) (lf 3350935) (lf 945853783786012684) (lf 1663115)) (node (lf 1515577) (lf 6420178585559972954128) (lf 8781713136357328388164) (lf 1515577)) (node (lf 14027432081) (lf 9298077842039919706156) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913489) (lf 1157554856673509398) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1252047979033116695) (lf 3309923) (lf 7453286324582622838798) (lf 1252047979033116695)) (node (lf 12819325087) (lf 7895918115857467949080) (lf 12819325087) (lf 12819325087)) (node (lf 118211661586583) (lf 9150485880549023481910) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 945863684692525124) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29140078338053) (lf 954842291477438480) (lf 9002902903167637831702) (lf 29140078338053)) (node (lf 113263121064130) (lf 7896134288639582126104) (lf 113263121064130) (lf 113263121064130)) (node (lf 6241869853) (lf 9372081008709192351820) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 1157562558757945448) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3288702993) (lf 1080962874132160564) (lf 1126029657402867748) (lf 3288702993)) (node (lf 100344827939109294114897932) (lf 9150512888952648220702) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 1157560353292206088) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 8781532959386884407304) (lf 3178765) (lf 3178765)))) (node (node (node (lf 43433863667727) (lf 3260743) (lf 909835981346619404) (lf 43433863667727)) (node (lf 16711622809) (lf 7379481334988652527632) (lf 9002956972751445442630) (lf 16711622809)) (node (lf 1089988771796639938) (lf 9150395804158429397038) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9445818464106941382832) (lf 115457378631716) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393353) (lf 3309935) (lf 8560181040999756775438) (lf 12416393353)) (node (lf 1564861) (lf 8043537104443686584344) (lf 1564861) (lf 1564861)) (node (lf 5973385289) (lf 9298059835337991585850) (lf 5973385289) (lf 5973385289)) (node (lf 66528305946681) (lf 909835987185123398) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10920940896786848227336) (lf 878300893584719896) (lf 9076897045045469675542) (lf 10920940896786848227336)) (node (lf 119310502125765) (lf 9372080980121890029592) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980353181) (lf 8855419057754612645974) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634747998) (lf 891787497707765768) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 32439284441139) (lf 1144024264971190339) (lf 7748524321546269409330) (lf 32439284441139)) (node (lf 61028331806795) (lf 8855220874082240544808) (lf 61028331806795) (lf 61028331806795)) (node (lf 1117024664621220008) (lf 108862456250380) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3293463) (lf 8560235080896750436360) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1122313) (lf 3260709) (lf 1107963581577674764) (lf 1122313)) (node (lf 12416622771) (lf 1080983764853276739) (lf 9224416969833048768562) (lf 12416622771)) (node (lf 122609439694991) (lf 9150485872852442087464) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091597) (lf 78067741761550) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854089) (lf 3227987) (lf 1071984262045827084) (lf 26939175854089)) (node (lf 8389107771) (lf 9371927853336512643088) (lf 9076861044835752968266) (lf 8389107771)) (node (lf 134704738771141) (lf 9150539919346505515054) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675405039931916340) (lf 882803392157089842) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1279072875734892573) (lf 3449251) (lf 882787994900398102) (lf 1279072875734892573)) (node (lf 680003) (lf 9150368770466037219352) (lf 680003) (lf 680003)) (node (lf 67626341195859) (lf 8855365006862502707272) (lf 67626341195859) (lf 67626341195859)) (node (lf 1702428837122097210) (lf 1044946171204288545) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 4094009357) (lf 1144001175226966046) (lf 909835981346619428) (lf 4094009357)) (node (lf 50033081294923) (lf 9372062967922403770396) (lf 50033081294923) (lf 50033081294923)) (node (lf 14966972575) (lf 141301337702433) (lf 14966972575) (lf 14966972575)) (node (lf 1056881) (lf 7453160220494521352200) (lf 1056881) (lf 1056881)))) (node (node (node (lf 109962438246537) (lf 3162419) (lf 108856349065228) (lf 109962438246537)) (node (lf 101717107957911) (lf 5829855753602429288464) (lf 8707773037675025088580) (lf 101717107957911)) (node (lf 5436465169) (lf 7600842279266732589100) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735759) (lf 1157559254183215118) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12080873624) (lf 3318163) (lf 882783596853886990) (lf 12080873624)) (node (lf 1564735) (lf 9150287705672744402968) (lf 9076861061328427384936) (lf 1564735)) (node (lf 65427317907479) (lf 9371846808334429126708) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511255) (lf 1157555958064201778) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8191210140627843072142) (lf 3383707) (lf 7305793441184017317910) (lf 8191210140627843072142)) (node (lf 954875284611965122) (lf 9371765728147973521432) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070931) (lf 9372081006510169096264) (lf 14967070931) (lf 14967070931)) (node (lf 68727732084845) (lf 1071972167417741345) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11142328850567662002190) (lf 1116987273641484332) (lf 1062964968028782628) (lf 11142328850567662002190)) (node (lf 1679437) (lf 7379508364282998194206) (lf 1679437) (lf 1679437)) (node (lf 1777873) (lf 1157532865501102088) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 7231925392399170682888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143965709) (lf 3473729) (lf 1098976173398310924) (lf 42333143965709)) (node (lf 8120639541) (lf 8855148803294062952464) (lf 9224444001326417690692) (lf 8120639541)) (node (lf 1728595) (lf 9371873825534146887724) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 97867339808804) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 118209782210711) (lf 3228009) (lf 9076599803072016171022) (lf 118209782210711)) (node (lf 17114325175) (lf 9297870665461944008728) (lf 17114325175) (lf 17114325175)) (node (lf 135804653068439) (lf 9371900852629469298742) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371822262) (lf 1157552660737228868) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1315079681179164676) (lf 1080943082922860560) (lf 8707773012386257649686) (lf 1315079681179164676)) (node (lf 57729259987013) (lf 9298086838244058185752) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389369933) (lf 9150666037728258162766) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527069) (lf 1157562559026380908) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7583703057) (lf 1116992771199623222) (lf 1108019656671526948) (lf 7583703057)) (node (lf 130305886871749) (lf 8043744273325080887326) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621361844068098120) (lf 141296773742604) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3162383) (lf 8707754990291166740488) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9961593105864873598986) (lf 3424585) (lf 1071965570347876364) (lf 9961593105864873598986)) (node (lf 67624193450035) (lf 9150368766067990708240) (lf 9224416980828165046342) (lf 67624193450035)) (node (lf 48933972369477) (lf 7896044228741662457902) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 141302814277668) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550660253) (lf 3441009) (lf 9076689875064563744782) (lf 12550660253)) (node (lf 2105535) (lf 9371702677753190219800) (lf 2105535) (lf 2105535)) (node (lf 5973286937) (lf 8855392020763685584954) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955257345633878072) (lf 945864784204152902) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416524425) (lf 927848735823216664) (lf 945853783786012708) (lf 12416524425)) (node (lf 114912455614601) (lf 7379454319987958022172) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523604059) (lf 9372026971011221946454) (lf 8523604059) (lf 8523604059)) (node (lf 140204578889967) (lf 1062924286097981448) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 102816619602099) (lf 1117004865827602499) (lf 9002902918560800620594) (lf 102816619602099)) (node (lf 43435743043599) (lf 7600869298665473605672) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846282987) (lf 141300800765964) (lf 16846282987) (lf 16846282987)) (node (lf 3424537) (lf 8781695088973470040072) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548869) (lf 3440925) (lf 675618010907656204) (lf 548869)) (node (lf 133053390684339) (lf 1135020364117164099) (lf 8707773027779420438578) (lf 133053390684339)) (node (lf 100949364644900102929465414) (lf 8043600163634562908200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 129753177489420) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955787) (lf 3244363) (lf 1062960569982205964) (lf 113810124955787)) (node (lf 138001394393267) (lf 7896044212248988041232) (lf 9224471024023693590598) (lf 138001394393267)) (node (lf 102762974726248130400632900) (lf 7896107279136445759534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315731) (lf 141303216980004) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698143883) (lf 3178869) (lf 8781559984283183562766) (lf 14698143883)) (node (lf 1515697) (lf 7895981166252251250712) (lf 1515697) (lf 1515697)) (node (lf 14564384921) (lf 9371909862027747311674) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238713) (lf 1157554859894734918) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 163831125229612) (lf 954870333855924252) (lf 1107983372787269668) (lf 163831125229612)) (node (lf 114912455598217) (lf 7600842270470639566876) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523604047) (lf 9372026973210245202010) (lf 8523604047) (lf 8523604047)) (node (lf 140204578693311) (lf 639585916293333000) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 40133852274697) (lf 3162411) (lf 891795194289242124) (lf 40133852274697)) (node (lf 16443187381) (lf 1135039055815114819) (lf 9224443991430813040690) (lf 16443187381)) (node (lf 131406606491791) (lf 9150512894450206359592) (lf 131406606491791) (lf 131406606491791)) (node (lf 1135039063399170220) (lf 882794047180668942) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849055752) (lf 3391829) (lf 1099009158747635724) (lf 82209907429036952849055752)) (node (lf 8389107757) (lf 9372080975723843518480) (lf 9076897073632771997770) (lf 8389107757)) (node (lf 16443416773) (lf 9298140893534214635566) (lf 16443416773) (lf 16443416773)) (node (lf 134706483601589) (lf 1157533967831318578) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302559) (lf 3244411) (lf 1062931982679572502) (lf 1302559)) (node (lf 1613893) (lf 7600869289869380583448) (lf 1613893) (lf 1613893)) (node (lf 12765696389844770185298) (lf 9371900862525073948744) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139105067032763) (lf 1157555959674814538) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12617908397) (lf 1116985074618228776) (lf 1098987168514752548) (lf 12617908397)) (node (lf 12175256454401242972170) (lf 6862945487022662680606) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 729169) (lf 88519812939784) (lf 729169) (lf 729169)) (node (lf 3162371) (lf 801715503818375176) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106507) (lf 3326259) (lf 130849265975308) (lf 106507)) (node (lf 12282388631) (lf 8043465042451602014224) (lf 8560235113882099269700) (lf 12282388631)) (node (lf 7583965201) (lf 9371765739143089799212) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374734) (lf 882794047717539862) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1237015) (lf 3490145) (lf 1062927584633061390) (lf 1237015)) (node (lf 4228309023) (lf 6641539518842936737816) (lf 9224471046013926146158) (lf 4228309023)) (node (lf 119311441748119) (lf 9371927873127721943092) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684415537923153974) (lf 891820489163980868) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 270353) (lf 684626312694005776) (lf 8781532967083465801750) (lf 270353)) (node (lf 47834058006599) (lf 7896107267041817853976) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846119123) (lf 9298122895628379537484) (lf 16846119123) (lf 16846119123)) (node (lf 68727731888189) (lf 1108000967859552338) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 16040452239) (lf 900815587818102830) (lf 1062977062656868388) (lf 16040452239)) (node (lf 42336231399437) (lf 7896107270340352737310) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445732885817342951584) (lf 945844441561317384) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 8707664918298619166728) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000833945388945089052676) (lf 3227973) (lf 945863679390810124) (lf 81000833945388945089052676)) (node (lf 12416639129) (lf 6715389541134645952528) (lf 8781560015069509140550) (lf 12416639129)) (node (lf 1522266157846519874) (lf 9298239971626505338924) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507192107217) (lf 108862456250404) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117659959279767) (lf 3244397) (lf 8707745986390446866446) (lf 117659959279767)) (node (lf 516153) (lf 6715371531134182948888) (lf 516153) (lf 516153)) (node (lf 9076770979996205891734) (lf 9298239977124063477814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440393833) (lf 1098986072023400516) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1491112) (lf 711652308504789016) (lf 8560235088593331830806) (lf 1491112)) (node (lf 57730333745221) (lf 9150548914451132366872) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980353243) (lf 9372081009808703979598) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 1157562559563251828) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11879686313) (lf 1116994970222878778) (lf 7748515314347014651954) (lf 11879686313)) (node (lf 990906280989769924) (lf 9372062969021915398174) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803241) (lf 17247272972) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440913) (lf 7748542312855034740744) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1589386) (lf 3359007) (lf 891790796242665484) (lf 1589386)) (node (lf 64325524299827) (lf 1117009263874179139) (lf 8560235103986494619698) (lf 64325524299827)) (node (lf 131405666967751) (lf 9297996775047603634216) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639378441600868428) (lf 141303216979980) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 927837190414786698) (lf 3391821) (lf 1126010965704917004) (lf 927837190414786698)) (node (lf 16845889723) (lf 7896125277042280857616) (lf 9002956974950468698186) (lf 16845889723)) (node (lf 119311307530437) (lf 9371846805035894243374) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 141303619682340) (lf 2007157) (lf 2007157))) (node (node (lf 119857371906186) (lf 3228023) (lf 8707809036785230168078) (lf 119857371906186)) (node (lf 2105521) (lf 7379481339386699038744) (lf 2105521) (lf 2105521)) (node (lf 16711885001) (lf 9298239979323086733370) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 1157560357452955718) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1417261) (lf 1135014318951071772) (lf 945863679390810148) (lf 1417261)) (node (lf 128107132035209) (lf 7600977378459460927516) (lf 128107132035209) (lf 128107132035209)) (node (lf 14967070927) (lf 9298276037806919712880) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099733975230) (lf 7453124191697502322696) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740205152083657170948) (lf 3309867) (lf 1062931982679457804) (lf 9740205152083657170948)) (node (lf 31339772796951) (lf 1135043453861691459) (lf 8707755023276515573828) (lf 31339772796951)) (node (lf 8781650092566125297806) (lf 9150548923247225389096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 909815644944941070) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936845490254913678) (lf 3359063) (lf 1126035154961088524) (lf 936845490254913678)) (node (lf 16980091067) (lf 6420169582758764707864) (lf 9076843034835289964626) (lf 16980091067)) (node (lf 65426915254355) (lf 9298276001523035996206) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664330421) (lf 1157540564901183538) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613844549654) (lf 3375485) (lf 1125982378402283542) (lf 10551960982613844549654)) (node (lf 46734412128261) (lf 7527091320773662916632) (lf 46734412128261) (lf 46734412128261)) (node (lf 138003542139091) (lf 9371909869724328706120) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034555501134042) (lf 1107996567665557578) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 15839232173) (lf 918841537910636588) (lf 1044946171204288548) (lf 15839232173)) (node (lf 120410282221707) (lf 7379472335485979164702) (lf 120410282221707) (lf 120410282221707)) (node (lf 1827025) (lf 1157507576733286408) (lf 1827025) (lf 1827025)) (node (lf 3227907) (lf 945830694041714696) (lf 3227907) (lf 3227907)))) (node (node (node (lf 614411) (lf 3359031) (lf 882803388063301644) (lf 614411)) (node (lf 16577454263) (lf 7895909104260166680592) (lf 9076743947946906239044) (lf 16577454263)) (node (lf 14027448465) (lf 8043699245025388494892) (lf 14027448465) (lf 14027448465)) (node (lf 1144045712696787118) (lf 1044923634303172630) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 47832447049751) (lf 3195235) (lf 1125977980355772430) (lf 47832447049751)) (node (lf 8523341855) (lf 7526983234382605828120) (lf 8523341855) (lf 8523341855)) (node (lf 135804653068499) (lf 7379535399074901999670) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672215) (lf 909834885526011972) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319057) (lf 900799095143686160) (lf 7453376400973216923670) (lf 1319057)) (node (lf 1468220762757849154) (lf 9371846792941266337816) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 6241869909) (lf 9298239989218691383372) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 1157555961688080488) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3288719377) (lf 1116988373153112110) (lf 1126027458379579428) (lf 3288719377)) (node (lf 59928551661581) (lf 8855355976573503766558) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990851) (lf 1157554855733985288) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 7305793433487435923464) (lf 3227913) (lf 3227913)))) (node (node (node (lf 25840603766799) (lf 3162439) (lf 1098986069003108364) (lf 25840603766799)) (node (lf 16711622837) (lf 8043555114444149587984) (lf 8560235114981610897478) (lf 16711622837)) (node (lf 133605361377491) (lf 9372080991117006307372) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856689) (lf 141300800765988) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84628054252200188107210760) (lf 3244399) (lf 9224254820455253835790) (lf 84628054252200188107210760)) (node (lf 466993) (lf 7600815246673852039192) (lf 466993) (lf 466993)) (node (lf 5973401685) (lf 7896107285733515526202) (lf 5973401685) (lf 5973401685)) (node (lf 66528440295481) (lf 1126007669787672644) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57727112224777) (lf 774702703288090648) (lf 8781713111068560949270) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 9298239960631389061144) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14832803997) (lf 9372026969911710318676) (lf 14832803997) (lf 14832803997)) (node (lf 69827243728959) (lf 74769206706184) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 16174686377) (lf 1117002666804314179) (lf 9076680887656518287410) (lf 16174686377)) (node (lf 1062970472298815684) (lf 8855211866882985787432) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 136355549880488) (lf 107762944606220) (lf 136355549880488) (lf 136355549880488)) (node (lf 3211543) (lf 9002920909869565952008) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 2483134469) (lf 3178789) (lf 1062927584632881164) (lf 2483134469)) (node (lf 11363464596172608782372) (lf 1117010363385823299) (lf 8707908135768241799218) (lf 11363464596172608782372)) (node (lf 131405532717255) (lf 7822320299542938452008) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873101) (lf 137449758998540) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9346855575561) (lf 3457359) (lf 1098993765584617484) (lf 9346855575561)) (node (lf 4094124085) (lf 9371900831738748370960) (lf 9003056054142271029322) (lf 4094124085)) (node (lf 134704470319301) (lf 9150512897748741242926) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 141304022384676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 3342711) (lf 9076897040647423164430) (lf 1286173)) (node (lf 565315) (lf 7895990173451506008088) (lf 565315) (lf 565315)) (node (lf 1794139) (lf 9372080998813587701818) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 945866983227408458) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 4094009381) (lf 819741998096760862) (lf 1098986069003108388) (lf 4094009381)) (node (lf 8560262142083443769480) (lf 8855419025868775440412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114587351) (lf 88520216551438) (lf 17114587351) (lf 17114587351)) (node (lf 1056895) (lf 6567716504954852261896) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261243017) (lf 3457325) (lf 1125982378402168844) (lf 110512261243017)) (node (lf 65425170161687) (lf 1144052852273938499) (lf 9224263857341322543172) (lf 65425170161687)) (node (lf 5436465229) (lf 9372026945722454507560) (lf 5436465229) (lf 5436465229)) (node (lf 1648379043718479918) (lf 1157552657113350158) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14295474329) (lf 3473755) (lf 7453160223793056235534) (lf 14295474329)) (node (lf 12684992669) (lf 7600761203478323494936) (lf 9003083080138081812562) (lf 12684992669)) (node (lf 65426781003847) (lf 9371765743541136310324) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513849524) (lf 1157554858552557618) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14966579351) (lf 3506557) (lf 8560090973405255712790) (lf 14966579351)) (node (lf 11953868501719538221060) (lf 8043600154838469885976) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846135515) (lf 9372026963314640552008) (lf 16846135515) (lf 16846135515)) (node (lf 9298289549712696230074) (lf 1157552661676752978) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4228243471) (lf 981879282807103532) (lf 1107996566926999588) (lf 4228243471)) (node (lf 8634004080183119200394) (lf 7600842271570151194654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1810641) (lf 141296371269640) (lf 1810641) (lf 1810641)) (node (lf 3293443) (lf 1098953083654012936) (lf 3293443) (lf 3293443)))) (node (node (node (lf 24740152582149) (lf 3375425) (lf 1044932977064558604) (lf 24740152582149)) (node (lf 3825655861) (lf 7379409277394614468624) (lf 9076861041537218084932) (lf 3825655861)) (node (lf 16174948553) (lf 9371864818334892130348) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913457) (lf 1157559254720086038) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985504407) (lf 3342691) (lf 7748434229762512535566) (lf 100615985504407)) (node (lf 17114325179) (lf 8043492068447412797464) (lf 17114325179) (lf 17114325179)) (node (lf 135804116164759) (lf 9371846809433940754486) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 945863682545041476) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10773132750418941878276) (lf 963849490866397200) (lf 9076689879462610255894) (lf 10773132750418941878276)) (node (lf 117661167575234) (lf 8043708241229526974488) (lf 117661167575234) (lf 117661167575234)) (node (lf 6241820749) (lf 8855401038958056620110) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245757) (lf 1157555961956515948) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7583703085) (lf 1135006070465912884) (lf 1099009158747635748) (lf 7583703085)) (node (lf 114912724082885) (lf 9298086841542593069086) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 78067540279308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195149) (lf 9002893888271801679880) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9961448981879765196810) (lf 3293511) (lf 945864778902454284) (lf 9961448981879765196810)) (node (lf 1531963) (lf 7527055287578597376016) (lf 9076743949046417866822) (lf 1531963)) (node (lf 1089990970819895490) (lf 9297969756748374245422) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9445818463007429755056) (lf 141301337702436) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877001) (lf 3342703) (lf 8707754993589701623822) (lf 14563877001)) (node (lf 1564857) (lf 8855193843688383250456) (lf 1564857) (lf 1564857)) (node (lf 8120901717) (lf 9371846811632964010042) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943288) (lf 909835985037639750) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 89464347826477860678565896) (lf 878301993096364056) (lf 882803388063301668) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 6346391615862070296604) (lf 128106595147973) (lf 128106595147973)) (node (lf 1826911) (lf 9298140915524447191126) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 909801896485683208) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 168228903354419) (lf 1144024269602144328) (lf 8560181060790966075442) (lf 168228903354419)) (node (lf 44535523139599) (lf 9150368779262130241576) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040960235) (lf 108860308766732) (lf 16040960235) (lf 16040960235)) (node (lf 3326231) (lf 8781596009781667708936) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 13745036271621) (lf 3309861) (lf 1125977980355592204) (lf 13745036271621)) (node (lf 134702591025331) (lf 1117012562409111619) (lf 8781713126461723738162) (lf 134702591025331)) (node (lf 131405532717199) (lf 9298059825442386935848) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416012) (lf 88520215789582) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44531361898505) (lf 3277139) (lf 1099005860212703244) (lf 44531361898505)) (node (lf 4094074925) (lf 9298239956233342550032) (lf 9224434997425697816650) (lf 4094074925)) (node (lf 14564368581) (lf 9298113871936450363438) (lf 14564368581) (lf 14564368581)) (node (lf 1675407238955171892) (lf 1157532868319674418) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10478164998020239958028) (lf 3473785) (lf 891795194289356822) (lf 10478164998020239958028)) (node (lf 1614019) (lf 9297942723055982067736) (lf 1614019) (lf 1614019)) (node (lf 67626341195851) (lf 9150512912042392404040) (lf 67626341195851) (lf 67626341195851)) (node (lf 1702429936633724986) (lf 1044946172882255946) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7315365933) (lf 774711499381112872) (lf 945864778902454308) (lf 7315365933)) (node (lf 50033081278475) (lf 9372080982320913285148) (lf 50033081278475) (lf 50033081278475)) (node (lf 17114587295) (lf 141302814277665) (lf 17114587295) (lf 17114587295)) (node (lf 2105599) (lf 7748308125674411048968) (lf 2105599) (lf 2105599)))) (node (node (node (lf 109962438312073) (lf 3195187) (lf 111055640756236) (lf 109962438312073)) (node (lf 135802102669491) (lf 6346364587667236257808) (lf 8781560013969997512772) (lf 135802102669491)) (node (lf 5436448841) (lf 8855220876281263800364) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735727) (lf 1107974028549603342) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14228357272) (lf 3375457) (lf 891790796242845710) (lf 14228357272)) (node (lf 4228341815) (lf 9371648634557661675544) (lf 9076870068527682142312) (lf 4228341815)) (node (lf 65426780905495) (lf 8855364995867386429492) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 1157559256599134258) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1318945) (lf 3408255) (lf 7453367393773962166294) (lf 1318945)) (node (lf 112163609419970) (lf 7379535382582227583000) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070923) (lf 7896134317226884448332) (lf 14967070923) (lf 14967070923)) (node (lf 68727732084829) (lf 1071972168693039186) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11879702671) (lf 1135001672419401772) (lf 1071972167417741348) (lf 11879702671)) (node (lf 44535388921925) (lf 7379535385880762466334) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105561) (lf 891801246032773128) (lf 2105561) (lf 2105561)) (node (lf 3416479) (lf 7305712368694143107080) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217707533) (lf 3506497) (lf 1107983372787269644) (lf 42334217707533)) (node (lf 8120639529) (lf 9150296708473952649232) (lf 9076897070334237114436) (lf 8120639529)) (node (lf 50033618231379) (lf 8855419034664868462636) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 107756703219745) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100066162573463) (lf 3260777) (lf 9224173755661961019406) (lf 100066162573463)) (node (lf 12819226783) (lf 9371657641756916432920) (lf 12819226783) (lf 12819226783)) (node (lf 135804116066455) (lf 8043744286519220420662) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117028513516011702) (lf 1062957275004371012) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1315079681447600132) (lf 1116971880478695440) (lf 8781559988681230073878) (lf 1315079681447600132)) (node (lf 40136939708425) (lf 9371873814539030609944) (lf 40136939708425) (lf 40136939708425)) (node (lf 6241755165) (lf 9298239990318203011150) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 1157559260625666158) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11879702701) (lf 1135007169977540662) (lf 1126034055449444388) (lf 11879702701)) (node (lf 130306960629963) (lf 8855419026968287068190) (lf 130306960629963) (lf 130306960629963)) (node (lf 1621361844068098088) (lf 88520752545804) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211535) (lf 8781541966586139164680) (lf 3211535) (lf 3211535)))) (node (node (node (lf 96216999387275) (lf 3457353) (lf 1098987168514752524) (lf 96216999387275)) (node (lf 8254906427) (lf 9297942718657935556624) (lf 9003074066341757288518) (lf 8254906427)) (node (lf 64327672045651) (lf 9371783754641110941742) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 141303082745892) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698143901) (lf 3457393) (lf 9224263827654508593166) (lf 14698143901)) (node (lf 1548473) (lf 6420241640352802766872) (lf 1548473) (lf 1548473)) (node (lf 8120901657) (lf 9371900854828492554298) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 945864782056669254) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637881001) (lf 963877532842246168) (lf 1044932977064558628) (lf 15637881001)) (node (lf 128107668906183) (lf 7600833263271384809500) (lf 128107668906183) (lf 128107668906183)) (node (lf 6376087583) (lf 9372062999808240975958) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889951) (lf 1071931485486940168) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 133602945179827) (lf 1135019264605519939) (lf 9076689894855773044786) (lf 133602945179827)) (node (lf 61029271330891) (lf 7896017203845363302440) (lf 61029271330891) (lf 61029271330891)) (node (lf 16040943819) (lf 115459526115340) (lf 16040943819) (lf 16040943819)) (node (lf 3473689) (lf 9076842994153359736840) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 548875) (lf 3473693) (lf 78067741605900) (lf 548875)) (node (lf 133053390700723) (lf 1135020368882270286) (lf 8781560004074392862770) (lf 133053390700723)) (node (lf 100948774286038799349235726) (lf 9150404808059149271080) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 141303082745868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3260747) (lf 1071967769371164684) (lf 113811198828687)) (node (lf 16845873339) (lf 7600959357463881646096) (lf 8560235117180634153034) (lf 16845873339)) (node (lf 12544200349672429731908) (lf 8043681231726390607918) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846315699) (lf 134148203511841) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698373279) (lf 3277173) (lf 9002920913168100835342) (lf 14698373279)) (node (lf 1515681) (lf 6641611576436974796824) (lf 1515681) (lf 1515681)) (node (lf 14564368585) (lf 8855419042361449857082) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360920) (lf 1071965573770756166) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 163830319906826) (lf 963877533110681628) (lf 1125997771565187108) (lf 163830319906826)) (node (lf 128107668906181) (lf 9371765730346996776988) (lf 128107668906181) (lf 128107668906181)) (node (lf 6375989279) (lf 9298276025712291807322) (lf 6375989279) (lf 6375989279)) (node (lf 140204310388927) (lf 6567680476157833232392) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40134926016521) (lf 3195179) (lf 909809593067159564) (lf 40134926016521)) (node (lf 16443220149) (lf 1135039060579942512) (lf 7453376426261984362564) (lf 16443220149)) (node (lf 8781650092566125297862) (lf 9371873823335123632168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 1157532865903755278) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 3424597) (lf 1108016358136594444) (lf 97316511015049)) (node (lf 8389107741) (lf 5829873772398985314328) (lf 8707908153360427843666) (lf 8389107741)) (node (lf 9003002018649834406084) (lf 9371927869829187059758) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028053) (lf 909824992068845618) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 34636696838159) (lf 3277179) (lf 1071939182068531222) (lf 34636696838159)) (node (lf 46734412161093) (lf 7896017195049270280216) (lf 46734412161093) (lf 46734412161093)) (node (lf 12765696389844770185290) (lf 8043744296414825070664) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204578660539) (lf 1157559258209747018) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 129754989985965) (lf 1134999473396146216) (lf 1107994367903711268) (lf 129754989985965)) (node (lf 12175256455500754599946) (lf 7379454321087469649950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 106390194915959185433296928) (lf 141296371073032) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3187075) (lf 882780298319003656) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033271307) (lf 3375413) (lf 134148203511820) (lf 5033271307)) (node (lf 16577388723) (lf 5829873768000938803216) (lf 8707809066472044118084) (lf 16577388723)) (node (lf 14027448525) (lf 7527109346167288709164) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788374702) (lf 909815645481811990) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 30238650343447) (lf 3514795) (lf 1071934784022020110) (lf 30238650343447)) (node (lf 8523341879) (lf 6715326495137909162008) (lf 8523341879) (lf 8523341879)) (node (lf 135804250415303) (lf 9372026952319524274228) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684412239320891446) (lf 1157533969039278148) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1319071) (lf 711647910458277904) (lf 9002893895968383074326) (lf 1319071)) (node (lf 12027664488512367419458) (lf 8043681219631762702360) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16846119115) (lf 8855419052257054507084) (lf 16846119115) (lf 16846119115)) (node (lf 68727329366109) (lf 1157560358258262098) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1071961176731410574) (lf 900827139535339566) (lf 1071984262045827108) (lf 1071961176731410574)) (node (lf 59929625469003) (lf 8043681222930297585694) (lf 59929625469003) (lf 59929625469003)) (node (lf 2900034) (lf 1157540562082611208) (lf 2900034) (lf 2900034)) (node (lf 3383707) (lf 8781451894593591590920) (lf 3383707) (lf 3383707)))) (node (node (node (lf 81000834017446539126980612) (lf 3260741) (lf 1044942872669356044) (lf 81000834017446539126980612)) (node (lf 16711622839) (lf 7527046280379342618640) (lf 9002920943954426413126) (lf 16711622839)) (node (lf 120410953392339) (lf 9372026947921477763116) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107185) (lf 108860308766756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 3309933) (lf 8781532962685419290638) (lf 1253401)) (node (lf 516145) (lf 6862945483724127797272) (lf 516145) (lf 516145)) (node (lf 9076798002144061472918) (lf 9372026953419035902006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393817) (lf 1157559257807093828) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1491118) (lf 878288798956634136) (lf 8707809041183276679190) (lf 1491118)) (node (lf 57729259970569) (lf 9371909843336049639448) (lf 57729259970569) (lf 57729259970569)) (node (lf 14832853149) (lf 9371909876321398472788) (lf 14832853149) (lf 14832853149)) (node (lf 2089087) (lf 1157562559697469558) (lf 2089087) (lf 2089087))) (node (node (lf 11879686289) (lf 1144016568389754938) (lf 8560172053591711318066) (lf 11879686289)) (node (lf 1062963875027697860) (lf 9372080983420424912926) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789159081) (lf 97867339808780) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457297) (lf 8560199052099731406856) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 872488965) (lf 3408159) (lf 909805195020582924) (lf 872488965)) (node (lf 64324987412517) (lf 1135023662652096579) (lf 8707809056576439468082) (lf 64324987412517)) (node (lf 114912858267791) (lf 9371783751342576058408) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600868396) (lf 141303619682316) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 927837191354318991) (lf 3440973) (lf 1044950569250865164) (lf 927837191354318991)) (node (lf 16845856947) (lf 7896134284241535614992) (lf 9076743951245441122378) (lf 16845856947)) (node (lf 121510330785989) (lf 7896134300734210031662) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 135250735710244) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119859250970780) (lf 3252619) (lf 9224317870850037137422) (lf 119859250970780)) (node (lf 2105505) (lf 7527055291976643887128) (lf 2105505) (lf 2105505)) (node (lf 14564270233) (lf 9372026955618059157562) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 1126008769299300422) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3288703013) (lf 1144000075715338268) (lf 1044942872669356068) (lf 3288703013)) (node (lf 128107668906121) (lf 8855355975473992138780) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114587355) (lf 9372063014101892137072) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099197104318) (lf 7748272096877392019464) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 92919001391241) (lf 3326251) (lf 1071939182068416524) (lf 92919001391241)) (node (lf 65424767508531) (lf 1135043458626453624) (lf 8781541999571487998020) (lf 65424767508531)) (node (lf 8781650092566125265038) (lf 9298140890235679752232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438094895) (lf 1157536164438687758) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850312) (lf 3359067) (lf 675618011847245838) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 6862891440528599253016) (lf 9224416987425234813010) (lf 12685058221)) (node (lf 48934106587159) (lf 9372062977818008420398) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982863572) (lf 1044932980890206258) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10551960982613844549646) (lf 3391869) (lf 7231925400095752077334) (lf 10551960982613844549646)) (node (lf 11953868503918762827842) (lf 7600878297068635340824) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14832853203) (lf 9298140907827865796680) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034555501134010) (lf 1157560357721391178) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 129754989985965) (lf 927836086473351212) (lf 1062960569982205988) (lf 129754989985965)) (node (lf 129207314800843) (lf 7527046288075924013086) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105567) (lf 74769206878216) (lf 2105567) (lf 2105567)) (node (lf 3252619) (lf 1044909887320260616) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171595) (lf 3359035) (lf 891810587452260364) (lf 1171595)) (node (lf 16577388695) (lf 9371648630159615164432) (lf 9224317900536851087428) (lf 16577388695)) (node (lf 14027432137) (lf 8855355984270085161004) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 1157552657650221078) (lf 1974385) (lf 1974385))) (node (node (lf 1252047977422454807) (lf 3228003) (lf 7231925395697705566222) (lf 1252047977422454807)) (node (lf 12819325111) (lf 7600770210677578252312) (lf 12819325111) (lf 12819325111)) (node (lf 122609976631447) (lf 9371783759039157452854) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204444672183) (lf 1157536168062566468) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 29140078370853) (lf 918813493921603600) (lf 8560181045397803286550) (lf 29140078370853)) (node (lf 118211393167559) (lf 7600977376260437671960) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241869901) (lf 9372026965513663807564) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792886373586534460) (lf 1157559260223012968) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7583703087) (lf 1135002771931029550) (lf 1071986461069115428) (lf 7583703087)) (node (lf 59929625468941) (lf 7896134291938117009438) (lf 59929625468941) (lf 59929625468941)) (node (lf 16242262210) (lf 1157555955245629448) (lf 16242262210) (lf 16242262210)) (node (lf 3293449) (lf 7453367386077380771848) (lf 3293449) (lf 3293449)))) (node (node (node (lf 43432789811215) (lf 3211591) (lf 1107993268392067084) (lf 43432789811215)) (node (lf 12416524441) (lf 8855211853688846254096) (lf 8707809067571555745862) (lf 12416524441)) (node (lf 8929206034056162730178) (lf 7379508373079091216430) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445818464107210014928) (lf 115454224138273) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10330573028833030774792) (lf 3260783) (lf 7453376396575170412558) (lf 10330573028833030774792)) (node (lf 401441) (lf 7822176175558769311768) (lf 401441) (lf 401441)) (node (lf 5973401673) (lf 8043681238323460374586) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077785) (lf 1157562556342026308) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57727649128457) (lf 783709902542848024) (lf 9076861016248450646038) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 9372026936926361485336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16980353229) (lf 9372062998708729348180) (lf 16980353229) (lf 16980353229)) (node (lf 69826975227999) (lf 801715503818178568) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 16174686353) (lf 1135017065582231619) (lf 9224254840246463135794) (lf 16174686353)) (node (lf 1695823) (lf 7379481348182792060968) (lf 1695823) (lf 1695823)) (node (lf 131957033337000) (lf 141300398063628) (lf 131957033337000) (lf 131957033337000)) (node (lf 3227927) (lf 9076707886164538376200) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 4630618117) (lf 3195173) (lf 1071934784021839884) (lf 4630618117)) (node (lf 11363716799950966136882) (lf 1135024766928781398) (lf 8781695112063214223410) (lf 11363716799950966136882)) (node (lf 113813078204559) (lf 7896107275837910876200) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639757) (lf 141304022384652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854093) (lf 3162451) (lf 1108000964973576204) (lf 26939175854093)) (node (lf 4094124077) (lf 9150566924451595370512) (lf 9076843030437243453514) (lf 4094124077)) (node (lf 14295916741) (lf 9298086850338686091310) (lf 14295916741) (lf 14295916741)) (node (lf 1675407239156768852) (lf 882803388063301665) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1279055281669775372) (lf 3408249) (lf 9224480000436622770190) (lf 1279055281669775372)) (node (lf 581699) (lf 8043564126041450856472) (lf 581699) (lf 581699)) (node (lf 51133398278219) (lf 8855355999663247949896) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727731871803) (lf 945866981079924810) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3020201997) (lf 1080950779504255006) (lf 1107993268392067108) (lf 3020201997)) (node (lf 8560262142083443753096) (lf 9298239962830412316700) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 14967038111) (lf 141300398063649) (lf 14967038111) (lf 14967038111)) (node (lf 1056893) (lf 7231799291609604079624) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92369178460297) (lf 3506477) (lf 97859890610188) (lf 92369178460297)) (node (lf 11437260579666835947542) (lf 1144052856904466556) (lf 7748542345840383574084) (lf 11437260579666835947542)) (node (lf 5436465225) (lf 9372080988917983051816) (lf 5436465225) (lf 5436465225)) (node (lf 1648386740299874350) (lf 1157554856136638478) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14295670937) (lf 3490139) (lf 9076473702282449567758) (lf 14295670937)) (node (lf 16980091053) (lf 8043483061248158040088) (lf 9076870056433054236754) (lf 16980091053)) (node (lf 47834326425623) (lf 7822320306140008218676) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982617780) (lf 1071954575231434785) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12819095695) (lf 3539325) (lf 9076599807470062682134) (lf 12819095695)) (node (lf 11953868503918561476612) (lf 9150404799263056248856) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 122610245066955) (lf 9298276015816687157320) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372076526007534436538) (lf 1062964971585765458) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7449600047) (lf 981891932693938220) (lf 1126010965704917028) (lf 7449600047)) (node (lf 8634058123378647646346) (lf 8855220868584682405918) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105565) (lf 801729253485199368) (lf 2105565) (lf 2105565)) (node (lf 3318163) (lf 1107960283042971656) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42332338626565) (lf 3408193) (lf 1062947375842476044) (lf 42332338626565)) (node (lf 8120639543) (lf 7526983229984559317008) (lf 9003083072441500418116) (lf 8120639543)) (node (lf 14027399313) (lf 8855364991469339918380) (lf 14027399313) (lf 14027399313)) (node (lf 62129722695761) (lf 1157560354231730198) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171548823) (lf 3178857) (lf 8560090969007209201678) (lf 118208171548823)) (node (lf 12819292335) (lf 8855148807692109463576) (lf 12819292335) (lf 12819292335)) (node (lf 135804653068487) (lf 9298077847537477845046) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 1157540566109143108) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1315079681447624741) (lf 963877532305375248) (lf 7748542320551616135190) (lf 1315079681447624741)) (node (lf 117661570228418) (lf 8855364980474223640600) (lf 117661570228418) (lf 117661570228418)) (node (lf 8389369941) (lf 9150548944137946316878) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180253) (lf 1157559260491448428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3288670225) (lf 927841584031490102) (lf 1108016358136594468) (lf 3288670225)) (node (lf 130306155323595) (lf 9371873817837565493278) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129453998121) (lf 88520215609356) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244301) (lf 9076680864566774104072) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9961593097067841052682) (lf 3342663) (lf 1044943972181000204) (lf 9961593097067841052682)) (node (lf 4094124083) (lf 7600842263873569800208) (lf 9224317901636362715206) (lf 4094124083)) (node (lf 1089990970954113218) (lf 9371756733043346669614) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 127550328438817) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161576584) (lf 3375473) (lf 8781541969884674048014) (lf 7969822190145161576584)) (node (lf 1564849) (lf 9150341748868272947224) (lf 1564849) (lf 1564849)) (node (lf 5973385241) (lf 8855355991966666555450) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 1157536168196784198) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11879653513) (lf 900827138058944536) (lf 891810587452260388) (lf 11879653513)) (node (lf 110514274869385) (lf 7526983236581629083676) (lf 110514274869385) (lf 110514274869385)) (node (lf 6376087639) (lf 9371927891819419615318) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711704186097745982) (lf 945830694041518088) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 168229171789875) (lf 927853678659469379) (lf 8707755013380910923826) (lf 168229171789875)) (node (lf 52232104534087) (lf 6715425583125804515368) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846266603) (lf 141300532297740) (lf 16846266603) (lf 16846266603)) (node (lf 3375385) (lf 9002956938666584981512) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 22541129293829) (lf 3326245) (lf 82465788182540) (lf 22541129293829)) (node (lf 12685058227) (lf 1135026961187029059) (lf 9076861031641613434930) (lf 12685058227)) (node (lf 131406606491847) (lf 9371846801737359360040) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135039063399415980) (lf 78073982910478) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 44531361882121) (lf 3293523) (lf 1108013059601661964) (lf 44531361882121)) (node (lf 4094074909) (lf 9372026932528314974224) (lf 9003083075740035301450) (lf 4094074909)) (node (lf 16443449557) (lf 9298122879135705120814) (lf 16443449557) (lf 16443449557)) (node (lf 136905641320629) (lf 891810587452260385) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164998020239958028) (lf 3506553) (lf 909809593067274262) (lf 10478164998020239958028)) (node (lf 1630403) (lf 9371729699350954491928) (lf 1630403) (lf 1630403)) (node (lf 67626072694859) (lf 9371873840927309676616) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204713140467) (lf 1157552661139882058) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 7315234829) (lf 900812289283219496) (lf 1044943972181000228) (lf 7315234829)) (node (lf 12175256455500821782594) (lf 6346436652957855711262) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 778329) (lf 141303082745889) (lf 778329) (lf 778329)) (node (lf 2105597) (lf 8707538817509052563464) (lf 2105597) (lf 2105597)))) (node (node (node (lf 900812294652559497) (lf 3227955) (lf 115454224138252) (lf 900812294652559497)) (node (lf 12416639127) (lf 6420151563962208682000) (lf 9002920942854914785348) (lf 12416639127)) (node (lf 7583965261) (lf 9297942734051098345516) (lf 7583965261) (lf 7583965261)) (node (lf 132507191861423) (lf 1125988427059118094) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14228553880) (lf 3408225) (lf 909805195020763150) (lf 14228553880)) (node (lf 4228341807) (lf 6198817661073102192664) (lf 9224444021117626990696) (lf 4228341807)) (node (lf 103366625961301253300994070) (lf 9371873829932193398836) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440148023) (lf 1157560356110778418) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270367) (lf 3473791) (lf 7748515298953851863062) (lf 270367)) (node (lf 116561655931074) (lf 7600896311467144855576) (lf 116561655931074) (lf 116561655931074)) (node (lf 16846151899) (lf 8855365009061525962828) (lf 16846151899) (lf 16846151899)) (node (lf 68727732084797) (lf 1157555960211685458) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 16040468655) (lf 1135014320024813612) (lf 1098993765584617508) (lf 16040468655)) (node (lf 59928820162635) (lf 7896044219945569435678) (lf 59928820162635) (lf 59928820162635)) (node (lf 1777825) (lf 1157533965012746248) (lf 1777825) (lf 1777825)) (node (lf 3449251) (lf 7453286321284087955464) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143932933) (lf 3522881) (lf 1125997771565187084) (lf 42333143932933)) (node (lf 8120639513) (lf 9297870661063897497616) (lf 7748542346939895201862) (lf 8120639513)) (node (lf 12470404365078758056002) (lf 9150566939844758159404) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 111225898279995991730552880) (lf 107762944606244) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117658348617879) (lf 3309929) (lf 7305793436785970806798) (lf 117658348617879)) (node (lf 17114325167) (lf 6346436649659320827928) (lf 17114325167) (lf 17114325167)) (node (lf 9076798002144061571270) (lf 9371909859828724056118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050661371592886) (lf 1157554859760517188) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12282355881) (lf 1134986279256612880) (lf 9002920917566147346454) (lf 12282355881)) (node (lf 57729796874311) (lf 7896161310237346398232) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389369885) (lf 9372026966613175435342) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 1157560360137310318) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11879702697) (lf 1144014369366499382) (lf 1126035154961088548) (lf 11879702697)) (node (lf 130306155323589) (lf 9298239963929923944478) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621357445551554600) (lf 141297310679052) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3244303) (lf 9002902895471056437256) (lf 3244303) (lf 3244303)))) (node (node (node (lf 113809185431691) (lf 3490121) (lf 1107994367903711244) (lf 113809185431691)) (node (lf 8254873651) (lf 9371729694952907980816) (lf 9076870049835984470086) (lf 8254873651)) (node (lf 64327135158341) (lf 7527172397661583638574) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846348531) (lf 130849265975329) (lf 16846348531) (lf 16846348531))) (node (node (lf 12550643851) (lf 3482023) (lf 7748542316153569624078) (lf 12550643851)) (node (lf 1548465) (lf 7379472332187444281368) (lf 1548465) (lf 1548465)) (node (lf 14564384981) (lf 8043744288718243676218) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554777) (lf 1157540566243360838) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15637749897) (lf 1143997876692082712) (lf 1062947375842476068) (lf 15637749897)) (node (lf 119310502125705) (lf 8855211860285916020764) (lf 119310502125705) (lf 119310502125705)) (node (lf 6376054863) (lf 9372081014206750490710) (lf 6376054863) (lf 6376054863)) (node (lf 140204578889919) (lf 1098953083653816328) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 133603213615283) (lf 1144026463994478659) (lf 9224263847445717893170) (lf 133603213615283)) (node (lf 52232104534031) (lf 7379517376979811090472) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846250187) (lf 141301337702412) (lf 16846250187) (lf 16846250187)) (node (lf 3490073) (lf 9076861008551869251592) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 141841429250052) (lf 3490077) (lf 801718802353078284) (lf 141841429250052)) (node (lf 1482805) (lf 1144027563506122819) (lf 9002920932959310135346) (lf 1482805)) (node (lf 114912858300615) (lf 9371765736944066543656) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 130849265950732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 3293515) (lf 1098989367538040844) (lf 783713206245908618)) (node (lf 12819325107) (lf 9371846788543219826704) (lf 8707809069770579001418) (lf 12819325107)) (node (lf 12544308438262711230546) (lf 8855337970971087274030) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16309182643) (lf 134151224066084) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698373259) (lf 3162487) (lf 9076707889463073259534) (lf 14698373259)) (node (lf 2105529) (lf 6715398552731947221016) (lf 2105529) (lf 2105529)) (node (lf 16711885013) (lf 9150566947541339553850) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360888) (lf 1157555959406379078) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 163831125213194) (lf 981891931620196380) (lf 891820483057057828) (lf 163831125213194)) (node (lf 119310502109321) (lf 7527109337371195686940) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523603999) (lf 9372063002007264231514) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 7231763262812585050120) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205143287027277828) (lf 3244331) (lf 945838390622994444) (lf 9740205143287027277828)) (node (lf 1098981675520925874) (lf 1144046255204073539) (lf 7748524331441874059332) (lf 1098981675520925874)) (node (lf 8191291231262545068174) (lf 7896161319033439420456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 891801246435426318) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 792721505079378056) (lf 3473749) (lf 1126030756914511884) (lf 792721505079378056)) (node (lf 12685107381) (lf 6198808653873847435288) (lf 8781695129655400267858) (lf 12685107381)) (node (lf 1761367) (lf 9150666020136072118318) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 1157536166854606898) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 52228882882575) (lf 3309947) (lf 1098960780235407382) (lf 52228882882575)) (node (lf 42336097181701) (lf 6863008534118911098904) (lf 42336097181701) (lf 42336097181701)) (node (lf 12765696389844703002698) (lf 9150548940839411433544) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 138005018534075) (lf 1107996566926999585) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 15839133869) (lf 1135014319756378152) (lf 1126008766681628708) (lf 15839133869)) (node (lf 120410416455883) (lf 7822176178857304195102) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827037) (lf 725157614459142152) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 891787497707962376) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122891) (lf 3391797) (lf 135247849357324) (lf 122891)) (node (lf 135801968418967) (lf 6420169578360718196752) (lf 8781596042767016542276) (lf 135801968418967)) (node (lf 14027448521) (lf 8043618180232095678508) (lf 14027448521) (lf 14027448521)) (node (lf 1080995317913600174) (lf 1157536164975558678) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47830836387863) (lf 3539297) (lf 1098956382188896270) (lf 47830836387863)) (node (lf 4228243487) (lf 6862900447727854010392) (lf 4228243487) (lf 4228243487)) (node (lf 119311441649815) (lf 9372062981116543303732) (lf 119311441649815) (lf 119311441649815)) (node (lf 1684415537855774774) (lf 909834881834975265) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1319069) (lf 756683906732064784) (lf 9076680872263355498518) (lf 1319069)) (node (lf 1468216364308684866) (lf 9150485864056349065240) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9224371956933029675210) (lf 9298140910026889052236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 1157562557281550418) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3288719405) (lf 963877534318641198) (lf 1099005860212703268) (lf 3288719405)) (node (lf 59928551710733) (lf 9150485867354883948574) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990891) (lf 1044923633363648520) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 9002812823478508863496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 81000834017453136196747268) (lf 3293509) (lf 1062957271447273484) (lf 81000834017453136196747268)) (node (lf 12416622761) (lf 7600833256674315042832) (lf 9076707920249398837318) (lf 12416622761)) (node (lf 133605092925651) (lf 9298276000423524368428) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192074449) (lf 141300532297764) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48929945346057) (lf 3342701) (lf 9002893891570336563214) (lf 48929945346057)) (node (lf 499769) (lf 7379454317788934766616) (lf 499769) (lf 499769)) (node (lf 9076798001593970114710) (lf 9372062982216054931510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 1107993271278157892) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1384489) (lf 756688304778575896) (lf 8781596017478249103382) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 8855419023669752184856) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14832804045) (lf 9371927890719907987540) (lf 14832804045) (lf 14832804045)) (node (lf 69827243729007) (lf 639585914816921608) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 16174686381) (lf 954873077803057219) (lf 8707746006181656166450) (lf 16174686381)) (node (lf 1062970472298815690) (lf 7379472340983537303592) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136904835670185) (lf 141299189956620) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490065) (lf 8707773004689676255240) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 2483101701) (lf 3473695) (lf 945833992576417804) (lf 2483101701)) (node (lf 64325255864357) (lf 1144030862041055299) (lf 8781596032871411892274) (lf 64325255864357)) (node (lf 131405666967695) (lf 7527172394363048755240) (lf 131405666967695) (lf 131405666967695)) (node (lf 1639371844329504812) (lf 135250735710220) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 927837191354310794) (lf 3457357) (lf 1062964968028782604) (lf 927837191354310794)) (node (lf 1126004373065261234) (lf 9150512881256066826256) (lf 9224317903835385970762) (lf 1126004373065261234)) (node (lf 134705007206611) (lf 8043708253324154880046) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867061) (lf 141303753916452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119859250954378) (lf 3277175) (lf 9076842997451894620174) (lf 119859250954378)) (node (lf 9445588753034933305504) (lf 7600842268271616311320) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16711884953) (lf 9298276008120105762874) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 1157562556476244038) (lf 2056315) (lf 2056315))) (node (node (lf 3288702989) (lf 774706001822973982) (lf 1062957271447273508) (lf 3288702989)) (node (lf 8560262142083443769540) (lf 9371900838335818137628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 14967070879) (lf 9372081028500401651824) (lf 14967070879) (lf 14967070879)) (node (lf 9445881518900173848766) (lf 9224011622776840503304) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110511187435657) (lf 3391789) (lf 1098960780235292684) (lf 110511187435657)) (node (lf 65424767508503) (lf 1144050653250650179) (lf 9002902928456405270596) (lf 65424767508503)) (node (lf 8781650092016033906830) (lf 9371927866530652176424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740367253582) (lf 945844441963970574) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 936845490254913672) (lf 3391835) (lf 7231799294908138962958) (lf 936845490254913672)) (node (lf 12685058205) (lf 7379400274593406222360) (lf 8781713144053909782610) (lf 12685058205)) (node (lf 65427317907539) (lf 9372080992216517935150) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135043461982863540) (lf 1157552659529269298) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86441664369572614550765582) (lf 3416479) (lf 7305712376390724501526) (lf 86441664369572614550765582)) (node (lf 97926090784102505085681668) (lf 7822239225953552613400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 138003542139083) (lf 9371927884122838220872) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372081034555501002938) (lf 1126010968322555978) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1433647) (lf 927848737165393964) (lf 1071967769371164708) (lf 1433647)) (node (lf 8634058124478226456770) (lf 7600833264370896437278) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1826977) (lf 88519813136392) (lf 1826977) (lf 1826977)) (node (lf 3260675) (lf 1062924286098178056) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13624270987) (lf 3391803) (lf 909824986230177804) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 6346391609265000529936) (lf 9224416979728653418564) (lf 9076653869361651925142)) (node (lf 16174948557) (lf 9150503889449974857772) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 1062938032812687382) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1252047979033067543) (lf 3260771) (lf 7305712371992677990414) (lf 1252047979033067543)) (node (lf 12819325103) (lf 7822131139562495524888) (lf 12819325103) (lf 12819325103)) (node (lf 135804116164807) (lf 7822320307239519846454) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 945863679390810145) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 24741763391493) (lf 927820693310562320) (lf 8781541974282720559126) (lf 24741763391493)) (node (lf 963883583378350274) (lf 7822347312344609701912) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8389369947) (lf 9298276018015710412876) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 1157560359734657128) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3288703017) (lf 963877534721294388) (lf 1108015258624950308) (lf 3288703017)) (node (lf 100344827939109294114947140) (lf 8855364983772758523934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1157559253780561928) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 7748515291257270468616) (lf 3326217) (lf 3326217)))) (node (node (node (lf 43433863553039) (lf 3227975) (lf 1126007667169984524) (lf 43433863553039)) (node (lf 16711622825) (lf 9371720687753653223440) (lf 8781596043866528170054) (lf 16711622825)) (node (lf 981902380739748034) (lf 7822230230848925761582) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445818464107209818288) (lf 115459526115364) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893321) (lf 3285391) (lf 7748524301755060109326) (lf 10268893321)) (node (lf 96718788214909369626001440) (lf 7895963151853741735960) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8120901719) (lf 9150485882748046737466) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077753) (lf 909835981346619425) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999369) (lf 878297595049787416) (lf 9224443976037650251798) (lf 57728185999369)) (node (lf 114912455614661) (lf 9372062965723380514840) (lf 114912455614661) (lf 114912455614661)) (node (lf 14832738461) (lf 9372081013107238862932) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227967) (lf 882780298318807048) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1466419) (lf 1135017070347386952) (lf 7453376416366379712562) (lf 1466419)) (node (lf 44535523139655) (lf 7600842277067709333544) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355079848104) (lf 108856349040652) (lf 136355079848104) (lf 136355079848104)) (node (lf 3277079) (lf 9224281838754483224584) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 4630814725) (lf 3227941) (lf 1098956382188716044) (lf 4630814725)) (node (lf 11363716799950966136868) (lf 1144031966183538774) (lf 9076843017243103920178) (lf 11363716799950966136868)) (node (lf 131406606491851) (lf 8043681228427855724584) (lf 131406606491851) (lf 131406606491851)) (node (lf 130307900154029) (lf 725162012908371982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898509) (lf 3195219) (lf 1126015363751493644) (lf 44531361898509)) (node (lf 4094124061) (lf 9298140877041540218896) (lf 9224416983027188301898) (lf 4094124061)) (node (lf 16443416787) (lf 9371873826633658515502) (lf 16443416787) (lf 16443416787)) (node (lf 1675407239156768820) (lf 882803394304573490) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1279072873855819788) (lf 3424633) (lf 801723200399769622) (lf 1279072873855819788)) (node (lf 614467) (lf 8855220865286147522584) (lf 614467) (lf 614467)) (node (lf 52232909905995) (lf 9298077857433082495048) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243499579) (lf 1157540566511796298) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7315234853) (lf 1116979577060089886) (lf 1126007667169984548) (lf 7315234853)) (node (lf 1663051) (lf 9372026939125384740892) (lf 1663051) (lf 1663051)) (node (lf 17114587343) (lf 141300800765985) (lf 17114587343) (lf 17114587343)) (node (lf 1056889) (lf 7305586267904576503816) (lf 1056889) (lf 1056889)))) (node (node (node (lf 109961364504713) (lf 3359023) (lf 107756703219724) (lf 109961364504713)) (node (lf 12416639155) (lf 5756068777307456864272) (lf 8560199085085080240196) (lf 12416639155)) (node (lf 7583965263) (lf 7527055302971760164908) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 1157555955648282638) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295670941) (lf 3539291) (lf 801718802353258510) (lf 14295670941)) (node (lf 16980091037) (lf 8855139800492854706200) (lf 8781713156148537688168) (lf 16980091037)) (node (lf 65426781003799) (lf 7896107282434980642868) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1071954576506994738) (lf 2023543) (lf 2023543))) (node (node (lf 14966579343) (lf 3359103) (lf 9224173760060007530518) (lf 14966579343)) (node (lf 117111747322053) (lf 9297978751853001097240) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003676356819) (lf 9372062992111659581512) (lf 138003676356819) (lf 138003676356819)) (node (lf 2072701) (lf 1157554860700041298) (lf 2072701) (lf 2072701))) (node (node (lf 7449468943) (lf 1080958476085649452) (lf 1044950569250865188) (lf 7449468943)) (node (lf 8634058124478159274122) (lf 9150368773764572102686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1810593) (lf 882794046778015752) (lf 1810593) (lf 1810593)) (node (lf 3326211) (lf 1125974681820889096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740957921293) (lf 3440961) (lf 1071954575231434764) (lf 24740957921293)) (node (lf 3825639465) (lf 7600770206279531741200) (lf 9076870048736472842308) (lf 3825639465)) (node (lf 16174948497) (lf 9298086849239174463532) (lf 16174948497) (lf 16174948497)) (node (lf 62129722695729) (lf 1157562553255018518) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782161559) (lf 3211625) (lf 8707664921597154050062) (lf 118209782161559)) (node (lf 12819292319) (lf 9150296712871999160344) (lf 12819292319) (lf 12819292319)) (node (lf 122609976533143) (lf 9371864823832450269238) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050661371822294) (lf 1044942876494856260) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1315075283132653572) (lf 981863889644314640) (lf 8560199059796312801302) (lf 1315075283132653572)) (node (lf 1646665) (lf 9150512885654113337368) (lf 1646665) (lf 1646665)) (node (lf 6241820701) (lf 9371927887421373104206) (lf 6241820701) (lf 6241820701)) (node (lf 139105067180221) (lf 1157560360003092588) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7583703081) (lf 954863182198366262) (lf 1126030756914511908) (lf 7583703081)) (node (lf 121509793849541) (lf 9371900839435329765406) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500509225) (lf 78073982730252) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293453) (lf 7453376393276635529224) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9961593105863934074890) (lf 3408201) (lf 1062958370958917644) (lf 9961593105863934074890)) (node (lf 4228341811) (lf 8855220860888101011472) (lf 9003056051943247773766) (lf 4228341811)) (node (lf 1744981) (lf 7600896323561772761134) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 127554154201124) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671595659) (lf 3408241) (lf 9002902898769591320590) (lf 10671595659)) (node (lf 1564833) (lf 9297915701458217795608) (lf 1564833) (lf 1564833)) (node (lf 8120901705) (lf 8855364999165921312826) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 945864778902454305) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15637815465) (lf 927825091357073432) (lf 909824986230177828) (lf 15637815465)) (node (lf 128107132035271) (lf 7600770212876601507868) (lf 128107132035271) (lf 128107132035271)) (node (lf 6376087631) (lf 9298239994716249522262) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711701987074490430) (lf 1044909887320064008) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 168229171806259) (lf 1080976068271767619) (lf 8781541989675883348018) (lf 168229171806259)) (node (lf 61028197556295) (lf 7379508369780556333096) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 111061479538700) (lf 15906726091) (lf 15906726091)) (node (lf 3408153) (lf 9076743914961557405704) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 40133315338245) (lf 3424553) (lf 801723200399654924) (lf 40133315338245)) (node (lf 134702859460787) (lf 1144034160575987779) (lf 9003083062545895768114) (lf 134702859460787)) (node (lf 122609439662223) (lf 7822347321140702724136) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080994218401956012) (lf 141296773922830) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 82209907429036952849072140) (lf 3342675) (lf 1071986461069115404) (lf 82209907429036952849072140)) (node (lf 8389107765) (lf 9298275985030361579536) (lf 9076870052035007725642) (lf 8389107765)) (node (lf 134705007206597) (lf 8855419035764380090414) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 891810593559330866) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1548445) (lf 3187075) (lf 945838390623109142) (lf 1548445)) (node (lf 1663171) (lf 6715425574329711493144) (lf 1663171) (lf 1663171)) (node (lf 104576584825608357357961290) (lf 9150539933640156676168) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204713140459) (lf 1157554860163170378) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 59926403915789) (lf 963877533915988008) (lf 1062958370958917668) (lf 59926403915789)) (node (lf 99739700883462732043010058) (lf 6641584558137745408030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 778273) (lf 141303216980001) (lf 778273) (lf 778273)) (node (lf 2105593) (lf 8781325793804024987656) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1138699) (lf 3277107) (lf 127550328438796) (lf 1138699)) (node (lf 16577405111) (lf 7526956208386795044880) (lf 9076707919149887209540) (lf 16577405111)) (node (lf 7583965257) (lf 9371729710346070769708) (lf 7583965257) (lf 7583965257)) (node (lf 131407411798191) (lf 1157562552718147598) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14228553884) (lf 3440993) (lf 945833992576598030) (lf 14228553884)) (node (lf 4228341791) (lf 6346391613663047041048) (lf 9076870070726705397868) (lf 4228341791)) (node (lf 119311441748167) (lf 9371900851529957670964) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 1157562555134066738) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270365) (lf 3506559) (lf 8560172038198548529174) (lf 270365)) (node (lf 116561924366530) (lf 7896044216647034552344) (lf 116561924366530) (lf 116561924366530)) (node (lf 138003407855819) (lf 9298086866831360507980) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 1098993768604794962) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12819226767) (lf 1144008871808360492) (lf 1108000964973576228) (lf 12819226767)) (node (lf 51132458688581) (lf 7600959365160463040542) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105553) (lf 909815644542287880) (lf 2105553) (lf 2105553)) (node (lf 3482023) (lf 7748434226463977652232) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217674757) (lf 3547567) (lf 891820483057057804) (lf 42334217674757)) (node (lf 12416639157) (lf 9371657637358869921808) (lf 8560199086184591867974) (lf 12416639157)) (node (lf 1522263958689046594) (lf 9298140892434703007788) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 111225898279994892218925104) (lf 141300398063652) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117659959230615) (lf 3342697) (lf 7453367389375915655182) (lf 117659959230615)) (node (lf 17114325151) (lf 6420223625954293252120) (lf 17114325151) (lf 17114325151)) (node (lf 8191327264458147414166) (lf 9298140897932261146678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280234678) (lf 1071964474259128388) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12215238824) (lf 1135014318145765392) (lf 9076707893861119770646) (lf 12215238824)) (node (lf 57729259986953) (lf 9371900836136794882072) (lf 57729259986953) (lf 57729259986953)) (node (lf 14832853205) (lf 9298276019115222040654) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345000124) (lf 1157562559160598638) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11879702673) (lf 1144021519950659638) (lf 7305793456577180106802) (lf 11879702673)) (node (lf 130306960629957) (lf 9372026940224896368670) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621361843598065704) (lf 2416189452) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293455) (lf 9076689871766028861448) (lf 3293455) (lf 3293455)))) (node (node (node (lf 96217938927759) (lf 3162443) (lf 1126008766681628684) (lf 96217938927759)) (node (lf 11585104751533025091634) (lf 9371765723749927010320) (lf 9224444002425929318470) (lf 11585104751533025091634)) (node (lf 64327403610181) (lf 7600959373956556062766) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 130852689133604) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698127499) (lf 3506545) (lf 8560199055398266290190) (lf 14698127499)) (node (lf 1548449) (lf 7527046284777389129752) (lf 1548449) (lf 1548449)) (node (lf 14564384969) (lf 8855401027962940342330) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456473) (lf 1044943976006484038) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1044936280432255112) (lf 878296495806578716) (lf 1071954575231434788) (lf 1044936280432255112)) (node (lf 128106595147913) (lf 9371720694350722990108) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523604055) (lf 9150666044325327929434) (lf 8523604055) (lf 8523604055)) (node (lf 140204578824415) (lf 1107960283042775048) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 102266796671155) (lf 1080977167783411779) (lf 7748542335944778924082) (lf 102266796671155)) (node (lf 61028197556239) (lf 7600878305864728363048) (lf 61028197556239) (lf 61028197556239)) (node (lf 1126030764565946570) (lf 127554154201100) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3375389) (lf 9076870015751124008968) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p42133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4efc9fd824f27ea1b5a9fdc20327eb172c00553ed823e0c3a555c0c300d2051409c859b0b2a163c2d685a70ae64f8400d801d0136050c008800d27ea2aac5538af915e22bbc3c9855127b6045c57687ff10021f143dd88ad117a169425684ef0a462bd438787170e221aa45728af7054e1d7a555c0c300d2051409c859b0b3216542d585a927c2007c00d801915562d0e3c993f927de2d2a555c0690186051409c93f50b3616642ca858f0ae64f8400f801b0132050c006801915564fb49e1815d16854fb600c800d0132006c00f80c327c24fd45558069028a04e42cc85950b1e16ac2d493fb0032043c004817727d94fee008800d001e00640878051278302ec0bf903720760dcc24a9039207a12d41fc8b508d3b179c9d8870b0d3a1b7a5a1cb43155e2d145a58b3b16521afc2a882c10e2e045c3b993cb0ffd2aae03481450272166c2cc85950b5a16ac2d4857302860a9c18781e303ba4f0c9e08aab27de4fec15081150ffe20043e287bb126e21549fe93bf03f2093c147867d0dad4ff616293bb26f20bbc0db825516314fee57d806f16014fbe2f38393063a4fba9fcc7930f2e2dba9fbc7c3118d4fd69f080b8a7e71a943af53f18f264faa9f7c5e727db0d541c953eb96522c849ee8b3aa7c301a400c93e127d309b49f3c26302c54f9608b93e38b4a200449788bca7c3051406193870b5204e4667c2d705b6059265acd1f196a333c3cb8212a7b7152c9ed5399a73204529efc5490aca15ac5698acf27b715d49ed53dd8576084a119c797042e211c3dd8855122a0bbc11986f4a7b713ac22d85a5090a4f6645e93d7925e228a461c7c1118616929eac2cf158e0ae416a82dd158a2b6c9e9c79304252246151883490631e743cf87a115b22b5c56a855505461a342798605091206844528919106120d62ac860903420f4441a88c511214f4612986bf279f0bbc9bc93cd90a64f2e49c89368fd724843f553c98f221e6c3ce879f15b62b6456b82c9278f0a7c12c93c58d1e4ef29e1cb0b00de2d029ddc6bb0d7e2d8a109c29304a607c417793bb04254f0658e806f16b54efe583806f16592ace582806f16452aae555806f15654ef610b82ef2777211c497885497571e5c24488a30f7622f448a85a509721bd20d9c1e303ba2eac9c9829b042e211c3dd885503660bba9dcc50b0e154ede2fa8620a76b128c11348338542128419b8acb0ab6047440287bf1066068430086090ec62b62144c28904821a1410253b3867a40da9d8c5e70e194ebe2fa861ea75b078c15693ab9bc6378418753a983c60ab40d14e919d223a4c18753a782924e1c2dd830e9093047410b8803123221229d2c67d0b994e8e1568226a743099c05c539f855a078c187539d8bea17329cdcb3d00de2c225d1cba304da2b1a9ccc80705de1f0442d539795ee4e2460d53958f0219129c6c0b9271a02fa9c9cbb127122b029b7c31b26dd4e464778828a71f0c7c005538d8a124e1a97dc3a125f6061a9c5c31b00154e162fc9384a713052428680f4a70f052407a47db8fb6248444053858d0a17329c1c88311314e0643784b1921a1f72256c4b1095a16929bfc7790dbd4df649c884ca6f717e42e6434f863a0d3a3bbc7930b061dda9bcc7930eed4dde4978800a6eb1e6432e937385de23ec47e8858a6e31e543cc860ca6df1254239536d921a248a9b5c5a5115a24e445d53699046238648f88e0a6cf4bec97e5365919617123f7c8ef0fdd4d8e3d0879d0f36358c3148d5aa6c316fc186830b015521ce45c8872a6bf4c0c1d247ab8f56001a9aec3a526b74bec0c4535987da4baa3dcc7b910594d5e4159355800e1ece3da87b2a6a74bcc1a3535186324d029a7c9210fb54d3626880e2a6970c541fc92eaa6930d5c1ac833b1dd14d1e33b86aca68b17e49a1c7a10f36190a9a0c34b08c64cfe4368921112d220e4868882a67b0cd499dc8610f4a1e8e3d18006a673005c0ad5337904e055c3d68816a66b0c6423e9324903b1ee440e53278f421e74993533386321182998d31710454cb618c932ca65f4bbc44a532d88fa118296fc00725be056a3d8c1f70f6220fa995c3190d1e1a340fa931f08c1227645c889ca65323bc44d48cf86e617a23d8c7b1119e0c642e2532787b2186a992c4612647226c3d8931a87570eac00553218632118c0fb931f913a22e4420531d9eba0fdc78553098b8a4c240fb531b919e171298cc839262f247c4095315a6264c242e25313841a07d23e8c91f0fa14c4618b92f6a61f4b24441530d8f3e1e7424b86aca61717140fa9309919e4c1e477883ea60b0e8c981c007110624343d5530186424c02966d2cd030d4c0624a833ea5ff0c5c1dc92f525fb0c5c02583a2a5d74bd41d24c3d8f421e749758c3ca5f720ac443c8b9110d4be618b83c125ef0e8c97ad2d511054bce96d8880a5e321fc977c91f10c14bb63cf879b099e1b5a041c08300154bae3d0879d0c0e18246544c3d987a180c61d52e9862e171264fc3170f421e6c64f8ca50c4e0e92973c79f0f3a4b9611086aea5c70564970c00725bf204c48f87a2a5bb232c96dc92110d94b662e292cb03114b5e4868826a5ab1eb4969c8cd0b89091e36b824709bd4b462e485c709a211d2967c6070c123602966c5c52597209c964c90d11994b1e18a83171de9117618c845ca58b10fc0eb85d50cb9) (q (ReplayFast.packedGroup 6 0x84e0a38ac32792084c56b8797088e259441a8ad1045627149ef85c2938b09643cb85730b16165c5698adb0d720b244e28aaf158e2b06149871728052abe0a382a9059a0c3a4e2c2c904b21e5c0f181eb157e2b5414d8629279d20d622381470b220d342e183910ad60a762b7833e84572b0c0a393c904262b5c3cb8259088e2b44277822b159e1a445d593db0a922efc569422b95ae2b1456886bd088e051c2b585c30b2e4efa109c4470a16179c9d88395094602f20d9c0c302864e1c9c480b1016613a42d885b90a1e140c0d9806b024a08ac0ee89c502ba0a74109825304b23342109c29d106a084c3cb8d27019633424e2c2a9059e4e9a109c213196a0a4c6688691277920d666580cb19d50a7665880cb196d08ae0a18aab1902320c4e28c6d19121a4412c879717564f6c2a98c8518fa0e9c19e83e28367030c9c385030a1e02cc058938917862f045dc8bc70d22047c12c879703664f6c9d38bc5057204045dd82932779045e256801f0036007404c8143001a045c128822b053a2b9c5d28b7904d209c40928bf7106a306214ec25104ce09b41378b2115922abc5608b468457045c12884ad0036007404c8143001a08ac9f38abd154e01ac092806d15be2bac5a09399053a2b845a1c25f02c52d06223830706061e4c3cb879915f22bd4579864115fb17843384ac1824a20d614e879727311426037806d158108ae08b826d2741045e25680c3003e006c00e809b0286003400c822b022e2b9c5d28b79270e049c27485090a1e304c60c85570f2e4f9208bc22b095a030c00d801d0132026c0a1806900220034007801927122af4035806d15be045c5754833859e0c3a2adc6770b99045e22380c327122a9c05d8b4300a25064574855b022e20143df888f07a2180481b80bb01722a9c25084a310660bfc180940c906720cc56e82a1106a378c3b18af69067076c0d4422f866e0e42115c4ad003e006c04c814300d200340078bb110662b240358125024e01b45858b41155e02e411782f105f20b7416782d5045508be11793ad15f920ce5b482f905ee2ec4256801f0036006405d8505282e0b3c086855f1066111c5dfc58b0b8520ce5d880bb095a2da400c800d0022006c00f9415282e0b3c086855f2752141417c82f705ea0bc404c8143001e05fc81b838106e6125425188330b8640e481e806d0b122efa419caa510662afaa0bc50505f20bdc061940f088e505c086858b0abe170aa0bc2cd02c9503ea079408a81b0a9c08693c18636111c2c5940d27f6170c1d38505067d2da6a0a8bb1095a007c00d806900220034007801901762da4a0d810d0212157c02893c10b16505a9e0c0bb0abe07742828de31bc205fc81b8381278250762c485c2a8370774007800d054e4eaa339c7a108a619ca5b4c0bb018601a4a07940916d20434084855f0b160144a0bcde31bc24fec81b4b698176141403482a7282e0144083941b06120c2c81b903b092a1284251903d27f6089c9d885970b2207e414686dd160e4124823851d27762da2a0dc2a7088e506c2138ded06e605fa6f6cdeb1bda0c3aa0dc5ad0b5e0c3aa0cc3370ace0f8aa0bc10b0b160a9c223850527de109c1c8831f075a128c2e681fd044d50565d880b8a827162c22383a7038210aaa08c7a10ce5503e037806d272550362af8561067d502e1d38426a7e30b7416782d527e15026566806b161d501e42a82eea59717149658184a80b193c3194b2981962cb2117c1dd054204543ff88010f8a1eec49b8855038a0574312864116522d2c3c99379045e0bba9fdc44727f6170a583cac500d62c1a5dfc4b516a12ec625680c3003e01a4008800d001e00649c385a90b7214242868503177e2ec4a0393e100152ec655582cf17612efe00c80c3270e143428485b90b5212b400f8069002200340078bbf03ba2aaca029407863a0c7c21354058022003400793b2977f4e1c28480bf0a1a2efc9d353e1801201449f053f383f20a3a9f0c353084d2efe1538bb1821240dc004833c95572aac037806d17612aae5df806b18fd154618d833c895b030c00f801b003a026404d814300d20044006800f003205149f08aab04a20bcc09c85730b1e16542cd84ad01f203dc2a88af915e22bbc572879305821c5c9f9826504be2bd457086b90526500e3b993cda79a0bba9f9caf90f262bbc9ed8aed15c64f7405b8ae08aa3050c133826127e2002c2d585a906360c741c844ad818601a40a282f30272166c2ca858f0b4e15cc18382fb02864e845538af915e22bbc3c9855127b6045c57687ff10021f143dd88ad117a169425684ef0a462bd4387871127e62bdaa00c9370f8a23d432e8ccf8b9e05fa5a2c0b720da2cee18d833e9557333c555422b955e2d2c59d8b290f260a5c08a87ff10021f143dd884d10aa0bbc12a822b168e09fc38787170e262d145a486a70ac61d7a9ffc6750db14ff62f3817ea7e34fc45a553fb86e2109a9f7c31d00154f0e213842d156717ec3224aaba7c20514061801f0036007404c809b028601a4008800f003204e42d485ab0b5a163c2ca85990b362aac07b80f915664f0c57c8af115de1e4c9ed80b715d94f0e157830f03ba4f0c0bb800b063a0e4a9f6c5ff0b994efe36e904695672acc5a1c96900152ace5a1814315664f0c9cdc15d27d52ace0a193ef27da0774559939b27ba) (ReplayFast.packedGroup 6 0x2b9c28281a084571e5c1158af48523111c0a38591069a170c14e83908457111c3c9879915f22bcc32081e115f906865708ae7088e051c2b585c30b2e164457c8aef0f26032c57182d5023e0c3c0ed81e115ba2bcc14d822b15ea096435c84ef034108ae81b84a3092a1c3481e8373096a40e2109c1470186050c0349387271202c405984e90b5216e42dd850f0a062e945fb8c1318323054035806d0d221e5c12c80cb27b62fb46088bab17fa305c2aa855305aa306c60781b3856e0e9c18781bd0855033608b84ad003e006c04c809b02860044006800f003206cc0668ac900d60494585821312ea02dc9d9421383ba051c59093f104260c3c3c8879d0f3e2d249e38b4684270aa415b8b490f2a4e6a066c019001e0034008809b0132006c00f84ad022e06cc0a380c3028601a406682af04260494093806d045613a42dd84ff0a16141414881dd12e20c3c16e82cf05aa1b7434e86a716622d9459f93bb138a2d84a098b448d4f0b7416a86dd27f2032c2f38b39166a504c35c8b44852301ac0a1896f16262c64588879727b620cc58a422b80da049c09280c3028601a4148822b0f221e743cf80b70d4e2acc5ab8b59169e14ee279853a8fbb4f642d246a782ba1e7c3cd86dd0d4e2cc45b293bb1c211a9e3cf879b01962ce45848b348d3b2cbc0658b5c84570774157814701860c3c16e82cf05aa08ac9fc869d15662d6c59e8b2d16ae1aec12a80b7169e13cc4e28b530aca16242e1844d08a62d345aa85530b4a22ec45e88bf0f8a1eec3de89371116245c9bc87dd07a11a76157814703ba0c3c16e80c3059e0b5411593f912e2111c10b80b70bce2cc45b18b65167e2d745b084f3277627122f3c0cb165e4f6c599422b8bce4ec4354869d0e161a2c3538ab30d6e2d645ad8b3d169e1e541154291824e01ac061814300d2503c4b786a5162602dc58884eb05221e443ce879f16362c6429dc68d0aaa0ae62d293d909110a462238217162a4f6c3ca879716362c6435393b084270abc0a3814300d220c40ee815d158a084c2dd84ff0a1614141878ad115ae2b3c16e87970d7a4f6c36e8ad301fe4e2c836421392ca057456282b9159a2acc568821315ae1af4417829115a10ae60ae8ac503ba0ae43c8879b0f3e1e8456d8ad715aa160c16286bb0c4e50049bc42b982ba2b140ee82af028e0c3c15c82dd059e2b6c56385830a762b2c56b86bb016e2b3c2798ac1138a2b4c2b2941c938b1e4c2a587170b4a27143b94acb8f26179c9d886a90e161a2c3538acf0d6e2b64115c2990e261554115453b855e051c0ee830f05ba2b6c3c982b902ba2b1456886bf0d3a2b5c36e84ef016e2b3c9ed8ad30aca2b042e180ff0a762d149c583e29583160c3c9844d08a62b2c56a85530c4e16949bc89c5a79622ea418c965028601a4a07883109fe142c2828ad115ae2b3c3cb93db15a620ce07f800a9063111c4b286a515a220cc56b8797016e2b3c9ed8ad3042e0be441893ad157d20ce223879f27621aa410b86a7159e2b4c56c879527b520be3cd86dd1c210a4656b8797088e085c56993db016e2b3a10bc14715f5084e22381470f3e179c9d8869d0d520e542cb833f0ade170a066c019001e0034008809b0132006c00f84ad022e06cc0a18069019a0494093806d042620bc27485bb09fe142c2828ac112e205740ee8147042e2cc45b18b5d04a61e5c34893dd04662cfc1488832842f07740a380cb166a2cbc3cb8259042e1a449ed830f17562ccc2a99413165525c65a8815d165120be0ee80c312e22714223882f156605745824ab38b220d345598b178642137a582c147160a2cc45b1879727ba2cfc15482cf061e1e6c36e8b65161b1aec7084b0581962cd410b8b050f362ce436e8b098d723842582c147061e0b741678b39164e1ae43bb8b3315f715945df421784b21e5c14882b705de2cdc42a868f0f76211c10b49c583ba051c0ae8b2d04a62bec9fe8b570f2e4f7459e82a9061e1e744e28b5895f70b741678b5b27a62cf24b8c0c312e22c8c5598ac1964a032c0ae8b1e9567111c2c8834d09be1394216867f0c7e1732417c1dd27f9084e03581470186050c034940f160a111c10984e90b5216c42dd84ff0a1614145898b1916221e5c12c869127b62eac58a8553161a1fb61d393fb07c5084e223806b12de049c092814300d2084c58c879704b21a9458980cb160e20bc3f6879d1636271614f93c48fdb051c3f685c2905f15942b58b1527b62c423f6c4ef04b21e5c2c58597162a2c7435c877716122abc0f181eb15f62c5c14d81a185de214c42a88570f8a1eec3de8937105e245c9bc81a10fbb193c37b477784b21e5c56046a5888e16441a68835084e10b43cd87a11565084e223806b12de049c0928147028601a43cf85e7276220d438583950d162c4c35b80cb27822c1c58a86cd163a1e4c9ed8b110d4a271458d40cd8032003c00680110136026400d801f095a045c0d981431586084c0d781dd27aa057456280cd27fa2b5a066c117028e12b400d80990286003c000879704b24f743bb8ac700f20aa43ee830f0f5a1e743f68ad9019a0a7c34784ef04651dde12c8797028e4f7456382a9061e1e6c3ce87a115b62b6456a82c50d760a7c31393cd0eed084e0618143281e084c9c949c5853e153c388822b8ee61d2449b89391255084e10985050179))) (q (ReplayFast.packedGroup 6 0x110c32f4ac18f3a1e6c6748791016602c466c8cb30aaa2af614f874c9567097412c8b39016232ca4e2c2a50aba1be43a6891512f724bc4964979816a2ce24b9c5bf061a0c2c057496f8f3e1e842f5496990d220740ad48578cf24c32423c81b106322e443348278f421e74417861d0f361e7c6738ce913be0c1c18082f9106217343438683274632cc347896912dd09e6417879b13be09e441388318cf21732413c2790f361e843cf8ce7105e1e7467489df060e20c430e93a319661a3c2e688270d0625a4666483184f21e6c3d08ce50f3e339c2e98c07105e1a1c10087a10f3a4ea430e42798f361e84672879f19ce174466985d3180e173c417879d06160c1c13c861d0c3620c419b817f0f361e7c67387a119ca174466985d3180e00cc9d480bc90631e6c3d08ce50f3e339c2e88cd30ba6301c2e7879d19d216fc2dd85b5094a0e5466c80330d1a20c405d42798f361e84417860113be1e7430d83b912e617343cd879f19ce1e8467285d119a6174c60385bf0b9e16ec1ca8033167213ec12e803114fe07640a180190d161e74674879112f21a8c659829f01da1fdc3fc87bb0f7a211c4968857042a1d343a382ef0aba153c13c8b8519c2040466649798f361e7c67384fb04ba1e84672844303b2050c34585d10f3a33a44ee879119b2155407687f70ff21ff43dd87bd0f82228c3f188bf123a122424380a30b4a1bd400a8331095e1b1c4bac861123e241a4b9c7a10f3a20bc30d879b19ca1e7c67385d119a6174c60385cf0f2216ec2da85ad06160c1c19183d9066e1ab466c86750cee151c0bf8ce100620dd453f84dd0286110c9ed8cdc92e33d4478e851d1e6525be1478ccc905f17dc2e387a10f3e1e742df85b506160c040d1862307c620bc44dc4a30d5920be417879b0f3e339c3ce8ce90b7e0c3418583070d1a1a3c66c8cb3016a02dc59c8b850282097427d855d054a046440087bb0fee03b400c889b015e05fc53f8021180d25a67b1827d1d75259600b8937866223362e28861123e232244dc79b0f3e339c3ce8ce90f4216fc2da830b0602068c30e86230b8e17dc2f483e3066e1ab466c868d105d20d670281951cf520be706879b06160c0441748318f3a1e6c67489df06160be400580fd009a03fc6668ce102ca1c540e28f630bf21cc2417ce8b03460654621482786020be43f6c683051d1f1e342828d04091eb618b804907411dde78783f71ebd1a9e13e93208d4b0134088469d8f421e742f9861a8bcf118c29dc007113623bc3d744ad851a04221aad2d711310a761e181950126299214dc91f0f8d0a4636c8f5684a313440d04233904e1eb446692e8845f0134005422b83164b2a109c79b0b2e170a0d9c79709de15d42d241a1863a0d5208bc44d045d03369f1811c819716b43cd93c2803b111c00593ef06360e4200dc01f0036007404c809b028601a4008800d001e00642568117028e03341288307034206cc55e8ae700d60494093806d15be2bac5a0844704262bb414e84e90b5216c427f850b15de2bd406593db15c62bc412f8ae10d222eac2a987ed15d1084e2238969060e051c2b585050b86085c2cb859115e22be457780cb15c6099412f8af515c21ae43bb80fd15c906ce0d0814300d2099c130826f0366084c092812700da08ac4ba8b470f2e03f49f5422b84de0984133830704a2030c11582910a76179c34e8b31164a2d8c279869104660a6c581830305f6068a2f3c4ff156514ee137826104ce0c0c17d825116462cb45ab8b4f09e61a44119829b03462c02148c147094e032c34e8b2d163e2cd427986911756111c3cb85490aa6179c595858b0fd908ae137826104ce030c282822b05222acc4bd8b31164a2d8c3cb93dd01fa2cfa148c26f04c2099c4bc8b23165a2d5c3cb93dd01fa2cf2115c5050ad609bc1308267060e051c0658b2d12e62c7c59a8447042e170c599859716721ae43bb80fd164d084e137826104ce050c5618ac515ae1e5c9ee8ba312ca03f607e800a836709840d080690a122c1ca0481b300d6032c585896f162613fc35241b383421424a048261160e09bc133830702862b245618ad70f2e4f745d181b3159e084c27f8ad127b604045694213888e259441a821715a24f6c56941b38a125024223896504c22c1c1378307028e15ac28285c3106a165c5688adb0dba1afc82341a186060bec128814304d209b413182710342049c03681b317ee2ff460c80b3182613cc34882330536068c5f341b384e2098c1368269060e0944061850d016606cc2238217042608ac2c8834d162e0a42115cbfb1856309c614879709e61a442a582b88427032c6018bf5180230142a584f30d222eaa0d9c30305f609446118bf917fe307c279869104660a6c0d18be8834309c4131826d04d20c0c17d8251173e2e845d480b3174e13cc34882330536068c5ce40cd822e12b4061801f0036007404c809b028601a4008800d001e00640668213157a2b9c0358125024e01b456f8aeb034206cc3c8879d0f3e4e5c57a80b70a762bb20d9c969045602dc576829d09fe2bbc9ed883315e106860618ae103421e443ce879f272e4f1c57a41a195c22b9c223814704560684576829d09d216a427f850b15de2bd406593db04b21a445718af117560b542aa855315ee06cc574429d95da111c4b4821705222bc49ed8aee8343) (q (ReplayFast.packedGroup 6 0x4c3460e85470ba625c46974aed8b7616fc1c88aed15d60c2c183817f160d2bbe413836515dd2c4e2d685bb09ba1e6c5768d2b15eb3c0c79b84b31ead2bce2308aeb0b7616fc1c887a10f3e1e6c18583071b723b1476c835f1a6634dc2e9817f18392bb63d0879d0f3634e43018d3288c32b8458987a10f3e17ac2f4835715920c7458f8461162a3b723dac7a10f3a1e6c5768af51b1d1186185816715c21e7c3ce879b0b7e0c3423086af0d5a2bdc1038477015e2bcc73d8e051636018402d8a4c88c3059c570867708c2081c5798dcb1eb239ec008815910261e9441c827d03e9118633c86770b8e0c4c0b3879f0f3a1ad423b87b51b963cdc7ac8011066621843d2889508c2144c28e8f1f00a20ed23dac31315c21e843ce879b0796378c00b833310ce1ed440d8b2102ad2c7e5718ae11d662c7c74d4ae38f3e1e745714b218c0e18246c74b1f8796379a58ec51d0d4d2c6e189801702a6211c1994b198b8e1ab2589cae115922c2c58a8b0695e72c4c3018af2962b1e743cd8b130c06181c40f8c6a96271e843ce879b1b1e207c5764b078b7e16ec1ca87a10f3e1e6c5838f491b1a34cc588c5d718652c2e185830702fd2c260d18622960f16fc2dd83950f3e1e6c7a48edd1b960d945818d36960b3ba41e08f2c9607174c60e4b018f3e1e7405980b10d692bc62df85bb072a1e843cf879b16da2dbc5788b4a95fb00946e44afb8d7a35e257cc79f0f3a1e6c6c886bd1af92bde3cf879d0d5e02dc3564af58c0e31aa579c79d0f361e846c785bf061a0c2c18080af035a2a8c635805b0c0e3812576c7a10f362bb2578c5d1104e3b64577c35b1e012bb6301860918c92bae3d0879f0b7e16ec1c885e895d3128c19f4ae787120cea572c7a10f3e05f42f54ae38cf64b92570c30b0f362b243ce8d510f42353418081ad18a6181441a4adf8042372256dd2dd0b892b663d0879f0bd23d22424c13f10912b5e27d80ec95ab16fc186830b006202ba568c8cd06692b3e46485c4959b171498783a09597024c1178e3895931e743d0882f0c4529fe423815693bf1e843cf879d0d5e171c30d411b827e1574152874d12661f04403811a90ef1efc47d482f86160c040d148279b7a36e41ac8dc884f323f443d41738f421e7c3ce879b0f2233a46728ce702e6334c21f84f70ba209e459c814104ba209c62181d30c0a197c47c87bd0ff203b43cd8279167205cc6698019004625cc53f427984f20c2c18081ad10ee20bc3cd87a119ca1e7c67382790f3a33a462186051eaa1a3c4ef48778f421e7c0b985e90f361e84672879f19ce05cc66985d104f21e7467485bf0b6a3d243018cd710ee0faa4efc0b5196521de251882f8f3605cc4ef833d0f3633642da85bf04f21e6c3ce8ce90f4233940b98cd3105e21da562c7a10f3e17a2417c603064a3b720b9c79b105e335c0b980190b7e0c3418580af159229fa417c2790b7e16d4562879b0f4233943cf8ce7105e301c2e9825b04f21e7467487910b7e16d466c868d09e6155437c89150f76228c244832307d520be0b9801906160c1c667882f04f22b2c7aa83b90b7e16d47a48ac502e60d5c13c879b13ba1e7c3ce85bb0b5a1ad435682070cea19e433d8f571e6e3acc0f988390f4a21845668edd06e63c0c26e84b319b92b360088330959709e43cd879f19ce1e7467485bf0b6a1a3466c8ac5866e0faa0b9c79b0f3e339c3d08ce506160c1c0b985cf0ba6301c0bf879b0f4233943cf8ce702e6174c603803114fe2b1466b8ac98f361e84672879d19d2180c13c830b0602381402d81a918852b163cd827913be16fc2da83e7158701440054ab3814625e63f187bd0ff203b2417c79b0f4233943ce882f19d105ce3cd879d19d21e846728173105f1814621882784f2207e1858301035905ce13c879b0f3e339c3d08ce50f3a33a43c88dcb1e920e244178ab311f21ef448b897902e6336434684f30df105ce3cd879f19ce09e46e589791e920dfc1c487a119ca20bc55988f90f7a207c76e8f0306ae277423b882709de13ec59c8033180e05cc00b834906662b06977886a92f3096c12e8c0700662ce2413c2791b963d241c4879b0f4233944178ab311f21ef448b87f91b3a1e7c673879d19d21e4437c86f70d1e209c65980eb12f12ace13c879b0f4233943c885bf0b6a197c21e887787d6335a417c1d703b2301c0188a7e904f030c35b82790f3616ec2d68f4906fe3c0c27284bb19b90bae0768ab30fed09e613c882f0c021e6c3cf8ce70f4233943ce8ce90f2216ec2da85ad0c36209c17585a10b4613bc27984f709f6337466c8cd316720cdc252868b016602d45c286af054a19d43a684e1125a03bc3dd897311ee29fc0ec865e85d7209c3d0879d105e186c13c879b0f3e339c67485bb0b6a0bac345868d0d1e336465984a5016a02dc191833716722e1466981410aba0a9443b8ab38f76200408c48778f361e84672843f0f3e339c12e81410f2216ec2d687f710ee245407483670dee030c25d86b709c23372175c2790c021e6c3cf8ce70f4233943ce8ce90f2216fc186830b15662e142ae82a5138a1d34175825b04ba24b46038b390f7623dc32f843f0886334c53f8033015d2ace3d082790c021e6c3cf8ce719ca1e4455986f9122a245c48e87bb0f7a1f0449688f90ffa2b0459c814101da00644b98a7f03b2) (ReplayFast.packedGroup 6 0xcfe0588b5e85db1a3c12c88270b421be20d9c02f065e1bcc2e783230f421e7c3ce85bf0b7616d42d6830d06160cfc08b849515c2188c30d869d0ab217d42fb84250bd6151c3a387270f7622f447b80af09de1e843cd8791036615f42d2814305da197c54e41b39aae2a440a181b28e4f1d1c2ac879b0f22222c49688270e4e0f3c1cc93a919791d1e3d0879b087a10cc6ae47278f364ea4661433f894e0c6c3d0879d0f361e442df85b50b5a0c341858d6b067e0f640578a930286110c0ec865f11ee23ec3dd87bf100223040d98d6708e2151c2fa872d02022e3c2ae82a502311bce2e787a10f3a1e6c3c885bb060e171c30d861d264e045c4b98d6b1526050c22181d90cbe23dc47c88fb0f761ef43df892d122e23043798d6503661f146b3870f0d0a1c9c9d18cfb197e0a4c34787468de71e6c3c885bb0b5a0c1c43084dd0d6e1a0436993a302e632fc12a868f0de521863cd8791060e11ac3438d672746153c65f88278d1e2af23e2c79b0f2216d42d6830709de06cc6b385470d0e4e8c65f868f04b21be20d9c54f03650cbe01787a10f3e1e743cd87910b7e16ec2da85ad061a0c2c230832f0636128c1ec833d1ad635b435680af072619d433b86791526173c26e85470286110c0ec865f1aca359c47d854f0f7e23040d9432f8f3e1e6c2df85bb07222bac3d2832f1a6d1e9657788271d8a0d7c76c432f95d600bc185830702fe1e6c2dd85bf0722348c24b89f115d611841dc868b0f22202c60e8f011db23724799825b00220cbc43087a5112a117c27784b3138a3d3c5c4867515ed00be3cf879d0f3616fc2dd85ad08ee25d401787c50d1a285c1c889f30d5a2bac33a8679161613744058f011db237247a78f3306b612cc69549f38b7616fc1c88dcf1dca3c241ad879b13e5285e3e2868d005e25d423b879b0b7e16ec572838f142e3d347728f0906b227ce4f982be810716fc2da8082942f1e7c3ce86b5142e28c49d485bf0b6a00e49b0800b009e0f8a56cc7c102821ff40764a318f421e7c3ce86ad0b8e1872405c7a10f36202c2e88b1090171e843cd8b031a651ffe2e98ade8fcb11dc05d47c58f3e1e6c518802f057e25d22d1c7bf0fc915563e188b685d31d3449987c1100e046215fc5bf0b6a002c041c05107c500be23b879f0f3616fc186830b06360cf417480830282050c5b78aa1005e02ba041c79f0f360ba418d8477067a25d41ec85550b7e16ec2d68307010616742d184eb09ea35ec5b78ad909ca137c9c3867f005e11cc0058aa1164a03fc083804d17c62e646888427057e0a9408c8d610ffe01b43e2880b02592b663cd879f0f4236343c885bf0b760c3418580c301de035c06a80af072605cc5f18aa10b9e0b0c0ec865f025623d428cc9391015020e3cf879b05d21e846c6897507b20c8c18d85550f2216fc2d68ad90a32020c59185a4810725d418d83d905d21e7c3cd85bf0b5a020c6c38b2517c616146b0822f084d2c96081800a81071e7c3cd85bf0b5a15dc2bd8d6117c6020c2134b23886e110c6b08aa1084a109c04088a38be6191228cc5550f3e1e6c3c885bb0b6a16b445d88bd117e1f143dd87bd10162004451892d0ff21224242874b0d2611643878cc70a8e361c38a845b0a32344408c8d7b173203e426f80b117c6030c5b7812b05c603a256cc79f0f360a9414c8b9901fa3442174c31b08ee0cf41ab897507b20c8c1dc85550f421e7c3ce879106160c0434684f30912228c45287bb0f7a22f4498874d05d22b6435685c7160f068c30e4ad9a58e1e447848f251c1a011456c935307412b661f783f50b4925d623b8b3b12e9277e583881292eb11843ce87a10c462b843cf879b0b7e16b430d869d0bee10944ef868d0d2635846638ad912ea3b1477083f71d992b663d0879f275217aa4efc5bf0b5a10943cd85bb1e123b947ad8f25064a0fdc68e838f15ca0e424bac79f0f3616fc2dd8323064a0e3c69b49098d8e232e41d87a992422422230c975142e1e743cf86b50442081c4b884610f421ab42e386750c362b6476e8f5713be39ec18980ef002e02ec0058b090b8a232446587a50f52204c484815902ce058c2538b1584521b1a584c0f701b92b663d0879d12ea1e7c35685c70c362c545704a178f3e1e742e586ac92eb2b843d0879d0f3616ec2d68477092e25d4188831d0b9228a451a8ae30c36180c7818f371d662c7c26e8f570966285a4bac7a10f3a0c2c1808b0915c225c42308ad912ea2c5424b84771dba3cdc7598313163e277c077800b00fa0d5c590cb13002a381258fc79f0f3a1e6c33a86d70db21abc2538229040e117c58dd31f03e52c4e4668332960f1e94567407d8b7e0c341858351006e01f40554af38a76117a3d7c7af000d277e7288eb3060e0be41278f57046205ca4bacad9092e11dc4b88ae10b7616b433d82210402090c4ef881f0452091427087b51eae0d4c76e8f371cf639441ab8313002e12dc363897506652bb63cf879b0db12b664b884610b7e16ec56c8ae5071d2ba607780de95b32b844b8846115922ba424b897115c21e7c3ce86af0cea2c4c58a8edd1e060d6456c4ae9816a00ec0b38207103e002c3da803f1dba39ec189801725c525c618d8ae888c32b843d0879f0f3a1e6c2df85bb0b6a16b4185830708c20e445758af315de34cc69b8aed0c3617d42fb85c702fe)))) (q (q (ReplayFast.packedGroup 6 0x4a60d18a3082331e6c3d085bf06160c340578a9d0132373c0498e390f361e840268858812b1e6c3d085bf06160c340578a9d013228a4230809481331e6c3d08023172e1e746c7879f1b1a1a34347880a812b373c5658e0c80471e743cd87a11b1e1e7c6c685bf061a0c2c183830105f202540618119015e4e9c54e8b6d00462b8402c8da5004230cc2308e0d0d1e33149d486230f6a3812011c79b0f3e1e846c6830b05f20c041838095018604649d38b6d04ba13ec2df830d015e2a7419f879d1b1e0a942ae80990d1a35aca0c8d33004604a204cc2eb0b7e0cfc2da83e70c021e6c3cf87a11b1a0c2c17c8301060e02540618119274e2db412e84fb061a02bc54e879d1b1e1e446e789c500420262175c5bf067e16d41f183e70c021e6c3cf87a11b1a0c2c17c8301060e02540618119274e2db412e84fb061a02bc54e879d1b1e0a942ae813f0f2216ec2d6868b11161d3449687bb117a245437a86b709c235e425b84b91bfa371404e85a482331e743cd87a11b1e0a942ae879f1b1a006408c8b6d09f6121a094c13f05d5046619f879d0f361e846c782a50aba04fc3c885bf0b6a0c2c18087bf0232201c3e089330e9a180409442c392621ef41614487827e0974175433f8f361e84028885885cb16ec2d6835109bd06ce30081b28587229424341d586020c2c0d187a10f3a2b8431187b5106904be30085bf0b6a0c2c1808051025306a41f387b515c1025604a87bb10021e6c3d0879d1b1e0a942ae809b827e046204bc13f023902563cd87a1027e1e7c6c687f7012a2db427d825d01d102563cd87a1012a331448a879f1b1a1e7418382f9012e1efc05a8e531ad60884279809b04aa05cc12786750d59026e18387bf1ca60be43cd879f0f4236343c886f50d6e093c0b9885711f1025e3cd87a10b7e0c341858097153a03bc05740978f361e7c3d08d8d03aa35e427788bd101a1e746c7855d027e1e4409482e304aa05cc06980ef17be16042d2812f0136025c6d24129922a1e6c3d0879f1b1a07546bc84ef117a20343ce8d8f0aba04fc3c887bf01de1bd435e817301a62f7c2c085a5109204a404d8da483ab1e6c3d08095198a245442a879d1b1e0a9409f879f1b1a1e442df830d0616035406b8bdf02e6095416182ef0f7e03bc05a80af1ad62a7427981d50df2026661985cf1615025642a880d0fee1e743cd87a11b1e0a9409f879f1b1a1e442df830d06161a3c12c89f316da0cfc2ce84ef09e613dc6bc8d6b1a660b9406a80d717be05cc16182ef025e01a40558a9d012a0262172c7a10f3628a450b8e52812b1e843cd85bb060e0b940ea8095186604bc0198bdf01aa4e1a04cc79b0f421e7c6c6833f09ee34cc2778d790b3a1fdc4f98b6d04b22154406879d1b1e0a9409f87911bba035406b8bdf02e60b0c177812f03aa026461980331b49212645e880d0f3a1e6c3d08d8f0aba04fc3cf8d8d0f2216fc186830b0d7a05cc0698bdf0b0216940948069012e02ac54e433f8f361e7c3d08d8d04b21e746c7868f0f22245437c87f713e62db4424879d0f361e846c7879f1b1a1a3c1038a29067e394c35a8a1788c20afe25182be867f173c3cd879f0f42363410381130b7e0c34185830701de02bc54e805915c20cfc2df85bb072a0cdc05f48498b9e1e6c3cf87a11b1a09643ce8d8f0d1e0a942ae830b060e377442480ef1b4a05fc0b58c3293e7096409f84fb01d125d63cf879b048a1a0436c49178f3e1e6c9ff48f98f361e7c3d08d8d0b7616b472a84e115f5222e3cf879d0926218633c86ac90b328a400540cb8f421e6c2df80cb0c91209e0a08ab2901735ac05b8cc48f7f1e743cd87a11b1e1e7c6c6868d0d1e35ac05a8cc48e4f23143fe432f839a197a0d9c7a10f3e16fc2dd81b3072217a42dd85bf03660e44197802f0f421e7c3cd830d06161e946998d371a461c9c7a6868f197202d45788b0b183a1ffc0578a868e4f06cc2dd879b0b7e0e443d2879f1a6e0c2c183833f82fe202a173c3e30c4506ce3d0879f0f3616fc2dd85ad061a0c2c18d81b307260cec1ec80af05ce34dc55087270f7e36f419f8dcd0be61f1634e84270c850cfe3cf879b0b7e16b4312833f084a35823dfc35f1bea024c3a3c22f1c511c9e185879f0f3616fc18680af154237247008093045e38ca379c5d515f90b9e18d85bf0b7606cc1c9833b07b21e843ce85ad05ce1094378c5f3105e187234ec7a10f36070c32242e78f421e6c173857d8be6190a173c1b30b7e16ec1c9831b06160c3419d80af07b20c1c0bf82e6867f0d7c1fb8dc085db3c0478e83f71e950b9e2df85bb07261e6c4058f011b923c747a583f71a3a30940128a9083671e843cf85e9063600bc3d0879f0f3a1e6c2df85bb0b6a16b40d98d6d022e1254570861b0d3a17d42fb84250a8e35846c383991dea3c8c200822f1c5906ce2e7802f0f421e6c3c885bf0b760c34185830703662b2408b80af1ad6359454981430886076432f88f711f223ec3dd87bd0f7e24b43fc891710b20bb465f82e70afa0cfc12e825516be05cc2d0c0d7270d0cfe3cd87910b7616b437b86b709ca030c074833f16bd15f63cd87910b760c1c27d86f116be4e1c19fc0b101aa035c5c78bd702e60a9416182ee85cf1e6c3c882ed197e15f43a682e7054a1be45c784fb067d15f63cd87910b42157437c8b8f04ba) (q (ReplayFast.packedGroup 6 0x16ec25280bd044e07bc049879f1b2213ec12e81430186090c0748ce901b61fd43fc89391232212c401823505c20aec08a8d1301f22e6a0b8c79d0f361e7c6c88b7109f6097408b8125025e0dfc01185bf06160c340568aa3088607640a185cf06821e442d6845902e2030c268825101d235f43fa87fd1272231445588ff097a19742ba86251b12150421541718f361e742df830b061a045c092812f06fe02b455185ad05f204e45f2806b00da32bc6b1834d1afa1af406380c91b5633a4010815d186904be09281170f3a1e6c3cf8d9100460c342d6830b060e0be409785d3186a05fc018803315462dc40b8813917ca01ac0368caf1ac605741a687ba82e3008c185830702fe045c3cd879d00622a8c400880700321e7c6c8803316e213ec12e825b0f22050c07687fd118a23fc32d8625075628d418082f9001605c40ae82430f86089c1a68b09017105c60e28164825f04943ce879b061a16ec183817116e204bc1b580f482e31e743cd879f1b2213ec0b8436b86d60eac7a6879d0f361e7c6c8830b060e25d41218f4f02c61b940bf817108c10dae1d58f4d1cf21e743cd83070602089c757820d199104be09281170f3a1e842df85b506160c041ba93ef00a204bc0d183e30c463d220b8c36b0032201c0b8436b8f3a1e6c3cf8d9100460c342df830b060e02b40bf858082e31e743cd879f1b22097473c8d9b06ae045c51980230f223724076880106ea1ff476c88c5002e208447f865f0b8a234446481711172247c43388130662181c0ab4125822e0d043ce879b0f3e36440118d39087e174427b86f906d621ec47e87fb158a366c0928b7104ba03b2092c79b0f3a049466480230f3e364469c85d10df22b146cd8dc9087e13dc08b834106d621e448c88bf0f220c342d682f901de02d405881391c9a35bc5cd8be5024e155c2d241258df2008c3ce879b0f3e364469c85d1158a37246cd83ab1e9a39e421f84f7022e0d041b5887b11fa1fec43e88c510b61e4418685bf0b5a0c2c17c8259042203b45b880ef027239345f2812501560bbc0ec8aa280fb01f400546f98f3a1e6c69c879f0f420c342df830b060e00640568aa3004a30d42f4817e8def0dcc56246f391a6171235ec67f0f7d121e6dc83ab1b9e1e743cd85bb0b6a3714252847d1add096e3ce879b146a1bca0eac67f25d9045e3cd879d0b7e0c2c186825b015a2a8c3d0879f0d7a075408b85e883ab0c2c17c879b0f3a16fc186825b015a2a8c2d6842d038a1f0a08bc7a10f361e742df830b061a096c0568aa30d7a121c3cf85eb0b9e0c8c011844303b2050c6c887910b7616b41808625019619740ae81a311f633a463588fd04aa075448d87fb114e045c6b784f30dee1be435b8af90d22139426e8cc901861164074848516e2155c0588b9a890f1e6c3ce85bf04b61e843cf85bb072234e42f487a484b71e743cd879f1b22008c00c825b0ba2174c69c8c35100200cc0188b711546097427d8443090e209a379c12f0015121e011879b0f3a1e7c6c8825b0ba234e42e98c3500622a8c221803316e213ec12e81410b7e16ec2e7838f1002006451a85ad01da1fe448c87e30142121c00580bb1586109c07b86f31ac5121e3ce879b06160c0419b8d5100b6068c635425b8f3a1e6c3cf8d910ffe121c3ff87e70f361e749b08aa30286006412d88c50ffa1e7c6c8880b186a00cc56b8b709017059c4b7425b8f361e743ff87e7100200643cf8d91104205f461a825b02e1201e3ce879b00460c342df830b088602ac551480180461e743cd81d703b230d40188aa28fff1e843cf87e702fa17c23f3c79d0f3616b451a85bf1c663c0400580511e3a109c1fc8d628f871e743cd8d63004632bc315879d0f36358c3d08caf0c9201bc71b47c191fe23143f347bf8f3e1e6c36b47bd8cea1b5a2c0caa30ffe30d2243c25b04ba30d4230c03316e10eae4178461090e1604417802f08c21e743cd8a3500461e7c3c885bb0b6a16b4191888b094635bc51886ad067a19dc33a8389075613746c48d7d08b62bd46cc8f330caa4f6a2c0c02f0f3a1e6c51a85bf0b7616041c98d390f4a128c19e4581905e00bc3cd879d18d6118451a879f0b7616d42d68aeb1116128c6b78a310d5a19dc33a84dd1afa2bd41d58d8908b616021d5c3ab0a8d1eee67486dd01911d363ce879b146a002a379c06d17c91af6011879d0f3616fc2dd830b060e05fc1c98c350de634e22cec1971cf116060cb8e72805f0c74017800a89df134406e44b9863a0dd419d44878b7e16d41f183eb0bee04a2064c79d0f362be40648d7c85d3157415282e8867f231440342eb8cea1732064c0c91ca90afe3e1881082531e843ce861c8233174c12d93730cbd02661ba8038812b008c3cf879b1a22174c606402f80a200ba041c083149a0184537408380b2016c5bf402f8b7e16d4185830108c20f9c1f184a30251008e3d0879b0b7e0c341858a2900462e5c04a809916021184017800b009a020c05580ff86ea00da017c5b50f361e8404c84610f3a363c51485bf001604bc028808307ce128c0178d6a81331e6c3d08023172e02643ce8d8f1452002c07e812f01fe34347aa8d830e2a3d8c2fa8730812b026404a81191c19025604a879b0f421e74514879f05d60afc35a42eb8f361e840118b97060216d404a8a290b7e0c2c05b8ac307ce) (ReplayFast.packedGroup 6 0x1fca3e7c8510f9d1fc645c87f08faf22e43eb47cd91721f32449c8fd1125223e47e888e914b24644524879923221e2457c92f115d213e497884e915b24e445648d591de2412468c90d11c51f5648687d4918f248446b47c992421f22460c91f120522f648f88d48b8b23442e245a5918e169245dc8c10b49216e45e85a48f6f22ec2d242ef90b60bba003c7b7000d1e9e3d3800688bf0c6422f44638632118a095c13d025504b609e812c8143050c050434b862a0d2a173c58b05cd0eae3cd83aa969b1e7c9dc430d8f3a0c32230c14b08c12d2e22694189693099c9d14b478df24d8a057c14b015d02a60a580a8814f052c05340ad829602b219dc31b067502ae0a580aa87670c7c1d94139828a04e2338c7a10ce119be3d0866e8cdb1e843364471864211c2237c32108dd11b6190846c968b1e64962433986360ce21a9c31d06a50d4618e835088e70c842394475864211d21d7c31f075d0ede18f83b687630c7c1d843b5863e0ed25a0c5f7264d1d8e3ce87628e1b1e7c386478f8f361e3a385c79f0e151c263cf87088e0f1e7c38347058f3e1c123c6c79b0f191e2e3cd878a8f131e6c3c447878f361e1a3b0c79d0ec11d7e3ce875e8ebb1e743ae475b8f3a1d6a573c31b15cd2cfe0fb883f030d2cf632683ed0c8d217617785a527ee217259cc6c708c61d942898b28966f065c965484d9272213413f485385de09fc9be8852966b214c1774b3385de217c42e4b3183ee062441fd391107d2cbe0988088965b0f1c81e4b2b82460442594c5f90e621cdc3068b278c9a1912591d11b162304c43524afb801a40fa413c04d104d23ae18a84b315f510be2e292c911d510a621785ab08512c26024934a95d72b945754837927220da581c3c11d892c0611481f695fb3cb42598f1695f714749a042478f3e1e6c2dd85ad048d2be63cf879b004635842e88d1c95ef23a41fb8e2c95e30c5456d49238ece248a074c79d0f3603a2577c0230f421e7467b87131ab52b7e7838f0b1e023c3c551876700451f8642887e08fbf22e43ef4ad789760d2a123c681048e1b62565cbb700da29e255ecbd500d62a42559cbd100d62a3a551cf070c9e3c0a550c6e30d8921563d088551542175c2e98d1895431e843cf8d590baa346a54ec541076d2a4e3628a7390e2243e477890e924b23bc4924a6f8f421e7c5f78c930ba63242526ca4d1eb9234e3cf88d290ab1e843cf8854946b3c3c5378f6491d329cc51a8f0691a7234c4748bf30ba22fb2543c7a10f3a32443028c94950b0c541a592db104929ce1ff84011de929be2598f46949b3c1c2598f3c946b0fe4791486d924221b41a3c315068d28a64ef815a942f1e7c3cd80231b0e174c61749f38f421e740118d810e2634124e2c96f10dd15563d0879b0aa925e63ce879b1a5634943888d28900f1e743cd88070e2a340c3888d00925b24b4437496f921a23aa409c91f1026055a498c3b90c35201e3ce879b100e33f2491c71b25aa248a469c7a10f3e234a496c90d11d618d23d9c5c5000e1ecc46849299ac2324c3148d589237090c0714915896a22aa47dc3ed11f306bc32448038f421e7c3ce880291e3174464548e98ba6175464448d3994e2fc42eb8c86919304c407148bf84524c22416c82d0e36214449448ab862a0d2c453c00710da24843d3487b862a12cc433d32308c5216602583170f3a1e6c64b8c950e261c449ae48559842308c2e88c1090971d9c31a48498f421e7c6498c910ba231fa413c131011d20869ab81889023062c30e480d924223a2405cf611e8a222c77448079ae61c4c6ba48039b1630c42eb8d308e2b1c5c38a80c890033d4c1fb8f02845708ac30e47ff87724bf23fec04b15991fee11981868ff3012c97d47e78f360324652871518f51f8e61d862718711f0e3cd8c590b7e0e5c2da83e70f42312462a8c390c521eea3a6c3c7033a1d323dfce0b033a3d4a3ddce0b078e3d4a3d2ce15078e3d623a6d367030d1be6316862b00451af618b92f48d3f29cc544807114a9197e6a38d450c0a312a32ec5c525ba0d1a2c0cae10f421e7469e86271892181469f455598fe34743148d18897b2aac54244878d3e1732230c1e501550f4631983a1110e23c21d5c58d0f1d0dae2c984dc81e303c405e430d856e1d82173c44528150b8622685610b85096e3cc865c846b073432d41718b4e16ac1f3412f89fe164422385c2824b17cc325411d864a10ec1e841178256148c2aa8810822b04fc1508057023903d633c8321092e11ca074c67d0e590326064804d0e9903560a1825d09f625e405040c98f3a1e6c3cf8d9100460c2c18381170192035437b8e330ba2174c69c8c3506ea05fa06ac79d0f36032451a825b1c6a002c3d0879d0b7e16d4185830100a2034e0d182e68193045c3ce879b0f3e0c342df85bb06160c1c092812f06fe02b455180c901ea03a406a80d319d21b7457c8dd101263842074c79d0f362f9409281170b7e0c2c186812f06fe02b4551806d1ac60d3418385bb019203d4071806b195e05744b740c98f361e742df830b061a045c092812f06fe02b45518373075616ec2da85ad060e0c0417c8b7102e2121c2528021017a30d4113897501d204e42708be5019201ac674815d195d03a6183830b022e0494097837f0f361e745b885bf061a02b4551837302e2121c1d583010b6a))) (q (ReplayFast.packedGroup 6 0x301e3cb8c06982b461c72d90b910ba0fe41ae834496b31b042ed87650c9a181c5ac8642928309cc36386c505821b8c23185171281304e0b2816104521b1c3b2864b0c8a30062248c0098231ed40258b38980b0fb436387650c95167e18c89390b8a22743da8b71159e230496988d125ae221c9b287a9118e4d3c2fc804b17f230140d7859f03113036362822902c6059c2ef85db06ae181c49dcb5906a1167e0cd819d032217e43878bff181a167c11487c72069167e36386c50f260b04375827f26fa213c59a893b0b3e1dd2606c273033606740c8804b08be09dc23185170a2a3034607c47d206d30362318513038617e44a08229045a058c0b38c0d0e6a19dc8224c0d835e1d9432086c106a21e5c37483570bba301e32a885d027a050c0398e1892831c3c36386c5058a1e4c3ba86eb0cee25047428b3297ff2ffc37186c504521f1c0b1903502ce07c42ed86050d2d30160b2816104521b1c3b2864b0c8a102c600c1eb28212fe60258187030a09cc0d78bf88f6b2dc418c92d311a24b5c2e2888726ca1ea446384b30f6a3004601c19d207130062fc804b030a06bc0b281610452059c59386e323462de48c383c107422cf430747b5895e12dc25584a716e20c6496988d125ae171444393650f52231c2fc804b063a0d4c0d0835707da102c20e83a50742145422d83c707820ef4600818b0c0e18242ec85dd0dc61ae40b387b502c2190431e8d6b1b1e14142b484871d0e170a600c5f90096061c0c2937104e606bc15e816502c2246411481670eca1b0c2ee86e30dd6195c6008bff22e6090c88c4c0184ea2ffc72d885c97ff2de48224b7180962dc45fec19716712fee0b3815697f324640b28b158eca2c525b8c319159e4c5c0cb92d325ae012c0c38185057a06bc46885c5110e4d943d488c716e12c9e36185db0eca2c9a5b8c4b30bf22dc45ef4bf782d62fd6007815697bf05840b3815716fe055400b820716ae417c5ef820d20992f7e5bc907a96e312bc25584a704e64dc42fc8353123206840b2816106ae1d941f6822902ce1b0c1d283a10bba055c5bf81550dc61bac28a83c1077a195c007829316e237a442e4b7196f20dd47be493996e224e48ce84b300962f7c59cc31926ca171496987a9113a4b5c4688187030a09cc0d78b39170b08a40b2493996e217e418c93650b8a1ea444e8b8522f62e8434287c7051a12dc49c4b8596e22e145efc19d207d2e1618c8b7125a6234496b85c5110e4d943d483410096061c0c28273035e24640b2876504521b1c2538b85078e40fa5b8c19700960c6496992d7030a06bc0c38273159e4c5c46885c5113a221c41893650f522dc45ef831902ca0584114816702aa081c59c8b57096647ca5efc27306322f9459c8bdf096648a45f9c3c1002e0cd422d83a297cb08a40f8815f02ce05525efc5f906322f7c2598b3896e3065c025831925a64b5c0c281af030e09cc567931711a2171444393650f520d0448c816502c21d9411481670d8e055c25384b717a22dc45f24bf1894e2d725f7c01321312fb69c192fc97d31eac3d192d7262e23f60c3815b04e623f25f3c16702c12f960099029173a414a5f1c1c302c12f7e5bc9277041a2f045d44bd7830a0e8430781af16792f5600a903e97a3004c00b9064978f0f1c1e0906496372c6c22f4bc582ca058c5dcc1af02ce2ee25e1cba902b608a440b816525ae06bc0c24bc1802641d25dfc35717770fb41a84bb9a66e06125dbc6770ea21cca5cfc013173d2ec6049800d0f561f540324b99a6aa206c4158b9896e3065c1918353170a0dd41e38b9f16e22eae1068ba983e62e9e98c815a974b090c0b24ba38d0a090c1024ba1a2422e748bd4b9f801e3dda5cec2430f8d2e6e43188d10c212e660ab8b97830a2e3e0b38b89835e05825c2c04b072e0c740d0835307da10742108357074221fc4428889262e4bbc98387b903e6081c5c48b85041a39e473b918d27f6048425080be97130cc400a8017207d2e162fc8b71033a06140d7816102ce2dfc2ad91c696ff004c0ab4b718bf22dc4914927716f30c6c2ad4b718bf20c742ad909a96df1b8c5b6d36516d31ea43624b65918624fa5b1c35706a12a763428a9c96bf209c58881af04e606225aec3ed03412d661f683a096af1a14146820296ab227422f4b53a5e60e825a8c3a106ae2d3e1dc833a96531e9c96d8348963f0f1c1d04af787424bc41964a9d851a1f1c49cc229058924be18e85cc92431d94360491f8442080a48cc5f91652192c486c51307da0e92482c6850405240e103815a91fb081c10148ef910e0e92471c3f906950b1636384630eca144c39a41d7858a4f4208bc13d022d04660eb811887a30c5c1e848d786322c7a462c62515ed0ba609f82e8917301349f045098a12502245ac051153908d63cc82348ff30c5c3fc411d8aa60472197c799065d06ce0d980c890bf099c9cf432d86260cb219ac31306691dce3c987728eeb1e4c3ba47718f261dc2199c31306650cc618983308deb1e5c37a4345862a0d121a4c3150691028e0a180a2813f050c04f46598f321962076c14101d903ae0a080ea8e931e543a4474b8f2a1d2a1d0c31707410e8e18b83a2873f0c5c1cf439d862e0e721d2c3170749196e3cc865a9013217c404487d918a22d2428c8c510f9001e42880069087214442147f390a2) (q (ReplayFast.packedGroup 6 0x221c96b88d117ae0f1c81c425b80960c5c0cb825b26ca17149698acf0f52221c44e92d711a24c5c0c28187035e06dc1398cdd078e25041e08369078a09cc02584a7096612dc6938cc686d3012c0cb83170b8a221c96988d125ae06144a0818704e622749b287a9118e0da41e2c1af02ca08a469943698096065c0c28cdd078206bc9b883c5094e12cc2558b9f1d820da49144b9f86a605841ab816717e62f1a4a0c04b032e0c5c2e2888725a6234496b818519ba0f1c1dc81af159e4c5c44e8b9f15ce30e425384b3198625045e0c00f1ee12e7e02583170b8a4d540258197062e1714443889d25a6234496b818519ba0ee461c804b032e0c5c2e2888725a6234496b818519ba065c025831725a64b5c0c38acf262e06140d79365118e1ea42e2889d11a209cc5cf83b902c2059c259833b06ae2fcc5e04b9f835e05840b281670452055c5cf84a71a671b1c23187650c522ff6289872f0e6e18325cfc35306ae0dd45cf8bf38c9e177212dc1970c02012c18b836104b62fcc9698acf25ae4c5c0c281af032e2ff40b0816702fa055c695c017001e3f42694c1bd1a3b05dc0b04bf3832e012c18b84a7096612dc2e292d3159e20c444392d7262e2fcc0c281af1a3a349c0b0816716fd347689c922d1a3a2502693c35302c20dfc0b381571a4b003c7b74d1d801e3f2c0be80ef02c2037401a81af0386048c048818521ba01cc669c7df10552f7e38485ea84b718041b085cf032e012c18b870f17be334c9b285c525a62b3c3d4888725ae234498b83a3074206140c3860f0c22144c0d782bd04e6073421b87370532096c39788f50eca4df43638be504fd346e1188c8899a7065c0258317094e12cc6618cd325a62b3c96b9317030a06bc5ff4cd3832e0c5c2fc8cd297bf18041b08197062e0ee41e38bdf0b8a227461c4bdf894e12cc6619079094e330c259804b062e17e49698acf25ae4c5c0c281af17bd346623b93329a27183c305819b0e91343697883309647012c18b85c525a6221c96b83a1074606241ff851304e62c8c85d4d0580960c5c32793650b8a4b4c406888725ae234431883a30312182c3b2851304e61cdc3974279862e4d9496988c7101a4b5c46882789a071ee40c24d0186ea154267ec36f06a133ee1b9835099ef182c31887370e631d94397c7310b8e1cba675d12116224302674c37306a20fb45a783a08edf06dc0c246eb888a0cea1e2c51707f60e9213cc64f06d21bac0c8819b078a09e2375c1b50ede18c21b4c64f0096061c0c2860d0c1e0af40d88559053209e61de885d11761bac13c85d90bb605bc1b44ce7863608ba672c3f7069533861fb834499bb0e84315860e99b30c5c2e2889d1875335e007935499a71714969888725ae23445eb435586aa0612668c20d001e2ea2667cb711ed531f6439889d18fa0d22666d2f30749301696d87a9180a0d2a665cb55122133263428cae998f437489c8b11121a209a5ebc04b17ad331644988ba99870dcc1a94329a6ca171496d889d08be4d541948348997f2b6c1a44cbd862e0f045664c1f862e307c2e248cd919a2dc265cc551067613f42b385c2996f17b42f4826f196b14043844cb38a26118a60fc887113a2d161d083b9183e0ce247bcb450e9225ec47b4cb184e60422657c31b0b99322610681f2990b0d5c23b855099071a14640c5f9125d31fe1148204953b1ea444e8a9c98fb0d5c60f85509207240c5ab4c6d86b20d22635c35f069131961dc8c4388ee2cea61dc3b91873307c59d4c358452059c0b14c33878237b2618c6e30d31306660b8c18985f2d542e24c2b90560612614c3f907424bcc1a54c2786762cec1ab84770692309699f845e984700449aa4c218262021a60fc47708bd30760b28161026a306e130824e982f0a1460b4c198cee17e439a87330f021d4c1874c1785160c3a60ac77f0c85304e139818698231a64603c8c110712fbe42181f296e30f0400883308caf024c032436186c2195a5acc19717ed195e5ac8b7117de195a3dac3570691195e18c85c516e2195c8d0931b260e4b4c96b93650f52012c0c281af113a12cc0b282290f69195e5b8865717df0674821465796e20c6498d930725a64b5c2e2889d110e4d943d488c70096061c0c281af057a05940b0822902ce195c3dac6c50dc21b8c8e9867717de1ed48bf4bef88be07cc23b82070d61195e73e8e810096129c25584b7095e0d4c0d0912506ae0fb412185df0bba0e948bf86eb0cae195428a827510b92dc618c8acf262e4b4c46892d70b8a227444393650f52231c025870f032e4dc40c38185035e0af45b88c0702ca058411481670d8e1b140ab86e30dd2005c22f8bef08c5301e0d7819709662ffe0b0816716fe41e25b8c16502c208a40b3815716fe055400b829316e21b1c362845f08c61b8c3748bef8a2e14542448775279622825b8c4a7095612bc1a981a106ae0fb42ef85dd074a1bac32b86550a2a381c42e4b5980960c648e2819725a62b3c96b9317030a06bc5f7894197ce055a49cc35b06911ed61108b568b3f12cc25b911a86c324e45b88319159e230496992d70b8a227444393650f52231c9a792db0bf2012c3da859f182206440cd8c13035e070c0c4894104520aec0b1816716b21bac374816302ce066c0ce819100962ffc23187970a2e145460a8c070bba0d641b08e6110b9) (ReplayFast.packedGroup 6 0x2ffa6becb4f032e05a402583170e1e23dc9698b991106003c0099069092a36947bd4cc98e661cb416c83aa99731a0c2e64c058e6a1cac15587629773003c5dc4bf985621d8a5f2c2650e112dc6205837706a12d3e0b488378d060c849bd416984460c5c0b48837237529fe0b085e50c8d24661a8835706fe2dc241bd2d325ae220c4688d8282d3012c3878197123205a447b9246837329fc19841699232065c0b492a700960c5c96992d7030a06bc5cc8161001e05f47f941699e723cec0cb804b062e4b4c2e28acf25ae220c4399317030e06145ac82bd1fe626d49378b4f1452055c12b829302d22cd441b81b917af0fe45a84b4f80264242593ccd71035246648c819700960c5c38788f725a64b5c44188d11afa418a48cc5f9032e012c18b891925a617149b28acf26364b5c44188d110e6231c3d49317260e061c0c28bd704e606bc1dc8b4f17ca2c9c5fc8cc91d563aa459d833b093612845a883810b860fb46c74b278bf21b8c0b0816502ce08a45934bf98bf2482c3428ba3040a458c1148c0497cb08345f281f2969f17e45bc831725a64b5c44188d11afa424a48cc1971b561a145fc891923e208340258317197124660cb89191bce330c1b984a7169e2c5248cc19700960c5c37192d326ca4b5c44188d10f52061c0c28273035e374448c4de7832e012c18b920b041a32e69698acf26364b5c98b930703e607d40c281af17c92fe62fc8b7924e23d0479f8bf919860dcc1a8840b083a32e26eec81725ae061a6e8c1650eca372611486c29b5717e46574b9980960c5c5cc4da586ea0d441f683a107720ce241fc187107e07d25fcc5f916f2065c18b927125524b4c9b28acf25ae220c46887a9262e2fe45ac84a71fea36661ba83529b1f1dfc3254b5196a20d1a6c6c01520852dc65b88faa9b13129c6bc47ff88e60ce428987fe9b0740f46bec5f9033a0f1c5eb4d7b894e0d226bcc54306c1045e2bd81169aeb1244239493b86ae24ea47bc01707820c5c96985c5159e220c4688831262e0e8c308860f06620cd40ad81570a960a7c34988f6980b12ec6024d6f8a264dba6b6c4950aa135ae253851306c1359e2a1868308e5355e1dc8b3a9a27150c341936e8a6f14ac29b85c2999f0dcc19d49b586ea0d441f683a1077212e24a0c7330ec60bc43c7447991c22b3a1b4c49316750d86341847484b708bc215422386d20c5c11185c5113a26d44a0883100964b4c44183a308be11f423c8515197a0fdc1f6825b06c22ff40ce903906a20d5c1bf8cce86c30c5c96988d1009632f41f883fb07ee1c3c1b08e611cca467442d864f12f6344a1b0c3170b8a20c40258cbd07da0d441ab8ceb17aa0cc2111c94106d20c5c2e2804b25a6220c1d185130c020d844da8b15033a227465e83ed04b6117c23b847d208617e469493431aae41146f085cb18321c0c11186b09acb019c0c3811304e604325dfc45f1132225444192ef07422efc1964bed97da118a6b1c01500223daa6aed33b0661355e82190451a6717e42ad436986d2096c4da89411a6640da6a8c3f91a9b21cc1a54d3f82f608f40b14d3980962c8e18b87b2936b0da412d804b094e12cc25b8941136a34e48c3859f197a2c8c1f683ff035e209c85d49b5928212cc1b4825b0c020d8469f91a11a5217e48c38601062e0e5c81c819d002a069c568918708b611f48d1855b135626d429983e89a7f25042538d398096068466cc3ed0d7b1af41d04b39a2e62dc47d14acda2322dc47c8494184b60da435fc3c1078e40da1b4cb3906d2012c18b86bf07ee2b3235fcb3919b2096c35f8941207234ce0ce8b1499b32ce412d83690d7e250425984b720720674025831725a62c8c44188d119b92ce666c83c704b61afc59c894180962502693c5e916bf112433746bf84b60c8c1b486bf16be349c0258317162a4b4c9b2819d11061ea481f83a11a0a18b40d78b850d8d349e1e3825b06460da435f8b5f062e4b4c2e2936517fa25bc44e88c70c0e40fc1dc845f08c611dc1cc8633035e05840b38bf318fb0d5c19c4b5f80960c5c25984ab096e12bc2cf919d1cc2399413c92d316464b5c44181b707420e8c85d83ed0a262d7a35fc6bf033a31f41b4825b00960c5c969888307420fb41a88357207e33ae18b9365118e193c6828b8f0bb91afe35f8b1518fb1afc66c4c0d8dc630325fec04b062e4b4c9b292d7110623443d48185030e06bc139816504521b1c3b2862d0c522ff41d246bf80960c5c25381a107da1afc5664ba1840e1ad235fc4a706a60d5c0d083ed096e0da412d831718fa181c969936512de231c319862f03021afc35c93090bb22e8263ec4a706a60d5c0d083ed096e31f2663d383266531f6025831725a64d9496b8883118e06140c383a5035e06dc139851302c233ac61cc16717e5307e8e38e851d1209e21b4cc1f0096096c300836106d206744a08317207231f42e24c1f8096096c300836106d206744a08b39896640e24a0c37319860d44253894086d30da459c8b1580960c5c9b285c525a61ea444392d711a20e8c0c281870c22144c0d782730e6e059458a872e973f1d943634b39973e0da412d804b062e4d9496d8b390f6a2d3a59ccb3923412f1e2fc8b78973f0da4300836100960dcc1a8894187da307a1e2ccb30e5d0da6300836104b60c5c25384b3198646842fc85c525a6))))) (q (q (q (ReplayFast.packedGroup 6 0x10945a388d302c206cc0118cbb26b906ce300879f0f3610fc314832f1ac223fc27b885106da00640d9535d9ea20c0417c802315de1d9c14789751e9d234e2df88a30b5a4b742128b47264e0fdc1ab8c3f258e234c57c86291976354c9a5c71125a6220c6acc04b0749354e3d0830b060238540d18e93032a315265dc79f0f42356418d879d0b7616b42fa861d16f21734341867d2752137465d8d530d1e1ae47b0532786ae30fc18d85bf114616b496e84250f421e7c780932710922be43148d59269617d45bc85cd1e1219f49a9c6e31e154d2e18082f91e1e1d9c5778f0b268325d41475327a5ba012c96387a10f3a1be465385d1004632a41158f0f26331c4c96c422b80961e843ce85f50455329e37c87a10f3e1e6c653862719594c3e78e8ef506b23b32986c5bf25ba1e843ce85b507c6186a97dcf0f1dda0d647a84c3fa5ba034e3d0879d0b7e16d4185830101a51f8e64387e3187d322e185830706020be47008df506b237b2643c6f90f421e6c62a862918b1234e46986f910a915563d0879b0aaa1be4643862719154bd60218184a5db0654379881d16fd4ba6027938ea5bb0c043d0879d0bee4b5630e830b03454b2613e8b3e91471e843cd88a2a58b17dc1d952a984ca1c2a93bc1df0155474e0f0866ea38b07140ee8162a1371264849c3710aa13fd632784790c1d3fce1ff8ff1836e09e2712ce231c4a170a7b7c8a7068d3d0637185da84f3012c18b92d325ae220c4b782789e7f023c0448f3b83be02ba79cc1af170939d60d781811ce93b161fb83a09d830b541274e4d86ae0d4a725ce4d1c960c3a754c135037e023a744c97b280d3a1e4b7888325ae012c1ff81b704f309e40c24e8587820cd41d18e8188ee144c2394e7d8452058a73cd357030d39de0d7822916611fee025819d0ff539d645f81649ce3129c736c47708e1399611881f69cc30c841174cb98bf232e272dc2ad03b60c3a72ac7370d2d369618b8da49ca71cd4396856317f137f66fe8dfb061d37a62fc81c12729362637185de9a4f144c97e46ab8cee1aac3994d03a6ae061234bc6e30d2d33de227941099d706749654ce989ba037266ec1490b6e051c2de84a50175307e3d192ef1bcd303606d850309b9148e9b5852297fb062c0c34b4f81de00da59cc4b306912c062248350959b4f343ba47ff91060e8a3dac31725a61714441889d0742117c1f684a7069d1b0625381a088c3114423046bf833a01921f8c45f04ab0d5c25383528447340c4444191960205920b4c169062e4b4c4b7888325ae06443da804b044606140ce825504f30e843038632844705a418b92d311a2220c0c887b50096088c1d08cdd07ee300a111c3c702d20c5c2e2887325a6220c0c882230f6a012c5a7903884ab0fdc81c41918d7e09e411186830f6a05a4025831725a617149b292d7110623444b788310f5206140c48191033609cc3ff8d0507424bf41f683fb07e2144c1288351034233dc1ab84a70f32189c36386c104520aec12a816317fa05f45668231040a2ce25fed18d1cea0cb4599854b09e616923ffc04b062e4b4c96b8185033a2ff235fc1af02ca08a40b4804b062e4b4c9b288830f521ffc13c87b50d7d2ff61e0903684f31ed40b4804b062e4b4c96b888304f206140ce8bfd074234141f68cfb207d2ff60b4831725a64b5c0258279030a06749b287a9118e25bc44183230682088c3da83b90c0e18cc1f683fb19f60d440d08357094e40fc2ec8c0d0dd20da460f427982d20c5c9b287a925a6220c02581af02ca08a413c87ff87420fb4316876d8342129c36342798d6e012c1118169062e4b4c44181af02c205940b39365118e25bc19183410d061ed43128601078e09e42e7864f17e6176c1ab84f70dc60d441f683a50c5e144c3b684730926307a13cc683207e0dcc6618cfb0ffe1194341847306c2122c249834d17ca40fc0bb8d2684471ed40b4822304f224648cd4b2d8f7223ca48cc04b07ee0c5c9698883165a0e8213cc7b5044605a402583170b8a20c413c918b078232f41f6835112320d5c67591b684f305a418b9365118e4b4c4b788830f6a088c1a08e6d1ce2012c1918bfd19d246dc3278d050c660fb41fd835104f20d5c37485d897fb0c8c0b4831726ca1ea446392d311061ed411183411cda39c402581af02c205940b3822917fa129c36286c70c5a1db41d08ce9236e1ba413c4bfd99860d4c8db835717e51ed60b487b5032e36245fe4b51892a11c25a7c3f7074a144c1b084a719c91ed60258169062e4b4c441819711a24b5c0c28cdd07820f1c1119063009605a418b92d31106065c46892d7030a33741e382230f6a41cc18b92d31106012c1fb85c510e62d423dac04b02d20c5c969819725ae06140d79365118e088c5fe81611732129c0b3800f19860d4c1ab837517e63fc20b4c7b5169e05a43418e531bd24642729c31707824b4c2e2888310624bf4289847308ee36346f34e3587121542714cbbb0749381e1dc83a29bd305a424a8d6702d1379e1e083349ba306bc0c44da58f563574441893a9b1f4c1c3d74d838d0611cc23884bf0a6d35f62058cfc97ff4b840ab48f785aa07123dacb4f032e05a402583170e1e35f447b85c50f6a4d5458ac01320d11ed624a819700960c5c96992d7030a06bc56793170b8a21cc3418471094e2c541dc83390f6a) (q (ReplayFast.packedGroup 6 0x3cca3dac6f707721e7c47a89730dc61a3c78e8f331c0231bc02283370f6925ce3cf88f51396326419b931b06a6243c25386c491eb1a3447a429981aa059411481610a1203ac3d0879d0b8e18740c5861b0f3e16ec2da8973147a3b9414c8ee90ece29047768cab0d061a142528b49193223d63498c7085333b943ce85bb0b6a075433e86810da63b542528eed1d36068447a83a705321c4464e845b1935290651e8ee50f421e7c3b386e31dda3b6434285e906fe3a6c72f8cd11b7128f633b86751dda1d9c774497381aa05840b285090f421e742e3861d0f3e1e6c0648cad127a00bc772493d8d161a3c63a81fb169124067088045259523d676a85b50b5a3b342a3851d0531231618c932308b9195e020865690cb005c0ab4851809e10540458ad506a11fd60208bb08e871a3c63747279e8a1d9c7a3450989f6142232cd3ef01a9142619187a10f3a171c428861a89f70fcc06a43fd80a20eda1f9c31d15850cbe13e8043167d03ae451879d0f42171c30d861d01d63c8c5a08ee11c1600545c2832f1d72062c1dc879f0f3a0fcc7ad86770cf23d7c79e83fd08ee1ad41038ba91d050ff619a886910ca210c99481f70e2a4cca1f9c18b17563a0a197c8a301d63c8c5a08ee10cf63d6c3ce87a10b8e186c705801507721a1c79e847d046b0cd4418817386261712075cb85072e035445186010f421e7c2da85ad01d61adc0ea867d0d0219d479e8f5f0a8e3ae47ad851d053205cc1f982c9046a1c4c0e693211afe15fc221832f26f108d616486b70f421e7466f8d810da6110c6b982350afe23d49e5937887e71e7c3cd80c91b0e1a3c34681f3263e4cca0b9c8a301aa03ac0ea8f3d0cfa3d7c28e85b5072e16b42a387a10f3a171c30d879b0b7e0ff454c83f302e50ff606a879d0f42171c30d839701d6228c0ea8f3d0cfa3d7c28e83fd0d023ae433a8f5b0b6a16b42a383b90f3e1c4c0e681f7152a21049b08887118a0fb41ce43fd8b6a07542d6867d0a8e1e742df8a9719be0fce4b986d31b320f8a14cc79f0f3a1e6c6528ca119460736389932a81d70e5c4518d9f0f421e742e3861d0c360354300879f0f361e442df85b50b5a24f42158e3726c205940b083510342129c53780c304a2035c06c82431e7a3ae414c80eb14ea294453d8a79147a29dc53e83f307fa0b2c27d81cd0cb2173c1f182ef86ea2c2a0e6c8f511fe4f2c46187750a9e1c4c99040eb8c02228c3ce87a10b8e186c30e85bf072e16b449e842b1c6e4d8406a8165034229bc06180d701b20a646cf879f0f361e4407583f307fa01c451c8a5914be296c52e82c904ba13ec0e640eb8c02228c3ce87a10b8e186c30e85bf072e16b449e842b1c6e4d8406a8165034229bc06180d701b20a64024831703160ee43cf879b14ae2a3c5208a9104ba13ec17787f501d62ec470542ef8596161c28c812a839b073411a88f511fe24049e587428533367c0c583b90f421e7c3ce879b0f221424177806f157a2acc16481cb00d609745e78bd30886196c4808b3305321fe2177cd9f0f421e7c56483f3159601b412e84fb176a076432d88ff0e4e0bbc0754ac98f421e7c3ce879b0f22325c6488c951926110c0ec865b11ea23fc48093cb1766097427d858705961d0e59988c30e861dd2537c5bb0b5a0c1c17c824f0d0e138249ec317072e1e743d085c70c360ee446283ed0ff923a637188d3a6ca231c2ef48c581aa0d443ce87a10b8e186c2df830b10a20dd4057887690a316fc2da83e281ab228c96e88510f3e1e8406a85eb0bd216fc2d68425118a23a471b8ad510ed2316451885101aa3a0c96e8f230f3e1e842f5816706160c040d1804b0f421e7431183b90742382c43f8195262e2dfa428c0d50f421e7c2f4835725ba16fc45185ad084a1e74185830110a2068c31187e30772234c1fb88c491a7399c0ca8df4918b012c436c3a110da2202428c30b0602068c96e8e6b0b7e228c2d684250fc606546fc47e38f421e6c3f14617801a4d522aac18b25ea37e206ac7a10f3a0c2c1808b0701aa4b746fc88a31e4616fc2d684251592185c2aa8c87109306547354555a5ba03542fa8f311bf2010c4518f231e3a4b1c2df85ad084a1e843ce88510aaa212465385d100464c646544851a5ba16fc45185ad084a30fc06a8f2302c217d418d85bb072600c44288877809a022a428cf311dea38b446281b710a1035606a88a310b3382c7418747802606545cc436d8772188a197c23510ee24f2177c0931c1506ce28982730e5d035661f831b01aa0ffc1fb874681ab1e843ce830b060203542fa8b0681ab0bbc2df88a30b5a4b7421285bb036615541c98161036e06c42df88a30b5a4b742128b4700324b1c0188033065e4d2c3cf879b004635845488b5b08860352197c79b06160c046a986291c2a068c749819518b10bbe61f85bf0b76228c2d692dd084a06cc2aa839300320c6c3d0879f0f3a1e6c3c88c9719223254649832f14de194c018803314ea2c3c0a1825d09f60db4428885918ee0a641608ad905dd2166025831b04e6062407e882b1706221c70a8059074121463ce8c950f36325c389871118ee323c083800a86db4b74963822a865f16fc45185ad25ba1094963832e83674b7496385bf114616b42128357264e0fdc0d98849065f21641158f5083674c9c1fb8c3f064616fc45185ad25ba) (ReplayFast.packedGroup 6 0x1c446858d0f0ba6302a3fec79d13e61ff42e98c2d0e2630223fec79f0f3a36143898d068de31e7c3cd8d870e2a344232cc7a10f3a1bc496e88110ffa0d441f6879f0f3619647968f230dc61d9c69b4811a5ba204479288f1862e20b2408c8570e1e4b742da85ad06020be42a3881111e223ba408c70f06020be440888f195c60a3a408c7150f3a1e6c40848ef8f3a1e6c6768d2f0e2634b2408ccf30e2233c23fec7fd11de4b74963802f035e1e843cf879d0f3620b43798f2d0f721b8c69a8d370ece1c4c79181830be62042477d2dd258e1c3c2dd85b50b5a20b4792888b0a8e137442e8978905b171437988870f7220b242ecafd1de91ff63fe885c91474bbc199485da5ba4b1c96e802f035e2b3c2e286f325de221c3dc882d1d9a3c942aa88518f421e743118a31077211dc196482d805e06bc3d0879d009606140c4818b0e2a381c31147fda5ba1e843cd87fd1e5a19641f6857d26391ff696e92c7005e06bc3d0879f0f3a1e6c3718d351a6e1c4c56786f325de1ee40c181890316000402586231d9a0ee419847e7984a0d2a3dacf4b06b23c1a3d8c3590cb91db643983468e8720b40c4473d86b224da27dc24f02c500be27d802e8dcf2274418847d0da6095419946d388fa1172069c4a5018100be01780d28d4f012c96b888303121be41d240eb80961c4c07540d581aa062213dc27b03090db644383a284f7062c1b641b192f6216a075c1890e220356477882a805f03ac06a831d06020be42e685f504f60a3c373873d02ca08a43538767036200bc3698eba805f00bc06a46d38ece1e6c13e89e526111a9e13d82f9060e1b9c35b8165049e08a439e86d301aa0c7407585cd0bea0c0414788a30f3e1e743cd85b50b5a3c8c75c827d0d4e344468787111a0e151c12883ed0cb11a9e13e8f230f3616d42d686e31eb6222c2a38f3d0a3a1a9c35c8d088e7b059437380d5063a03ac2e685f504f6228c7af86b7060e0be4114824f0e7a06c47b1888b0e8506c637386b703611d0e798831706020be414785bf0b6a16b42a38f47162210ac2e281a1094e1cea39ecf3106020be414785b50b5a0fb41ff82511c7e151c58846e781aa0c7407585cd0bea1bdc18583070dce3cc418b804b02c2171444389b502fd1cee443889d18760bba373cb850dce09ec75e827d1e5a0c5c98446e784f6035418e80eb0b9a17d42da85ad03aa151c07580d515da08a40ea86e71d4e3c5c13e87b08e4f1ab423b88d68dcf03ac06a8aed0f361e7c36b84a70452075445187a10f3a012c3738f3d1d5609f45988b3f03ee1be40c588410c46221c1dc82ee8dcf012c28e86a71d72118c44c8883074a1be464f46d381aa0c7407585cd0bea0c0417c827b051e1bdc3cf879b1e3a3abc7a886d31e9e075457686d71e6608a42538b1c8da7035437b8eaf1ea209f478e88a31e961e6c3b38c7b0df2196213dc27b02c91a2665387a10f3e1e6c494427b848a09ea329c51d08c5194618b82998a3a219a13dc22901aa0c7407585cd0bea1bdc451827b1e463d2c7af8f5d062e4b9c7ad86e30cb24c6c1f6890f0d821b1213dc2290362035418e80eb0b9a17d43cf879d04f64b947b1427b81aa03ac18e85cd0bea08a40d8827b06461e7c3ce85b50b5a0a647b0880b0d5e222c28e865903f2151c4f986f90c4e1f9a14cc767062e035432c931b07da243c3b6427b8f3e1e749728f248363035418e80eb0b9a17d437b879f0f3606c413d8f2d1e621b8c3b38a2f053109ee06a831d01d617342fa87a10f3a0c5c13d8f6500961b8c379931b159e329c3dc890f117a1af436183b90c46062c0c286290bb20fee1ab833a84f70c5c3d0879d0532368402586f30f72196437c8ca707f6062437786ed04f619443898627195119463c880230192194c328873b0e7a217232cc3170b8a221c37987b900961e843ce86bd074a0ee438a8bfd0c450a663718767036b1b0c487931a83631e446cd8f1d1e9e3d4418b87672636008c064890f0e761cf436186c70dce1b942538b5d062e4b4c4b785c5110e012c35e83a5109610f428d81b50362217212dc715030d03ae075825b0f3a1e842e3861b05320f641dc8659007e1be435e81b7009a38b2284c3170ff90d563698a6e85df012c1d042998f421e742e3861b0b7e16d41f180d502c2096c28480eb0b7e16ec2da85ad10a206dc712425b8f421e742e3861d01aa1e7c3cd816502c20a6437b825b00460324656802f127a3d343a188f084b71a243ce87a10b8e0a6406a86f702c203ac30e818b04b62de433a82ef11161c9c18e83530aa2129c23b800b007e0d5422f425b8f3a1e842e3861b053203541ec831d114616fc2d6874304b60d423a1c79d0f42171c30d829907b23c94706804501aa058430e818b07720dd456a8dcf001a061441587d7110e01941d0809307da21dc71c4689853203540b081650f421e742e3861d0c361e7c34586890d021b4c5a48353066e1d0c6558c730d22326a3a1c8f50e851a26345879d0f42171c30d829907b203540b288a30b7616b418387b50d121a1c0fd824309c20d4c1ba8337270e02f23a1c74319311a2618e85bf0b5a0c1c17c824f0d12096c12847b58d161e743d085c70c360a6406a83d902ca08a40b0861d03161a0c3428b490f6a3cb418b89008f6b1bdc3cf879d0f6a32ac4e68c730d721b8c34885c516aa))) (q (ReplayFast.packedGroup 6 0x4bf41f687151ba21922416c5d101d20d5c017879f0f3a16fc2da83e71c0a353c1e1881186763b72407c79f0f3a28b43cd8d91005e203c408882d1eae1d9c12d8f52905b1c3c017867f0b9a096c2ff48118e1e00bc3cf879d0b6a16b479b85470a3a3612407c3170c9e203c23cc4790c21203e1dc83c106763b8412dc04b062e1bcc96987b91106096c32cc7a10f36012c0c288fb074915564608ace81d317442ea802f0f3e1e742df85b51e3e03a476683e1062615546a7860713bd15560178f1f0f3e1814301881f189d03a60178f1f06ae16fc2da85550c0603a41f38ae08aab00bc78f85d106ae1e7c3ce8a2b159e238419d83b91022184213dc1971cd503a60178f1f0e221ce449e8f2511163c5c98d93291a321542017d2dd01d21e843ce879b005e3cc42fa827b0e5a1a0c30e8f170632155213dc27325ba03a40178f310cb21a0c13d8f168cb303a496e802f1e6217d46578c3e84f70c6407492d325ae2732017c02f25ba19640748f1d0f3e1e6c18c831106264b1c13d8f171d9a07544948f2d0b9a28bc3b385f31e4500be96e80e925a64b5c01781af101e0614408c8491bf1203e96e80e91369155696e80e9005e06bc96992d70aa909ee38792dd01d2196478e879f06020be418c8313258e3c5c76681d50d0e24a4753828f04fa278a115c0170669028609680a10b46203a074c22b01d20fb413d40e996c603a2115c317005e06bc40888f104563c3a408c81112f609ec1fb885890234b742df85ad084a109c2f9869c8cb303a41ab8ac481d31e843ce830b060203a42f98b0681d303a4017830b05f22042074d38b01d2196496e8f1d005e06bc3d0879d0b7e16d470083e30c4608cc0c592f48cb32bac32c83b90f3e1e842f5802f02ba17a41bf92dd0f3a22fc7668e5f1b720c5c025800f178a062c30e85f5105a3bb245fc79f0f4217ac2f4837f02ce1e741898917031618742fa896525ba0c2c183830105f222fc7354917a5ba00bc0d781b91cd636cc0258011030a0cc497788228373005c0dc46598f3e1e842f581670f3a188c30d818b0bea196418992dd122e277e735897393be219248bc02f035e0c2c183830105f2012c0c28823262e219445fc8f11d21196696e8ecd11e23bb2111c017178904a6994933281d3196496e85b50b5a04a448b822312e603a45188f311e4a22fc50b8094917f4b74017879f0f3622fc78b867f02ba1b6245fc0e925ba3cc413e802f035e1e843cf879d0f3622fc36e84a70c3a062c0c1882b10522274983845f03ea1a4c3488d0e917f0c6445f4a31922e1e843ce861d03160c5c01781af00964b2a50bc547064219fc2e6497383de4b7401781af0f3e1e743cd830105f209cc147867d0e561b5c36c85130a86129c11493211e2e012c59842238cb20c0417c897304464d0206ac04b01a9088e14692dd04463a9a4b9c9170cb24b74074897312ea23c4753497392ea3afa48bc65902524b74017879f0f3616d42d6830b06020be42e385f30bea1b640e2822902ba25d41478917012a39842a34917a5ba0c2c183830105f23cc475f8f63062e1bcc42181f3041a3a42094c5cf25ba00bc3cf879d0f3616fc2dd85ad06020be433a89170dae1ab423b81290be617d40ae8975051e23d404a8f311d7e235c7a381d511160e3c212877710a923d62da85ad08ca151a094c79f0f3a19d43568477122e4b7401781af0f4216d42d688570c360ee44ba815d11ea144c2a380e904e604a446b8ea700964d6c97e4129a5ba04a478b48f58f3e1e7433a86ad08ee1e6c18082f90e560a3c04a86c39e8e235c75f46598d86088c32c485188560d423fec04b12e5196632c897b07da1b0c13dc317005e06bc3d0879d00961bcc35e87b904f5196647a86591eca16d496e84590b5a151c3618317005e06bc18582f90ffa3d8c37181c500961bcc9b287b9118e1ea40c485df04e6059c0b18b110452395c25b8aa08ffb196447a86c3005e0c2c17c81c500964b742da84590b5a151c18b81af0f421e742dd86f3159e1ee49778189030a09cc0c5862310a22c441dc8eed09c21af43fe83530eed23d632c88f51e8e285c42b8f62942f196447a8f650d860c5c01781af0f421e74371804b25a64d9496b88c70f5206142ef85d90316059c31183b90d7a0fb44bd8f5f02c6189c6e4497b8f421e6c2be48f58d86088e18b802f035e08aa094c5f5005e06bc3d0879d0f3619dc094861b0e56062c1dc851325fa012c11146c386021e843ce865925ba3cc42fa92d48cb34b7418082f90e1e196447a86c304e60a3c4788f2d06364b744e692d725a624a44bd49cda5ba00bc0d78189136b010c6fc497ba5ba1e7c3cd8319145e3c5c3b386871e4624de2f985cc8d874b7401781af0f421e7c3ce893711e23cb437186c30ece3c8c2f9861d031637e497a92d725a6278c3898a2a92e7088c1d04937a5ba24dc49ec319062e3c5c4458f24926f4b7401781af0de620b43dc8f250aaa1ff2494c319062e3c5c796888b12031b8c79247fd8f421e74311833714611b0e3cf879b145e1ff42da92dd0e1e16b437885470f3e1e6c688827d145e4d9441687a91d4e1b0c3438c7e8ffb4b743fe48f591ea19623fec82d1e5902563fe809491eb16ec2df85cf071e00bc18e830b05f2002c98685f3102301340e24095812a1c5450b47fd8f421e7c3ce87fd0e2a) (q (ReplayFast.packedGroup 6 0x15e427b80970f421e743c88da11e5a3c2c7ae931d00960d749a48d5b0772153c1e888c3059224fc3b9412b860e0c0411340b1805e16fc2da8f0307ce2042050c02f01423c7c18b8357009602c42e288871c5103a618b8357005e4c6c2e29329110e0e741dc833b1dba150c19293331e6d02c60178f0325fe2042050c5d1012e0d5c3d0879d06160c1c18082f90162288c98d8acf26522384305860d07720cec080819d1866173c1ab83b906761e843ce8d81261e3b341928d6906a6129c23280a11e2d02c61ab80e90772182419d812b01623b32095c3170782012c37985c50f72221c0c283a50cb21be4770412987ee3b82080cf3107823bb2074c13d012e3cc41ab802f0b7e16d407483e10aa211dc0808f25127a222c98d81291e2d040623b879f0f361b8c796867d0dae129c24a88c51e2d03a604b8f310ba20d5c2e787a10f3e1e744fb8d4526360cec994930f1d9a0d4c25380a11e2e1a0c0ea84650d5a240479640a18f3e1e7422e86d308ee4d1c792409786ae00bc3d0879f0f3a1e442df85b50b5a1c3c07480230d4e028438987110e7e1d0439c8097025613dc0a083e113ee351467a85470b8a04040828887171a2f2c2c381cb027e2184792413f827e4c441ce8045086a03320e5c7a10b7e16d401783e113ee2b3c97785ad1a8a151c011879f0f3611dc23488f50dae350435c8ee91e5a0cd40009310828324f42a881410b8a221c0e592fd1e49072e49e85c5110e4c6c99484770646222c0e584a708ba4bf478b41cb80461e843cf879b1ae21ae43de93331015050638785b50b5a151c4458f25027b012c988412b805e1e843cf85bf0b6a16b46bf8d490a8e35b41f040978d4e028407487a10f3e182404b882f18c1025e1ab80e90772028419d8023012e160c09580231d9a0c5c9a5412b8d4e0f04058c3cb1bf1025e35383570772028419d812b09ee10ec39f879110b602c49bb8096825736541e08d96812f16d438785ad06ae03a4353802301421c4439f87410256151c39c85cf0f3e1e7404b83c1261e3c9433c86ad11ea0d4a04bc5b50b5a151c01187a10f3e1e743cd8ecd1dca0f1c33c86ad012e23d436b8b910d722c12095c3b90f422e4c19d809707960f1c76640b18d4e028439f84f70f2210ec3db851911860ee439c80e900461c4438783570f4216ec2da85ad016204f42a389f3067603e45828bdb0ed61ae40958d710186138209ec32101fa0ee435380a10e7203a401187110e261c3c1ab87a10f3e1e744f9833b160a1ae467f846b11ea1ab467c83251dc902c648e893f00461c3c01785b50b5a1adc37a82e304ba09649bc86250162151c190867f27d902c63d08b6701623302050c6a701d2008c38783570f421e7c3ce879b0f2216d42d6830105f2288c6c58a2509ee02842a38d810e2a15e45678d0b11c2182c30683b90876153419d80cb0d6e05045ca80f917ba04f436b8681051d050609f82a100c2033209ec7910b7e16b409e82cb11861edc49f851926f204b4095862500d2030c21582e481971e843ce85b50e1e16b42a38d810a9a008c2bc879f1b161e442dd8b050ed61aec35c8ce31aee138406180d701b22dac5ee814102560afc2d240a18f3a1e7c3d080e91b16289451183570d4e173c37880a10b9a19e456788e10c160ee419d8b050dc63c941e08ee48143171c3ce87a101d228942e685cf0d4e0d5c40186f10e1e00bc2df85b506160c042ff80a103520f9c63180cb1a950286185830702fe1e843ce802306ae16b417c801906a60d4426884210c7e04e49b08ca917ba2a6c1648587088201ac0e580a0819739843ce879f0f42362c01185bf0616032c0558a9b02ba016c5868ce28de31e743d08a230e1e0d5c3cf879b03aa19fc36b86f11a161c545678d8111c223d43058551261e0f1c64546f186020be49a046a781d21c3c01787a10f3a3c7c18b86a7144a1bc46c0851d0e2a1bcc2e28f371a161ee4443880f1eae075433f8f030b9a20442ff83b91091203e3ce879f0f42362c011870f005e0c0417c86e30d763d54671867927e61aba378c79d0f3e1e8407486a71b16008c387802f0b6a16b42a386f11eae1b8c35c8f551aee19e447a86ac8de316d42d6854706ae00bc3cf879b03aa19fc78186d706b223d42a88edc8d4f00bc78f80e906c6008a28dc4a708c507363888713005e1e7c3ce81cd03ea3d5410386750d5d0d8e02587110e260c5c01787a10f364d2c37992d307da1ee4353818911f23d4a074c0e906ae1744407802f105a012c6ce8317087e1e442e2888710b20ee42ac86f11ea6096c0e9865b11fe2044781833b1dba0d8c461851b1c5120461ab802f06b22042378c02f062e1c3c2df85ad0c4a17fc3788801084a4d2c57c46f1805e012c18b870f06020be418e8bbb26960e94289851d0b9a1bc479b8687051d216618b85c5110e1bcc3dc804b005e1af442483ed06a22002416c5d10c9e181439c860310b21c44416870f005e1e7c2df85b50b5a0c2c18081a518ba313c1f0888b0a8d2166017879f0f360c2c18081a518d120b612d8f5a901f03a418b85d10e1e0d5c017879f0f3a16fc2da85ad101e20b432786071a9e0f842a888590a8e361428e86f325a63cf43dc88831091216623b85bf0b6a00bc3ce879f1a9e0f8418b888b0de62b3c96988c10f72220c34a8f5b10931e843cd804b05de) (ReplayFast.packedGroup 6 0xbc3d0879d0b7e16ec2da81010396222c1f0838f057e181c3048d30857f1e843ce8d150c0a345a0e5c79f0f3a025c0a0810103961ab423b92c70f360afc36b84a715b6091c16488d706923bf2164c3491d450afe04b81410202072c3cf879d0d5a11dc0cb92c71cce3a3c73984b3185d09661fb8e668397012c96387a10f3a1e6c2dd85ad06020be42e386750cee19e433d84dd051e4b4c9b292d711064b6c0e586430c8a0fb40d786bd074a062430386090e2a28d46bb41cb8b6a16b42a385cf005e16fc2128adf0396193c1fb8ce115de28d20e5c5ad0b76137412c41018282012c96387a10f3616fc2dd85b50b5a0c0417c81010b8e19d433b86790cf613742a3828f25a64b5c0c281af0c8a10940e58259949a201c7af410190ae1e7c3ce86ad08ee050402592c7012e1e843cd82bf25a64d9412d92d711064b6c0c281870cb206bc13985130c921cbc1f68f0f0d7a0d14080825914690afe3cf879d0d5a11dc0a0804b258e025c2df85ad084a072c2e28831057e3b841e0832c857f1e7c3ce889a83974b4c96b8185036700bc18583010352321a0a0d2c7005e3c7c77a814107da06cc796879f0f3a0c2c180936525b6231c1728f23268617e479881cb1e4a1ce437181a51cd6065c63341cb812e3bd40d98f2d005e3c7c963936525b6231c0a083ed03960b9479187a10f36192416493430bf23cc40d785c510624b4c96b879f0f3a16d42d686ad08ee0afc06486030c0a0cb457081831d9a0cdc13987151116151c47742bf835e3cb477a82bf06aa070c7164355805e3c7c77a879f0f3a16fc2da8047069206240c2885d0e26181c44583e11a9d0b960178f1f012e193c164c0230bb20afe35c8348839700bc78f87a10f36171c32193651e46231c32785d900461b8c3b38f250cee3cc20d9c14107da3bd40178f1f258e025c3d0879b0b6a16b418082f90366072c2e3867d0d0219fc32193651e620a3c2a38f23118e30e404a41cb8f3e1e6c6bd86d683674b1c56d41ad90ae3c920a0c0971dea4b1c32e40cd9d4e02d613e9308812f1e843cd85bf0b5a025c05a80cd0bf21f12066c09700fa16fc2d68425019a00bc05a92c70b9e16d40a08689035e00bc3d0879f0f3a06b4400864f1b16012c9698d0525ae18240c241ad82861a22066c5bf012e0d5c2e7802f0b6a1ed415f8ee0816b0b2404bc357012e03340d68f31009602d20d6c02f1eb20ee419d8100819b0d5c06687a10f3617e43228353094e4d0c21083ed035e06b409f8f171c5a0c6402380e8819b06b40d98f3d039603341ab835107da0d4c253804b062e171465e873b1dc106ce0e580cd00fa0d5c3278bbb062e06ca0e5c35700fa3c8c0d68f1706322eec066864f036506b63418c81019a01f41ab81ad039605a479141cb8f421e7c3278bbb144206ce969936512de231ca028b8f0bb506b63418c8103aa03340d6864f1eb906b6066831d0d060754796831726ca231c969896f00fa0d5c2ed85cd02ce17e47ae8bbb17125012066c357005e3c7c1a883ed019a050e0d7813f80960c5c3ce879b0de617143dc8887031206cc1d2412984622db2074c79d0f361bcc98d87b9265206240d98462819b00bc78f835706a20fb41a984a7062e1e743cd8165045203a475980cd1e6e4c2498d827326520f12066c30705f20332074c229094e0c5c017879f0f3a1e6c4ba86851eae03a439781f90d5e2dbc7aa40e98a2603a2066c1d509a2093a05accd906a102c618c83131e2e3b340ea8928814300bc185830706020be47ac81971d2101f62e885d70b9e00bc3d0830b060e0c0403e817f034a04ac5f5407d81420d5c058831d00f902060409276814302d40b18165005a06bc180830b005e0694058831d0142144c2e884f7012e16fc2da812901fa0f9c066812b906a065c0ce8de2819b008c2bc87a10f3a1e446318a6d16fa31342a7814308820a9402c80cc82530c04185802f0f3a1e6c18382f90e5e3d647988e91062e012c59b40b586ae1744058835306a20284289809701ae0d5405a879f0f3a1abc18e85cd005e16fc2d6800b103e04a4026842a825300bc3d0879d06160c1c18082f90bf23d647488f63032e318c3478c40816b035c1aa879f0f3a16ec2d680b50d5a11cc095897509c102c6164879b027e19f43cf86d70db216ec2d680b1049a137a058c2c90162359c09f879b059219f43ce80a10a261cac2fc835702523bd4783804b035a072c35e833b1605072e1cc86f91a0906b62df802f0b6a12541f041298b7e16b4164879b0f3a0284289813f0cfa1cac2fc84250ba20d5c2e7802f0b6a0d64094814187ce072a094c02f0f421e741858301028204a41cc8d5b0c1206b462a41298f4234f419d812885c70fdc35e42c98b9e025c1ab802f0b7e16d497d82bf87ce0cea12cc88b048e1b0a09fd2c70ba2008c04b83570b9e04fc97d8f650aa21b8c35c847726363d8c994888b08be3d1a09fd2c70142144c2e880230f421e743cd872f04e609642e385cb0cee1a1415f82c91e5a04fc9a4804b0c860ee466c42c98dc61aec9848eba857f4d4c78442598f3a0284289879b005e1cac2e485f9027e096478181691de909663ce80a10a261e6c3978273258e0d5c2e786f30f72050440881cb0096061c19d819d1915072e1ab833b261d050601785bf0b6a0f9a09fc5bf0b5a10942e880230142)))) (q (q (ReplayFast.packedGroup 6 0x25c180830b005e06942f581670f3a02846e68f531d06065c0078c5518ae055c30186a68143025c3d0879f0bd20d5c572804b005e0c5c0508e7b1b963c0c0078f6e81432bac1918ae50f3e1e842f58167014221bc40b80cd1b7a399c0cb8bf4819b1e843cf80cc8143012c180830b005e06943ce879b25ae220c17783a5078e0ef428981ad04e61c5439780a1190e06120d6c189030e071c5a38197112103362f48357068d032e01783d081631ee40c34097812e040478e8ae50f421e7c0178dc11cd6003c2f581671e3e065c0ab9317258e2b3a04bc02f0b7e16d40658ecd012e0f9c25c40979b82025c0668f23005e3c7c0d68f1d0c9e1e843cf80b11441025e0668f23005e3c7c0d68f1d012e2b3c45e8bf302d639aa065ce6b062606b478e8097005e3c7c3cf879d002e088c79280cb0b8a20c432e83330c1211dc5d08a288197088c79280170b7e16d4017832307c20c4c0668f231e3e06b478e864f012e1e843ce8d4b07922c4c3ce879f0f42362c2df85b5005e0f846a58f1f08ee13cc35686790cea19dc0658f308447005c1918313019a3c8c0178f1f035a3c7432780970d1617145678831117a0ccc5f985d90d1a059c2c341ad8dee3b341898e6b002e1e843cf85e906ae17ac0b3802f1e3e1e7439f85c5103a20c443281590cba0ccc10386070c1211dc35a8d8b0d223c92066c02f1e3e088c0b08167019a3c7437b8e6b1d9a065c35b40cd8f421e6c11186450bf23cc43da80970b8e0594114816102ce2b3c45e85df035a09ec7968975019909ee78b931b260e08a43cf879d0dc63c9435686af08ee081c61781f3096e1bd475341ad83aa3cb437181ac84470c740d781c31c5a011c1118f1d04f61734640863f1e6206843b98f2d0eee3c5c3da86f30f72062413e87911d4d1ed60178f1f0f3e1e7418980b114563b3439c893c8f2316b417c825102723cc4716804704463c740178f1f0f3e1e74139820502ba4d8404a88f50d5a3c943718739153e357c0368be08eef3cc40d785b50b5a0c6422c86f30a8e1ee40c4827304fa0254753815d040909ee0e18e2d008e088c0d7802f1e3e1dcc79687770d0609ec78b47779e3a00bc78f879f0f3a0c0417c8f310eee3c5c33c86871e4a3a9c14786e30e7209f46874777805e3c7c13dc3190de61ee413d4773838638b402381af03aa25d43b88f171d4e3cc418c827d25b11dc633e8c80844700bc78f87a10f3e17ac37b815d1cd63b340cb82228e8b1b8c3278a208e830134597473f86261bca389c27d166109ee13d81848deb090c72346f189a211d236ed34f00ed18163028d488cbf1e843ce865e8b4b0c2c183830105f216941e38ded0782169601785a51db91b4e12180da8d8716fc2d6830b05f210ac0e287e28d6f0c4c4b946a785de221c40d40eb81d63d62302c79f0f3a353c3028c4e8d1f01141e186bc8d1300bc0cb8f548cbb005c1984659832e2e6212cc2591cd510be217884a8c1b11f419945dba63616ee98381f28b4b0f0c70245879e3a3c9476687a10f3e1e742df85bb0b6a362c40186e3071e3cb40ea8f17094a11f46b44583862e17122c0d31702b513de199884710c911a62ce8f4887df011c03b43d19eae065c747435d894e0d72011c0230c0603221aec31910cd0a46017879f0f3608a4118829086ab12dc433432d80a215041da42e599a601e2164c19703710afe24b8470848f01449c741cd87721af20e5c1b70ff906ce017830b060206a43e18a87033a06dc705414386160c0401781a907fe1efc532806f186d05061fc865c820304040e58141258e06cc1f685090f421e6c1e381cd1c2a17e40a18644839b00bc0e641b3805e1e843cd86490c8606bc2fc81b30f4a0736095825a836706cc70a804b25a64c4496b8715031106ce0228cea820304040e58141258e00bc2df85b50b5a10941f381b3039a0f1c6fa41b386160c0401781a9048e0fdc0d98580848f0c2c180802f03521e7c3ce87911c161eec6cf8509033a2b841f783f518a2313c39c87450dc61bb45b2877083671e843ce864f07ee356c30492d312de06cca0241cd805e1e843ce8aa31e0e352c69e87390df234143bb4101828204040e681410202072c1e38e0c839b3c24963804b0f421e6c96986bd25ae220c1f683f71eb6212432185f91ec5072e9638097039616ec2df85cf057e0e3c01781011eaa050496380970f3e1e743cd85ad094e073419082470dae3d5c3718d371a6a4d942e68363118e3d642ef85f91002059c2128854848f00bc3cf830105f219fc34186871eae3d641478eb30dc609f467741cd894e00bc76e8f550f3e1e743cd85bb0b6a3cdc57a8247094a11f437986d70cfa3acc68f8d231a42210c0e68f58857f00bc96380970f3e1e6c15f8eb30396129c1648af50dae19f436e8f59045202d2164c02f0b7e16d424a83e716750afe0e584a7048e1a1c5a84247805e091c57a41cb805e32fc7814101828200bc0808f030396222c15f82c9005e1e7c3cd84a70f7a2bd2164c02f11163cdc3cf879d184e0ee419b8bed0d5a147433b8f58857f04040e5888b258e154423b802f1e6e0b247598247057d0b260178f3711ae0afe2e28af516a9072e08080970b9e16fc2dd838f10ae00bc76e92c70f3e1e740e586ad08ee2c820e5c02f0b7616d42d686750cee137457a8f590a8e25e2080c0970b9e) (q (ReplayFast.packedGroup 6 0x4ae2a283b6819b065c06640a187720fb41d940978bf6173204ac34d0675008e123802280fb0c54984402f882a0eda011c5bf0b6a00bc1f3812b004601f404b802f0f4901f6095802301423bb404a807d004604ac04b8317159e4bbc19880151c29025604a802f06160c040d4818c814304ac01180950142067470a40a18256008c05080950dee3d4404b83170f421e6c56788e10c1e193c7af85c50de6221c3dc804b030a23ec177407d8256008c3d0879f06ae01f42f48f50831b1e843cf86048257028418e800b009a028418e800b007e025404b812b268a1dc41f6818d078e1af20c6c097012a05a47084143833a4bd2095c30b05f2071404a8097005e0c049b081a902560f1c61e87bb036e376209fd365118e2fca09ec543021504ae1858301005e06a404a85bf0b5a0be421581c50256376471b819d0d8504ae01785bf0b6a0f9c04a8097028606ca080c06d00d61ff2075c933067e026a065c5a31009025601780231eb2032c79b80950f3a1e6c2a1828d0e5d025601780231eb2032c79b8543012903a60d78190812b00bc75980231eb2032c79b868301420c742e68097009602543ce879b060e0be439792d104e63944127829102ca06bc59840cb805e008c7ac8097062e032c2e2889d01d603a475940eb8f3a1e6c14683c481d3025c017804b00463d6418b80eb1cf63d4c56793170b8a032c07486f9171239d40b3873b10ca3b72075c02f00463d6404b87a10f360402065c097062e008c0178f59012a3d5c96988830142129c0d083ed096e39443ce879b009604fc1d281af0a2605943978229048609cc9848eb28193231c3d485df186a1b1204ac023005e3d640508097062e1e7c3cd81d50ee219f479b8f530dae129c02589751d6604f47aa85c5185e03a423e86f90e763b72011c0a1012e00bc2df85b5012a1bdc1f080c90046032c57087671eae075479b851d01d5032e04b80a1012a1bdc2d24023819216fc2da802f0142025437b83e100461d9c3d0879f0bd20d5c1bf8097062e032c72f88cd1b65008e0118ae0819702542df85b5005e028437b83e10f421e7c2f483570bd6059c38785ad06160c0409581a50196151c0ea8b0505923ba2065c7a10f3a032c6258c5f0c06316a095c0a1012a1bdc3d0879f0bd20d5c1bf8097062e147409581d51b8a233476a412b8142025437b87a10f3e17a41ab8097062e2c144b28ee88197062c3d0879d259e197a064c0970192083c1e081930b7e16d401780a1012a1bdc1f0870f0f3a16b41858301034a06346288197019607542a3812b1ce5083e0c980950616028406486f70e1e025c01785b50b5a0c0417c8ee91cbe07544ba85471daa3a6c14781a50a3a09f40cb8c4683271e7c3d080950bd202841bf80c90dee025c0c98db91cbe003c32c41938f3e1e8404a85eb0bd2028406485bf0b6a00bc37b83e106ae025c18b879d0f360f04570818d1a9e1aec35c85c519aa350c418815d069a19743248e82831b025418580a1012e03241e08739031a16fc2da802f0dee0f8457087110e1e16b418081a50cbe215c2a3418d8f421e7c2f483570bd6059c7458689037104ae28e8d46819300bc7a980c9005e3cdc05080950dee3b743d0879f0bd6059c73d818d103604ac432418d812e00bc3cf87a1012a17a4050837f00961bdc76e851d1b9600441ab879d1062221c3738333074a3d5423b83ed0d5a171c9a140c9812e0c5c04a80a10dee00bc3d0879f0bd20dfc6e581d51ea63d5c76e80111b3a0d5c2f581670b9e1e7496985c5159e096c96b888310624c5c4248333077611dc73d818d0326056410386b51eaa1a4c348820f0192362c3b5937481d70c5c969888326364ca4075839c827b1e7c3ce86750e4d025604b80950e2a012c18b92d325ae061c017812a812b025c09e85a5012a1c3c050809700960c5c09e92d311060e941f681a111ea355a04ac09700960c5c04a92f684b30c5c96985c511062274111c3a501d70fb428d81a0812b025c2d2813d07724c0404b804b01420c5c01783b9012a008c79b8b3b25a6171423b8883113a0e945f8845c812b02841dc84b9012a310c111409581d6025c185830704b209cc0bf809484b30c5c969836326da1c62111c09706160c1c18082f9078e37f404b804b01420c5c991845d094e4d640d040eb812e00bc7a480eb044604f609e8096844700bc7a480970e2a1fec70041ad8b9208ba080d3450bf219140d783ed027d028608085bf0b5a02842138ce715d504060508101005e3d242ce81010b7e16b421284270d3a17e47a881c302ca025c78083ed062e0c2c183830105f206b43fc82ef04fa220475792db12ea090c7a78ad71c9506b60178f49012e03ae1e38e00814302840d680eb005e04047a487a10f3a16fc2da830b0602069462b8c550c060f9c62441ad82023c0404b87a10f360bb41fc8649038638ca075c02f020211a2050c7a10f3e17ac3cd8ae5014219249a185f9035e070c0ae802f02560c04185802f034a025c07581ad1b520fe46de40eb805e1e843ce879b0ffa315462c8c570c0603aa0d6c0970096033473383f91c3d03360078bc481430c04185802f034a2b943d0879f0bd6025c02580a11002033412c83f7032e36f45dc87e2819b0284017809710021e843cf8ae5009617ac0b383171b9a3a0c0cb800f17fd02863d0879f15ca) (ReplayFast.packedGroup 6 0x1b8436d4b37a70e4e24281834e965f11f444d48d39346234a590c04917ad212600888488b4b00342d2489b863230ba27ac3131ab9075e3c981d681db13d40764891859a226a3cbc04911210b9602382e4861f0c3c5fc41198f2e046211ac01704690f2614983c88fb30c6c3ec46f586de1bd23e9c7d307651afe02186be83b30124614409f83b2027a548c01315212c3e18a8006944b0f645124657801a195a586c5f927490ba63ca82e895af0c5456b48f98aba23e253ec5f714f92c2e2518550946b1a1c23a49b58bf226d21c2c385146924a6027892887c316241f045a38bfa168a583c67d26fd16d633e85b4916b0c8445a449f8a0e127a49ec04f1279139e2cb84e694a30b7c5284861862a218219fc271067d200618d880089e7140427943bb88ae0eea582c68704092c0e3438202861b15c41864afd8966309257cc513094e11d257ac01106ca0cca577c2b50ad21d823e0c6610bd5196e1ac865c813f110c04f87c10cb52bb60de816495d712ec1a447f7849a0592394c67b0d611226394828e81db03b424493d70fed24d649a874a95cb17cc1754ae395b63392064c6e301912b862598c268e3b17d433085cd15be1c7430d4adf8be619843224ad98cfe133c23a4ad5883628c232dc1d90cb52b2e3b386c69593015c5c3491f8cf6247a065c145028e0432051c0cb01452b169ab92f49587013c0a5814515652af637d85ea8e2b1c541d141cb87fe072a559c1af010d2abe25a8462954709143e34a9f87ee154459d835707722d4c6704a9b8ac22eda54cc28104052a5e1ca8453089a188a54ac31906263f3a548c19502ad201653c8804951f162426f4a87862a0d6465f46a9836e18ca24fc26b0d521c320f2c1e5015d126624c849f032529f61ec83b4922f065c48b818694f709343d24a7986a6111c0d04a77830e29d6998815a94df19f42fa873485cb0b940c44a6d876a11141db4a5f8096307a52ec5f50cee1d3c399474d80861d3252dc8c7102920f641e889903ea4ccc52cc20714af11dc05f4a518b361e2a526c5c70d5a09ac3594a418406097c1024a3d8bfa30122e1c4450d060c1c34183610b8611ca51ac48b0aa128c62fd83b6945b15b459d4a25877a162c1da4a178ada1d6a4fbc3192649277e4ef88fa93e70dcc2f649e3833e2dfa4efc31f139b00fc00549b58ef2190a4bdc0431be125e60a58149006d25d633d85cc91df010c47746bb80021aea4b9c1450292093406d496586ae059c2f7493f82960514044493d82960514494c4150111247602580471c55245e0008ba703e913be0a2814909dd240637d86ae91ff19fc36f48fb8096010c6fb44798e7211e247cc2a50e9123d637d85ee91e319ec10048a39b1e07da435c8a310d523be0238dd491db081c06048d7810e3752466c36506b236ea462c68505061cb2461c17927ce00f2040c44b010122fe1338b4290930d9437183331092177a44dc1910502093a0d5c37f06a1069e0d382fd035522461fc88aa8c7300ec01a84ff08aa064a273c31d063e18e4224842489c7139c2d484e2911716e426e486789fe1372430c313062e489242fc5c702ca058c1008205059e0774133821f0321217628284fd06a521662d385b30855215e22f8855a65e0cca424c83111b9211e027841507650cf618e834d0fb20cec2b3833c906b068432386490bf20f12417c7b5160219c2339c67316025042416c1e10d121ed41a8481f8bf6106c1d948118a021c12407c24902c9202e25a845e900f11243364805872a0d4a401c5630ec11aee23e86ba9003142c283833c8ffb1cbc39a86770ec51fee45685208ff30b643c547e38c86192c3edc1e128211f660978591067a13f40c947d396760ed419d85050b16157c22381928f8b0d440d0873f8b121cfa3e1c64f0c1d1efe1e183308f7b147499947bb89fa13923dac4530ce11e960e181648f43159c0c943e9888a10aa1f2c3e90b660f923cfc6d90dbe1404386479d80520a6c3ec479b84da036a32cc6e30cb2177a3c8c51d0e4d1dde29f83608ee7047c084476b82fa058239fc4ff042d1cee1ff83a48e4f0e9438ad38308c51be648788ec8d934aa436485cc8def15841f146f587ae0dc40c940d985ae03642ca81388dcf0b5c2cc8429085604e422380d906a51b563ed80788da705140a486d28d771aec19a46c3808e001a35dd32f26651ae625a93508d6f0a3c08446a7828e052405d46a18d0e11c234ec689089219c4212842903da16640434689889218f40f086708cbf0d642ee83470cb321cc46e460988a619b2302c0d106961fcc43a45c389fa16fe2c881928b6b1de436b45ad8c8a192c60081608b4b019401487c90fa5168e29f83b48b3b0f041774587862e4baa27bc01709ed14de34282008a37013c2fe83b489e71b3c5f244698a021c2a1f0c4fd08ca13821e8c4d30cfe11c21e4c2bb04a6501a1e2c59305b21b543c543bd87b24b121ddc1ed015d0e7627f850d01bd0d8e26d81a0867f143c386430f8d420ac42e685f90ec10c2e0798387006d0c1e2b0856708e50c0624880bf017609a49c342f98cc2187a176c17b05c308fc0b140238046396a164c02318310a460118d8284f7008c29b425b8046305a10bc02305c104be011812e841f008c9e041d58046085a0d9c02310bd06a60118aae8327008c2e1419180460c3a0c6c4b30689))) (q (ReplayFast.packedGroup 6 0x1442984ca78092329a6dcc31526a9179e18c85e69a2f0c547b74795863e345a2d1c5fd0b45046e3ca811a9b6719fc5c64a258bee289264fc051193d04ae028812a9b5301e428982731655363e0678d8f03e5368601f87b29b3f07ac3394d9d8cee17d44974d9b8e9e1caa6cbc3c320fd36561bf85ee9b230d6c4534d8f840e362e07280bc9b0f06ac5ae837f02fa16442f7850109c1361618f8d838bfa156a6c0c7eb112e118a5a0c47d041a1a6422f8b4103e528c62898a309a9f06ac1bf817d1a9d35fe20a81a0920319d44804ae386262b8a6bdc74f276d35de33085e890af12cc42b4cd389662cba42bc01710ad327e2fe8cd2825717f40954c05840e3012435c35910d6327a465c6b30d5a081c37081f311961b126b9c24b037e05926b8c5ef1ad307ac3374d618966117a6afc6750df61ab26aec16702bd356e2fb85fb0cdd355e25a851d07ee4d426a9c3f711d51d463a7861a8e5f1d443974d4f82c2020401c4d4b83d202b23c3c5930f0d14c62fb85308e871d9c3a14d498cc217b26a3c2df0f1d2e8600b847d174232f2683c74f1a0e29726a2c0430e25350e3a786b29a8311f49514cc58a3a2b2c66284629a7b22743294d3780864032611c313184534d60db81888a63101c208819307b614c41da4c5f840e317c35843f188fa0fc2451c04b04fa228a698c51d04fa0352697c3c3205534b695486b097fb2ff40ab4d23974e1bca454c04b11512ffe1038bfe9a431fbc0684d1fa636243c5654d19845233ba619c0111865345633a8d149a2f17f49d24d158df61ac2688c47d15ed343e37d86d69a170ddc3374d09917e008a683c72b1a070b4c3c74cff8842070c41a87a499f31acc356826b08d12dae2fd8b6a99eb222497e44f7831613da5adc47d16b533ce11e8bba99e30fb43194c4786260f2c0cf8c4699df09cc0fb4ced802a40f227ac36509e933ae9b4860e915322a46384ce3832e0612670c59d25e2379a5d0c81d10862e8252dca5b17e522a61e0893a90132024454440d883e10340c947ff8ffe0cd266fc3ff0b0d336602487b299ab135420e81a099a715141da4cd18086413a665c01717f131660db8d0291e71f844794bab97562d725dfc27d03ed21de21081c317c62efc62c8876977f10840e18be310ee00c41a84af7977e129c1a981a106ae0fb457b4cc7896e08c46658aa0998b22744884cc1898a32fe1be835282531b8c25b8128997b227c43483f187e20cca65dc4b71135100e662840298bb0c4c62e4cad84622b2a655c4c506a532a60cf87f498d30c4c6344ca787f23334471439b896a0c543d985c510e6227461a839b08c5329644788ba994721e44464ca184fa062264dc04b1935327e1ac8c2e914f0c544538c2e8e7b0c5439e4c9d802e005481d4c9b802e31ca64cc19d030d2a4e5498aea992f004c021819525bd325602187b299271de439a4c9187ae28f2647c161035e050a645c015190f010c6394ad1985e4cfc405493387962b4243ec87d126532060ca92cc98ff0c542e24c41841a310263dc4bb150d31de0238c7298cf0c5400b85c5062a319a63ac8bd0bbd31ce18a87b297ff1cdc5ff4c3b801e30ea638c197103620ac5cbcb9710c931be415818698d3005c62e4c67808e4d52631c4b100f131860d787f698bf1b842ef4c5d808e1eca62dc16504c2058262cc1e91899315e1f68c5595e230d2194c001096a0c541944c51847e0592627d2db167131360b08c4b82ca09840bf41b9806e00d41ab81670371311e2e292d3159e20c446893170cba183c2ea886497fb2ff4307490984622422621c24d02c5310640d815a987f227c9994ac186b611f45604c3d86b60d1a212c5a70b66109261dd2e116b130e60ef8190986b12d41a54c33a6762bd23ffc7ff10c52b061998ac1185f12d41a44c2d846e0592614c5a70b62137a613c81b127720c4443893b0cb92eae0d5817d02c2058c2798baa984b13441a94c1f813e177260dc1470175306600b8b1386262c4a60bc3c11b49069615681a49817089c15780ba981305ec0af4c07848a057a602c16702b12156405801106b62152600c7390e312ffe0ad861117fb234440b496992d208aa5fcc3130f650eae1d5872c97eb0d6c27a4bed849607040b244fb85ea0c0c0bb84fa97d70e2c01c4be185ba1b625eec2cd03212f6e0b28c1b02c12f5e0be816297a70de401b4bcf859a2f3a536c6e3025121260b281dd02fd16fe0b5884885c70f0417143b7876e29b42df479b847a1e6c0b14bcf859e05925e5c7790e552eee0bc816297731d7c3114bb785b604e25d9c149028e02e25d5c34d17562eca5dac1df01592ece1a685f1089218f43374bb190d20cd240cc1af02bd16ee0ac85bb10312eae0f085f0974f20744218b94974308345ca469b980e1a6a5ccc81b10822e560ac81671cfa07ca5c9c26f0e192e461218200971b09141004b8986f20d425c3c27316052dfe25f835296fb12cc44d437b86f6131c1a94b6d8abe159c1da4b6b88260edc3e283b28f9f1f3c46f4b6781ca00aa5b2c34b07da32cc1db4b5b862617142e1c83116ca2d6a2d1c53f0b46170c1db4b65894e226a5b1c51314692d761bf835296b739341994b55998e0e8a5a9c01716912c3e58786f296930c4c02587b2968f12d45434b4386b22c4a53ac51d13ed245e13e819714ea245a5a0c4a70452) (q (ReplayFast.packedGroup 6 0xbdc369828f1cb236d40ca8093030e29ac412882b10464d3c3eb93170cae2fdc1dc839914920f1c756807708563ac40d7871c975f0a740dc8b2917960e442d7814b028a17040a480db01fe037401a8427094e05743698e2119d23a7a14ecb2907221b4c75241b98da616dc2e08b2907c62f2c1c8814b1d4a3a5c72c8e21053a0f0c0ca81b8970307e45d94b2989122a2e0a281471507014408544898da61222538c14b028a31e45de806b150529a628985e6948f292c534806115151a7e0a58145028e291c34f8a71186e015c5c04a7180d601bc5e44a5393be144c97e83a507da291a391c22904e62c12277c01702b112262898391028a05243518ea5091219bc71084ef01b91ade19b80ba89131a8c75d839109123a5c7528bcb0722396418282ff1bca004c0ca86b707720f1c75885f50c421d3c52946b793be144c1c8814b028a4bf443f88890fa21ee40328185035e3ae44ef851325fa22243dc818510fe1f440a581450292388432b81011b6a01bc5d680ff05ce2eba351c5410a8a3b72244c3911bca0c8c0a585c10b6e2f2c75283e3078612240268e211cb2065414e81b9837236d2277c4a7072213bc6538e9e891316dc2e0832307c63a945e58de50a2605140a381091d7e09cc39184890e9a1884758445d8a7611721c8c6a31652150c1c886a309de07bc35b8ef1009629c473180cb04e632046f846b780a21ada594c149028a1a8c06e81ef05fe0bdc14780cb08ca306a337c04d0d6d12f618a8b2887230e443518145028e05247534391828a051c351810b029207bc17b80dd0fda119c06582ff051e01341908309072205849bd81c4872305140a386a30216052c0a484ef1dc2036c06e8391006e129c02885af0b820134213815d097a05240a286a301ba07bc3f684670642032c17f82f7051e4e742778ee1060a134c1c885c10b7a0c242e685f90cde17a407a8708872316f40a585c10292371c1c84ee19d5e1a8a244c2ff05ee12223f6c2ff05ee032c3f684729d5f051c0a48495017533be1ec833a99d3291c0ec4a678bce4d54289884119de032a3f2c7e5266525ce1fb886c8d471a8c1a089730b7a16bc0a2814919d11a8e3518147029202ec5d98477040e05140a480db01ba08a42538b1a8d473be47578f43063a07bc0a381491dc2337405d8bb30d4617345338edc9dc307bc182814705fe05245d993b501753b760a2814705fe0bdc75d828f16ef01440844a679b3a17f479a81691e25298618983171d91291e0a5814514ce2ddc5238061149e01c45304a47829605140a38a4700e229125bbc145028e016c036805916e5299e524805916ed29260a5814714ce01845244ded860a0bfc18482f71b4637c41ad8dec9dab1a0476a4ed98b5e05140a385b700120c842a3810a9daf01340444ed58cfe19f475d4eaf828a052426d80dc9c6301340854e0f9c5636fc3fa8df6991b06dc2174bcd87fe06dc4254a8d896a12ec7a148cd8b5e1704213814b028a0c2417b81c51d5e2f34546806b19191c9e2898726897b16f42e08393119a12f47188a871c4536de3408e0e919b233476b835f1b6d3abe76a8ef11d5e3c1276ac3f908023c82766c0c711553afe35b8eba9d7b09cc0a2814702112e0e0a2814702152dde0a28147170601ac5bb4ebb8b5e0bfc2db82f7051e151c0654eb9809a021a35bc145028e0bfc17b813d0d6d3ace2de85af0d0e13840d04eaf87ee0ffc7134ea39036205c44392d71d460e92755c3f9068d3a9e06e84650175371e01a817d071d2f2e18482ff03452aae18c83171e2529c618a83171de1294e1138bb283fb19f45e540d38b7a051c2db81490cf607f434380d2897b052c0a284bc919b23346e3835b1dfd12f655584bd14e201c452944bd8296051425e4ea3830e144c13980ca9d37144c2c34e938a264c42748d30305dd06e60a581490371088e44e888704453a3e24d84a103253a2e2c884e0900320043854e8383ba059416d81908fff0f0c3ff4e7d810200f25f2c50b17c939ee12281dc91b7235446d41dd82c607740b24e758bea3322739c17503760582394c4970e512e363408b8c9cd707a40574e6789fa15a40c948af85621d7a10ac25303e20852141c2831209149642d88af0a49397e0ef81c49cb72f7401c4e57863e172418d861d0c4215bc22783e285670acc0d14c3985aa30e2702c45107c52f7622b8e048b4307e451a8dd1016e0434087804d01b1098e13185a08f630c543d8412d858e04b211dc25f17b9086611d8219040139460e0880e99d733ac0c24e4b8cf6080a2d0c5030b41391e1c085ec9c7f157c2c681929c7306f40bb815e9c6f08740ff4e338b3e12d48d24dd18d0e11ca5b6cb6d1ba138b6224863d23a538a634082450dbd38964408e1f901a212a6c0cd8101a1385627f8350847308e410c81fe9c231a1c1004e0d88ae19c2705c24302bd381e07780dc9c0b07b40554e018cf211ca6fcc2d503c206426fac50b0e09305620e8c149687005c1898b429bc7198430fc61f0c360ad42b4875e9bb319e424984709ba313f41db4bcb8bf22f2a6e7c35f1edd37362af84fd0b12064a6e5d3a90bd937066e085509b9301141e183a29b8b097c13286ae9b832cec39f84728f43154419d84fd0f412c061bb8b010bd136f609080ba99bf11dc44d457f8092337a0ebc57f03ad36ee18b86f28a63) (ReplayFast.packedGroup 6 0x3abc6fe8817072212d42de85af029206e426f831b028e375405c8247017637dc23b84a314ea233411393851c2501560418817037216f42d7830502960bfc18482f702924eac0068daf1d5e03fc73784df072212d402a808312f205240a580ff14ca034a02ac14b028e017402a8a4a94cb339c04140d381063abc7378817096a16f42d781490372137c0a385c11c36091c05d8e69084e0cdc1fc8d3a810729940a2814700a2299c54184ad14e2020c18f80d30b99020e53280830b8216dc53bc5f707d5299e3518a65810617042db83e294c34c0c1cf410186321eca041c083193e0402529c0611475106e0a5814702922954554805b146d0406041810114ee3b245308145028e12b4146803f009a2f2c0658deb1c4632043619355111220ac52981af08360612080cbcb14ee3b246f58a81148a011474b8a610106205c0a58ab11dc633a46bd8edb078e295453280c5018e04045338e230cde3b42558ca771d2e020c0a3814901721a2c1038cdd0a86032c139883e9503106c53bca77002e00546f04a778106327c53b44e1848a138253bc31311f61eca522ca4514ed29560a381491562052c0a48aff00ae28fa522c14b028a051c5228b7500ae2952522c14b028a051c030805b1489207e25a85e683af013c40f40838106075c6f5408d829605140038821111206bc1d283ed0119214628e8581896e179a0ebc1d714c2020c640858110a129de0a58145028e2eb45b98059149d21460218e790837065472e41d78106075c18c8a831da1075e04181d70b02106c711831f1902010c41081af036e2b2476f83ed08263b0c40b80430f561b0c96b8875030e2b5c0ce8ee71db61a0449b441b8086205c49e8ec3009e16bc0a5814505ee022404383ed083606bc3c68189104a4b6c56b834b1dce129c71440838b0221440418ed9150229dc1178e2a94ef2f2c00a804306260f0c73c8b7714ee2a225bbc043029605141f68b77053a023428981af26b63722544c14b028e2a246248057171529de0218a769503020c5e58851002a010c1898581150206bc34f83ed188a0f0c7484c4582c2059c7348043032a37745484c1b80862082559c14702922aa402c8afe810716044288a81035e2acc4288015062616040418ac900864d54415818716ef065470d4ac980862a3434f4083835e2b240414b0f95063be2564c1d70b020c4c4288043002a104c56486c326aa21d44158187032a398c1f6881715ae3a34122816495932acc428801500860c4c5878e26810706bc559885103ae16bc17b878d159206dc71e8165048a38ec3b3814b028e0bfc18481a31c36020c0ca8c52959306bc189816102ce4bb473f4ac380861222559c8510b02052c0a2804f15662a06021801506262082428c3130b0231f44288dd515022b0c4ef88209503052c0a288fb009a2acc410485186261b0c2c081d710ea2a044284a8d831639e2540c817008e0c4c9aa882b031206dc70485fb15020fb42098df1151a2b5c6db4a8d808e0c4c9aa882b030e2a3470181971bc12a360238313183638240db8820950301441d948519112011c03481d71db2384c6fb885125fa0e941e083ed07f20ffc7018df11c1224dc0dc8ed51d6521466fb8869111216bc0a585c10292144c28e8dfb1ba21a1c74284771c060ccc1ab80371bda24dc42845818b02378413980cb14e22a0c58f85130b02397453080151cd2372444486c31c3516060eb82730196144c5388a83163e2f2c5308b030d0e0c8418482f7150237ac7118ec9002606542c092fd14a60f1c0e289371db51606103858110fd2a0654189df0a26051c0a48a811bee375405d84650b0e0fb41fc81a11be12a0600b868713be06545f44a71819616bc0a281470b6e2ddc2a341d783ae3b72493ca8d1155075e17f82f7051e032c4ef85130d4619bc5308c7919d2075c74b8ea507864c120ebcbcb14c2032c28981d71dd63cbc71e83c30d8633d20ebca610296051c13e81d71c4638ac1e18c4515922a020ebc27d102e032c4ef85130b5e04ec2e093550f5620ac42089271106061c0c48bbf1cca07d438d818f033206bc0db81d714a61a7c5388f29099e109a674c0151903004c72e4c7994c2277c6f28deb1c2631e463ec0171bc131e613e9355105621040c48f39177d30de999834708ee31f260dc31f126d2f261ac8d16976706540c24a7787da3a42486c3ff0d79205e0dc8ddb03722ecc1038bc91c2e29dc7228e41008a052c0a28013032a056c40d8817110e4b5c0c3818504e606bc065890d011929de0dc8bc91c2e013c0dc89df1766081c53b8e40979331e461b8bc907da01040dc8c811c860c4c99e83b90786306c0288e4499032ecc10381b91d5e392418c8c971c8131e60dc80131c8130de23b86a6983706e41e183cb1c8a4b1472746a3828a051c02886a302152f260208bb3040e06e4720801314ee01440ca8e451d46056a53bc013028a051c0848273032a29da5dec88905dd2ebe00992de950705140a38a82963f05140a38b1e9653150414e4b1f809a0422541c54115051c7610685ba8da7011458f448985361e8a1c8cdf10026398a0dcc39103721b4c6f241b9891206e414ec145028e38c20dccb2911f612240658273053a0c5c5d781b91b4e386c00681951cf106e65d7829d03720c6c59488fb179612240658273072216bc0a582ff0b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1884041c1e70f69018628e871480bb1f1c342828d04522e7c39a4059809e2b5202ac04d026e3cfa013c375184900764ef80550106205c0a3814900ba014475780bb155611dc003889f003a202c00e806100aa017402689df00a2020c7578aab000e222401383b914ce38ba00ec09500b2018402e89df00aa01440418eaf15564d544208149028e02e41038145003a144c08682731df2147478681f5051a3a7a04ac06100aa01744ef805101063abc55580071112009c1dc83ed05dd016604180270292051c02c80ba80c3015402e89df00a2020c7578aab000e227c0a481470176009c19b8477102e16bc2e08f131016117c77884a711720d3a02ecebd004e025402a806113be0c54003888900ba0ee45c1851325fa277c02a831526aa20ac0c381951cd102560a281471962020c01383d9150601844ef8055062a4d54415805d0196018440b84b50129034e18d82ea8197277c64c8f34811b17d49d2405d811a37dc028805d00c300742898b8280bb01846fd8817096a023402e8df6812b277c02a8a69170502360308dfb0632009c1dc89df00aa0e5c046804d1baa001c096888914ce37c2046c39700c237ec18c89df00aa052c0a28147011a00746f88513021a09cc410812d035e235a046c81700c237ec02a84b50f2e02346ea4061804e0ee44ef8055028a051c5418df7062e018408585132609018604a8083150637dc18b80270772277c02a804d1baa001c44492fd0f5a144c1f683f900c2374204ac083150637dc18b80270772277c02a866f1baa001c44492fd0f5a144c1f683f90fda01866f88059866e0d42013c9df00aa009c030805918e6389a02cc06100aa205c02c8df101a637ec25a80950f2e37da04ac0611be2205c25a805d93be01545348a8a80b3018401381b90b7a16bc17f830900b22a0c54584df0a26068c00e89df00aa205c522809500da3b340654059810606e42de85af0b822f2c2138a4500b201b402e8095902e291408c80c70296051c523406193be01540a2814706820074289810d04e62a2c08380ff063204b44108341003a144c5458bcb148a015418c89df102e001c4449355105606bc03580710d3e04640638145028e0d0400e8513021a09cc4ef8187032a39a44ef80830296051c1d08061012a292a096c31913be01540a2814706820074289810d04e606e418282f71bee14747098821051a06bc0db8e0902ca25e412740ff810603fc7578dfa81ff041c0418eaf01fd04660a5814914aa294c20d40ff868200742898a8b028a051c08682730292020c0a580ff00aa2aac6e180931586306c0d7816102ce0fec0144107868200742898a8b004e375408380d31c5d041e18c89df00aa4d54420882b1b2605140a38513021a09cc09d8e2b1796147428b8a451c7a20840c3828d038e0b1c09681991c42146459a81f504a607da013c04d028a051c013810a811b01340a5814501120fb44ef8055122a205a013c02713be205c289801d163e09cc069808d096a1a9a046c01d062a277c02a808d1e25032e52a805b156501660a38a891492016c02c8b7a804f01340a281470212013464f8b830a26075c17b85af0f1a0bfc1478817003a013449f83ed037216bc59485bd0296051449484df13be01547148926803b277c02a80cb003a2a0400380cb003a227c041814702923abc3f28ef8803b129c0418817028e052400e805117960d4c0d083ed004e031c08386b71489041e02a8df7027a0c5c9814027894e06841f6801d00a22f2c026814b028a051c0a48027154a2b4c51c8abf020e015c5638dd5027a060436a4027894e06841f6835306ae00740288bcb0292020c0a580ff00aa051c08c8943146e28ec00387a711121f2409e802700c20e7c6df41198342020c6618149029603fc182830902fe16bc2e0804d00a210ac1f68bcb0292020c0a580ff063616f409d81470b6e05840b186890c8218fc14e845d095a2ad455d8aa9156e106c08382cb08860f9c55686010d920a5408c8ab8895b01540a4805900ae25ac5308e0e88bb368c6ff816b1bc10a765e58055028e05245538967053a2b7200ec1490106052c07f84a70b7a1b0400e8352853b001c02b8889027b0e946fb40cb819604f4587897b0d4d04f606580511506020c0a5814901fe24f44778ab108ba0a7409e80930d46205c0a58145028e0bfc1848149095a29c43538e6f017206540fc81a314c60314527429d80aa0a7222eca8300aa0c1417f830905ee179c6fe413d950624f44778ab10126052c49e88ef0292015452185450bce2a0c5388273028e05240a58a371286020c49e88ef00aa2a3451d819d00c23cd41ec8a3e8197032c02a814b028a051c22e804d11f604f45558007111202241f685e7074a3c4a22ec0d3155624740a38149017202ec103847708ba37ec7378195175d1a9e02a85e6853b179c6e140cb81a60524041814b037216bc2de80cb09be03fc2db854715560a745e588fb0d4e11dc558845d1bf6370c7378093032a29aa22ec05508b92ac602a85e71c5d032e2d785b70a8e032c17f82f7051e05245b08817028a2f640628cdb1702032a540c08306323abc77c4a6787f21eb2532c4b507ee22aa4bcc083119b0c6c586439187b217dc30d40d39d5e020a02eceaf09bd01560a4808302960154009800f1b4603fc18d822f05ee0c1417f83090106) (q (ReplayFast.packedGroup 6 0xcf2563c375158d2476189835b07ee3dba2b5c5ab0bf62472168c54100a20cb41d885c70822101c239847505a213f42b5812c9797372c385434b8696212a5d6c04719c506ce2088407067a298c0d98b3a81071d3c19d8d7b0106186a5cfc51d16112cb638b863495e300fc639430b870e0c2c07980ab02ea00ea575c1b70ede2cb4a024a578fa24bbc03383350226295a192c55308760c941e74acd850a1cb23bfc77b0efe1c2c1818670923b105c3f148bb95e22baa3c9c793159909c628782710e15223e21d8553123904762a984f11176223c08e4b8ba106065c81d4b838aa632925c0c56d0c2a1d825bdc68704862ca410044df8b5616e426f4b77808a4c425bac3df07ba04b25b9c3d302592db633b8d4296d7141c24f92a904012d8618c8ace96ab19dc2fa8d9a89170ebc16581a084a30d8c26d867f07a21bc42458250966b3844594cb07160929de02885350b56169c45a8a7707612c962498e00963f101c67e4b1b86b22baa587c35909792c1e1538bcf03ba2c1a2aac21d0505123623a84730992123409641d18aaa30c2051c1d101452c1e45f811895ff19e431f4ae78b8e1ac256ec5c508023532113c359044e31b2204c40907652b561a98e8b06a1094642e8251100916662af812c810b16640428bb695a71a1c31f434586b600441a283a5094e144c199847708dd036e07780da95932ba407782190daa219c2a846c9883a1b22563cd99095a0d42562c4a101792b0e11088f08fe72a84068879f8fe6244a3c2c78504961e7a560cd7303ba046255fc0171ac52aee62d938c901f06fc407414186b2000c0a04ab98a8211d20e0c1c10b5a0b640b24ab78642002a55ac3f91fe120fe000827d107d2a4e1268b06938b1b8c25d823115250d2e4e2834a95670fe402481cd16752ac64398887164101ee0be807a8e77012439d402f809e00ba468c33907520d4210cc68104322e341228e7b040a23440b24aad899e213e23a83c988e2068453c858b0abe2174096427f852607c41e4884f04fd08ee153823a9557162c222812c955317bc68585ea954f0c643d3439f8b220e7a552c7ef260e363a03dc16106360e24573803908a2002c03d9276951b06ec0af453b862e14ea545c0471a692a266618cfb15070dcc25640fd8636392c07e80be95030834009819517511eb61ff83c30f5929c60fc81fb1991029e0f480a691b71b8c34b88db0bbd29ae1a881a106e2135c0964a69825a0cf46de4a6386761544222833c94c307a40554a5b810e1f940474a55901e092416d80da94a700ec01a8455071d293e60580bc94970f0469742d182160b4408746638cc6102c323893d0c85089e2538e6d066503de07780bb017a047c07b822704be036a524c3c10e79291e1fb876d0b0529162638cbe814321cc418834701420cc2521d2b3041a46ea51fd19b041a49c251dc3ed025528e62a28c9f0ef2324251bc52d1ae9277e24b8d6680b7016c5fb42ff946a0bfc6e849c195ae12ec438890f195911e618b83c708f104560f582610231028e08a8057014525ee3bc85f90c89205e27f834d102d25e617882fd038925ae1ba835092cf01c403689c124ee252249fc58b085524f616e878a9253123459d48cf919e27cc1378cb51985249e1558118857f19e415f47b583d617943da491d89e20c9415c45e18bc22d32484c27d246523ee380812c91df09c4287938685a30b4409c41e588a2079246bc50f04e21c2243ec7491806467a3a4c197032a41da161c2c30e91153e2a7874910fa147a468c2a7059e046238cc51d26211a4e9839329124a07d499986930e3120d641a81648c1f193c5f9860f11a2236245cc6610af922461de8a7d028a33ba42fc16b14b62d6240bc44707251fb618a8adb16711f962258e6a8fb3242473247d38e3606243b281af02491f16382839309aa06823d0d15d223a0834898473fa26a44a410691708deb14f439946eb8b2a137236ac59501b6138a364c40b02591b06264812c8d7706540098ac48d6f048405f46a78ad215c405f46a3802e379a34fc1e30c391a262b386208cdf40dc1e0903a8c83463c1e191ac8c7f125400e45a18a861f1c2d08b568c730c8433f824d09a6038c59284748917162c2af848b052a04b40a286ea8b8304c406e45bd82160aa4147425184a21bc4268837b0b1629e4296812c8b6f163c2ca8a348b5f0ffc71283a48b4705d40bc81188a6319fc12282048a3319f42fc8c92895b164419d8445073d126699b818688bb0c84341939c88874fd4102442789fa137220dc51d0b0d104e05c80bb040e11dc58d440d80920fe43c8401d803a11c21fdc2a70231007600e8dc0876f007468443a1803a30e21cfc01d0f410cf600e8e8e861300747334305803a37e217fc01d16d90bde00e83b685df007471f42cb803a373211dc01d04750b2600e8e82853b00742984295803a1032148c01d0b4509ee00e8b6a84b7007424c4253803a1f1210bc01d1121084e00e8638841f007439f41d7803a217a0e3c01d067906e600e87d88367007437a4199803a1f4a011c01d0045064e00e82c883230074148414b803a09ea0a4c01d04b5051e00e8216825f00740974145803a083a09ec01d042504ee00e81b2825b00740c94119803a0642083c6bb08fa2d5207fc0111581025600e84110826064c2b4809481970f6459d40958c36) (ReplayFast.packedGroup 6 0x4c41588230fae20c498b80650cba00940ab4c27a672163440d8477110e349c6e8443d823e02fa0d8c43d0361305633b87530d5d05460a8930a97eb12cc4714bcb86320c5c91a4bb3832e05525cdcb270b45084623e84b7042123163ab88c490af11f442b4adb95b624e2386c31700924d5219fc33f0e1a09bc5294b85849a2ba25bfc21b0a6d2db635183c1173503f611080fc964f087454c4a8588022a1454548eb87f223aa148c05105212ace24a8ab2962f12d40684699841a20fa13dc05104f50a7e34c8695053e1d2a579c81b10562a44575cb8f0ded2b7602583c3184e2a42555c01706261b0a493c8691d091dd61038e5514e108063ba8200859f0b3c4934a9b863a2c5a26fc35109bd2a3e026808e8153114405443d38c9e173c1dc83d30f8619b447289b726a90be62f982f894630fb45184a398b46058206ac3ff036e03520dac6e3036912b61a884ad06a514de1418537142b08dc08c4a0587ee2b5a4f7c5fd16f126f618b83c7033a1fd2244c37116fd105e20b812c8057122401549a7801e004c7b6498b86e232aa2c1c31719ae160a48bc16518b6313417a824e8c1318244038350907f065c41f8916930f33cc08c4985901a18ca4c1c013201126061ff877e92ff2c9c4224969833a30924b3cb85177d257e3d49329058924ce289851891f7012c65048f99ae217a2294c5290259232e106884490a70c7433b89368a0f1abc359850725511dd658382048af315e43ba484d8376087c56040e3849a038a422c16b001e0562416c06912cd1e6633e8a388d77010c35d4783862a373a3c0c04718b104a618c812884af005412b430b8b720c2a3bfc04715d51df618a8adc8ef700445fa45af809216ba02ac5ab00a91dbe0618e328e4b17cc6f1455d8bea1572385c3131865185e18a86168e03012c67146f7808a2eca07ec4a301f9079e13381e68d9b19d4687466b808e1dba321c04b03090cce00b83328c7717e460a45eb88420d422f0c5611555166e2cd8d468b1b005c4b4455d8cee341a2adc6fb0cea1ab41588d148ab30c5c025935e8a1f05ec38185ea89e311540188d4a89cf1bcc3dc876e857b20b40b04257862624ca108c31915e5072600b8197103620ac432815b030e061412b81c9041a084415e88528873137c16543fb8dbe1b6461484df0b2a1404096438f988a06540cb901286d747348d683f7233d084e1098036861316442c9864285d3012c2c342df898a04b216ec12d0612140c5274213825a140c05580a903d2084a166c2a701710b0e3a98acc85771d5c39641ed83da3832152d10121c60f0c8094293832e40f2075c2a501d5085614982bb042a07c4426884484ff0aec13f40eb91f2157407541b18ab21e6430181b10e950a8e0b4926c84d70fe462a414b82960d8211dc5931a05008e33b85f5004617320f3c1e302fd077e11888ca8147079c338402396da028c15686770e9e1ab413585f503be186c11d82a300464ea40b0402385ba008a151c31b063e1bdc5aa423b8e9e17d433b86ad16da09ac05182ad03be08ec396828b054508ee2fa861b089a16e4135823b054704ec0118160847709ac3be8bca83bf17d43a7867703ce052408c87330e5a1e043c1877d0a66046c2dc86690e15046e47d867081471d3c2fa8d7b0c3a113c2ad831f0636028c54d83e28147077c6bd855b064208ec16f859b0bea1d3c30e84e70cee1ab4227831d06d60c6c5b6826b0c021a2c38782a70e4a0464335866503d607b41c78d470dfa04b407c85490236028c4c3898312fe262c4c0845b09e20a8c16140a385d227bc50289bd134e257c21c80250145046e4d88a1512aa046c4c2423b8bea1d3c33b872d020a2d520efc6770e9e1ab46bd85f50c3a113c2ad831d06420dac5b6826b0476077c16687330e5a163416c86cd0f1e093c332821a859b0a9c1668305022a058211dc44f01c60374287823b0ef62d5211dc26b05b21b342f092a9047619843c7436b8a020b4c5aa86cb06d50b4e2b085890259077e5b686770e9e1ab41358d7b0bea18742ad81df0c760fea0efc1df089e0c7c18d86f683bf00245aa8a5d09ce0a9c169808f0112077c08c463b86420c742718501151e1b2c5aa43fb9af617d43a7861d089e19dc35683fb0c76357c33087011a0e1584096463b9af617d43a7861d089e19dc5b6877f03d619c458381650c761cb23bfc6770e9e1ab46bd85f50c3a113c2ad831d06360e3c72d877e871f142c1c7477f8e9e19dc35688ef0ab61d3c72b80ba87f735ec2fa874f0c3a113c33b86ad16da09ac3bf866b0a7a0fea3bfc5a90efe1b7c38543fb96aa29743c183fa8237015c08d435586320d522adc5f50ab51dfe2d4877e8ef7158429e812c847714f42d48b5514ba1dec11d92a90cd605dc2f64c53862a1004646469b8d3607d2594c48d11fb14e4096487f8d0e22243dc887f262e065c47e4a8d9b660914594444387ee333467242878a5a1244237424b84860134098879b0496110c1438119151a06ec0f480868497047c1408108843f092c11f81188437086c10f81189893088424b80bc939327244ab845124ed3116802819d218530e61ec8cef0a0a2cea512c3d9077a28945ec4c31951606dc70f8824984b0c5c1e38ff4827f193c1ab8609134204fa60dc047036e3282605c831113a0fc2601c67f08e92f6659d833b088e))) (q (ReplayFast.packedGroup 6 0x4784057831300b62f2c0178091099204b418b84cf247e0fb414a840b21be48ec1bbc27d186102be048801906a1027691d876713b9006602d8313062e02445e584cf247e134489d84c9005e129c1a683bb003202741898bcb0cf2020406786e1015e04b424787590d5902be3f889110d8e1d9418b831308a615f491d8acb1b3a490204ec31300b60c5c830801901222f2c268913b099e48fc1dd80e5092e312401191e124820cbc0ca91888033024402d8313062e2f2c268913b099e48fc1dd834d06ae129c91e80191f9a06ac1bc92371bea1b8c3f98aa11402020448380e5117a177c0b38035013a01a403892771395027618b83131796398486f401986260c5c02d80911796134489d84cf247e0eec253801900430c4c18b923d06ae48fc1bb8455246e37d43718aa10102256c483802118e90066189805b062e418400c80911796134489d84cf247e0eec1a6802f094e0e5422e80af013a0e0a1ddc31317960c5c1148231166a47821c1c05b062e0c4c5e5809108ba0d341c180931dae437a1c1c05b062e0c4c92080911796133c91f8949078a22e4068c9610ece48ea057c0af1cd60eec1818bde813b0c5c1899241247e048c52880d111721fc491d89111595016e048802f062e0c6418a838300b60f7c1ee82d3025a15cc26a85910b26165464884c9210210dc945835106e60dd45a592851bea3f8c3718a01143628bc4cb843f141610242a589cb0a3e3cec459895b112602740368404886f2c2c18b8319012200bc02d83dd07be04b4264838309ae455426a831519220dcc1ba8b4b250a3f8c1fe84370d5a1ad433d820723fe08c40f98839262e110642291a8886f0244017805b07ba0f7c09684c9062e0c641c18373250a135418a8c9105a616442c98b55251e0ff421f86e916961a2c78a8f110ae60c4c30c861506124a243b38a07143e283c513854b086e1f74241443f862e0c6450d8a2f0e221d9c51592890c3215f21fecb4d255209bc0b1405b9676128c048833b06de0dcc1ab83fd09720e0c017831706320c5419e84d5192213243e2908123523f8c942928b02d61b8c2ef89f911a6237c735881d00b6256a204c317063206bc092862d25110ff62c88bd8874f0c5c18c90811fc6024c87e43838bee032c1ec8b1f05960ebc1a68cee81230c5c1898319062a0244913925d052f01445124105809e1022048c091020a00bc14b87e3064b164453b4297812217dc19641058bee00bc1ec81050a520ebc2c88929025904161ec85b3167611941fe812f19dd024618b8313062a489404883dd1676031618a8317062612549124091812203941898315062e489401784a7092a2b4c31f8d13167631642a891ef0cf249a41ef9267025e49940968593099a452c11880cf01021fc4371891124be32b445c926281230c4c18a8317244a00bc048849516ea2cea04dc3dd07060cea048c313062a0c5c9128319094e132c2c485910b263244266914b092a0c5418b8dd123de08c418a83171ba247bc18992251a2603d493480bd24ca081c0f9883b0f522b2c55092631172497a040c0cf0f3e1b12017c4ff09fa154427e84e9062e0c4c18c84c1097e1314925923504f6491c062802f0a8a49343c38767141e266408280fb13ca263414b8557090a202404d402f818a0c6418984c1097e131c18b923504f6491c2fb850309fe16a41fe802f01022edc06c816481030c4c18c8317246a01441da90e107da00140488075128a4d3c2308081104a263c4c881811515031618c8313098212fc18b923504f6491c2fb850309fe0c941fe802f21c20244062894b010206dc4e140c5898212fc1898319062e48d42fb84c704f60c9489e802f21c2014427f85030b520ff40488441024e0fb49238ecf1da6131492584fd0a0213a418a80c50e1e157492483a70a4e10fc4588a0b10f21b8c1b3444186260c6418b9235076a00bc8709247036e272221fc54b0a490246189831920c60244049803715290e9e18c8313062e48d401790e1000a10fc22081b70d5223cc03b40c586320c4c9238ecf1da6492c28184fd09d20c5c253924d0f0e1d9c5078a1f12fa152c0628521159622b448587b712de10fc317432586320c4c26084bf098e0c5c91a827b248e44f47678ed3098a492c27e84ff09d218042618415074e43840938545249a1e1c3b389fd141e27c421d8b830649130e70a84c186260c5418c9227098248c4261913910c217dc27e850109fe129c6b38051065a150491982ff1c02477c91782310bd20f1434692290dc62a845178a1b12261c5c4218e648d1b0c4c18a80030bde059c38e91868bd30c4c18a89d913ae1b8c346922913b618642f443fd8bee0ff2648d28d0992499a646c8470ac200ba640c89b190a1fb263ecec525e63392493c889124d1db663f84010ed931e632693ae98b319fc31f47f986ea2c2a368c6d10ff109a605f8269017531162f28d9e8a6b005c67645298a6a14a2619d33117ed1f8e1ed83d502590bd63f1893d0f16191c17a8cf687d704b41f58589075d2cde59b8013001a3e9259bcd25206d09a61348b3686632afc1984c0f981e4112614c19d032e40da5cbc195008620743dc8b9690ef21dc1b985ea83af090c0eb4c13971e2a42012c04b032a0f0c01286f697ff23a412a8b6e90c734545ff8d5e80cb0cd42c68863040e4b5c6098b02804b) (q (ReplayFast.packedGroup 6 0xc5c18a831924ba075c00c9287005e4a3c39c82070d2202bc0e385d1144615a450441c793da15a44f340af862e0c5418c925d03ae136c26a831317960dd49c4833d018215c4506409d862e0c64943928f25161ce4942831317960c5492e830305f6099c3ae89d314561a4450686731446193c9448d7d067900be01080af003202440e38313179602746be802f015b50443ed81eb02c100be18980af00422f2c04e85f901220c2411d8091013a33fc0e38313015e00845e58d7d062e0c64942802f251626d441a8351251a20440de83750dc602b41d3895a84770d34531409d81220c6418b80af00424a240e3928506262f2c00c9287158e3f8c04e84ac838f024418980af00422a245e5412b838e0d42010c0af012200bc25384bf09a21324267812b0812008409641df83be26742e889a083bf175c2e989e88043102c18b831306a235f41bc923f22760eec010412b8d060f746898091097e132409684cf09a202bc18b831322760c4c18b80af247e024401784a7077604ac1bc802180423f32095c0af012200bc00c8351089232dc408812a824f0dbc0938338833726dc4dc85d3133504ae18b8313246e48ec91e923f0e8a48e2057c091005e00642fe827b015e04ac34184c9099e14fc51e823b128104ae04880af03362c7c0ef812d0b2204aa0efc091033613fc27e88d12715075e26a82de833704ac18c802f06264924048827b003202bc2c88407069a04b428084c5249623e418c8313248e49144038745248502be048802f003202bc341819b06260c6483185fd191a438413d924714760c4c18c9245033a19ac412934f036e1dfc1f7924301262eac54a419b8a5e16cc2fe83d7038e0eba057c5fd06221732048c0910812066a048c19b0d0602440178019062e0c4c18a81d7147a02ba0ebc543033506e6188800a83370c5c18a831924ba17f418992270622066c2d385b10b660f5c29784dd0a360ebc586842c83370c5418c831724ba151418a83190626489c18b925d003202440178a3d0cfa066c2c8888b0371066e18a8319062e04ac92e40918b2602440cd842710ce0c5418c83130aa2489a0cdc315062e0a4418980af9a264892048c795062e0c4c18c831524ba489424a8315062e0c646b3925c805f277c017809106320c5c1898bcb062a49742c986770622173438f819b04b6049c057419b96322934365846906e62c2a017c9df06260c6418a802f033609ec5e3922683370c4c5e38bca805f00bc18b83150632497418989ef244d00be189802f0122426c5e5402f80320c5c1898319005e169c2d58591033648d42fe83ea833700bc345870f03ae09cc4b883b913de16442c485730b56006418b8319250e4a240cd8cfb2509066e18b80050632173c327866d144e27fc50c862d031233ac411819b11c2153c30541d7805e16442c4867700320c5c18c87350bfa0d441ba8fe3062e0c64944928715120d44942809d86ae217c8d4402f805e02740578127025a0b4c3974127888a33f2057cb3b04b60dbc19d409d862e0c4c18883191b0648d2017c02f01230c446c1408187ae2dca017c313179609cc33b831706322b1c4978fe32352006418b8319250e0014066819704522cfc8ff81d709c1006601780910032016e028805b0bee014414e83b280b717dc1ed83d505a60bda00cc05b012200bc300831706260c4418a8bcb0992133c91f8019024e02bc91e81df248210140968549010248dc04e892f126e32dc91d87870c261d9c4fe89f112fa10ec1e788d7111a28bc43c86e506cd0206253809100b60c4c18b8bcb09a244ec267923f024e02bc91e86e3077602020efc31308ba2f2a057c0910626016c5e584cf09921344057885300460f842ae40af8626016c5e58127062e0244267923f09a244ec253826f0626016c5e58679062e0244267923f09a244ec25391e1015e123c3ac81de84df2b0c110822901021b84394412780b60c4c18b80911796133c91f84d12276129c1c181270cf2123c3ac81df0d6608848f041278706152400c805b06260c5c0488bcb099e48fc3008311062a049c91b845d248202744978937196e48ec3c386130ece27f44f8843b09f20f3c6518366813b016c18b8313248248f400c80911796133c91f84d12276132434391e104620f142798cb505e609bc3c58d4901390f16189805b062e02445e584d12276133c91f868723c208c423392410032129c6bb923b0f0e1d9c6568a2f141e244c3488bee824f0c4c18b805b247a0e0c2a4801901222f2c267923f09a244ec0178319094e173c371870513d613e421b83c50bd6437c21f868708ce11ac8f08a0b143608c43f98485024e1fec450443f86260c5c02d8019012217ac86f8bcb099e48fc37189eb09f20e0c2a484d122763b1c7658601094e0c1c1dd89f90fe610ec0938ca5079d10de1c1805b06262f2c204c68307bb14ac6ba43838032016c189831701222f2c267923f09a244ec264802f094e04b41c1923d07ba48dc38286e313d60d4414a844908960eec86f8a2112b61fcc4ec85d500d6268c0ae89ca880b0c5c02d831301222f2c267801907ba48dc26483c50be6198a1e2c05b062e0c4c920923d01222f2c267923f005e48ec3c3876707890f763348cb6878b173c3718705145d0e0e189805b1796125c189805b179603940118c49015f016c18b83132482) (ReplayFast.packedGroup 6 0x10849448313179611141dc837106ea0dcc14a8fe3250a0f7c2b792870cda4204327898902e2193c1ab813f0c1e1f9402b895883cf0c4c1238e6117960c5c18c831524ba33ec1498363053a091c18b8319250a0c4c5e5831524ba02042278d7d03cd0a761238e6106320c5c18a81a124b90a4e123831706320c4c5e5831524ba33ec149844d01020682149c313048e2f2c18b8319062a497467d834f09be0202137c5610ace11ba0ebc24703ae09a600c83e483af0c5c1898247062a0684912419b8c5a18ac513406d92c601b44bb415d88a22ed2097c49508dd0376249867908d902be28680dc815b057451140818256083c27f83b90032001418c8315000602b405780810b2a04bc83980e70336239447387d70f7235920cdc31506320064936926b0b261f0c2b5926e825f02bc09583d7025e18fc2e388b4815f04ac27f80ad07260c5c18c831524ba316418a8317066e083c18c925d005e00641818b25142e0a72056c12b066e13fc680834d015a13242688269025902b609583371a0213fc1ab80e5005e006418b8319015a13540eb80810ada3f8c942928f250e05c44d280af0e724a2a0b8c16b235102b609584ff005e006418c80ad010209ec2c98171211a4ab495292ab254e06743b381a7137d05c60b88019063202b413d866d01ca039c0d3819a82e304ac27f80e52552058a056c12b069a0cdc0178019062e0c641f38171250a4a3c943928d0ada02b40f382f50b8e09bc67c881084df0c5c18c8b1904de4a2a095c551092a04ac2a8856700320f9c14984fd025a0c5418c801924da41cc0ce926b0b260014001856b034e0f4c9374293873e33ec14940c5818a4972149c5510ace13f40968593059600bc00c8319062a125493a926d20e606740d389b3137e1c4438b89bb13520aac3b0415d9466189c50140e781ce423c0ca91b881cf067414940e5848e0072068c0d1033a417a068c315062648cc0688167000a000c24c918681a30c4c18a8319244e09cc13e853123bd0276513862b140d007604e8e610039029e24a8d00803b02740b38019062e0c4c253801d10c248e483084d1099e44ec91f80a701ca0eec067815d0fd1029e0538a61013a007443084c9097e029c0968313062e133c91f84d12276418400c83e521be00bc92080d1069a0eec169876901ce00dc7e640e78a920c5c1898ec71d960c640498943129a252c073843b10b612449eb848512a10b4e00e8313062e027443084cf247e418400c923902ce129c363890702bb4c5c4f1918881a3029c00e8313062e027443084cf247e418486f802f2482006491c815d0f0e48ec6b480d10ece289c049864f1f9a06ac91b415d803a029c1698019005e007404e88610992133c189831709a244ec16f8765247e437c62283bb0c922edc0ae8993105a275216fc86106260c5c91f8351188a0eec41a893d02ba2772053c01d06260c5c04e8861099e48fc268913b20c200641f290df005e490491c8ec71d9610c416f8fcd014e024c4a1894d01ce0f3406886250816253c17b87690b0a2584528894485ef0c5c18a840281a30c4c18b923f005e49043c380d085bf21841bc82d308962f4a169c35110c1007604e8495013a007426484d1097e34042a88373102e0dbc0968b3b04d315bc13441c78cf233e42b68368803b0b4c04e8167005e006418b831524ce0b7c17b8e3524be0c0c00e9265038e0d5c019829d11b60c34476401d8cf20072181c317062a0064930802f24d21cdc39c92650cf233e217bc2df062e0c5483890ed003249840179269013a3f5c053809305ee257439c8aff24c90bde04e802f00322bfc516875a853b0c5c18a926524ce0e246fa829c85bf125404e42d398b2027214ec25324bd071e18a831724be499c00c92610626489401792691022071c932426f8e72094e3718a2a84770c4c5e58317062a0c64544925c813b0c5c18c831317960c5492e809d19f60c4c5e58317062a0c6492e8a83013b0c4c5e5825309460c5c18c9285013a006418a925d047631140f3825306262f2c1b7834d09fe00bc188826f025a0c241fe8ae7061e2c62137c3131796169c59d856d05ea2c64526880083cf0c6418b928d00324a1c01781e7251d094e18b831906262f2c04e928d250a0064943802f251e4a2c40887390dc628ac3ad8569145908ee18c8317013a4a34942831317960064943802f251e08ec9458811038f1ce43718a2b0eb615a40e3423b86262c2c5e541e7a5121e1c3278767144d02761898bcb062e0c5418c925d013a1fe418b8319013a4a141898bcb02ce3f8c585831317960c5c18c831524ba13541ab836f04b6075c59d80af8cea15b435686b30dc2081c2ef88df103a110204ec019005e0c5c18a831924ba13542628b93013a4a1c947928b0e724a140f392890c12193c5108a230eb61d742d982b1015e27420f3c019062e0c5418c925d06262f2c6be80ad062e0c5418c925d06262f2c6be81d7098a2e4c00c9287005e4a3c945873903ce2884515856d0eba27e415a86071371079e18b8315063249741898bcb1afa075c00c802f09aa13145c9809d250e4a3c9458739250a3c5478886ed015e08ec1a68375067a152451683130632288c5068a0313a619540f389bb090a181c9eb89fb10b6094c2bb8a1c84770c5c18a831924ba0c4c5e58d7d0255071e2b68338815f)))) (q (q (ReplayFast.packedGroup 6 0x74001879d07dd01d6123831706320c5403a925c80e3091c11d406d82fe0bcc8e2406b88a633ba00ec0a90039013e2fb861e803b01ac0368057062e0c6418a925d003a013c0388198803b01ac18a831901220072038c06b062e0c6418a925d009e04ac038806d020a0e44936801d0c4a06bc02b85fd075a0594047858f05ae1e340cd80ad13fe180c4fa412b80d60c5418c831724ba01b400e8057036e43bc027812a820b01ac18b8319062a4974036801d00ae06dc877804f020a04ae1d8841917b10416035831706320c5492e801d035e04140db90ef009e04ac2fe926d00e218941d68803011e0bc415a858f0f1a066c8cd8197135904ae035831506320c5c92e806d003a015c0db90ef009e0662082c06b062e0c6418a925d00da00740db90ef009e2892035c1af00d60582062c96b1b321044203834d0189034618b8319250a193c943406b848e01aa04ec41f013901ae07281a100d6107c036809d80ae2f62035c1af02ca03941a981a114f201b41b8806b003a189418b8319013901ae00e862500d21b9c2788859027a0344314896100d62662068c07112b201ac4ca40a9810201b204ec93f025e43f2048c1b721dd01c60d78161003a189403680570f6a0cea036c01d0c4a06bc0368071012202a4027816102ca07ac114809d0bee356c5af8457011502760f587b506260c5418c922700ae0c4408286710bc61734343867923be1a34917409180e2007431281af02c203943da835280e301b400e805700e218a431689ff012210540688541065a4b441684091803a01c403681af06260c6418a9227012248cc3b392310cfe05840728ab880e301b402b831306320c5404e85c700e2171c0368057108e0cb4068409d835e0274054816101ca213c068c01d06260c640db90e0815300741898315036e437204ec06d00ae0c4c18c8315009e027442383b50a82489a04ec0a900da007431281af06260c6418a85f70bfa0274913922b02c2059407280d105b21e22068c5fd0bee007402b819b13fa289c50386070c060eb44df8a3315de11b204ec01d0c4a10546bf8787013902a603681af025617dc2fe80d1015235fa068c1af06260c5491580d102c104ae036805706260c6418a884700e101b60d780a9035e05841898317063248d418a9225028e47844278317062606bc0b2822902ce0c6491a80030cf248f438e9188803b06bc18b831306220c6418a806d0256489491a923b02c2059400e822903420d4c20e814723c2057441d88c7197206cc368817083670c5c1898315244a0c64427923482e3059c18b8313063248d42e3867f0cf2191491f923d0c9a17947a0923682bb0c4c18b8319246a2efc14941478d0e213a0a2c19d20c104ae0368313063204ac923854100da04ac18980570632491c0d7816101ca28d48f4814504fa327c92c414586260c64923816101ca28d48f481650452059c0fb8839262e46441898a9120d104ae02b831306320c5413d85fb00e30cb4913406d80da01c4095805716760a5c2518057193e0c6418a8145092a49c20a2c495028a0c6418a926d23e249d434c919a828b06bc18c8315092a12849369271028a49d43ad87390942126c24a85fb00ae051c19d8381082e29fa0a3c1470d022e346038245093e039436d414786320c54935927124e61c14129414586224e12095c06d02550246048877682570c5402b8319260249ba062c33d067101c60368071062e0c5418c80c480db0204095831706320514944805700d9051609581b3034104ae0d780a981ca0582040c49500e101d600e835280e3015c59d406d834210745ec4057848e0c5c18c831500da497402b81d70102330a02bc081062e091c18c806d062a49740eb8d99062e091c18c806d1fc64a14040831524ba015c05483a700e2059c03a864d1c9a000c2ee87cf005101c61238317063201b4038407580ae02a4040806d048e0e9c4a981d702560cdc4a884eb06ae256418b831921023f8c94290fd1e2a3c4418a925d07720c4c002800302ce00a42d287cb0f9a074c3ea84b111ba018c2ef8557054206841f6814500ea01dc4ab857b058e148445b88b1166622943778482825701b412383170632020418a835324b90206123831706320c54036925d03ae015c0728081089e11444f98099250a3f8c063c3a700e305c44a3406d80da075c03880af018d040e1a980af84de113419b837111fa11ba038c06d03ae01c4093808183ae02041b9812a80db075c1238317062a01b45929265015e006401780e524c249a439c810323de1a1c6e88307066e1d6c09589ed134a113c51185d51c8e497a081c247062a0c5c057802f24d2006493081d700da2c949328247062e0c5434c9198815f075c036812e80e312540eb406d83ae01c4036867f16a101c60eb820f08ca1542036c247062e0c54933806d020606e2036c317048e0c540eb8dd924ca14e402b82e721da02bc0638147070a142c1c3850d24be01b43718070815f0c5c12383152296075c29c8d6d015e051a063cd6d03ad01c60638a1280db015c4bb896300da01c44a1815d12d9075e123831706260c6491a826903ce075a149cd79248109a6123826883cf111413783e2827f0d4c91240579cc2015a063c0c7132d015e18b82470632015c18a925d06262f2c0f3844502560d4a02bc247062e0c640f3831524ba) (q (ReplayFast.packedGroup 6 0x102e23e840a8863065c19c442f801e0c5a111c51d044509e61fb8278885b232c40e825088434b6c1a743a5874a220c1c1441f832e02c60588250883b0c6c17589710946156c5c08d5e8833003c69c441787ee315220ac51d103d10463dc825088171ef49948380880f001c4934405800e21a2201c1970711000e0018bfe83a3000c0e843fd80064bb21f5c003192900ae001802a82a3000c0a843e780064b8a0dac00303690f86001897e87bf000c66c43dd800629b21edc00316dd0f5e00184e687ab000c47443d380064b621e8c0030d750f3e0018820879b000c5d743c98006347a1e2c00319510eee0018780876b000c96f43b38006325a1d8c00318750ebe00186c2875b000c21743a780063fd21cfc00312450e760018cd68713000c5f4438780061e9a1c2c0030f450e0e00187aa8703000c3d7436f80062b3a1b3c00325a50d8e00185c4869f000c9b2434d80064d52003c003000d0cf600187f48673000c514433780064c220e4c6a310620722196c19706250c66001847d14bd0c5e00187b2862b0f040e48831110e1a8c32e859d25fa11fc24084350aee148a189c3c1002e218c23b8b6d0b1a1cdc103890086230d5c585430f8e32319453a430d863624da0ccc003114503760cc80dc86130c6c9ce43079a7a31fa181c53b0ca50a66001829885ef19ec49b429989660a6217ac00326290b9e0258c7285a7144c16942e5895e1e4a16fc3c316ee3a0411a4065832e012c1e0801700c90b661038b8680cb21fc03283a308ee144c6e8412f87da04ba169c4a71469072602581c885a3128c01142cb88ee008a06fcc43049a037c0b38b6684b71bec33a8cc302362c0417684d502ee0a7412d855a858f0d5c25641e18966320208dccfb198616441b9816113e617bc0f08e2d0c7a112408d825b07be0ce2150c28916fd0a7610f811917c2059214bc1610cea2af437d892f03c218dc554429580061bcc5678c19103a22f423b8c5f09dd0a4e0be837f1a9109be4398269896624e2129cd4917ca1f02128c0030de508ee259835f0cb231aa107cc851671079e2b683e283bf0d6c42b41d78006348a0e9c241142905160a2800a838f08340d941b981de293a0d9c0030bb5066e0018ada81bb03741b484890bc206820ccc4cf099212fc24981c7024e04b205ac00301690626343817189a20f24378415d828a4fba0a5c67f155905160018da0827f33941fb892c827b09345eb412f9aee22e437089208257000c2598b6e820b04b43648b8881cb0f2c00a8da481a3000c98d40c787720d5c4b940ada43a45b45ce92c0813b15645f885e6813305dc08c409186b61fb2040c3f70d1d01d62de811080e3012c5e44057832a0cba017c197032a4152010c20714ad00762cb86d080332d542cb855c800b012c0c440038626091c03883170006001400c81452471001602b8313062e01c4123800523c20c540a39224800b0c4c1238071062e0c549128057003a00140108b31031208a44128829101a4c1c0b180e5034229e41a983ed005e48ec31a876500ea23fc91f40758626091c038831700ae02043b3913b24820e740a5402f862e0c4c123831500e2489400e800500422cc4114816301ca06841f6818910524c1c02b87a521be06cc33f82e5247e048c040934d22750086189824700e20c5c02b827d248200846bc4003800a00740c28829260e0c4c18b8071048e00bc91c801900ea08a40018bc5231101d618b8313048e0c54038922500ae05740a391e0805f001400e8185105224949838825101a0c5c189824700e201d4017809122760c5c189824700e2026491f8057062a489453c81a1013a0644350847108de49048f086790a2609f4600923c813b0fb418b8313048e0c54038922500ae0074282814b2482212c91d84910d91026602b83170626091c18a8071244a09441e8836315b229e41be858b0b31024618b8313048e01c4040923f00ae19fc18b8313048e0c540388aad2449020618b8313048e0c54038922500ae051c1dd815d23c100be002801d030a20a49838823262e20943d483170626091c18a8071244a015c00184a7005e039426784d1248248fc89d83bb177e2b2c8f0923b02c2058c3438237048206f408c8a99040e056c8c440758c02001400e818510464c5c41283170626091c18a8071244a015c001918902ae059c03a84a7099e48fc04084d1227502063d483170626091c18a8071244a0d440b083bb1c5a1b1437081df0be248da03ac3170626091c18a813f00e3020402bc317048e0c6403891a900ea091c18b831906262f2c18a925d00ae02444b583751b320ce42c8844b06790246123831706324a147f18091032a4202048c01d000a30cc0c24075848e0c5c18c8091062a497403a801906262f2c04e81a080eb091c18b8319012201c4942928706262f2c18a925d003a00148d48197030a208c43b931725122fdc03a80991fc50246123831706320c4c5e5831524ba015c87e809101323f8c0569287018e333c94240c7848e0c5c18c801d015246a2056c317048e0c641898bcb062a497404880991fc6006466180c7250902a65d6933116b101d6123831706320c5492e831317960394661928500ea0d5c0b3801d250e03445f988d9034225bc6784091848e0c5c18c831524ba0c4c5e580e51b323f8c03a835702ce43f40d083ed074e) (ReplayFast.packedGroup 6 0x4c00b902081bb053c69c839702060e540e6917f230a460c1b483ff01ba45ec1d69181035e182a0e6cd390206053c1ca800f0002029c0e68fc48207053c69c8377014e0e5c1309301020612fc264812d07d233f20e6c3ff039a4c021bbc377089212368cb801520911126000856b046209f459881b71b1a46421bbc017002641bc00b801320d241b41ff8376885741240068fb6829f049c69c814f072b0e542ea9172872b005c149c0152069053e69c831d072a053c33c8937085608c4149442b800210ac8cb918f04fa30a459f442b80260004833906f032e4b220a7cd39029e0a4e8ca801320d9053e69c8231029e02d48cb414f80260004223906f052609f4215814f167d10ae215918d0006464a215c01317a2000c83543959a72005c00a80010563127c82441db8cc2233a06ec49301b9062611b824108ca04641588a70828f065c4c0413b828e1a1c10084c90312052c0ed85e906a210ac1f48859089204ea0edc1470d0e080412084c9097e076c1a8848d0729076e21583e910b211240ed4497823206f451c420384061dd410242bf892e0afc25f868715860884696460f86ae0322305c16502c208a40b3800286fb448c5cb902a86a7449c5cb902e824f2b1c0934287850e06841a9837d0d91049e24a930104c2424c09386c10205182610681d080df1b4c1e3814300de1afa303d0c902d2430a302c70d0601180e1f687d28be308c4552452d8a5a06dc2538b630b5d14de1a68301832e206c4158157171e1c020bbcd9d02ed09862d883008133098404c4465851214da223cabf166d10e62328438812b111c04a45eb84862b22179c2f30f09020e2fa808287af011c1eb45e780222472057c4d1015e0d4a296c3ff0a5a1c8c61841db8bce25e40e281db1771179e0b08c4b05fa078c5dc43958bca0e542d985eb02c2312c0f182fd0bcd17ae1ca85b312f207140ed85e78ebe2a5a296cacb0df22f3209dc2410bca179c10188af0c460edc09d8160891b051c25f868719fa2ca4296848c8bd3051c26484bf0d0e0de451b812c8bcf08dc14082170ebe188c0f181db02c117962ff892e8b5306bc983896687eb46446189194815f134405793008267134453c842b0b5204cc1fa8804860304841804493998633ec24984c9024e10aa2f0c3ff036e0eb227dc4fb17ae23dc3b5423395ba08cc5754293852613121b4ccc319f613241f4842b08920da446745df9f56003481e45858d0a1612052c0a5010d17761e1865a8bb727dc63293108baf00fc9c545d58026412a2e9c31d045d17461d48a908b9f18cc1dc818b18f110ee00b843a868f1d3c6e2431186220d1a2e3c3b31ee51716009801720bd16f61f58f74887710ec0ad45ab840e2d5a2d3c04d0a7a04dc0854021832a01141e180208a6320ac40d85308aeb094440e85748b4b19dc4974599a28205a48a34597896612d48a345758f7214c2292c4b50f2d13b600b801320c5117e31f926e8877206c115c831113a08ac199845f266615d42a684ed087614922a9c013002e412a0e4c47d03910cd69788334884310845fa44a987ee161a0c8c495032110ce1e18bb087eb134470342b9a622161c1a789f708660fd496d8553111e0d2425482b88b2b0fe435c4593a56e05a495d452f8d0a14ba2c7cab106c5047621d811c8b1b14ec8804101809604022c2ce53040515f633e8308804300841c240a38b56028a2bdc02324c915de33e8cae8ae712d4302429780860a5a2b8c051271515be85c8015200915b68c78015208115ae8ca8015208d159e85d827b2189155e63f889d10e612cc5b2454f801a411a2a4c00d062d15163428308877b0f6453e83bd0a260fb461b43a9869a206a107c20f1ac1008601083b4818b0ea406243cd841a0f3229fc20d076914ee0cb881306dd14e610683b28a63004c0ca818702b609cc10389048a5f1d3c0118b6b25c914ae13983d285b30b640ad43a586be291a14dc3f700960e92014c36310e60dbc45e93170536003c0b5835f16b200a452383fd1d56307a0c8c127032114a624b80228a4f0d34415452389661202290c273079d147e1fb83a4871306541c4451b809210ba286c4bb0f2d142e13e8150860f12d4183450189462c2c59d8357077221b224fc27d093d13e623b8a9e89e3012c21a44cf84fa133a275c20d08ee0742274cd5118fd139e25b8652853b012c53241718d0605c214bc013062d05de33e82970df605dc60a829c89c311dc2ad44df9112372226dc1bb1a39135e2598ae289ab012404e44cf801e0662266c20d001e0e745cc44cb8a3a15fa263c3ff083513160be876b06fe06ac71685ec898714741aa44c18786369225ccb9704a1054612883170f7205440c344a1869a210224fc0b509373ce41e944999b761ee423f449184fa0662247c3f90efa161c2538513180512260db83d28333012c0cc448597ae39dc3b543a5915635ac1d24483841a075a240c42119c911fe47d8f39016911c612887b9069e20340db8a8b0afe0ffc596446f87ee3562236c3af04a111ae114833688d3012c63844678092332a230c04b1b71115e1ad88ba88ab21cc56b4453835e0f4a228c27302b2081c0ff444d863a2732222c17d1b2906662228229033111160b281af079d110602583c3032a08cc0c382d9184d10fe5b4834e886f108450242598a3a096221ac3f70835))) (q (ReplayFast.packedGroup 6 0x21246214591852e3dea23fc2f90ad20e5c0f78033062e11fc00982610afa160e7bd8ff31ef10dce003889f11120dcc6618cfb094e0fb45a2456985f22a242dc85690b22146c17c83cb19ce160c88a45b985f215a42c8800f0906146c673800f2226443c6ce816b0a7644422c8c569072e07bc01987471efd160e2eb82588ad30be42eb85830ad111fe1b392d70e8e0e5c0f7803308fe3e022b4c04b062e0be41e580010ad20964009839703de00cc7c0456987960d3c544801300020e5c0f7803302d23ddc7bc82d10bb612b47be83570c12116c06445658a3a1352264d009079b06541e644af809a2c4426442f99a720e5c0f78033088d049e330812705f112ae2a3856502110f2e01383cb00960e5c0f780331f5640f40068b228833296c0b043cb88320f2a252cce7201d0fa6025873b07fe06dc6d48a8a87970e5c0f780330796009c2de43cb804e004c7ba4067832a010c0098b9718e20f2c47387d700ce18421d1c2a5074645dc1eec297209d0e8e56385d3054a0e8c249903518d2401a0e5c3c303950e8e8b9874720950a965638033054a462409c8c5d0ba642f2152c2a5063a08bc25c801718ba4032152c13907d6418212ac34d18e103ae6058c4080cf03ac033421384a214ec3dc8167191d073625c908083170dd40138d9903160d42019cac7006506c628e8dc8835717d48c7418b8b222b54092c5b9042504161ff836707ae14244b785ce81cb06541eb40b1832a061a053c27d016100ce32e80a70066062c025831d045e03941f4831d045e012c6609049200a147413e857f208633540828121107a4b5c441936d11f60e8c6ac871b035e19bc1f68765024a4102072c31d161a023407290410ada13020c5c0170466062c2e9804b0a160f7c80d418b802e22a4025831d011a05cc49d870d045e0a92019c033009606ac0d891c9207e0f0c0e682550316472a12ac1691b3a470a0e6cd11238d06c602581b109260ac20d8c4930e1e012c6ef90470c6e1024068904104ea0d8c1a788d51b3a231c607904515ee226c2e186e3095e12ac193869503621762019c017004e075c1b182070b8611dc05e80f101de03cc56a8033039a05820c5c51d07860f7412a8060814f1974053818b0096330418e9037045e42e425291970a3a09f4248857f0e9a15b48c88cd515ca04148c981210d2620f4442882926da180c6ac44a5961a02348c88ff3231d062e331818b17a20fac832418b8096330418e818b161a335425281050a3a09f4090883d25ae220c9b688fb030e356438d81af185206541f68765024a419a0c5c31d0096062c046849f094b0a5c837418b863a08bc0c590e520120e3c61290e28317062c14b906883173fcc3a39066813b147404e40a78cba06ac9f780a7231a465402580270c6a0d9c24f918f25ae465c2fa8d9d2326182c09481af2232190c52280f7031612942b48688814f18cc053874720c918ce3a3906c814f029c9f7804b0e8e127c319906f20ce367483584eb01ed029e053829720d9029e0258747093e4084319906f096e419c6ce80a68cdb120c87345af8a3a16ba331cb5d17ae1b3c222465d804e197429a8663098240f2331c6630cb919a623b80f68cc708cc01385350ba611b480744c1808a130232ec0272316009c3a390628cb714cc28c40e58096039432cd0051fe6410a32ac3af0e1a0e14444882b0fa201ba31ec3df00bf0ffc1eb805f0a1118de8238169056118d68ca849f02d2465a319d06d02d2140e285906e8427140c2d882128c5f30440fa41b999e606e2316c483251518ae5798629910e1b4a313c0150f7d187e29a83168357009c5ae837f0356361c5eb817d0ed6035c73e44c5863a4e742624619a0523da480e8b5920551856690838087933fbc1e48fe887bb00541ee4613a06e01148c445e9802a1ffa09dc0430275179691d849124b115be2678ff88a5702d492c44d1a2c244ac37b90328993093c09a8110897f010c611449b8096010c844449380960fa2229c1af0a55009e7308026889309cc204c49b066d0fa600a84c087bb0f0c6868dc8875b1d9c3ec41e7a7d24e1a093c1e70c3902be55f8316804f009c057812686f30ff4827432f832a422a17fc54100a20bfa178c4530c150afe023849e850f127c8da40f58a8203d20c8c3d1209505c625c901a829709443dc8c1a827706545e28229065d009e123831d001600fc0138317027332748308013231101b60ee806d02c5009e01386871a7204e4000930126de0ee47494139804e1a1c69c84470272213c25f84c9146e041209cc0271a72111c09c814b0d0e0e5c6a782bf0276179209cc5a1004d03669278017239500e68a38017225100de8c880111f61009e013819106d2009c2048683109e05c425f84c9025a0de41a8844b006e00e4461817501b2359c2a181490166043206cc13901b20bc4164413384e60cda053d06b07ba4192013c14b075a029c26881a109a22d740138397050e04ca1d6c0a7015e0da62238d3881bb037400b80111f4503768b9800f1f71029e1b480a701ba34e41cac56f002e260a1b4c0dd06d10dde1bb8f83002e3e1a1bbc00f002242e21b4cd3904c3098400780131ecd09867c1800d20090736760816281bb34e406e81cd222e005c007912d014e3e4a0e6c1cd029e44aa0e6c017001e053c7d080a72291053e000849e8207) (q (ReplayFast.packedGroup 6 0x35e42538a85088631f4672813f05820efc06c411785c6117486140df8e1e012c1fb8459217206dc2a18361094e2a142218c7d19ca04fc160854d01b321bc08b8c62803f00dc5bd801b006e109c1fb8101003e0eb406f8d3909621ec406c90c118a6472206fc4d30fee310c07182db01bd03560a591ca803f45cc8cb90b904fa0fd400f80d4875b2dec1fb848922e6465c85c827d0c720fd2169c04b07ee22ac1698558869712ec1a5438ba07606bc0a191ac868f37443dd8a34864b1504239847509fa0c9427243059b7221047328231097609cc595861481430d6c050426588aa0c5a080ce61006f00dc077c01b2322322c8214037803600dc8c58535190e40f201bc0ef003600dc13281010432105c26b912882030994080803f271e0672132d119096a091c8c48d5719ca465c43886852652243c14687c7045208648ca816903560b12080c3170652091c88e403781de006c01b826502010b563d8912084cb2d2400a84172039040620b9118806f00dc077801b0202091c88e84b5168e2cbc8d591b117ae05f43b5826505da23d455e8357060a1384568426597ae1dac16a911d22ee46cc12783ad048a143c8da838b23a619dc1a3424597ae09940be85ee824b0f0c81e40ef81de40f4021801b0c3e462a077c037048a090c10c834101de092c57480db0daa1bac4338124848b09140e28036848b006c01b842707ee091402584130962135c86491c902822fe2258c0ef17ae05f43b582491cbe00d2209c0ef0b82129c6798e7314aa2cbc20981192302047c11280b8848b012c12291950f22465c0b4918f0fce11dc01181b88437086c4784455808e010c8024427884e12c422a4413826203bc06d8229049208f47398413023e046225ecb7d230512c600a824720750716077824d0fee310c0ba8a5501b604c40e24455848e06745fc442780360406123918881bf25e42d140378036109c8dd80370202006c21391bb01be464401b91251f620d6c45380432085037e21391af084e006c01b8fb1237646441ad80df008e4ba486240df870e12f43e484a70966037c8ea44278036115421384b10096179c7d58f91096a2b8a258c04b07ee462c88c84471229109e22a84270913012c057442780361154213804b02620fdc24484471155122625380e30489115600d8247231246a47d4801106b6176485e8455223a067445344558036091c8c491a908aa3ea41ad80110911115609884548913067425e4455894e12cc07191b2875b09f41d64427a06e3e9485c8043080206dc280436b826230344644245a31612cc8ca420588aa31fa00fc513003d006e00d8247235e339c2c790c4818f1524821401f89a6300a00dc01f0096031c00d401f8036007c1238ad322ed006e1b5801f00360914102917887df090c10c80ef0bd62ba436a8426840b339c85f81b7009608648df820507ee2e7425891c100f20d2c09184a7123509161f7831b0016013412285230432149a1f7c31b00160d0402682450432090c18580db0dd62ba2122d0350c7a42da00dc36b003e006c8bc83ef223e10dc10c91be840b012c18d822f217e153c3408245040a09cc244454fa23e10dc8df43ef9f56092c81e83f707de42fa27cc54f1f69006e1b5801f0bae13e418d822f0a46006c3408aa3048a08141398417215a44ac28e80d48037012c1fb91291f6a432400d891489f3007c2eb824b04320fdc27c8fb52192411c1f7c1b70962024c1f745d79f460fdc67390b7036e12c41f7809320690dae00f8247235245dc10c836a80a7003481d401b880206dc00d8c35270201da00fc01f00a6012c063c4951676031c2a84053848e007c73090bd00a640ea280c00d01261b741c3401f803e091c8d4858f0a0112c6258934f10de2204590450199ce42fa00fc01f063614042eb808d09f20d8c1178ab12191175e280804b07ee106c18d8363156208bc8654501803e091c18d8501011a0daa280c31b236a052c321419d808640ea00fc247003e46a448c91b8803f0674123831b003e08bc82080532185007e18d801f02d22ad413c81af0bae1fdc67384172159007e280834f269e31fc7d48ce7217a100402381b71b721db400f80768baf08bc8644527882e44a2280c07b063646ac327836712de175c321436b83c246ca0cec2470bfe06748d48499238106760ce807b0a0209f41b5865d082218ca280d1b523a2472c4b4904889f3012c23cc4b309f22df20cec19d237247047d5827d0a4e40f20cec5010c6e06741b5c341235a0dac6988d571aa606bc31a419d84fa19740ce85270c2211e47d4465d89e240ea31bd1b523a209e40d784170a4644ac3fb91dc8a030c6c175831b0a0246a48dc8ab5045e42fa280c6370636197428091b28cbb09f42598d53150a190e11790bc8c6f46d4280c3f700961402293c0430c66003429345cf89660f642e74635a2461fdc8e745a98b520e02319c0431931014e1b187df008610040db83d71b72014c1f74611a08a476c7d98043033a09f430b8c6e814f010c0ce80a68c070f644b845d98802011c68b45d788021aa22e7ccef16760d5c23b8afd0691170e0288363113a12d462a8a3108c516f679d87408b7310043d8919718a64652050c0a106c511fe1af84bc80670be42eb842f072e07bc019856905f2262c2dc831d045e11fc66a8d7d14d116e60f393e9049a) (ReplayFast.packedGroup 6 0x8a40b3807d09b6022c1f680890b4a136428f83670cea220c14a83651fae3f840d88f70811315cc221834f06de4b6c98b8c3d15223da203ec16102ce05941148c512716111c6268119023e043c13982a7055607dc4808839262e01f42d284ef041a106201ac04d04e2002c085862525d200d40d5847f035e3aa473985c90a2617ac9c582450076022409b85470b6615842b1855f0ce2186c35b820703ae000400b8139095212c2044c04d1d5239cc166808880774fa445f8179007603c42828a52859b093c08c8163023e00b41668108848b2f5c114824f048a22fc1ab80f108ee4ccc44c8895113e220c9778843066607dc222846f121106ae21281aa84e300d4974810b0bd601349c5844700aa151c2d881210abe079c0608217840e075a02ac58b00a904d60b28bdb05ae071201ad2e9021617ac02681350016172c7398035042e06fc03a807f064e0bec08f824f021e09cc58382cf05ea02fc05c847704e21abc0fa89f724ca147494143278b460c9a0fac04d001639cc10b81bf00ea048c0d780350b960d9c1a7836301a24b5c3f5889d260e0cc411481631776168c08f810f04e62c1c16781f5017e02e423b827116fa202c357873e842f059462d8217095d00d60268bd702fa1dac0df8075049e01fc9f48034826b01349c584470bd6042c9748135122e14b40d7812308d6111c1f38367069e075c0f892d70fd60cc658b80b509a104d626d804d2716111c2968123026a2f6c0d7854d0b4a143c28f85b906aa08c419845b9a2963e5c01290228a1f499c83e80251fbd0cc61b3836f066e25bc9778273021e047c08c817b0a1e1c0c32685ef0c620d5c38b83311b2e49a22d2d2252466133c7e5454d97b606bc9c5844709060d9c1a7825103ae4b5c3f583e704e607c4087811f023216e40bd87030a9a17bc21383570b4a13422dccb1706a6110a1f3c3e7066d15361a792db06ce25bc139810f023e04640bd850f0e0619342f7854d0c620d5c1fb8717185e45821f3c4470b720f9c2d7452d809a01d40df81c48873156c21c86cc891f120c4fb836304a2075c23b889d040e118c25384b50a5a19d4247452d8dbe1b5c10f88ef023e030228fc48304a248bc5cb907a89b341d409d92788267047c099810e88d714b4068851f096e08c4690435586aa094489c8b9720451066941813b20f5071602684188217189409892e909b2042c0e285fc82174ba4098810b01b30aa406c8e0682174ba4098804d101e1e6c20c81bb0232047c084810b04e611aa26cc1310c4a013426d8d3f101e046408f8109021609cc23581c501c6136408bc5470b66109408b446b81b211ac46445fd8fee310c3cd81bb02fd17ae312801b234e4ba424c91988ab735cc26d82ed0ab604622f3c7471ed917667c9901f0a4e44ca09fc1c30ed604fa2ebd155246a4a3463d9284874b459c8b183a51f350aa6098804d1622042c1548bcf051d17061af8fcc8b7b010c1ce40a5837602921f3c22902c6059c02583cf03e20f9a2dcc23109360f3a2d7c3d12049169613e8bbf166220ec627849a808b011488e413f8386316c5f187a5009a162473985a508fe093c10b842305ae04fa2d2c04d026206a404380d9005a17022c4cbe303860134626891703d23082058c0430161153e6118c708a9b26141a7452da29a408c7cb852782d60ff228fc3eb20f90e2602183888a03048c58b44fb87d64292279c3eb20591396834813b24b1138690d8fc5242a13760b5853a89a70fac82b44b1a46620fc91544aba3c62e5c828438d8ed606fc5eb817d071a09142f786ff049d123e1a991448117058462681e9011512261ac835b1fc911fe60e8a8e88eb48dc89d90611f9a12d4021847e888b49048308d4523c1110e8a480b52259109e25a8d80835304440d4810a87eb05a48df419d809606721dfd11d225205a489143ad892640f21b0c1b70b5d0d2e121806d17490d268d28169233d0d162228b5d1b0a13cc5eb40c586ea0d4406293ee864f00d49f4811885b706dc00d8ff3020a467a169c3af113e222443482d322ee1eb481a42d38bfa16941f89180858311b485b42bd857a07ac417429b879646a20d5c58b0a8d04fe25584ae822f16f44134045a2423e4480e80450f05040662a912881df09cc23540df8082140206cc5890a8e16c426e401b803603ba06ac875111221a41a240378022007e1ad834f25b60d247388b12803700dc06a85a1006e109c06a801b0202036406f801f053600540db854306c2129c54281d9027e09cc1e0876514de410200fc01b006e109c080801f01aa036406f8117157e13ec0d580150a860d8425381d9208e0c9c45d41ab8282448208bc037084e0a6c06a40df836e1a0c2a18361094e2a14471813f04e621bc3b287351d0e06aa06cc04b072a147a06ac101003e109c01b801b01aa036410c80df022e14b42b582d2822f44ac8ee84bb03b20f0c82440df836e0fdc88c919706962a348ca40d9a15a086421b90c881ab040421380370036035406c804b091d036602583f72172432c85b827d1a721ec455f84852181035600f8101084e0fdc06f81b701aa445c8c2834b2305035621383f70202007c06f801b01b234e455f84fb0b72035206fd0ad219642dc4e090c881b344648b991971382465200fc01b006e109c08080c3003e037c0258117036e1c3c02583f708b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec69c9080802300d4974804d271647048d48fab231609f4008819880ab0fac84b40458036466a01ac04d27de01349c58035008a002c18f805700aa45d48fe91df209a47bc5cb80c080ab015403a808900b2005c5a384d303861dac06cc3eb20a5016689b901f22620164060c51d09bd02268c29117206a45dc0ce84b50786018203ad17323da44b482591e1096a004c021830280ab189400d805504a2016420b8cd1199501665cb901e80af03ec0444055a3da44b46ab91e0808b0114026938b006a037402a805701ba01d40e187a514f60714114812301b2030453d8be302ce1e941148117096a109c58b86150a261fa402c931710ca0654025904e822f0ff480f40c1a25a030482540d9a22e40d4060c4b50086185203ac0dd09a50156026938b006a037402a805787d6413202ac0350c4a0114026938b01ba006c02b80750c4a35cc06882510fde4ca406080d90a2601543c68439155e176206cc6750c4a35cc2968123026e1e341fd822901b22c5c2ec40d9847e136c0f38225043d03065cb8f6d20b203fc80f407587d6412a02bc1310552038c289835c808b00d4026938b01e201d4022805701e2006c04581af032212e482d901f08ae3db203ad1f71f8a47a40489220808b01349c582a900aa0dac01a804500af45d48ef84b920990116124823d0552144c09880f1003601349c5808b035e06ec08c811f021209cc02284b920ba0e7c82d4045a3da47ac82580430e8500d602b8513008a036407d8d73009a002c73985cb006a4e2c03a81c30ed6030451c407580ea41e48d0927f0217004c09d4075a716006c08582ed17ae0464114811f0269015e02680d91ae601d409b804501f6002c73985cb006a015c0e187a5147208a409940578f1a0fec114821f023e043c13982a703ee02fc4208477113a066c00d880b00ad03ee098824d01b50366022804d001639cc18f8035271604fc04484e3022e036428981ab1d5203ea06cc04d00160c7c06c8117a4fa453c93f9263096e08c458e40fb803603ec085c1b1002e2c5207dc01b17ae05f4114824f04be015c09a84b50566273c4d8814d133d0366026800b063e07d2044c04d00160c7c09880d8808b00d402280890a2601349c5844700aa045c08581c30f4a2f8c0e2822902ce048c07d8245040e07cc4208839262e05e413884ef02a6065482f4271a30e3e9c25f903882f3111c21385bb02f109160e18aba82f344ac80e804309422efa085cd730f1a05e4289804d2716006c08581b189ca06c425a8463112e4b6c63683eb2131042e6b98513009a136c17684390232047c09a81b1096a118c44f8843174e07c408541b1a05a04ec8b7413580ae12d42139321024632c202bd02d00ae45ba08bc04d2716111c098879b049a29ec07185fd1582129c08f84630212227c13982a70556210c480810b00364682085d313214604ec9614089808a00d402a80f10112468493f907924fa015c118822906d6453a044c0f1008a00d4085804d271603c400d8447011214ac279823109f5042e02a92e9022d03c60e1808b826a04c40e24045806a01349c5844701e235cc03a813725d201140d8810b03861e945f18c5b0452059c2dd8207041a106433a81e7189a022c17e840f051e043c090812d093a1bf435841e79ae6013426d890102320aac15b810e8217042c93141b1a34e12448cc4045a5d201349c582a901e235cc03a8123006a01140d881e703861e945f1808b04520fb42b9816704520ff405a903283cf111c2f281e7252215bc95e41e7968e09445cb902c836301346b9807502464e2c154844709b60bb408c811f021e09cc15382ab120206c43d28be30452059c0fb85bb107621043f58b17069a012c3d041b1888e179419b822902ca06bc0d8859101fe4a7426792c28363456c7cf8025205901160268d7300ea048c9c582a9088e006c0e187a5045206c40fb8273021e047c10f8d2901160fb402284b5033a18520d8c841033a0d320cdd1a124fe015c83c40f1809a4e2c22382a9006a04d40e180f102f3468493f813b20f1042e93f84cf1fb503c6223801b09ca022627984b50336164203ec36f066e4c5c1148d5d02ad00d6026807d0016172c01a8e731ae64e2c044851301e200ec08c80c1823e02ee1b189f70182227423b822908c602ec05f84a701e6089419f86da81e30224289807d006a39cc6b982ed17ae0464114811f018306cc52c89f68113013403e800b0b9600d47398d730216189403a81370f1a0fec1148133043d01f601a92e9021617ac03e86250356144c6b9804d2716111c02a85470f1a16c42d981210ac2158c2af81e70182081c45f8089011606ec1db867102fe188c0b18229091e21f45d440898c4a35cc02a878d009a4e2c223851309b610e42478ba70832169444f932c80fb189401a8d73009a01d409b878d25d2042c2f5938b088e01f407880890a3e034433a930707f608fc0bc40898bd6042c9748035009a35cc03a807d01e24e2c31281370f1a03449838179047e0fec33a808882f306ec026884d02fe047c0b18d19021d03c6026938b088e0bb4426811f021e09cc15382ab120202242d28419041a11f49898ba70c5e20e443486e1262e18344b284ee8113111c241834f04a20c5c96d808906a60e6c617835b1fd50226025923c80fb01349c584471ae601d4091816502c2) (q (ReplayFast.packedGroup 6 0x455a0f9c47709b60bb44808149040e1aac5d38513187d0716012805525d2004467381c483cf48f47e6842d246d07160f3870f038a094406884771086008c0f98d41247d07ce23b8e73096621ec289807d03e611f468d913a83e717c48ae41e78e1e0714165808b06c6120c4398feb254609a491e41c596fa3c9c795923f04560d8a0ccc53d06d50096008802503861e945f185f918b604fc53d897b0ef216b4325876b161a178c21185b504c62a6c27e855b149d04fe09d804d0386316c5f1808703d2052408485f9027e1dac0e0811f092d04fe0e181c481c7093409880e303ba129c659807d826204fc5884025a5d201540088025033201f205dc03b017501fe0be876b009a01fa0d6c04b1b720c020ccce7319ce01346b9867d02f2043e01d81490177046408f810f0a2602ea0bcce73009a35cc176876b02fa04f40a4811900ff047c1c685a7021e0424299807f17d604b2045c017001e3f3203ec07d0242022c673844704a20e6c40e8117172e1862045c121009a4e2c223836310e6022a090c1310bf9022e23a8121091230ba03ec04d1ae6136c1768149023201f4025938b023e111c084810f0262144c254881f09e501f626d8d7305da0464026938b023e111c084810f024604c4289836300fa022c021908280fb0d8c24181d700fa27dc1a681f108ee010c213855b205d009601292e900aa339c1b18887034e0f940cc804b035a05e495f90a124a60f0c76241798096339c0bc851309524be492b4179832e339c026807d02f209cc25a8b110016451c52589aa835b339c008816906de4bbc2918593213e1774928419999ce066494c92952112311c91f419999ce12cc43d82510a2605e48418b97247105e6026819700fa09cc588800b09c626c2090c11722b240946239156804b4ba402a8011004a2f5c114807b0e1e0664025848504e60484289887b0952429495f817924ad06660f9887b066e144c13981208117420c30b8fe6804b4ba402a808b035e06b411484db0022058c0bd814902ce04842898ce7004a06620d6c055011606bc0f3804b166209cc67380258096004422381f50242144c2549257214a00947ff4121809a043c35281210b36047c0d687fc83eb012c0268169096621ec2898b11060a45ac571859883cf4ba402a808b035e339c0f381f3a11212e491f41e790f60cdc068851304e61fbc58886a50a0216ba0d8c3c10ef5066643d92991fda003c29d4055a5d2004400d819903621e942fc8be30386015433e8d7303a725ec3bc8115033b1d5c56640558b1239cc0e18c5b17c61e940268ce7029212bc28985330a7a04ec547808702120fb4207802d10660acc1f1819d1cae35ec16e8a4f1c0e11dc02a81bba6664e0c6ac413b838604ea0d8c01b0386004456f876b0ef2022a0cdc4b316fa06cc348843e8333006c0088199045e066c73980110bf207040e18c5b092e00242d6877917b605240d5c1310ee5066e0e185f90b5a1de42c4419980224ba400d8199045e172c0e1876b09b6316c5f18447033a066c4bd87790bc61b5c00384a7113e0524499846283371dac045419983861dac18d8b0d0115064608f810e830f12cc16241799502019a0a9d04b1f72185c1e8881b1825053613980b0827f1e6c0a4413b8262307209ac2ed023104ce13e807c8123490417c91ec80fb065c12887b9030e060c00081af00f9016625984b52061015e94783cb2421015609c881f223900462e98010806b111c8c49119232a465c30988508023004401a805500ae016403ac4b920e5016610c80c10496016425c8f7508ae425202cc4b9204d015e02a80350022030412582192336011488f91bf09762a1c02c91b680ab00d4008804d271603048c58fcf00aa418a01ac011018200d4974807500ae12e45a9907080af0044026938b0182111c125821900ae02440e18be3038a059c5288059189a07ac324864507da17cc62a8b6104a24c5c1be8865033e1862048c21901220fac099908505324292099cd5706c63dcc1379088812312e481284f12059015e0998be302ce015c7c08091215504ce09983eb214e105c8454133a2c240cc040916e8183013400585cb1ce6080459381d280eb4ba401a801104960864026938b088e01d482f9231246644e4912804310a101d6026938b00220864125844700ea03045f181c3038a294402c8c4d03d619241f68c55022f44ec7ca8029227d030606083eb20c2355c83440c1a276450c6a9914680eb34e492040578086174202ac5bd06c500d6008824b043201349c592e900aa00d400587a517c6172c1208b9a80ab4ba40088219049601349c58447006a070c5f181c514a2015402b8059189a07ac32483ed00ea446c8cc819d01131dbc3c8407598aa0b5202cc7a504822f8c1258099043a047c1224057a34e44ac7db819d1b2101568c391892232465c3098414806b006c8d39187223640e48cc819d0a3a1dbc1e1871480430a6c8bc4011809a4fbc01a804d27164ba4008802123e247fc8bc804b23c6414402a84ab07860d64444920b1d8a05f45f1920e8043013497480352716016403a853500ae4a3c010909680eb48d4926906304fa004c0cc4059a38246a48c5827d0a6a0662008c03525d201349c5801123e247fc7df91e322f20d6c02ad1e320a212ac434862680234ba401a804d27160044223805500af) (ReplayFast.packedGroup 6 0x413205dc02308ee17d48fd8cbb046a44bc1dc804d017e1d4434e81ed0e81028e00c8031005a009467380bb0c02028c0258ccb009603bc07d81528147028c91091e919a6487a051c04b07ee12a41b183670a12144c28b887325ae332c0258e991d2a47ac05180ef031a2c440a6811c8177339c00880bb0096038c66580efa3d20fdc89685d51229038e07d80e1024102ee6738011004611dc05f80a316fa2d0c90b40a396fa47aa018c019005a4ba41ee402580324ba4008802500622f8c0e180ef014602ec5f1816701c502ee0258be30bf2070c67380bb0ef216b40be80dd0a6d028e2fc917d0146460433e87790b5a192c6d5817d07da45cc55f847d19c103be5f18167178e015405180bb01c70ff482a40bb809605a466591ea814745f40b4918280ab19dc2fc8be30f4a070c6b98a7b12f61de408a85ad08721d4c395403197c6059c1bc9176804b006497480110e1e00940168055006247d48fc8e9d1d42339c0e491de806300443878ce700623adc75a91e92436072490f4055803200b400892e9004a01548fb91f502d247ec0cb8ce723be0f0419683a723e5015600c802d00224ba402a408b8b3a221c2344055804a339c01891e9243605a400b8a49032e488418992148063012c20b803100aa332c8f3405580960b8c13c8c61225900c601891e709ae4872018c04b02d20b8c8f5402d803645d2012d203004a481c026938b23c211f412b904e804b480c8bb868b0e1e339c8f08067209d006600880310bea0094974804d0032070c3d28be318b601fc09d802d00a901fe0e18c5b17c61e942fa867d1ae625ec3bc808a80ab46643d282290386316c5f1804d02762a3c043840f03d205240d481090a66339c83883e305662a046bd9264803300c401292e90022015400c867d061201fc07980bb0cfa0c24025922f079a417a00cc011004a00c4974805500fe006467380a30177005c28f40a3a46248bc10682f5036609cc1148231227206645884019817e339c00c802308ee1d3c2fa89f7046a144c1dc855d1af6028c30d4019804611dc9188cbb13ee226c89c8513094e04c400c8a5d11921d045478285047a0e8203fc04d00964e2c8c3807f0cfa35cc05991a308fa038c8ce81731062102457a82731f4e39cc05d40e3809a4e2c8c3817903222afc28987ff207102ce011847701c501fe026938b230e469403f91a3165e4cd4253859f0a26232409880ef0d4901fe8d2804d2716461c01180bf08ee46740b9889b1062167c57a84131f4d01567778ef323321c3c673922506c608ac23b847d0af500c6008803103862f8c2fc8c5b027e19f453d897b0ef207ac2d6864b0292199c2f184230cb6146439685b508720b72018c02525d2004438780310166045c387810f19ce01fc0bd801700aa005c02581970a7e061a03fc10f009601fc93d83cd20ed01fe17684db029235cc08c804b009a065c0c8811f0a260424098807f035611a41e0836c835748bc7e5820d001e2f0a087c04b009a46848cf91a32716461c1e081070a26043c0c8cd73009a136c17681190292064208bd1991de63bbc9309265032e0834673922508fa10ea059c0b30096045c67380e1199605ea0c3c1970782019c83a83a720f105ee9169229245625a482f4117809601348d0919f2716461c1e080e1021f46741d38d0503021022070cd7309b60bb437d8119044a3052059c68b0e1e46649308ce7244a019c8384055890649ea018c01125d2009402680310692339c5a9922b02d248c2018d1992716489425c9070804b004401285f5006219f46b9805503861e940e98be28117199408a8149057501560128011006219f41848d73009a022c02a92e9016603cc0708e73021d038609080d104a24c1c99488d501c22d042418117001e105c7e84137850a052410f8bba81e7008c23b804b01c727dc05bc51308922972059c67d061235cc26d82ed02f2052408c80b30cfa17d43ab87330a26012c2548d2b103e2fe48a140b3809a06aa018c04d0116004401285f525d202cc0e187a517c604ec62d802d951e021c1f6840f084607a40a481a90212144c29981d5016e16246738031005a38141598d7b0c421c1c16e851108ee06ea05bc5f515be19843b587210c3a079430d40b38116009402a80110166339c1b4804b009a10249fa827304a2210c2fa80b70eae038c0798c89045205940b181bf0b4503ce079801724b6148c92a40f384e603444878363113a1c3c1cd81d722e208540c340e39ce6203c4c340e180962d4c003800f1fa502de2fa8e750dea1cb40b281bf0f1d02ce008867700461d3c23b80bf04a2226c4fb87b9094e144c2ae8a5d0b4e04dc13980b7016602c428380e100b102fe3a786770bea136c05f816502c606fc0bd81490756297205fc74f0cee37140a48e748117009400881c50cfa0c246b985f500aa4ba40458e7303ce05e407184770076052408c8a4f0eae047c07987330dea02fc29982ad025a1874227862083cf19f4184802308ee05e4071c70f01c60d8c5a18f191e3608aa071c3631136227425a80e32275022e008867d0612022c0f981f50242079c2419293168e45720fac67d0612022c6b985f509b60bb40a481190eae1ccc28989f708ee085c21e41f38cfa0c2404585f500461d3c23b81f3024207d411f886b0b822b4211fcb43022d07d67f2923710aa))) (q (ReplayFast.packedGroup 6 0x45948aa9167204e012c1fb804d8c5214c201ccb9d0021009601c80250022006404f804d0512070c3d28be300ea1d9401680690d0a0c3497482190146499c918928108fa021c83e40a38f4a08a45ce80a322a206d48a640a3896e028a04fc0190072009404f804c816f11f42df409f802200c42fa8219048e2e7404f80a524ce0d8c025839d01823f7a052c4b706c62a741a7409f811e0864342915322a2453403fc0d111aa0a34101404d802200e400c8b57040e0134012836f262e4e2c060887d088e056a02ac0a5002100e600c801100aa2f8c0b387a503860a24012868500720c3403a8765013e02dc10c8017001e01fa05bc36f262e02da04fc7a5045212cc05140998aaa125a03ac5f90c8a231408a40698bf22f8c3d2828909b6198404c84650eae0ab430e403980220064012805500ea08645ce84e325d217e45f187a50386189403480bb01c22e7434285cd013e12d42cb917122be45b401c8318813f271c07181e303d207ac4d889551422065c0ca809e81c711940d281f9136206044f040e186364e1205fc081002102ee3d282290bf2070c25980810b5a02b63b280a38d8e243c068408197c61e941448555013101d65f181670f4a08a45ce92e90bf2070c10c8bc7054200b426d817503d616b4323876507da028c04080b700ea02b425a916c816f16ac0ac40ad902a01d496d92b918d63ff2051c4b30d8e3534488405d97223014705405580320094008805525d208642fa808f00ba2e74060849b06c615d44398059213a31ac7bf405580320864012801125d2017402a800100264284045c19704a2107c40e87b904e6061448281af040e2f9c5d9405584320154051808a80bb12cc1b180d1113a243c2318513045e172402e40a585121a1426d8201046e155408c40a38d0a2e4410380c3043207bc38784310159023e10c868509b60624100408ba57e4a6414e916c8103086400b800f01fa01fe0608fd480eb206c443881525b630d48af859d228d0156128881d032e240a012c019002200949748219234a46640b4919f0062468c3428b9d0612167c59791868063086415084db0a5d009600d801100321a143d28241173a070c6168aa317c60094184802d006201548ec91950aaa03fc24b8fb480ab12d4114801b0bf2155408a86450c8e1d941f686c714e630d2018d1292232334c893402d8bf20a843a786650d3d009600d92e90f4a09045ce8aa317c6070c1df801b0bf2155408a8c570c8d006600c8025005a45e45f1816707fa4142016c011004a17e40e1801925d200b4018925d00aa1de446680750c96489c93683ed01150156974801900624974016802517c6059c3d28229002249cc6738169244e49b400b80a3147e16ea018c0250f4a070c62d80110bf22f8c0188a7b12f61de4325842300ea01542d68b0d0ed6178c2da8263153613f45274075804a01fc0084031805a009400c92e90062326c03a407d802e065c04583c1167a2ff203ac02d25d200640128031002e2f8c0b387a5045214ec94380a30e3a4a2a018c7a5045200440188ce7249605a492280a3038e4922018c7a50452004491a8bc721022a04945402d804a2f8c0b380110bf2070c00c92e9233646a4025802d12f61de4326864b07da23348c5865f236e2b7c3b591b903623eaa016d1a9009600448df81692372339c8c5836f25de0d3c3d4903d0a6a0f0c313873d0d7a0d5c1a1812f236d009600c92e900220114016867d004a483c8f891ff00620fdc18491e301024142012c019004a01146738075244d009600c804525d2339c012807c81032e5c1e18bbc804b009464d9249041a0ecc8314025804a326c0404087802e2e5c21940818096004492380b7095101f600892e9003201140168ce7004a48d400b862d0046038423b8b4325090096012804b00fa418c84782e3212101f600982e6805b0064974802d23e247fc9078ce723c60204828402d805a006402292e9002201f40438a3f076641ca043d25d011e41ca03ec019005a01149748011010e339c05d8251103a02fc1b1887300960134848909520c60fdc2548a05187a144c8138f750262029403e40bf802606540ad820d1486020492440bb99ce4ba400c8045005a021c008802308ee02fc047906316864232047c36725ae1d3c33b80b107fa1bdc1398167035e39d40af40878022021c91a808f251608341d99080811f008c23b8b43017e4a12043d081010e14e4945408785a20042018d20f23e247fc90683f70c564142016c019008a4ba4008802d24ba0a8c939402d99ce00940258011005a4ac495a82e3249500b60b492af248a02048474025839a48d200cd2e900220064012802d006201fc047808723dd023e0518ce7038602ec043c04b0386316c5f187a5009a04ec043808f03d20fb474d81a881774784904920710ae077c1ac8fbd0ed64802051c1c318b62f8c00885f50cee24dc011874f001201fc09d8087011e07a4225814903261cb424e82ee806300b40e18025003200448ba803122e6028c8c08cd3230629ec4bd91170cc22d1c8bd40a38022008c23b807f097900c63d2822906362f1c5869181230604ac8bd807b01e100b600c802d0062028c05d91f919ce477c23e82350786413205dc0310032028c016802525d2004467391df0176008c23b804b01c247cc3858fbb1ce604dc52e85130bd2) (q (ReplayFast.packedGroup 6 0x4374033900a812b25a48054087848e008400590ed21ee012c1e6900a810705a47ec40758ef20bcc02685a305c2125a026c5f5033900c614284968017091c010870f001601d4018907320e2417c6f98def009a117483b831501f641ea026c32120e2011c078808d106e0132018c0750016011c1238021010600c422e83cd010d00c60d383e5006220dc0ca870f244e03ac1e189ab1a6500c60ca85c501de1a0c04a803081071714023922524ba11740414087a44e49c40118477010d03be91381cb24dd03ae77d8ef7244e49c418a926c8107095493040758016008403a8d1320e501d60058247004201d40418677178e039422f408380f6011c0778047079a020a03ac00b048e00840758bc7008e2bfc03a925c81d7008400580ea81df0c241e6868324e103ae02383cd1a2649c2005c021001603ac07780f281f705a4196907c81e7011c05980f1a0be1714023825520ed03be2e283ea81d7171428f400b848e00840058bc7052e41c407790788017008400585f90bea03aa041c08324ca0f1c93d400b8042011c14b907b001641d403d84cd1ee1002e010829720f6083418d804707c23dc4005802120f60c6c9d2907d0c1204a423b80f7204503be0db83d7020a21f2075c74904a21ee41d7866b002641e2071c40515e900ae0b58365040e00aa060c3d9193d028e072907a80ff0e740db8197185500860138021048e01fc1e590fc80ff0a9403f90bd1f06012c05190b906ee038c6ce8c172185028e85e9005014636745e390c30c0e0e3c862825b184a4302051d0bd1512431c802804b1c32387438790c1014618042be90c9095a0bc430586e306ce0d5c13b8275069e03442ed81af25ae03241ea88d50a2a4bd422d81cf02de3a2414f40a3a1824014861860712d22334862407f854a03bc1bb807f1b3a1a2c387838f0182012c2b4803301462f0a060d0df201a019c880407f854a0ddc18e807f0ad219f49ce804b071e03040758233202d03be0778d9d04c203c412d811b0ad2059c2c640f180664034109910081df03a4544803281d3441429c900c81c742e45ad90c681831324873402180420302062c3c307824102060c247054a023a05dc1a3056a24c432b402b88ee362c01540a385da081c0bb409f97aa4632047c44708d9022e007846c8043011c013807101160f2c12380211fc6023c9448bc7099a4a2a047c3cb004e0394840408b80e2091c045808f014602ec5448bc70c4a011c3878d39001a40fc8228ddf0ee213e4178827704ea12b41ab83d502ce05b40b18229013d02fe420882b01d2001205dc08f00e2014c23640a3978e011c18e8fa91f663dac05d8faf01462c340ed8fac817705a43b88fb4814736b46d88625063a1c3c5868fb506ce0bc430592d706de09dc13a81af118206140c7809f04fe08b40e88697166611ec49a409f869e1ea40d98aa1036a08241724095808e1952047c047012a003c0478a89008e0e7440d84cd178e4a4c0b58a91210d02562fc80950aee15a204acbc700e23fac10685c68117022c04a8047018e06dc2368053001a19640829040812b3ec47d481b71fe604147d7408b81162a2401980248117011c217808a811f0dcc019408b8116023c7f4856904b600ca047cd9d011e096c08d856902ce14ec7f3408f80663f9c0cb83d681172a2401984831fd501b60368164810741ec7ee83c524f5014e0298fa881030254245407f804e441486f8ba121f901d6937890d07720f1c041926c80e303141d1406987fe037a02ac3c3066a1eb2026c0270d0641f483c905f201641d400b84070afe41dc289852908e613ac83d4045802e004c837403989224742018c02724560b7c83b401d8be60c34322801d0c8d00467308010805b479c7dc8b5923c900a61d48bf6804b004c0078f728023174c008401980262f02008c011003200c43d2824103862f8c01c80750eca2a8c016822900d20094014926b24e606d49384029802201a455187a504522f8c01692e90482070c03a8765008a30b4026928d255600a404c8ff6809b00440348685061a2a8c3d2822917c600b49748241038601d43b28045173a30b4276816700aa013424b8283040e056440a881b25b6118404f404d802201a45ce87a504522f8c0168241038601d43b280550bea3134332804d0c8d01568b181b522d101168df91b7036a46f2018c025002200e42fa80190d0a0864018808f008a49ac939807f24e101160088019007217d40478219048e00940228ce700aa020492592b5251a4aac00b83f700e102060408017248e10dc91a40818432030c69c85d680ab006401c8247004a030400885f5011e2e7402a407d8026003c7ba4055874a4552026c3ed040900e601c801925d2009402a804d24d9015600892e917c6059c5ce81c3154617e402a8ce7011613b403e9287248a4ac402584bb01022c3c952407d83862f8c00884ed25d2059c05f8197154617e40ab881525b6027c03e81692495027e9469285163648d2045d15522ca01f489e4055954646a41fa91b88073009401c926d25d2013601280110032497410c816924e500e600c8219004a01140088039256a4ac4974928d07ee4254025804c8073009400c8219008a004402a803925d2022c25d80c30bae0d8c0b48873248a31b4952408b80224e2c01f808b0aea423a01cc019004a011497480110072) (ReplayFast.packedGroup 6 0xc013801d230a42dc8bc83f3074645dc28e84d51f46003481a401d803a091c1d1401d803a002c22a849e803b009c0058003219647048248fb700820034003834d070a222441587d10046475c13d801d2369008e020800d069a20ac0db80df02860fb41ff91d106a206848da84ff00b5007605f806f09aa09cc01c8023035e06040b08165067a00741e19196803b0f2c1b9801d0cca312a011c513070a1f441c3934f0126037c03983990246018c089810c8043475c2b290c48017002c011800b0006008487d810b20150086010800b000611b4009907e8043000c0058247004201242854021804249a2014c0130b8a01ec83a4021808e142a005c0330042000c00590db21a2012c013825921a5002e803800b09724332005d007002609ec54482bd0426002c86b40218066000c010802d008e2a2466583a301ba009c8f6802923c500b60198021005a09ec0458f6d01ca3f12014c09d23c10086001803300ae31a40138021074600a490590510a4e3efa014c02f0746269c023809d2402413c0ca8028805f0e8c0408fbc8043009c13d802104f6015413d82bd001600bc04880a9134e011c014807e812336641ba84a72716337c46840578066000c82e9219032a015c0ca8013008e0e8c0148fc880af09ec1eb9222807b012c69b40338066113424f4033807a000c0198a8902e243aa019c03322120944028938b20362e5c875403d8006091c01e82bf054a011c0138057019a024400b8ba1016e0e741c18255075e206c42087d5197a2e5423b8207017615a411980ca81770c8c950929b16e234a433085f32116049c0ca80ba81230a940668a89012103360238033252e3fbc007832f005100f60a58c690079032e68a90a8816f3fbc1198f80807b000c12380b7151200f205bc1b70c4a0a94023803300da08a438982a5085e3fba01ec0e520dd00b6013866316ba05f45eb837f1b0e035c01e8bdd0bd9002e18e85f707b2032c1c88487009d000e005800322ea42dc023802d016e0e8c06e917722e640d41e18da522ed02de013917922e609ec8bf9035002a0b4a038c00d075d00b6001800b22ea01c47d19035001a0b02015c25106c61f843dc888707d1000e001800b0047433c12883af00264132001c00b0006367401190d7005643344548d8521a100ae6ce90d700e227bc7c290d1009605a486c825b07624352011c0030cee367400580230056361426280dd005a02dc8f3823320a902de26280dd0c0900b6023920304aa4782015c0031b3a002c0118047016e0e5c1d180dd0e1a0ebc40d830110d200b49098fc315ea00ac1f040b79b3a02dc63491e6816f02dc1d1827b0aa6065c1eb821320ad02de0cb80dd016e033413d84dd240103360cb84dd07ae485205bcfbd04f602a61eb8fc480472a240388003178e367400589ef004602a428d8fc28153065c0548fc1242a003c1dd40a9832e011c4c083b11f89008e90192051f7a065c0db800f0cd602a44119201262e2fec08d40038006002c01140af8d9229aa040c3970746179a03fc9a701b1008e1cb83a300961d1c1b1839d1ed9000e013800b000647fc01390d304f6008690782510f7219ac0ca905080070c74005802104f6434402380032406023413d804707463ef40019203001e481c2fc9209004648043308b71151218ec8f0847d042244c41bd8d3f0e1204b43e08d770eaa059c1ab84f70c39008e1d18fbd004602dc8f04023808e0e8c7de816b073a23741638d88800709ec1d18fbd240e17e406682290046478400185772411000e1d18fbd00062a2490040238746153c7de400382d6000a010c00b0042091c86840218016011c0108023074610bc7de40238016008c02a801706c609446058b9720b101568f480e52095008e2fa8b1f15120f64065833b10ba0202010c047001600841d192051f7a01fc90140218016011c010834515120374011836318160e747e340238822008a010c36704a24b5c0108aab004747a48f381970cd5008603889a7005e19ac270400b8042091c00580550046277c8cd4023a33242ec023802301662f1c2fc804706921de403380af17da0bb46948118815f461c8cf83c10bf246740438fa7157e13d2043c03b0382125a033c67705850156005802100ce466c85d8247233220dc02a4075802a40e202ac6832342150c239936f08ee461c02a903880cf00840058247233242ec023808700ce03bc8c380750cc237a4057867d0ef225ec02680f1837a04d2057c0af01c705f41298bd680eb468c23e86250c02011c387919d01e2469433e80751f4e2afc07140f188fa074406886e304164cd446a86950a2a1d2c4958409279609dc0f88579036903be8d190bb008e03bc8ce807b1f4e152481c40ef863602348d286e306de0d3c460840904e6176c28980eb03a21a540f887370e6206d2075c47708b6183c2a840238046466202ac01500a90256023890d078640e2011c0232175021e0058021048e468c8cc919f0692019c466918708fa0f04083851303fa146439b8273050a1a6c3b182070d4d019e00580212176091c8cc802385b64682005c2470042002c043802313be43ba011d0ed0096008c03380b321e5019e0258169032e43e419690dd00f63e2400783b5040e128c68a4023809643c403390f3004611dc4fb851314ba09cc0a840678d161c3c04a90f5178e)))) (q (q (ReplayFast.packedGroup 6 0x3c2003c247231210848ca4005a3120fe4024801b0e1a001c415884110ea2fd48ca85590a26020428c8273051600140fb81af045238e40194023803e000c0048023013e31da011c01f048e11b4001800900461ec41fc81388047462c8c483f90036315421084e92232129c5499194803f091c00f800300120afc2c791b4803f008c0018009003601ec5e3801f06362c3441b80c100623944679849705fa026c055858f271646a48d98ae101ee2d2c5a740318b1e46a48d891ab236644746638c851389007e689801e8057150c09b8518803f15c401880090046000c00d8bc706c6221c015938b003e19a45be401f8006002400d88cd003e46cc02b904680570024001801b178e15c44668031077e09ac0154023848e00f401180030012010400e80490706220c02a8a6680832acc029403d804600ee0018009106e006a01cd1dd008244a2018c0092352000c00d91b9119a0fd2016cfaf02d23ed2015d1b123664474118819a8047000c004846d0bbe008c015805307f200b40069049081a23ac25a84f901224072016c3f91f6e103447584b509f202447c8402b8006002400d834100560f646778c3912e200b459d402b801200041588009001a3edc0538fae804711b401180030012014c00d88cd084213e2011c31b0006002400d80230b9e2c3427c40238006002400d8bc70bf201ac3cc84f8803f000c004801b119a473a00ec0232369002600e8009003e004c803401d8012007c1ca801d0012007c00980011a2600f200ec02b003a002400f8013002e0004001900f1ba6375c018901b0a3a0c1c53a82b9200611dc34581b88063000c004801f00260074807802b06360004387836704a24b5c4218031202a2f1c80b8c89045205940d7818503c200e2018c4170a461204801806f203100ae004801f0026091c8064009803e00242a980030b1e002400f8013048e413a004c003003e091c004802b027200c403f402b8056163c00140318d06018a015c2470062344c004c009003e004c000802b093e425a015c01d0012007c001803b00560fe4000841b07f2004c2748c55094e2e14819403b8012091c018c01f0002004c285908a8057004c00083f90842106c85540098006007400f8247012e004c00b834109da00c40049069005641b433e877917da013424b82ed007500ae21081388013004c0188139002e148c836808d001200aa018c13907f2004c00b9067084241b404e90690bf2069c0cb93a500122fb44d780870ed60bb409e8d29006204640428772810f17e41a080871612144c040409d802e004c210906d0efa105c2538b850205025e18d8247003e004c001809d011a025a04ec247003e000c04e88cd0026163c8428b8b07ad027600f8013048e000c04bc58f2102022e1b18ab103c2422203fc013002e0004281403d8a16406a00fc00300fe007a018c28b0061007e00f846d048e00f45fc401f88da007c00190cd011643ac123849921bd022e870824721be025c025808a812f437c0d690e281231fdc0d78d30811702cc3364081850a146203fcaf1156d01be2538b8480af0fe4369405587724c0200fc0550006007c236808b05ce434202ac46d003e435c128853b0f72059c0b081af0286401a00fc01f05ce000a00fc46d003e091c57f80e8803f34e4236801f048e43f200fc46d003a01ec0018055048e43fc00f900d063606540859109178e02348829107041a12cc5d3815b113e20546b080eb08c5007e88084830266007a02ac24700f643fc881900d00aa440408583b3221208342fa8b79220901560cf8339074e08341dc89712209007e8828bc72211007600f8261003e269c00f8447003a007c0018ab3048e009200ec01d088e007a00ec055003a007c00183f9001e004c000807d08423dfc466841b1f01015600e80550636007c0018057011a003c009800100fa3dec23c8f7e80ab015400e4057801e004c000807d1f0210d47bd4055803e003c0098582803b007c02a801d0116009200ec01f000601fc012801f001e004c000806f003a015c7c0407f978e00942fc800f002601443cc807d0aae3dfa02ac01f001e004c7bd805500fe0204045c051112102060a58fee80ff000c00f8055001e004c7bd8401069e01bc96d831080df3de47c086991ef9015602a80c100490156009800f1ef606dc1b392d7175a3de200fc01f08da0fac8034041896a1e42019c21f1812046200fcd39008200cc33c846d000603d47c58aff003e437a019c46d0082000c02a807300a200cc7c690e11b0a443413e8251014202d43dc85f7045201fc88540339b0a01bc028831f010217dc175803281030c5c02182510f72406c13e80b50452404c03fc1970a76060c0b3881880ab11b402a8073807a0c5a02ac46d008201546c2910d0216403a02ac04108da000c1b1825110e6227440e8d8500aa17dc0378317008601cc8098b59083a4042039c073041e4442039c1332035015602880d30aae015488a8133222101be7c7810b1ecd00ce050803280d701442ab406387f201242748af90b0d016e2408af90951015e13e841e80ab01441de404f9a52087a020c24708da34e40744039871e406c04690188067155c874402f808e31cc001402d809e1c940358392803b180c7bc400b863e025a001c003001600748ba91a7057e42ea011c27d008e16a41e7401d8016) (q (ReplayFast.packedGroup 6 0x5e27c831680270d2c0014001800600045468003000200cc02680290076004c34380170882019419089372025005e00b868707124032009c251103a1ee4009900880530004001804d0066010c01d802916f642cc2209002805300a4343804480531a1c01390b121ba43b4121804b00522c12021c003000200cc026803b0d0e010c022804f220e110480c404f802e1a1c25d804f07124052027c36f04a2120498b87b900264032022d0df21ca012c02d404380060004019804d0076009c86e90ed0882402a01dc687004e2dec192401380260112019c04d0006000401d80330d0e002c63b8043027101360018ad3000101160ca82d90161010659a8241046e2c9c24b403b800600045bd80010006168401d8033151a1a1c02280410d0e011c02d915f18a64582022c687004e15046e8849506490106031915a8077000c0008a8d0066319c01d80330006000402084a709761a8451a8513008a12ec200849505d248fa020c03b0002000c019877d0082011694f80438d0e018a020c041002641a434390851ade329a020c6870a1a0e24842403b8066319c02380c30066000c000802705fe01442a085f7146a37441a384a70b6e12540888273150a107c9284033800600040198687004e010401d80130086171201dc3df0075010e013830d20ed010600180010076065c0248251083e20743dc8273175a2c0c0d7820717ce055201dcc69000600040198687004e002c912830d008e498401d801320e100ee3438402806700ec23380328077000c0008687004e00ec31f922c8077000401d804108e200ca020c1b7004e0f4483f403b8006168400040338002009c123926307ae0654838400f91121eb2000c00f048e000400b80728063011c015c4b7154e257c1c0402984e6005c12883d3103a06bc02e400f98d200060018001001e091c01490e1043213b4015913d0486058c0b383fd20c500ae925850d246900a6123800f000200a486f839500060e6c857824302ca058c025802a8053000c10c8001048e003c236801302721084836402587f216542b98513024604341578497088d00661218e511a7e0062007c0010052004c123800f094a00040148247001e004c2c79080801f003c0098003004a08640018031007a0d0400183ef03c244548838307216900c61a0800307de403402c84812029009600182190026022a007c07d04c2005401880330006003c07080251fda2e7c800402588420092019c031001e004c2fd806b1efd00c600780131efe12cc3be8f7a80530c6c0a240199a5200bc08c400983fe03e405c4001801200c42e2800100f60062000c0030432004c83980030026091c014800f006641c40098001061e41fa019c685061200f47ef80831fad00a60018247003210a4009900b20f241f4014907101fa0c2c1f780a307fe1c1427190230dc612dc6aa4031801200c42768003001200c4019827b088e00ec01ec6850512080411b8098806700c400480331a9e111a019c003043200140188009000613b4019824700770d8c000813904460112019c01320da004c5ab87c704522f448108221096e0f6c83540318012003c0098ac71ece2b1c0048031006601f413d800f0026000401282591f0100ce6418002806300245448003043200c4002818b00f900c60048a89000608640078013000200140c5806d045200c410c8247007600cc7cf8fa109963e6201dcfff1fda132c8004033896e0d8c1e482231f0100c634283090026003c5448247006600c41b38f9f1f323a1c7ce40339ffe3fb47fd81471ff900c625b80d1113610fc3f79329019e118c12e854b01da1b8c7bb400988da057400490dc8057059c0d7802a80130054877800321f200c401990b10486402c0218008806743ec2b884c321d900c687790f900061a1412390ed009605a487985f504a2207405290b11746114c02e402f850238da015cb6107a64c5c228401f84e608e200ecac5015d005610c8002801306545e2400580060d2c5d28243177625e416480da800700240028015001200141239177000642dc2c79172802b42dc001829318ed0016002801506460e5400f4015800a002400a90cb029e007a00ac03b0012001400f8001002a002400290bf217200ac03d801d218100ae00f800504c1007e0028009048e34e485e401d80120014001801b178e233486390c916fa0d3c075887a802b127c8654005802a00040048005048e007c001801d157e00ac13e8485050e050404f402b802a002400f800509190076000849f232d00560048005048e34e400e4007a23a10848944005803e000c004801b000a005422e8007005e11b455f8d29005604e42b681690ad500be003800300120014341801f004500560018009000a007c003802f0062005409c8141207d00c600f800500060024003802f0d0635e4253879723560ebc4348875044d00be00180090d06008e0319188800f0a44002c009003e00148c585350012091c0028d39235100160018009003e008c123801b0bf200140178abf002a34a4003867d0ef200c401981370e6a144c09c9045018a041a003c009003e091c002802f002a40ec0018009084215aa002c0030012007c01182470036462402483f9000a001c2238485027a09cc88c8519096a1c9a019c7790cfa17e437d8067009e1b62018c7790cfa198456f804d1bd2) (ReplayFast.packedGroup 5 0x2afc007911b223a1594895400f808e2afc00c800e802f005c014911a802f39441218cf3005e125a006c009000a0004001803d173a0034641911a801b003455f87c704520a342fc8685006100366419186801300140008003001242fc8648247217a0034865801721760c1c856801d07de3e0a00ec0010006090c5768e510436431c0b181670476006486040178002002412390bd000a42fc00690cb0a3a000c5448ac70096005c00e90ac802f000486482610b01003600080030d0a0c24303400980020084004919b0ae2163c8d44009804200040018009234a011c2b891b307f200348ee851d1ab222049a780892252090c0b29047035e01dc03c80930246036c7da400d973a0402004c021000a000400185710012078403d80010006005c8d39199008e14740068019006500367d38581001a40e2004c017001200b41f78032805b07848d384c32331002600b802d0066090c576816302fe099c13680090f3500b63b7803b084200b201dd1a70ca2466200bc685173a1f1c14685f906122f1c2cf80168067446c89588eb223900b63f68fa906be46aa010c001158e008402385df062d00860018001000a09ec563802123663ed427c90470aca26f48ee8545239d00860018001000a2a245638047004200747c88549203900766be824315da058c256817f06e2099c136801c804303f4023827b096e00b401083170856139c3c8889707da0d441ab803301923ecc006904480672bec7d640218d0a1f1c14685f90612005e11480ad0b09003e1218aed174a058c0d7817f04ce14840ff4005800a003c0008013872a0992007c001000a006c85d8ac7271600fc1308316800b000400d8013000a46848c38247012a4662002c01700260004002918b207a0fcc29a84c12351001600080052322410c1238493235d00160018d4f00020fcc9f7803f000a00848ca91b3208e15ac1d7800e8043008488c8029a23a124c80e4021896e008418b813906c21232010c7c7051a11b4114891f0272027c02f83db2089005e04780138002006c0018013158e091c8d0919907de0082009c013002d00861ff8049234a466c2cf8791234e1a147f98309233d005e000801b1f4e40e4006846c802700041238a89002601b402382290042005c0638fb0802f06dc00b903d1f5601a48d44017836e011c0148017223a44a42f0912a802f005c25b802d07fe331482480df1f6d00b6029831680530c24236825106ce014c743802d00e24102010c003048e2a2403682370026000434281fb00523ec48dd91af208600340104029808e12b49c480bd08ee00a48e091bf0bc246a2014c029223a131c89540299976))) (q (ReplayFast.packedGroup 4 0x432422c8005001a003c25b800100060ca45978317218e012c33d800b2179003e0008007219200340018459000a189485d8567063a42f400790cb0d0a24dc303400f800218942b384c32179003600080070006116400290b9219242b4728824303ba086c863847d16fa000400390b908b200148568e510006090c0ee821b218e2e7486586250ace42f400b804b06ee102a003c003000211640028007001a465400c9129001e170c8d9400fa32a003400c9129008e0fe4292800f0071006600c8247236500661fc87b100324722007c03d157d00368d2827b236601248ca856b075e159444f886923ba0fc48ec8d9d1b4a0f048e7400788b200140008003048e003400785f9051a1a141448b9d0f8e2d5c5208229000e011c88c9189004a00aa003c00f0f8e08a4146868514822d5c1448007003e00942924007801e2e74003400f801e00748cb88eb23110076194846c801f0d04019801908421fb48c483592355003622c8247000a0004001800d001e030c25b801d008e465c8c4918700c2194c3c8831d112e0fb41a88357006a40dc6c383c70c82463417b80c9232500760078047003a007e64e846c803b12dc236848d00c20cac44d400f801e011c88c8e5104862e940b181af003a090c0ee8163003205fc00f83d2803b00bc2d1400f802e) (q (ReplayFast.packedGroup 3 0x9ec8d483ad231500360058001008e009c8c3802700ea0c5a005c0070002000c006918b00361a1c0058022801b000400d800700060034007911f1ca2090c5768165008e06bc1e9827303fe22fc10e8118801f006c5bd86870016018c88e400d80020054001800d0d0e006c0078041157d003e343801b00821a1c00783f9008e0ebc43a80d515ae3ed2007c01b00160c848d988bb006e0d641288fa923561ee449b838b0ed500360238001002a001c8df84bb001a46a409281d8801b000c0008015000e46fc25d801b063e17ec54391b712ea22ec128835b0f723eac3b580e3035e039c0c240078006086400080072172) (ReplayFast.packedGroup 1 0x8800100060054004400380022b4c00140018002004c006800700020054002800b2336)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42133 : (runProg 6 (evenMask 217) (s42133,get4 s42133 0) p42133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h83 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s42133 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,Z6883,(R u1 Z4 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4639,Z7706,(R (R Z1304 u73 73) u81 81)⟩,⟨Z1996,Z5356,Z1996,Z1996⟩,⟨Z2734,(R Z6080 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z336,Z3663,(R Z7009 u70 70),Z336⟩,⟨(R u77 Z1498 77),Z4850,Z7794,(R u77 Z1498 77)⟩,⟨Z2153,Z5544,Z2153,Z2153⟩,⟨(R u113 Z2934 113),(R Z6387 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u77 Z654 77),Z3832,Z7147,(R u77 Z654 77)⟩,⟨(R u96 Z1651 96),Z4958,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2274 112),Z5741,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3092,Z6580,Z3092,Z3092⟩⟩,⟨⟨(R u21 Z1044 21),Z4152,(R Z7519 u82 82),(R u21 Z1044 21)⟩,⟨Z1856,Z5106,Z1856,Z1856⟩,⟨(R u48 Z2408 48),Z5864,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3252,(R Z6730 u70 70),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z158,Z3514,(R Z6922 u70 70),Z158⟩,⟨(R u74 Z1343 74),Z4711,Z7728,(R u74 Z1343 74)⟩,⟨Z2022,Z5393,Z2022,Z2022⟩,⟨(R Z2785 u114 114),Z6126,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z378,Z3707,(R Z7029 u70 70),Z378⟩,⟨(R u32 Z1533 32),Z4902,Z7814,(R u32 Z1533 32)⟩,⟨(R u74 Z2180 74),Z5578,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2979,Z6499,Z2979,Z2979⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z3868,(R Z7314 u82 82),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4981,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2317 u13 13),Z5772,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3134,Z6614,Z3134,Z3134⟩⟩,⟨⟨Z1121,Z4299,(R Z7535 u82 82),Z1121⟩,⟨(R Z1894 u53 53),Z5196,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u48 Z2461 48),Z5946,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6778,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3560,(R (R Z6954 u70 70) u82 82),(R u1 Z195 1)⟩,⟨(R u83 Z1397 83),Z4743,Z7747,(R u83 Z1397 83)⟩,⟨(R u48 Z2048 48),Z5439,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2833,(R Z6238 u82 82),Z2833,Z2833⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3761,(R Z7089 u82 82),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1576 32),Z4923,Z7848,(R u32 Z1576 32)⟩,⟨Z2218,Z5643,Z2218,Z2218⟩,⟨(R (R Z3020 u51 51) u57 57),Z6533,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3886,Z7357,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z5013,Z1765,Z1765⟩,⟨(R u77 Z2339 77),Z5803,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3167,Z6644,Z3167,Z3167⟩⟩,⟨⟨(R u83 Z1192 83),Z4375,(R Z7551 u82 82),(R u83 Z1192 83)⟩,⟨Z1930,Z5270,Z1930,Z1930⟩,⟨(R u112 Z2485 112),Z6000,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3337,Z6833,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z267,Z3632,(R Z6993 u70 70),Z267⟩,⟨(R u96 Z1444 96),Z4799,Z7771,(R u96 Z1444 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5503,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2867,(R Z6365 u82 82),Z2867,Z2867⟩⟩,⟨⟨(R Z563 u67 67),Z3810,Z7130,(R Z563 u67 67)⟩,⟨(R u32 Z1627 32),Z4939,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2238,Z5701,Z2238,Z2238⟩,⟨Z3052,Z6556,Z3052,Z3052⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4047,Z7376,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1830,Z5042,Z1830,Z1830⟩,⟨(R u112 Z2376 112),Z5836,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3208,Z6704,Z3208,Z3208⟩⟩,⟨⟨(R u96 Z1236 96),Z4532,Z7689,(R u96 Z1236 96)⟩,⟨Z1971,Z5310,Z1971,Z1971⟩,⟨Z2671,(R (R Z6046 u70 70) u82 82),Z2671,Z2671⟩,⟨Z3390,Z6855,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3458,(R Z6891 u70 70),(R u65 Z30 65)⟩,⟨Z1311,Z4659,Z7710,Z1311⟩,⟨Z2007,Z5368,Z2007,Z2007⟩,⟨Z2754,(R Z6086 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R Z348 u67 67),Z3670,(R Z7014 u70 70),(R Z348 u67 67)⟩,⟨Z1505,Z4868,Z7799,Z1505⟩,⟨(R Z2162 u10 10),Z5548,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2942,(R Z6391 u82 82),Z2942,Z2942⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z3852,Z7151,(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1655 96),Z4968,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2281 112),Z5746,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,Z6592,Z3101,Z3101⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4175,(R Z7523 u82 82),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1860,Z5156,Z1860,Z1860⟩,⟨(R u112 Z2428 112),Z5868,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3259,Z6739,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3522,(R Z6926 u70 70),(R Z164 u3 3)⟩,⟨Z1360,Z4720,Z7735,Z1360⟩,⟨Z2026,Z5403,Z2026,Z2026⟩,⟨Z2796,Z6136,Z2796,Z2796⟩⟩,⟨⟨(R Z401 u70 70),Z3715,(R Z7035 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1548 96),Z4906,Z7820,(R u96 Z1548 96)⟩,⟨Z2191,Z5582,Z2191,Z2191⟩,⟨Z2988,Z6506,Z2988,Z2988⟩⟩,⟨⟨(R Z746 u13 13),Z3872,(R Z7318 u82 82),(R Z746 u13 13)⟩,⟨Z1727,Z4992,Z1727,Z1727⟩,⟨Z2326,Z5777,Z2326,Z2326⟩,⟨Z3151,Z6622,Z3151,Z3151⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4327,(R Z7539 u82 82),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1901,Z5205,Z1901,Z1901⟩,⟨(R u112 Z2473 112),Z5960,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3320,(R Z6798 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3566,(R (R Z6958 u70 70) u82 82),(R u1 Z207 1)⟩,⟨(R u83 Z1403 83),Z4760,Z7751,(R u83 Z1403 83)⟩,⟨(R u112 Z2064 112),Z5473,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2838 u115 115),Z6266,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z522,Z3765,(R Z7093 u82 82),Z522⟩,⟨(R u32 Z1581 32),Z4927,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2226,Z5652,Z2226,Z2226⟩,⟨Z3029,Z6538,Z3029,Z3029⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4003,Z7361,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5019,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2348,Z5811,Z2348,Z2348⟩,⟨Z3181,Z6656,Z3181,Z3181⟩⟩,⟨⟨(R u32 Z1206 32),Z4403,(R Z7555 u82 82),(R u32 Z1206 32)⟩,⟨Z1936,Z5277,Z1936,Z1936⟩,⟨(R u113 Z2516 113),Z6008,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,Z6838,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z300,Z3641,(R Z6997 u70 70),Z300⟩,⟨(R u96 Z1451 96),Z4807,Z7775,(R u96 Z1451 96)⟩,⟨Z2115,Z5507,Z2115,Z2115⟩,⟨Z2878,(R Z6370 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R Z588 u10 10),Z3820,Z7135,(R Z588 u10 10)⟩,⟨(R u32 Z1634 32),Z4943,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2242,Z5707,Z2242,Z2242⟩,⟨Z3060,Z6564,Z3060,Z3060⟩⟩,⟨⟨Z1002,Z4060,Z7380,Z1002⟩,⟨Z1840,Z5050,Z1840,Z1840⟩,⟨(R u112 Z2386 112),Z5848,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3223,(R Z6715 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u96 Z1244 96),Z4575,Z7693,(R u96 Z1244 96)⟩,⟨(R Z1975 u70 70),Z5319,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6061 u70 70),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3422,Z6859,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3467,(R Z6895 u70 70),(R u1 Z39 1)⟩,⟨Z1325,Z4680,Z7717,Z1325⟩,⟨Z2014,Z5374,Z2014,Z2014⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6096 u70 70),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z353,Z3677,(R Z7018 u70 70),Z353⟩,⟨Z1519,Z4882,Z7804,Z1519⟩,⟨(R u74 Z2169 74),Z5562,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2962,(R Z6398 u82 82),Z2962,Z2962⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z3856,Z7165,(R u77 (R Z670 u73 73) 77)⟩,⟨Z1659,Z4972,Z1659,Z1659⟩,⟨Z2292,Z5751,Z2292,Z2292⟩,⟨Z3108,Z6601,Z3108,Z3108⟩⟩,⟨⟨(R u21 Z1099 21),Z4199,(R Z7527 u82 82),(R u21 Z1099 21)⟩,⟨Z1866,Z5179,Z1866,Z1866⟩,⟨(R u112 Z2432 112),Z5872,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3264,(R Z6765 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z186,Z3530,(R Z6930 u70 70),Z186⟩,⟨Z1376,Z4728,Z7739,Z1376⟩,⟨Z2030,Z5413,Z2030,Z2030⟩,⟨(R (R Z2809 u51 51) u53 53),Z6146,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z497 74),Z3737,Z7059,(R u74 Z497 74)⟩,⟨(R u96 Z1558 96),Z4912,Z7825,(R u96 Z1558 96)⟩,⟨Z2202,Z5588,Z2202,Z2202⟩,⟨(R Z2996 u114 114),Z6514,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u77 Z761 77),Z3876,Z7345,(R u77 Z761 77)⟩,⟨(R Z1735 u50 50),Z4996,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u77 Z2330 77),Z5784,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3155,Z6628,Z3155,Z3155⟩⟩,⟨⟨(R u21 Z1152 21),Z4348,(R Z7543 u82 82),(R u21 Z1152 21)⟩,⟨Z1919,Z5225,Z1919,Z1919⟩,⟨(R u112 Z2477 112),(R Z5975 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3324,(R Z6802 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3613,(R Z6985 u70 70),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1413,Z4770,Z7759,Z1413⟩,⟨(R u112 Z2071 112),Z5479,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2846,Z6276,Z2846,Z2846⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3773,Z7120,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),Z4931,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2230,Z5669,Z2230,Z2230⟩,⟨Z3038,Z6542,Z3038,Z3038⟩⟩,⟨⟨Z900,Z4023,Z7367,Z900⟩,⟨(R (R Z1814 u67 67) u115 115),Z5030,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2352 48),Z5816,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3190,Z6672,Z3190,Z3190⟩⟩,⟨⟨(R u32 Z1215 32),Z4455,(R Z7560 u82 82),(R u32 Z1215 32)⟩,⟨Z1950,Z5289,Z1950,Z1950⟩,⟨Z2645,Z6024,Z2645,Z2645⟩,⟨Z3372,Z6844,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z320,Z3647,(R Z7001 u70 70),Z320⟩,⟨(R u96 Z1458 96),Z4816,Z7779,(R u96 Z1458 96)⟩,⟨(R Z2133 u73 73),Z5518,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2891,(R Z6375 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z605 74),Z3824,Z7139,(R u74 Z605 74)⟩,⟨(R u96 Z1643 96),Z4947,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2253 48),Z5715,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3068,Z6570,Z3068,Z3068⟩⟩,⟨⟨(R Z1014 u19 19),Z4072,Z7395,(R Z1014 u19 19)⟩,⟨Z1846,Z5056,Z1846,Z1846⟩,⟨(R u112 Z2390 112),Z5853,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3232,(R Z6722 u70 70),Z3232,Z3232⟩⟩,⟨⟨Z1255,Z4587,Z7698,Z1255⟩,⟨Z1980,Z5336,Z1980,Z1980⟩,⟨(R Z2679 u115 115),(R Z6066 u70 70),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3428,Z6863,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3493,(R Z6899 u70 70),Z141⟩,⟨(R u74 Z1336 74),Z4695,Z7722,(R u74 Z1336 74)⟩,⟨Z2018,Z5379,Z2018,Z2018⟩,⟨Z2774,(R Z6113 u82 82),Z2774,Z2774⟩⟩,⟨⟨Z359,Z3701,(R Z7023 u70 70),Z359⟩,⟨(R u32 Z1523 32),Z4897,Z7810,(R u32 Z1523 32)⟩,⟨Z2176,Z5569,Z2176,Z2176⟩,⟨(R (R Z2970 u50 50) u57 57),Z6495,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z3861,(R Z7310 u82 82),(R (R Z694 u10 10) u13 13)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4976,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2307,Z5764,Z2307,Z2307⟩,⟨(R (R Z3130 u53 53) u57 57),Z6605,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u21 Z1103 21),Z4251,(R Z7531 u82 82),(R u21 Z1103 21)⟩,⟨Z1873,Z5191,Z1873,Z1873⟩,⟨(R u112 Z2436 112),Z5926,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6771,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3553,(R (R Z6950 u70 70) u82 82),(R (R Z190 u66 66) u67 67)⟩,⟨Z1389,Z4734,Z7743,Z1389⟩,⟨(R u48 Z2039 48),Z5423,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2821,Z6160,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3756,(R Z7085 u82 82),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1572,Z4918,Z7835,Z1572⟩,⟨Z2208,Z5616,Z2208,Z2208⟩,⟨Z3005,Z6520,Z3005,Z3005⟩⟩,⟨⟨Z775,Z3881,Z7353,Z775⟩,⟨(R Z1759 u114 114),Z5001,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u77 Z2334 77),Z5788,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3163,Z6637,Z3163,Z3163⟩⟩,⟨⟨(R Z1173 u19 19),Z4359,(R Z7547 u82 82),(R Z1173 u19 19)⟩,⟨Z1924,Z5237,Z1924,Z1924⟩,⟨(R u112 Z2481 112),Z5992,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3328,Z6829,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z262,Z3617,(R Z6989 u70 70),Z262⟩,⟨(R u32 Z1426 32),Z4780,Z7765,(R u32 Z1426 32)⟩,⟨Z2083,Z5487,Z2083,Z2083⟩,⟨Z2861,(R Z6358 u82 82),Z2861,Z2861⟩⟩,⟨⟨Z557,Z3795,Z7126,Z557⟩,⟨(R u96 Z1605 96),Z4935,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2234,Z5692,Z2234,Z2234⟩,⟨(R Z3047 u115 115),Z6548,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4035,Z7372,(R (R Z907 u17 17) u50 50)⟩,⟨Z1821,Z5034,Z1821,Z1821⟩,⟨(R u48 Z2362 48),Z5832,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3201,Z6688,Z3201,Z3201⟩⟩,⟨⟨(R u32 Z1221 32),Z4503,(R Z7564 u82 82),(R u32 Z1221 32)⟩,⟨Z1956,Z5298,Z1956,Z1956⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6032 u70 70),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3382,Z6851,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3654,(R Z7005 u70 70),(R Z326 u3 3)⟩,⟨Z1479,Z4823,Z7786,Z1479⟩,⟨Z2138,Z5536,Z2138,Z2138⟩,⟨(R u113 Z2927 113),(R Z6380 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u77 Z647 77),Z3828,Z7143,(R u77 Z647 77)⟩,⟨(R u96 Z1647 96),Z4951,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2260 48),Z5734,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3078,Z6574,Z3078,Z3078⟩⟩,⟨⟨(R u83 Z1023 83),Z4092,(R Z7515 u82 82),(R u83 Z1023 83)⟩,⟨Z1851,Z5078,Z1851,Z1851⟩,⟨(R u48 Z2404 48),Z5859,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3248,(R Z6726 u70 70),Z3248,Z3248⟩⟩,⟨⟨Z1281,Z4611,Z7702,Z1281⟩,⟨Z1990,Z5344,Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R Z6072 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3434,Z6870,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3454,(R Z6885 u70 70),(R u1 Z7 1)⟩,⟨(R (R Z1305 u73 73) u81 81),Z4643,Z7707,(R (R Z1305 u73 73) u81 81)⟩,⟨Z1998,Z5358,Z1998,Z1998⟩,⟨Z2748,(R Z6082 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z341,Z3665,(R Z7011 u70 70),Z341⟩,⟨Z1499,Z4853,Z7795,Z1499⟩,⟨Z2157,Z5545,Z2157,Z2157⟩,⟨(R u113 Z2936 113),(R Z6388 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u77 Z659 77),Z3842,Z7148,(R u77 Z659 77)⟩,⟨(R u96 Z1652 96),Z4960,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2275 112),Z5742,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3093,Z6584,Z3093,Z3093⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4164,(R Z7520 u82 82),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1857,Z5107,Z1857,Z1857⟩,⟨(R u48 Z2409 48),Z5865,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3253,(R Z6734 u82 82),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z159,Z3517,(R Z6923 u70 70),Z159⟩,⟨(R u74 Z1349 74),Z4715,Z7729,(R u74 Z1349 74)⟩,⟨Z2023,Z5394,Z2023,Z2023⟩,⟨(R Z2786 u114 114),Z6130,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z379,Z3708,(R Z7031 u70 70),Z379⟩,⟨(R u32 Z1534 32),Z4903,Z7815,(R u32 Z1534 32)⟩,⟨(R u74 Z2182 74),Z5579,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2982,Z6500,Z2982,Z2982⟩⟩,⟨⟨Z724,Z3869,(R Z7315 u82 82),Z724⟩,⟨Z1712,Z4983,Z1712,Z1712⟩,⟨(R Z2318 u13 13),Z5773,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3141,Z6616,Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4303,(R Z7536 u82 82),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R Z1896 u53 53),Z5197,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u48 Z2465 48),(R Z5954 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3317,(R Z6795 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3561,(R (R Z6955 u70 70) u82 82),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u83 Z1400 83),Z4746,Z7748,(R u83 Z1400 83)⟩,⟨(R u48 Z2050 48),Z5453,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2834 u115 115),Z6254,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z512,Z3762,(R Z7090 u82 82),Z512⟩,⟨(R u32 Z1578 32),Z4924,Z7850,(R u32 Z1578 32)⟩,⟨Z2219,Z5646,Z2219,Z2219⟩,⟨(R (R Z3021 u51 51) u57 57),Z6534,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3975,Z7358,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z5015,Z1770,Z1770⟩,⟨(R u77 Z2340 77),Z5805,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3168,Z6646,Z3168,Z3168⟩⟩,⟨⟨(R u83 Z1193 83),Z4383,(R Z7552 u82 82),(R u83 Z1193 83)⟩,⟨Z1931,Z5271,Z1931,Z1931⟩,⟨(R u112 Z2487 112),Z6002,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3339,Z6834,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z269,Z3635,(R Z6994 u70 70),Z269⟩,⟨(R u96 Z1445 96),Z4801,Z7772,(R u96 Z1445 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5504,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2869,(R Z6366 u82 82),Z2869,Z2869⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3813,Z7132,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1628 32),Z4940,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2239,Z5703,Z2239,Z2239⟩,⟨Z3054,Z6558,Z3054,Z3054⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4055,Z7377,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1832,Z5044,Z1832,Z1832⟩,⟨(R u112 Z2377 112),Z5837,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3210,Z6708,Z3210,Z3210⟩⟩,⟨⟨(R u96 Z1238 96),Z4543,Z7690,(R u96 Z1238 96)⟩,⟨(R Z1972 u70 70),Z5311,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2672,(R (R Z6048 u70 70) u82 82),Z2672,Z2672⟩,⟨Z3394,Z6856,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3460,(R Z6892 u70 70),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1314,Z4663,Z7712,Z1314⟩,⟨Z2009,Z5371,Z2009,Z2009⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6088 u70 70),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z349 u67 67),Z3672,(R Z7015 u70 70),(R Z349 u67 67)⟩,⟨(R u77 Z1508 77),Z4870,Z7800,(R u77 Z1508 77)⟩,⟨Z2164,Z5550,Z2164,Z2164⟩,⟨Z2946,(R Z6392 u82 82),Z2946,Z2946⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z3853,Z7153,(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1656 96),Z4969,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2285 112),Z5748,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,Z6596,Z3103,Z3103⟩⟩,⟨⟨Z1095,Z4184,(R Z7524 u82 82),Z1095⟩,⟨Z1863,Z5157,Z1863,Z1863⟩,⟨(R u112 Z2429 112),Z5869,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3260,Z6740,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3524,(R Z6927 u70 70),(R Z165 u3 3)⟩,⟨Z1363,Z4723,Z7736,Z1363⟩,⟨Z2027,Z5405,Z2027,Z2027⟩,⟨Z2797,Z6138,Z2797,Z2797⟩⟩,⟨⟨(R Z403 u70 70),Z3716,(R Z7036 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1549 96),Z4907,Z7821,(R u96 Z1549 96)⟩,⟨Z2192,Z5584,Z2192,Z2192⟩,⟨Z2991,Z6508,Z2991,Z2991⟩⟩,⟨⟨(R Z747 u13 13),Z3873,(R Z7319 u82 82),(R Z747 u13 13)⟩,⟨Z1730,Z4993,Z1730,Z1730⟩,⟨Z2327,Z5778,Z2327,Z2327⟩,⟨Z3152,Z6623,Z3152,Z3152⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4336,(R Z7540 u82 82),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z1906,Z5212,Z1906,Z1906⟩,⟨(R u112 Z2474 112),Z5968,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3321,(R Z6799 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3572,(R Z6982 u70 70),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u83 Z1404 83),Z4762,Z7752,(R u83 Z1404 83)⟩,⟨(R u112 Z2065 112),Z5476,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2839 u115 115),Z6270,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z531,Z3767,(R Z7094 u82 82),Z531⟩,⟨(R u32 Z1582 32),Z4928,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2227,Z5653,Z2227,Z2227⟩,⟨Z3031,Z6539,Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4011,Z7362,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5020,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2349 48),Z5812,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3182,Z6660,Z3182,Z3182⟩⟩,⟨⟨(R u32 Z1209 32),Z4411,(R Z7556 u82 82),(R u32 Z1209 32)⟩,⟨Z1943,Z5281,Z1943,Z1943⟩,⟨(R u113 Z2518 113),Z6012,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3353,Z6839,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z308,Z3642,(R Z6998 u70 70),Z308⟩,⟨(R u96 Z1452 96),Z4808,Z7776,(R u96 Z1452 96)⟩,⟨Z2121,Z5508,Z2121,Z2121⟩,⟨Z2879,(R Z6372 u82 82),Z2879,Z2879⟩⟩,⟨⟨Z590,Z3821,Z7136,Z590⟩,⟨(R u32 Z1636 32),Z4944,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2243 48),Z5711,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3061,Z6566,Z3061,Z3061⟩⟩,⟨⟨Z1005,Z4063,Z7388,Z1005⟩,⟨Z1843,Z5052,Z1843,Z1843⟩,⟨(R u112 Z2387 112),Z5849,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3224,(R (R Z6717 u70 70) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u96 Z1245 96),Z4579,Z7695,(R u96 Z1245 96)⟩,⟨(R Z1976 u70 70),Z5323,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6062 u70 70),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3424,Z6860,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3488,(R Z6896 u70 70),(R u1 Z41 1)⟩,⟨(R Z1328 u10 10),Z4683,Z7718,(R Z1328 u10 10)⟩,⟨Z2015,Z5375,Z2015,Z2015⟩,⟨Z2763,(R Z6098 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z354,Z3684,(R Z7019 u70 70),Z354⟩,⟨(R u32 Z1520 32),Z4888,Z7805,(R u32 Z1520 32)⟩,⟨Z2170,Z5563,Z2170,Z2170⟩,⟨Z2965,(R Z6400 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z671,Z3857,Z7170,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4973,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2295,Z5752,Z2295,Z2295⟩,⟨Z3109,Z6602,Z3109,Z3109⟩⟩,⟨⟨(R u21 Z1100 21),Z4207,(R Z7528 u82 82),(R u21 Z1100 21)⟩,⟨Z1869,Z5183,Z1869,Z1869⟩,⟨(R u112 Z2433 112),Z5883,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6768,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3531,(R Z6931 u70 70),Z187⟩,⟨Z1379,Z4731,Z7740,Z1379⟩,⟨(R u48 Z2032 48),Z5414,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6148,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z498 74),Z3738,Z7060,(R u74 Z498 74)⟩,⟨(R u96 Z1559 96),Z4913,Z7827,(R u96 Z1559 96)⟩,⟨Z2203,Z5597,Z2203,Z2203⟩,⟨(R Z2997 u114 114),Z6516,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u77 Z763 77),Z3878,Z7347,(R u77 Z763 77)⟩,⟨(R Z1736 u50 50),Z4997,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u77 Z2331 77),Z5785,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3156,Z6632,Z3156,Z3156⟩⟩,⟨⟨(R u21 Z1162 21),Z4351,(R Z7544 u82 82),(R u21 Z1162 21)⟩,⟨Z1920,Z5227,Z1920,Z1920⟩,⟨(R u112 Z2478 112),(R Z5976 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3325,(R Z6803 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z259,Z3614,(R Z6986 u70 70),Z259⟩,⟨(R u32 Z1414 32),Z4774,Z7761,(R u32 Z1414 32)⟩,⟨(R u112 Z2073 112),Z5480,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2847,Z6284,Z2847,Z2847⟩⟩,⟨⟨Z544,Z3774,Z7121,Z544⟩,⟨(R u96 Z1602 96),Z4932,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2231,Z5671,Z2231,Z2231⟩,⟨Z3041,Z6543,Z3041,Z3041⟩⟩,⟨⟨(R Z904 u17 17),Z4027,Z7368,(R Z904 u17 17)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5031,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2359 48),Z5824,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3191,Z6676,Z3191,Z3191⟩⟩,⟨⟨(R u32 Z1216 32),Z4463,(R Z7561 u82 82),(R u32 Z1216 32)⟩,⟨Z1951,Z5290,Z1951,Z1951⟩,⟨Z2646,(R Z6029 u70 70),Z2646,Z2646⟩,⟨Z3373,Z6845,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3649,(R Z7002 u70 70),(R Z321 u3 3)⟩,⟨Z1466,Z4817,Z7780,Z1466⟩,⟨(R Z2134 u73 73),Z5519,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2892,(R Z6376 u82 82),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z606 74),Z3825,Z7140,(R u74 Z606 74)⟩,⟨(R u96 Z1644 96),Z4948,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2254 48),Z5716,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3074,Z6571,Z3074,Z3074⟩⟩,⟨⟨Z1015,Z4076,(R Z7512 u82 82),Z1015⟩,⟨Z1847,Z5058,Z1847,Z1847⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨Z3234,(R Z6723 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4588,Z7699,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1981,Z5337,Z1981,Z1981⟩,⟨(R u113 Z2708 113),(R Z6067 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3430,Z6865,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3495,(R Z6900 u70 70),Z152⟩,⟨Z1337,Z4699,Z7723,Z1337⟩,⟨Z2019,Z5380,Z2019,Z2019⟩,⟨(R Z2781 u114 114),(R Z6114 u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z360,Z3703,(R Z7024 u70 70),Z360⟩,⟨(R u32 Z1530 32),Z4899,Z7811,(R u32 Z1530 32)⟩,⟨(R u74 Z2177 74),Z5570,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6496,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z695 u13 13),Z3862,(R Z7311 u82 82),(R Z695 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4977,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2309,Z5765,Z2309,Z2309⟩,⟨(R (R Z3131 u53 53) u57 57),Z6607,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u21 Z1104 21),Z4255,(R Z7532 u82 82),(R u21 Z1104 21)⟩,⟨Z1886,Z5192,Z1886,Z1886⟩,⟨(R u112 Z2437 112),Z5930,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6772,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3555,(R (R Z6951 u70 70) u82 82),(R (R Z191 u66 66) u67 67)⟩,⟨Z1390,Z4736,Z7744,Z1390⟩,⟨(R u48 Z2041 48),Z5427,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2822,Z6162,Z2822,Z2822⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3758,(R Z7086 u82 82),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),Z4920,Z7838,(R u32 Z1573 32)⟩,⟨Z2209,Z5628,Z2209,Z2209⟩,⟨Z3006,Z6524,Z3006,Z3006⟩⟩,⟨⟨Z777,Z3882,Z7354,Z777⟩,⟨(R (R Z1761 u66 66) u114 114),Z5002,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u77 Z2336 77),Z5790,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3164,Z6639,Z3164,Z3164⟩⟩,⟨⟨(R u83 Z1180 83),Z4363,(R Z7548 u82 82),(R u83 Z1180 83)⟩,⟨Z1925,Z5258,Z1925,Z1925⟩,⟨(R u112 Z2482 112),Z5994,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3331,Z6830,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z263,Z3618,(R Z6990 u70 70),Z263⟩,⟨(R u32 Z1431 32),Z4781,Z7766,(R u32 Z1431 32)⟩,⟨Z2084,Z5499,Z2084,Z2084⟩,⟨Z2864,(R Z6361 u82 82),Z2864,Z2864⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3797,Z7127,(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),Z4936,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2235,Z5693,Z2235,Z2235⟩,⟨(R Z3049 u115 115),Z6550,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4039,Z7373,(R (R Z908 u17 17) u50 50)⟩,⟨Z1822,Z5035,Z1822,Z1822⟩,⟨(R u48 Z2363 48),Z5833,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3205,Z6692,Z3205,Z3205⟩⟩,⟨⟨(R u96 Z1229 96),Z4507,(R Z7565 u82 82),(R u96 Z1229 96)⟩,⟨Z1958,Z5303,Z1958,Z1958⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6038 u70 70),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3384,Z6852,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z329,Z3656,(R Z7006 u70 70),Z329⟩,⟨(R u21 Z1481 21),Z4824,Z7788,(R u21 Z1481 21)⟩,⟨Z2142,Z5541,Z2142,Z2142⟩,⟨(R u113 Z2928 113),(R Z6384 u82 82),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u77 Z648 77),Z3829,Z7144,(R u77 Z648 77)⟩,⟨(R u96 Z1648 96),Z4952,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2261 48),Z5737,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3080,Z6575,Z3080,Z3080⟩⟩,⟨⟨(R u83 Z1024 83),Z4100,(R Z7516 u82 82),(R u83 Z1024 83)⟩,⟨Z1852,Z5094,Z1852,Z1852⟩,⟨(R u48 Z2405 48),Z5861,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3249,(R Z6727 u70 70),Z3249,Z3249⟩⟩,⟨⟨Z1284,Z4615,Z7703,Z1284⟩,⟨Z1991,Z5346,Z1991,Z1991⟩,⟨(R u113 Z2719 113),(R Z6074 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3436,Z6872,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3455,(R (R Z6887 u70 70) u82 82),(R u1 Z14 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4644,Z7708,(R (R Z1306 u73 73) u81 81)⟩,⟨Z1999,Z5360,Z1999,Z1999⟩,⟨Z2749,(R Z6084 u70 70),Z2749,Z2749⟩⟩,⟨⟨Z346,Z3666,(R Z7012 u70 70),Z346⟩,⟨(R u77 Z1502 77),Z4860,Z7797,(R u77 Z1502 77)⟩,⟨(R Z2158 u10 10),Z5546,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2937 113),(R Z6389 u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u77 Z660 77),Z3847,Z7149,(R u77 Z660 77)⟩,⟨(R u96 Z1653 96),Z4966,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2279 112),Z5743,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3099,Z6586,Z3099,Z3099⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4168,(R Z7521 u82 82),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1858,Z5137,Z1858,Z1858⟩,⟨(R u48 Z2410 48),Z5866,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3255,Z6737,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z160,Z3519,(R Z6924 u70 70),Z160⟩,⟨(R u74 Z1352 74),Z4716,Z7733,(R u74 Z1352 74)⟩,⟨Z2024,Z5396,Z2024,Z2024⟩,⟨Z2787,Z6132,Z2787,Z2787⟩⟩,⟨⟨Z385,Z3710,(R Z7032 u70 70),Z385⟩,⟨(R u32 Z1535 32),Z4904,Z7818,(R u32 Z1535 32)⟩,⟨Z2183,Z5580,Z2183,Z2183⟩,⟨Z2984,Z6502,Z2984,Z2984⟩⟩,⟨⟨Z741,Z3870,(R Z7316 u82 82),Z741⟩,⟨Z1723,Z4985,Z1723,Z1723⟩,⟨(R Z2319 u13 13),Z5774,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3147,Z6620,Z3147,Z3147⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4307,(R Z7537 u82 82),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z1897 u53 53),Z5198,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u48 Z2471 48),(R Z5956 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3318,(R Z6796 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3563,(R (R Z6956 u70 70) u82 82),(R u1 Z201 1)⟩,⟨(R u83 Z1401 83),Z4751,Z7749,(R u83 Z1401 83)⟩,⟨(R u112 Z2058 112),Z5455,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2835 u115 115),Z6262,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z518,Z3763,(R Z7091 u82 82),Z518⟩,⟨(R u32 Z1579 32),Z4925,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2223,Z5649,Z2223,Z2223⟩,⟨(R (R Z3023 u51 51) u57 57),Z6536,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3983,Z7359,(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1787 u3 3),Z5016,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u77 Z2341 77),Z5807,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3175,Z6648,Z3175,Z3175⟩⟩,⟨⟨(R Z1198 u85 85),Z4384,(R Z7553 u82 82),(R Z1198 u85 85)⟩,⟨Z1932,Z5272,Z1932,Z1932⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6004,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3341,Z6835,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z270,Z3637,(R Z6995 u70 70),Z270⟩,⟨(R u96 Z1446 96),Z4804,Z7773,(R u96 Z1446 96)⟩,⟨Z2110,Z5505,Z2110,Z2110⟩,⟨Z2870,(R Z6367 u82 82),Z2870,Z2870⟩⟩,⟨⟨Z565,Z3816,Z7133,Z565⟩,⟨(R u32 Z1629 32),Z4941,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2240,Z5704,Z2240,Z2240⟩,⟨Z3055,Z6560,Z3055,Z3055⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4056,Z7378,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1834,Z5046,Z1834,Z1834⟩,⟨(R u112 Z2378 112),Z5842,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3211,Z6712,Z3211,Z3211⟩⟩,⟨⟨(R u96 Z1241 96),Z4551,Z7691,(R u96 Z1241 96)⟩,⟨(R Z1973 u70 70),Z5312,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2673,(R Z6058 u70 70),Z2673,Z2673⟩,⟨Z3395,Z6857,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3462,(R Z6893 u70 70),(R u1 Z36 1)⟩,⟨Z1316,Z4667,Z7713,Z1316⟩,⟨Z2010,Z5372,Z2010,Z2010⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6092 u70 70),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z3674,(R Z7016 u70 70),(R Z351 u67 67)⟩,⟨(R u77 Z1511 77),Z4877,Z7801,(R u77 Z1511 77)⟩,⟨Z2167,Z5560,Z2167,Z2167⟩,⟨Z2958,(R Z6394 u82 82),Z2958,Z2958⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z3854,Z7157,(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1657 96),Z4970,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2286 112),Z5749,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3104,Z6598,Z3104,Z3104⟩⟩,⟨⟨(R u21 Z1096 21),Z4187,(R Z7525 u82 82),(R u21 Z1096 21)⟩,⟨Z1864,Z5161,Z1864,Z1864⟩,⟨(R u112 Z2430 112),Z5870,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3261,Z6741,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z184,Z3525,(R Z6928 u70 70),Z184⟩,⟨Z1364,Z4724,Z7737,Z1364⟩,⟨Z2028,Z5410,Z2028,Z2028⟩,⟨Z2807,Z6140,Z2807,Z2807⟩⟩,⟨⟨Z404,Z3733,(R Z7054 u82 82),Z404⟩,⟨(R u96 Z1556 96),Z4910,Z7822,(R u96 Z1556 96)⟩,⟨Z2193,Z5585,Z2193,Z2193⟩,⟨(R Z2993 u114 114),Z6510,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z748 u13 13),Z3874,Z7343,(R Z748 u13 13)⟩,⟨(R Z1733 u50 50),Z4994,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u77 Z2328 77),Z5781,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3153,Z6624,Z3153,Z3153⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4339,(R Z7541 u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1911,Z5213,Z1911,Z1911⟩,⟨(R u112 Z2475 112),(R Z5973 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3322,(R Z6800 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3589,(R Z6983 u70 70),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u83 Z1406 83),Z4767,Z7753,(R u83 Z1406 83)⟩,⟨(R u112 Z2067 112),Z5477,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,Z6272,Z2840,Z2840⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3769,Z7118,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),Z4929,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2228,Z5662,Z2228,Z2228⟩,⟨Z3032,Z6540,Z3032,Z3032⟩⟩,⟨⟨Z894,Z4015,Z7364,Z894⟩,⟨Z1796,Z5021,Z1796,Z1796⟩,⟨(R u48 Z2350 48),Z5813,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3184,Z6664,Z3184,Z3184⟩⟩,⟨⟨(R u32 Z1210 32),Z4415,(R Z7557 u82 82),(R u32 Z1210 32)⟩,⟨Z1944,Z5286,Z1944,Z1944⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6016,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3357,Z6840,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z309,Z3644,(R Z6999 u70 70),Z309⟩,⟨(R u96 Z1456 96),Z4809,Z7777,(R u96 Z1456 96)⟩,⟨Z2130,Z5511,Z2130,Z2130⟩,⟨Z2887,(R Z6373 u82 82),Z2887,Z2887⟩⟩,⟨⟨(R Z591 u10 10),Z3822,Z7137,(R Z591 u10 10)⟩,⟨(R u32 Z1639 32),Z4945,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2247 48),Z5712,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3066,Z6568,Z3066,Z3066⟩⟩,⟨⟨Z1008,Z4067,Z7390,Z1008⟩,⟨Z1844,Z5053,Z1844,Z1844⟩,⟨(R u112 Z2388 112),Z5851,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3228,(R Z6720 u70 70),Z3228,Z3228⟩⟩,⟨⟨(R u96 Z1247 96),Z4583,Z7696,(R u96 Z1247 96)⟩,⟨Z1977,Z5330,Z1977,Z1977⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6064 u70 70),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3425,Z6861,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3489,(R Z6897 u70 70),(R u1 Z42 1)⟩,⟨(R Z1330 u10 10),Z4688,Z7719,(R Z1330 u10 10)⟩,⟨Z2016,Z5376,Z2016,Z2016⟩,⟨Z2768,(R Z6100 u70 70),Z2768,Z2768⟩⟩,⟨⟨Z356,Z3697,(R Z7020 u70 70),Z356⟩,⟨(R u32 Z1521 32),Z4895,Z7806,(R u32 Z1521 32)⟩,⟨(R u74 Z2171 74),Z5564,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6493,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z3859,Z7172,(R (R Z692 u10 10) u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4974,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2300,Z5757,Z2300,Z2300⟩,⟨Z3115,Z6603,Z3115,Z3115⟩⟩,⟨⟨(R u21 Z1101 21),Z4239,(R Z7529 u82 82),(R u21 Z1101 21)⟩,⟨Z1870,Z5188,Z1870,Z1870⟩,⟨(R u112 Z2434 112),Z5914,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6769,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3533,(R (R Z6948 u70 70) u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1381 u19 19),Z4732,Z7741,(R Z1381 u19 19)⟩,⟨(R u48 Z2035 48),Z5417,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6152,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z501 74),Z3739,Z7066,(R u74 Z501 74)⟩,⟨(R u96 Z1560 96),Z4916,Z7828,(R u96 Z1560 96)⟩,⟨Z2204,Z5610,Z2204,Z2204⟩,⟨(R Z2998 u114 114),Z6517,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u77 Z764 77),Z3879,Z7351,(R u77 Z764 77)⟩,⟨(R Z1737 u50 50),Z4999,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2332,Z5786,Z2332,Z2332⟩,⟨Z3157,Z6634,Z3157,Z3157⟩⟩,⟨⟨(R u21 Z1163 21),Z4352,(R Z7545 u82 82),(R u21 Z1163 21)⟩,⟨Z1922,Z5231,Z1922,Z1922⟩,⟨(R u112 Z2479 112),Z5986,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3326,(R Z6804 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z260,Z3615,(R Z6987 u70 70),Z260⟩,⟨(R u32 Z1420 32),Z4775,Z7763,(R u32 Z1420 32)⟩,⟨(R u112 Z2074 112),Z5484,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2852,Z6288,Z2852,Z2852⟩⟩,⟨⟨Z545,Z3793,Z7122,Z545⟩,⟨(R u96 Z1603 96),Z4933,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2232,Z5678,Z2232,Z2232⟩,⟨Z3044,Z6544,Z3044,Z3044⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4028,Z7370,(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5032,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2360 48),Z5825,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3192,Z6680,Z3192,Z3192⟩⟩,⟨⟨(R u32 Z1218 32),Z4483,(R Z7562 u82 82),(R u32 Z1218 32)⟩,⟨Z1953,Z5291,Z1953,Z1953⟩,⟨Z2647,(R Z6030 u70 70),Z2647,Z2647⟩,⟨Z3375,Z6846,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3651,(R Z7003 u70 70),(R Z322 u3 3)⟩,⟨(R u21 Z1471 21),Z4818,Z7781,(R u21 Z1471 21)⟩,⟨(R Z2135 u73 73),Z5520,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2921 113),(R Z6377 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z616,Z3826,Z7141,Z616⟩,⟨(R u96 Z1645 96),Z4949,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2255 48),Z5721,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3075,Z6572,Z3075,Z3075⟩⟩,⟨⟨(R u83 Z1021 83),Z4084,(R Z7513 u82 82),(R u83 Z1021 83)⟩,⟨Z1848,Z5064,Z1848,Z1848⟩,⟨(R u48 Z2402 48),Z5856,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3235,(R Z6724 u70 70),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4591,Z7700,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1988,Z5340,Z1988,Z1988⟩,⟨(R u113 Z2712 113),(R Z6068 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3432,Z6866,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3496,(R (R Z6918 u70 70) u82 82),Z153⟩,⟨(R u74 Z1339 74),Z4703,Z7725,(R u74 Z1339 74)⟩,⟨Z2020,Z5381,Z2020,Z2020⟩,⟨(R Z2782 u114 114),(R Z6115 u82 82),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z366,Z3704,(R Z7025 u70 70),Z366⟩,⟨(R u32 Z1531 32),Z4900,Z7812,(R u32 Z1531 32)⟩,⟨(R u74 Z2178 74),Z5575,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2976,Z6497,Z2976,Z2976⟩⟩,⟨⟨(R Z697 u10 10),Z3863,(R Z7312 u82 82),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2312,Z5767,Z2312,Z2312⟩,⟨Z3132,Z6608,Z3132,Z3132⟩⟩,⟨⟨(R u21 Z1105 21),Z4275,(R Z7533 u82 82),(R u21 Z1105 21)⟩,⟨(R Z1892 u53 53),Z5193,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u48 Z2457 48),Z5934,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6774,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3557,(R (R Z6952 u70 70) u82 82),(R Z192 u67 67)⟩,⟨(R u83 Z1394 83),Z4737,Z7745,(R u83 Z1394 83)⟩,⟨(R u48 Z2044 48),Z5429,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2823,Z6166,Z2823,Z2823⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3759,(R Z7087 u82 82),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1574 32),Z4921,Z7839,(R u32 Z1574 32)⟩,⟨Z2211,Z5631,Z2211,Z2211⟩,⟨Z3009,Z6528,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3884,Z7355,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5004,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u77 Z2337 77),Z5792,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3165,Z6640,Z3165,Z3165⟩⟩,⟨⟨(R u83 Z1181 83),Z4364,(R Z7549 u82 82),(R u83 Z1181 83)⟩,⟨Z1927,Z5262,Z1927,Z1927⟩,⟨(R u112 Z2483 112),Z5996,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3333,Z6831,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z265,Z3619,(R Z6991 u70 70),Z265⟩,⟨(R u32 Z1432 32),Z4782,Z7769,(R u32 Z1432 32)⟩,⟨(R Z2105 u9 9),Z5500,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2865,(R Z6362 u82 82),Z2865,Z2865⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3799,Z7128,(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),Z4937,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2236,Z5697,Z2236,Z2236⟩,⟨(R Z3050 u115 115),Z6552,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u83 Z967 83),Z4043,Z7374,(R u83 Z967 83)⟩,⟨Z1824,Z5036,Z1824,Z1824⟩,⟨(R u48 Z2364 48),Z5834,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3206,Z6696,Z3206,Z3206⟩⟩,⟨⟨(R u96 Z1232 96),Z4511,(R Z7566 u82 82),(R u96 Z1232 96)⟩,⟨Z1962,Z5308,Z1962,Z1962⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6040 u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3385,Z6853,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z330,Z3658,(R Z7007 u70 70),Z330⟩,⟨(R u21 Z1484 21),Z4825,Z7792,(R u21 Z1484 21)⟩,⟨Z2144,Z5542,Z2144,Z2144⟩,⟨(R u113 Z2930 113),(R Z6385 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u77 Z652 77),Z3830,Z7145,(R u77 Z652 77)⟩,⟨(R u96 Z1649 96),Z4956,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2269 112),Z5738,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3081,Z6576,Z3081,Z3081⟩⟩,⟨⟨(R u83 Z1025 83),Z4119,(R Z7517 u82 82),(R u83 Z1025 83)⟩,⟨Z1853,Z5098,Z1853,Z1853⟩,⟨(R u48 Z2406 48),Z5862,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3250,(R Z6728 u70 70),Z3250,Z3250⟩⟩,⟨⟨Z1287,Z4619,Z7704,Z1287⟩,⟨Z1992,Z5353,Z1992,Z1992⟩,⟨(R u113 Z2724 113),(R Z6076 u70 70),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3437,Z6876,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3456,(R Z6890 u70 70),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1307,Z4647,Z7709,Z1307⟩,⟨Z2004,Z5362,Z2004,Z2004⟩,⟨Z2750,(R Z6085 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z347 u67 67),Z3668,(R Z7013 u70 70),(R Z347 u67 67)⟩,⟨(R u77 Z1504 77),Z4867,Z7798,(R u77 Z1504 77)⟩,⟨(R Z2159 u10 10),Z5547,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2939 113),(R Z6390 u82 82),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u77 Z664 77),Z3850,Z7150,(R u77 Z664 77)⟩,⟨(R u96 Z1654 96),Z4967,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2280 112),Z5744,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3100,Z6588,Z3100,Z3100⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4172,(R Z7522 u82 82),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1859,Z5139,Z1859,Z1859⟩,⟨(R u48 Z2411 48),Z5867,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3258,Z6738,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3521,(R Z6925 u70 70),(R Z163 u3 3)⟩,⟨(R Z1355 u82 82),Z4719,Z7734,(R Z1355 u82 82)⟩,⟨Z2025,Z5397,Z2025,Z2025⟩,⟨Z2795,Z6134,Z2795,Z2795⟩⟩,⟨⟨(R Z400 u70 70),Z3712,(R Z7033 u70 70),(R Z400 u70 70)⟩,⟨(R u96 Z1546 96),Z4905,Z7819,(R u96 Z1546 96)⟩,⟨Z2189,Z5581,Z2189,Z2189⟩,⟨Z2985,Z6504,Z2985,Z2985⟩⟩,⟨⟨Z742,Z3871,(R Z7317 u82 82),Z742⟩,⟨Z1725,Z4991,Z1725,Z1725⟩,⟨(R Z2321 u13 13),Z5776,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3150,Z6621,Z3150,Z3150⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4308,(R Z7538 u82 82),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z1899,Z5201,Z1899,Z1899⟩,⟨(R u112 Z2472 112),Z5958,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3319,(R Z6797 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3564,(R (R Z6957 u70 70) u82 82),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1402,Z4754,Z7750,Z1402⟩,⟨(R u112 Z2061 112),Z5459,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2836 u115 115),Z6264,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z519,Z3764,(R Z7092 u82 82),Z519⟩,⟨(R u32 Z1580 32),Z4926,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2224,Z5651,Z2224,Z2224⟩,⟨(R (R Z3025 u51 51) u57 57),Z6537,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3987,Z7360,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5018,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2342,Z5809,Z2342,Z2342⟩,⟨Z3180,Z6652,Z3180,Z3180⟩⟩,⟨⟨(R u32 Z1203 32),Z4400,(R Z7554 u82 82),(R u32 Z1203 32)⟩,⟨Z1934,Z5274,Z1934,Z1934⟩,⟨(R u113 Z2515 113),Z6006,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,Z6836,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z272,Z3639,(R Z6996 u70 70),Z272⟩,⟨(R u96 Z1450 96),Z4805,Z7774,(R u96 Z1450 96)⟩,⟨Z2112,Z5506,Z2112,Z2112⟩,⟨Z2872,(R Z6368 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z574,Z3817,Z7134,Z574⟩,⟨(R u32 Z1632 32),Z4942,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2241,Z5706,Z2241,Z2241⟩,⟨Z3056,Z6562,Z3056,Z3056⟩⟩,⟨⟨Z989,Z4059,Z7379,Z989⟩,⟨Z1839,Z5047,Z1839,Z1839⟩,⟨(R u112 Z2385 112),Z5846,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3222,(R Z6713 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u96 Z1242 96),Z4563,Z7692,(R u96 Z1242 96)⟩,⟨(R Z1974 u70 70),Z5317,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2674,(R Z6060 u70 70),Z2674,Z2674⟩,⟨Z3397,Z6858,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3464,(R Z6894 u70 70),(R u1 Z38 1)⟩,⟨Z1322,Z4671,Z7714,Z1322⟩,⟨Z2013,Z5373,Z2013,Z2013⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6094 u70 70),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z352 u67 67),Z3675,(R Z7017 u70 70),(R Z352 u67 67)⟩,⟨(R Z1514 u85 85),Z4880,Z7802,(R Z1514 u85 85)⟩,⟨Z2168,Z5561,Z2168,Z2168⟩,⟨Z2959,(R Z6396 u82 82),Z2959,Z2959⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z3855,Z7161,(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1658 96),Z4971,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2287 112),Z5750,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,Z6600,Z3105,Z3105⟩⟩,⟨⟨(R u21 Z1098 21),Z4195,(R Z7526 u82 82),(R u21 Z1098 21)⟩,⟨Z1865,Z5177,Z1865,Z1865⟩,⟨(R u112 Z2431 112),Z5871,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3262,Z6747,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z185,Z3528,(R Z6929 u70 70),Z185⟩,⟨Z1370,Z4727,Z7738,Z1370⟩,⟨Z2029,Z5411,Z2029,Z2029⟩,⟨(R (R Z2808 u51 51) u53 53),Z6142,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z405 u70 70),Z3735,Z7058,(R Z405 u70 70)⟩,⟨(R u96 Z1557 96),Z4911,Z7823,(R u96 Z1557 96)⟩,⟨Z2201,Z5586,Z2201,Z2201⟩,⟨(R Z2994 u114 114),Z6512,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z749,Z3875,Z7344,Z749⟩,⟨Z1734,Z4995,Z1734,Z1734⟩,⟨Z2329,Z5782,Z2329,Z2329⟩,⟨Z3154,Z6626,Z3154,Z3154⟩⟩,⟨⟨Z1148,Z4340,(R Z7542 u82 82),Z1148⟩,⟨Z1918,Z5214,Z1918,Z1918⟩,⟨(R u112 Z2476 112),(R Z5974 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3323,(R Z6801 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3591,(R Z6984 u70 70),(R u65 Z233 65)⟩,⟨Z1409,Z4769,Z7758,Z1409⟩,⟨(R u112 Z2070 112),Z5478,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2841,Z6274,Z2841,Z2841⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3771,Z7119,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z4930,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2229,Z5665,Z2229,Z2229⟩,⟨Z3035,Z6541,Z3035,Z3035⟩⟩,⟨⟨Z895,Z4019,Z7366,Z895⟩,⟨(R Z1812 u115 115),Z5029,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2351 48),Z5814,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3189,Z6668,Z3189,Z3189⟩⟩,⟨⟨(R u32 Z1212 32),Z4448,(R Z7559 u82 82),(R u32 Z1212 32)⟩,⟨Z1945,Z5288,Z1945,Z1945⟩,⟨Z2628,Z6020,Z2628,Z2628⟩,⟨Z3359,Z6841,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z310,Z3645,(R Z7000 u70 70),Z310⟩,⟨(R u96 Z1457 96),Z4812,Z7778,(R u96 Z1457 96)⟩,⟨(R Z2131 u73 73),Z5514,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2890,(R Z6374 u82 82),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z593 74),Z3823,Z7138,(R u74 Z593 74)⟩,⟨(R u32 Z1642 32),Z4946,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2248 48),Z5714,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3067,Z6569,Z3067,Z3067⟩⟩,⟨⟨Z1009,Z4068,Z7394,Z1009⟩,⟨Z1845,Z5055,Z1845,Z1845⟩,⟨(R u112 Z2389 112),Z5852,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3229,(R Z6721 u70 70),Z3229,Z3229⟩⟩,⟨⟨Z1254,Z4584,Z7697,Z1254⟩,⟨Z1978,Z5332,Z1978,Z1978⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6065 u70 70),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3427,Z6862,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3491,(R Z6898 u70 70),(R u1 Z45 1)⟩,⟨(R Z1333 u10 10),Z4692,Z7721,(R Z1333 u10 10)⟩,⟨Z2017,Z5377,Z2017,Z2017⟩,⟨Z2770,Z6106,Z2770,Z2770⟩⟩,⟨⟨Z357,Z3699,(R Z7021 u70 70),Z357⟩,⟨(R u32 Z1522 32),Z4896,Z7807,(R u32 Z1522 32)⟩,⟨(R u74 Z2172 74),Z5565,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6494,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z3860,(R Z7309 u82 82),(R (R Z693 u10 10) u13 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4975,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2306,Z5759,Z2306,Z2306⟩,⟨Z3121,Z6604,Z3121,Z3121⟩⟩,⟨⟨(R u21 Z1102 21),Z4243,(R Z7530 u82 82),(R u21 Z1102 21)⟩,⟨Z1871,Z5189,Z1871,Z1871⟩,⟨(R u112 Z2435 112),Z5922,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6770,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3536,(R (R Z6949 u70 70) u82 82),(R (R Z189 u66 66) u67 67)⟩,⟨(R u83 Z1388 83),Z4733,Z7742,(R u83 Z1388 83)⟩,⟨(R u48 Z2038 48),Z5422,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2817,Z6156,Z2817,Z2817⟩⟩,⟨⟨(R u74 Z504 74),Z3741,(R Z7084 u82 82),(R u74 Z504 74)⟩,⟨(R u96 Z1561 96),Z4917,Z7833,(R u96 Z1561 96)⟩,⟨Z2205,Z5611,Z2205,Z2205⟩,⟨Z2999,Z6519,Z2999,Z2999⟩⟩,⟨⟨(R u77 Z765 77),Z3880,Z7352,(R u77 Z765 77)⟩,⟨Z1749,Z5000,Z1749,Z1749⟩,⟨Z2333,Z5787,Z2333,Z2333⟩,⟨Z3158,Z6636,Z3158,Z3158⟩⟩,⟨⟨(R u21 Z1164 21),Z4355,(R Z7546 u82 82),(R u21 Z1164 21)⟩,⟨Z1923,Z5232,Z1923,Z1923⟩,⟨(R u112 Z2480 112),Z5990,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3327,(R Z6805 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z261,Z3616,(R Z6988 u70 70),Z261⟩,⟨(R u32 Z1424 32),Z4776,Z7764,(R u32 Z1424 32)⟩,⟨(R u112 Z2076 112),Z5486,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2853,Z6292,Z2853,Z2853⟩⟩,⟨⟨Z548,Z3794,Z7123,Z548⟩,⟨(R u96 Z1604 96),Z4934,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2233,Z5679,Z2233,Z2233⟩,⟨(R Z3046 u115 115),Z6546,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4031,Z7371,(R (R Z906 u17 17) u50 50)⟩,⟨Z1818,Z5033,Z1818,Z1818⟩,⟨(R u48 Z2361 48),Z5831,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3193,Z6684,Z3193,Z3193⟩⟩,⟨⟨(R u32 Z1219 32),Z4487,(R Z7563 u82 82),(R u32 Z1219 32)⟩,⟨Z1955,Z5297,Z1955,Z1955⟩,⟨Z2648,(R Z6031 u70 70),Z2648,Z2648⟩,⟨Z3378,Z6848,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3653,(R Z7004 u70 70),(R Z323 u3 3)⟩,⟨(R u21 Z1477 21),Z4822,Z7784,(R u21 Z1477 21)⟩,⟨Z2136,Z5534,Z2136,Z2136⟩,⟨(R u113 Z2924 113),(R Z6378 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u77 Z646 77),Z3827,Z7142,(R u77 Z646 77)⟩,⟨(R u96 Z1646 96),Z4950,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2259 48),Z5728,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3077,Z6573,Z3077,Z3077⟩⟩,⟨⟨(R u83 Z1022 83),Z4091,(R Z7514 u82 82),(R u83 Z1022 83)⟩,⟨Z1850,Z5065,Z1850,Z1850⟩,⟨(R u48 Z2403 48),Z5858,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3236,(R Z6725 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4607,Z7701,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1989,Z5342,Z1989,Z1989⟩,⟨(R u113 Z2713 113),(R Z6070 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3433,Z6867,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3510,(R Z6921 u70 70),Z154⟩,⟨Z1340,Z4707,Z7727,Z1340⟩,⟨Z2021,Z5390,Z2021,Z2021⟩,⟨(R Z2783 u114 114),(R Z6116 u82 82),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z377,Z3706,(R Z7027 u70 70),Z377⟩,⟨(R u32 Z1532 32),Z4901,Z7813,(R u32 Z1532 32)⟩,⟨Z2179,Z5577,Z2179,Z2179⟩,⟨Z2978,Z6498,Z2978,Z2978⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z3866,(R Z7313 u82 82),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4979,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2316,Z5771,Z2316,Z2316⟩,⟨Z3133,Z6612,Z3133,Z3133⟩⟩,⟨⟨Z1114,Z4292,(R Z7534 u82 82),Z1114⟩,⟨Z1893,Z5195,Z1893,Z1893⟩,⟨(R u48 Z2460 48),Z5938,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6775,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z194,Z3559,(R (R Z6953 u70 70) u82 82),Z194⟩,⟨(R u83 Z1395 83),Z4742,Z7746,(R u83 Z1395 83)⟩,⟨(R u48 Z2047 48),Z5430,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2829,Z6168,Z2829,Z2829⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3760,(R Z7088 u82 82),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1575 32),Z4922,Z7844,(R u32 Z1575 32)⟩,⟨Z2217,Z5637,Z2217,Z2217⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3885,Z7356,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5006,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2338,Z5794,Z2338,Z2338⟩,⟨Z3166,Z6642,Z3166,Z3166⟩⟩,⟨⟨(R u83 Z1191 83),Z4367,(R Z7550 u82 82),(R u83 Z1191 83)⟩,⟨Z1929,Z5269,Z1929,Z1929⟩,⟨(R u112 Z2484 112),Z5998,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3335,Z6832,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z266,Z3620,(R Z6992 u70 70),Z266⟩,⟨(R u96 Z1440 96),Z4783,Z7770,(R u96 Z1440 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5501,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2866,(R Z6364 u82 82),Z2866,Z2866⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3800,Z7129,(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),Z4938,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2237,Z5700,Z2237,Z2237⟩,⟨(R Z3051 u115 115),Z6554,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4044,Z7375,(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1828,Z5041,Z1828,Z1828⟩,⟨(R u112 Z2375 112),Z5835,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3207,Z6700,Z3207,Z3207⟩⟩,⟨⟨(R u96 Z1235 96),Z4512,Z7688,(R u96 Z1235 96)⟩,⟨Z1967,Z5309,Z1967,Z1967⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6045 u70 70) u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3388,Z6854,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z334,Z3661,(R Z7008 u70 70),Z334⟩,⟨(R Z1489 u13 13),Z4848,Z7793,(R Z1489 u13 13)⟩,⟨Z2150,Z5543,Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R Z6386 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u77 Z653 77),Z3831,Z7146,(R u77 Z653 77)⟩,⟨(R u96 Z1650 96),Z4957,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2273 112),Z5739,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3086,Z6578,Z3086,Z3086⟩⟩,⟨⟨(R Z1041 u82 82),Z4132,(R Z7518 u82 82),(R Z1041 u82 82)⟩,⟨Z1854,Z5101,Z1854,Z1854⟩,⟨(R u48 Z2407 48),Z5863,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3251,(R Z6729 u70 70),Z3251,Z3251⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z4635,Z7705,(R (R Z1301 u73 73) u81 81)⟩,⟨Z1993,Z5355,Z1993,Z1993⟩,⟨(R Z2731 u85 85),(R Z6078 u70 70),(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3451,Z6879,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42133 ok42133)
