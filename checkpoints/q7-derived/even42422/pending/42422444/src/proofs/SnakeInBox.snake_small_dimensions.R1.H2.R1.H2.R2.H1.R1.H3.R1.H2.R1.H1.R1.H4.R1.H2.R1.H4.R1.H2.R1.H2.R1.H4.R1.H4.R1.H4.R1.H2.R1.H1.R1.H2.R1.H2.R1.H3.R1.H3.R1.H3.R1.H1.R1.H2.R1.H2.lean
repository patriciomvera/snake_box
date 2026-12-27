import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 7453376409769309945894) (lf 57349)) (node (lf 92919941079177) (lf 1144014371850010678) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 8855355984270085161004) (lf 13490512009) (lf 13490512009)) (node (lf 106390194915959185433296928) (lf 7748272096877392019464) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 3020136465) (lf 3539297) (lf 1098989367672602698) (lf 3020136465)) (node (lf 16174686383) (lf 7379400270195359711248) (lf 16174686383) (lf 16174686383)) (node (lf 13893165199) (lf 9372081009808703979598) (lf 13893165199) (lf 13893165199)) (node (lf 139104127393965) (lf 1098953083788886024) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650327047) (lf 774708756306296856) (lf 30238650327047) (lf 30238650327047)) (node (lf 16711622825) (lf 9372062965723380514840) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 747686058896179222) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 6125057705276382412822) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431771) (lf 837761900606865448) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 6862963501421172195358) (lf 1564857) (lf 1564857)) (node (lf 121510733439131) (lf 1098969576328445985) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293443) (lf 882790197279359002) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 909834881834975282) (lf 11074084997)) (node (lf 19998916652) (lf 1135017068199903304) (lf 19998916652) (lf 19998916652)) (node (lf 120410416439435) (lf 7896125293534955274286) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990885) (lf 7453178234893030866952) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750407) (lf 3211639) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987412517) (lf 6346436645261274316816) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 725157614459142152) (lf 16174948559) (lf 16174948559)) (node (lf 1657395039200706640) (lf 7231862345302922264590) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1253401) (lf 1144003925751349272) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9297870667660967264284) (lf 4094124061) (lf 4094124061)) (node (lf 103367511432038939215052822) (lf 882794047985975322) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114833083) (lf 891795194289471510) (lf 17114833083) (lf 17114833083))) (node (node (lf 1318945) (lf 918841537910636588) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 8043591150937750011934) (lf 1630403) (lf 1630403)) (node (lf 8389369947) (lf 17247944754) (lf 8389369947) (lf 8389369947)) (node (lf 3293453) (lf 747687701452734500) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3490121) (lf 1099008059235991602) (lf 1122313)) (node (lf 1062952877965025444) (lf 963886879429279828) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7315497029) (lf 9150503894947532996662) (lf 7315497029) (lf 7315497029)) (node (lf 974919) (lf 7305658325498614562824) (lf 974919) (lf 974919))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 7527109330774125920272) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605092925651) (lf 945844441561317384) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867061) (lf 891790796242960398) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 981874339434151964) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 6863008536317934354460) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 882795697723179044) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 945838393039405078) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1315079681447624741) (lf 954858789453594670) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670170696942895236) (lf 7822338308443889827870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353181) (lf 945864784204152902) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 7748515306650433257508) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001391241) (lf 3342675) (lf 1062957272118689860) (lf 92919001391241)) (node (lf 12819226767) (lf 1135039060579942512) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 8043708259921224646714) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664285675688) (lf 8707745983091911983112) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14295441541) (lf 819744752043212816) (lf 14295441541) (lf 14295441541)) (node (lf 3825655833) (lf 6641539518842936737816) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230532) (lf 88520215904270) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664330421) (lf 891790799464349710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983952629915) (lf 918823944785068062) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 7822338307344378200092) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 91268122558502) (lf 14564270233) (lf 14564270233)) (node (lf 17114587327) (lf 7748380193164053757978) (lf 17114587327) (lf 17114587327))) (node (node (lf 2751782919) (lf 1116991674574110772) (lf 2751782919) (lf 2751782919)) (node (lf 117661570228418) (lf 9371765736944066543656) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967070879) (lf 1062964968028782625) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 9003074047650059616292) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 891803993603883046) (lf 1597573)) (node (lf 101716168335497) (lf 954865386523361338) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490495625) (lf 8855401020266358947884) (lf 13490495625) (lf 13490495625)) (node (lf 2105567) (lf 6051207670890045292552) (lf 2105567) (lf 2105567))) (node (node (lf 5167751197) (lf 3342701) (lf 5167751197) (lf 5167751197)) (node (lf 11879653521) (lf 9371648630159615164432) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 9372026971011221946454) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063399170220) (lf 7305586271203111387150) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10256777031044749778950) (lf 810737553325326360) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094124083) (lf 6420178592157042720796) (lf 4094124083) (lf 4094124083)) (node (lf 48934106488855) (lf 909815645481811990) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440393817) (lf 7748371183765775745046) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572614550765582) (lf 963862690173468712) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 8043555122140730982430) (lf 1548473) (lf 1548473)) (node (lf 14967070931) (lf 141298385207334) (lf 14967070931) (lf 14967070931)) (node (lf 3416479) (lf 9002902905366661087258) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 107760058925106) (lf 13221798021)) (node (lf 401453) (lf 954875284275494988) (lf 401453) (lf 401453)) (node (lf 981897982089117834) (lf 9371765743541136310324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1597603) (lf 693629117324804104) (lf 1597603) (lf 1597603))) (node (node (lf 9961593105864873598982) (lf 3408249) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11363716799950966136882) (lf 6862963493724590800912) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432081) (lf 725164211529007112) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132188794928) (lf 8707601871202370748430) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10330573028833030774792) (lf 774708756574732316) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 6420241642551826022428) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 909815645750247450) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114751195) (lf 1098960780235522070) (lf 17114751195) (lf 17114751195))) (node (node (lf 270353) (lf 981879287706239020) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 8855256897381701435422) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1157536168062566468) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 7748380198661611896868) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134925950983) (lf 3244363) (lf 7748524331441874059332) (lf 40134925950983)) (node (lf 1062952877965025444) (lf 981902377450422358) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871749) (lf 8043744286519220420662) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175112361) (lf 9002758780282980319240) (lf 16175112361) (lf 16175112361))) (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730989123407855638) (lf 7600977371862391160848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089988771796639938) (lf 1157559253780561928) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1675405039931916340) (lf 1098956382189010958) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270064576834273307) (lf 1116982328255512604) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341815) (lf 7379535384781250838556) (lf 4228341815) (lf 4228341815)) (node (lf 5973385241) (lf 891802894830452772) (lf 5973385241) (lf 5973385241)) (node (lf 16980549853) (lf 6125057707475405668378) (lf 16980549853) (lf 16980549853))) (node (node (lf 99517413531813) (lf 1135002774548742190) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302198343) (lf 8855364983772758523934) (lf 5302198343) (lf 5302198343)) (node (lf 6376087631) (lf 1157554859894734918) (lf 6376087631) (lf 6376087631)) (node (lf 3326235) (lf 7453376408669798318116) (lf 3326235) (lf 3326235)))) (node (node (node (lf 756688309946753156) (lf 3539285) (lf 909835984299442246) (lf 756688309946753156)) (node (lf 3288719401) (lf 1144052854756982908) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 9298140900131284402234) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 7748524298456525225992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295670941) (lf 927831143100301328) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 8855148807692109463576) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785989) (lf 891801246435426318) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618382004) (lf 909805197973864462) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 4093878299) (lf 963859941058854942) (lf 4093878299) (lf 4093878299)) (node (lf 17114325175) (lf 8043735265026314502172) (lf 17114325175) (lf 17114325175)) (node (lf 51133398278219) (lf 1157532867514368038) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056889) (lf 882790193923768346) (lf 1056889) (lf 1056889))) (node (node (lf 10846928735012546469894) (lf 837769597188259894) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 44535120437257) (lf 7527055302971760164908) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114587343) (lf 115459526410322) (lf 17114587343) (lf 17114587343)) (node (lf 3309861) (lf 891803990382493734) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1089541) (lf 3326259) (lf 909818392113397798) (lf 1089541)) (node (lf 12416524453) (lf 1116994973108994106) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 9372026947921477763116) (lf 1663051) (lf 1663051)) (node (lf 2105565) (lf 7748308125674411048968) (lf 2105565) (lf 2105565))) (node (node (lf 1207006484530167812) (lf 3441009) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 32439284441139) (lf 6862900443329807499280) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 9372063014101892137072) (lf 5436448841) (lf 5436448841)) (node (lf 16174932143) (lf 693632411296284686) (lf 16174932143) (lf 16174932143))) (node (node (lf 118208171548823) (lf 900809545872900120) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840795) (lf 7379409283991684235292) (lf 3959840795) (lf 3959840795)) (node (lf 52232641470487) (lf 1157559254720086038) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872528070710125068344) (lf 7231871356900223533078) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 122606218076303) (lf 1144006675268616232) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515697) (lf 8855220868584682405918) (lf 1515697) (lf 1515697)) (node (lf 14698569931) (lf 111055640870945) (lf 14698569931) (lf 14698569931)) (node (lf 3547567) (lf 9002920919765170602010) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 1098987168514752562) (lf 4764803079)) (node (lf 499757) (lf 1080976071694614604) (lf 499757) (lf 499757)) (node (lf 59928551710789) (lf 9372026952319524274228) (lf 59928551710789) (lf 59928551710789)) (node (lf 1876165) (lf 7305649318299359805448) (lf 1876165) (lf 1876165))) (node (node (lf 113810124972175) (lf 3506553) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443187381) (lf 7895981161854204739600) (lf 16443187381) (lf 16443187381)) (node (lf 8855378520966094717072) (lf 1157516372826439688) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974481) (lf 7231871352502177021966) (lf 1974481) (lf 1974481))) (node (node (lf 119307280507017) (lf 819744752848519196) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107381) (lf 7600833263271384809500) (lf 12685107381) (lf 12685107381)) (node (lf 8191327264458147414166) (lf 1098966830100152346) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139654890143930) (lf 882787998256103446) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 1319057) (lf 1135001675037114412) (lf 1319057) (lf 1319057)) (node (lf 1459212463588810756) (lf 7822257243650597011486) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832853205) (lf 1098986072023400516) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 882795691481907236) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 7748542345840383574084) (lf 40134926016521)) (node (lf 4228243495) (lf 1144031964036055126) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132676) (lf 9150666024534118629430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712081577) (lf 909801896485994504) (lf 16712081577) (lf 16712081577))) (node (node (lf 792721505079378056) (lf 734170311808974864) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 104465954168998) (lf 9372080975723843518480) (lf 104465954168998) (lf 104465954168998)) (node (lf 48933972369477) (lf 1157507577135939598) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576213) (lf 7748515294555805351950) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120407194837147) (lf 774708756708950046) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 8043618171436002656284) (lf 4228309039) (lf 4228309039)) (node (lf 14564384981) (lf 945846092506480676) (lf 14564384981) (lf 14564384981)) (node (lf 139104664527069) (lf 7748371185964799000602) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905692565637) (lf 900818892459933748) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839118407) (lf 8855419026968287068190) (lf 5839118407) (lf 5839118407)) (node (lf 8523604055) (lf 141300532691014) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 891802894092255268) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900812294652559497) (lf 3391835) (lf 9003074066341757288518) (lf 900812294652559497)) (node (lf 3288702993) (lf 6346364587667236257808) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 9372081006510169096264) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639371844329504812) (lf 7748542312855034740744) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 116560313417880) (lf 1080953530431176720) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416639157) (lf 6715425574329711493144) (lf 12416639157) (lf 12416639157)) (node (lf 14295916741) (lf 1062938032275816462) (lf 14295916741) (lf 14295916741)) (node (lf 8523817079) (lf 1062927585304739854) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832607389) (lf 1080971123556745246) (lf 14832607389) (lf 14832607389)) (node (lf 516153) (lf 9150566931048665137180) (lf 516153) (lf 516153)) (node (lf 52232909905947) (lf 1157533967026012198) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105593) (lf 1062934181702942746) (lf 2105593) (lf 2105593))) (node (node (lf 100067236438178) (lf 954863187500105782) (lf 100067236438178) (lf 100067236438178)) (node (lf 12101460473106039078920) (lf 9297978762848117375020) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778333) (lf 134149076598900) (lf 778333) (lf 778333)) (node (lf 3424553) (lf 1098969576328544294) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 303109) (lf 3424567) (lf 9003074048749571244070) (lf 303109)) (node (lf 6789194545579406164104) (lf 918844286085726280) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459019851) (lf 7527082325669036064814) (lf 181425459019851) (lf 181425459019851)) (node (lf 1777825) (lf 6125012661583527231496) (lf 1777825) (lf 1777825))) (node (node (lf 43431850270727) (lf 3539313) (lf 43431850270727) (lf 43431850270727)) (node (lf 168229171806259) (lf 8043492064049366286352) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 88521021857818) (lf 5436416017) (lf 5436416017)) (node (lf 16107815086) (lf 9002704740385986658318) (lf 16107815086) (lf 16107815086))) (node (node (lf 117658348617879) (lf 963859940656201752) (lf 117658348617879) (lf 117658348617879)) (node (lf 104466222637210) (lf 7895918118056491204636) (lf 104466222637210) (lf 104466222637210)) (node (lf 65427317907479) (lf 141297311465494) (lf 65427317907479) (lf 65427317907479)) (node (lf 16711884985) (lf 8707610882799672016918) (lf 16711884985) (lf 16711884985))) (node (node (lf 8191075032088930599054) (lf 819749701120606252) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105521) (lf 6862999530218191224862) (lf 2105521) (lf 2105521)) (node (lf 8191345281055680184474) (lf 141303082745906) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211529) (lf 945840592062660634) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 1098989367538040882) (lf 2617434119)) (node (lf 7315365933) (lf 963883580894396494) (lf 7315365933) (lf 7315365933)) (node (lf 7315497035) (lf 8043618185729653817398) (lf 7315497035) (lf 7315497035)) (node (lf 15906676901) (lf 9002749773083725561864) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394321764490) (lf 3391869) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1098981675520925860) (lf 7379481334988652527632) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823237144659) (lf 891801246032773128) (lf 185823237144659) (lf 185823237144659)) (node (lf 16443662547) (lf 8707610878401625505806) (lf 16443662547) (lf 16443662547))) (node (node (lf 7969822190145161576584) (lf 900809546141335580) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058221) (lf 9371720694350722990108) (lf 12685058221) (lf 12685058221)) (node (lf 999917328870719638) (lf 84671053348890) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 891795197510860822) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 837765199141748782) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 9150422816960100646942) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353237) (lf 909835987185123398) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 1062939679261081636) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605869319544422404) (lf 3162451) (lf 8707809066472044118084) (lf 79791760605869319544422404)) (node (lf 11879702695) (lf 1135026963804553306) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464516) (lf 9372080996614564446262) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136355549839528) (lf 74774709944328) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 936845490254913672) (lf 756694357259911184) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 104465886920854) (lf 7526974227183351070744) (lf 104465886920854) (lf 104465886920854)) (node (lf 64327403610181) (lf 1157515273717448718) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028021) (lf 7453376396575170412558) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194820747) (lf 819744752982736926) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341871) (lf 9371783744745506291740) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 90170758971428) (lf 14564368585) (lf 14564368585)) (node (lf 1720445434923302974) (lf 747682203894595610) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 9150666011339979096094) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 1157554860163170378) (lf 8523603999) (lf 8523603999)) (node (lf 3440927) (lf 909817292601770020) (lf 3440927) (lf 3440927)))) (node (node (node (lf 111061010333835) (lf 3440993) (lf 9002956974950468698186) (lf 111061010333835)) (node (lf 7583703057) (lf 5829873768000938803216) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 9372026965513663807564) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057627309) (lf 8707809033486695284744) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 17044108140551) (lf 1144003925214478352) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416622761) (lf 8043618169236979400728) (lf 12416622761) (lf 12416622761)) (node (lf 14832804037) (lf 88520216461326) (lf 14832804037) (lf 14832804037)) (node (lf 8121147447) (lf 7305604289999667413014) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636696870935) (lf 774711505823563816) (lf 34636696870935) (lf 34636696870935)) (node (lf 499761) (lf 9372080982320913285148) (lf 499761) (lf 499761)) (node (lf 12765570287955625000986) (lf 945847192018108454) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 7453367395972985421850) (lf 3195139) (lf 3195139))) (node (node (lf 22542605918217) (lf 1080963977066709046) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 7527172396562072010796) (lf 110514274869385) (lf 110514274869385)) (node (lf 761937) (lf 639585917232857096) (lf 761937) (lf 761937)) (node (lf 3195179) (lf 7748515307749944885286) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 17314136068) (lf 3359023) (lf 7748524314949199642662) (lf 17314136068)) (node (lf 11342766245) (lf 1144021519950659638) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 9150503889449974857772) (lf 14027399365) (lf 14027399365)) (node (lf 1827037) (lf 8707502788712033533960) (lf 1827037) (lf 1827037))) (node (node (lf 5167620113) (lf 3178861) (lf 9003074072938827055186) (lf 5167620113)) (node (lf 11879686313) (lf 7600761199080276983824) (lf 11879686313) (lf 11879686313)) (node (lf 14966972559) (lf 9298122900026426048596) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399366860) (lf 5682272792713718054926) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 47832447049751) (lf 878296495538143256) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622809) (lf 9372080980121890029592) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587207) (lf 88520752775190) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 7231862349700968775702) (lf 7986667575) (lf 7986667575))) (node (node (lf 86441664234464075638292494) (lf 900812295390167080) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564849) (lf 7527046288075924013086) (lf 1564849) (lf 1564849)) (node (lf 14832853195) (lf 1098969579348983846) (lf 14832853195) (lf 14832853195)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 945863679390810162) (lf 13221568645)) (node (lf 19998916654) (lf 1144024267454660680) (lf 19998916654) (lf 19998916654)) (node (lf 981897982156300482) (lf 9150503890549486485550) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1876163) (lf 7748326140072920563720) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 3228023) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864357) (lf 6420223621556246741008) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448465) (lf 1157503178686709768) (lf 14027448465) (lf 14027448465)) (node (lf 1657395039200706608) (lf 7305649321597894688782) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 48929945346057) (lf 734173611149213724) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107771) (lf 9371657643955939688476) (lf 8389107771) (lf 8389107771)) (node (lf 119311441748167) (lf 891797393312587802) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980533467) (lf 909809593067388950) (lf 16980533467) (lf 16980533467))) (node (node (lf 270367) (lf 927836092177694764) (lf 270367) (lf 270367)) (node (lf 1663171) (lf 6863008537417445982238) (lf 1663171) (lf 1663171)) (node (lf 6241869853) (lf 891820489163980868) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 7231871364596804927524) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3539273) (lf 129750291808306) (lf 13745036271623)) (node (lf 129754184655012) (lf 1117009266760155220) (lf 129754184655012) (lf 129754184655012)) (node (lf 114912724082885) (lf 9371864823832450269238) (lf 114912724082885) (lf 114912724082885)) (node (lf 974887) (lf 7453232278088559411208) (lf 974887) (lf 974887))) (node (node (lf 1140973577) (lf 3539325) (lf 1140973577) (lf 1140973577)) (node (lf 65424633258023) (lf 7600896307069098344464) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 1157540562082611208) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 909805195020877838) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 981891931620196380) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 7896026204447548293148) (lf 16980091037) (lf 16980091037)) (node (lf 5973401625) (lf 1157532867380150308) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498287898684) (lf 9003074039953478221846) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1315075283132653572) (lf 963865988708352046) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8412670172895966150788) (lf 7896125284738862252062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298154428528259072156) (lf 945864782056669254) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3244315) (lf 8707745998485074772004) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110511187435657) (lf 3391829) (lf 7748542346939895201862) (lf 110511187435657)) (node (lf 855780697969049742) (lf 1144046257687216240) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100948774286038799349235726) (lf 8043735281518988918842) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 9002893888271801679880) (lf 1941613) (lf 1941613))) (node (node (lf 14295670937) (lf 837759150552727568) (lf 14295670937) (lf 14295670937)) (node (lf 8120639543) (lf 6862900447727854010392) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530437) (lf 78073983025166) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 7748542316153569624078) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 981886983818403978) (lf 927831144039825438) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325179) (lf 8043699236229295472668) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 882796790993436705) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 8707610884998695272474) (lf 2105473) (lf 2105473))) (node (node (lf 3691372583) (lf 1135006073083625524) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 8043618178033072422952) (lf 1646665) (lf 1646665)) (node (lf 14967038159) (lf 1062964971585765458) (lf 14967038159) (lf 14967038159)) (node (lf 3195173) (lf 1062939679932645412) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3227955) (lf 7748542329347709157414) (lf 1335435)) (node (lf 12416524455) (lf 963872585778118714) (lf 12416524455) (lf 12416524455)) (node (lf 14027399305) (lf 9298122878036193493036) (lf 14027399305) (lf 14027399305)) (node (lf 1826977) (lf 6124994647185017716744) (lf 1826977) (lf 1826977))) (node (node (lf 1206988891270283268) (lf 3285391) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 16174686377) (lf 6346391609265000529936) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 9372081014206750490710) (lf 5436465225) (lf 5436465225)) (node (lf 1135037413527748780) (lf 675618017350172686) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10256777044238889312262) (lf 819744752580083736) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094124059) (lf 6641539521041959993372) (lf 4094124059) (lf 4094124059)) (node (lf 65426915254295) (lf 945844442500841494) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440393785) (lf 8707601875600417259542) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 87421577519247) (lf 981877088682983464) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 6862972508620426952734) (lf 1548465) (lf 1548465)) (node (lf 122610245066907) (lf 107762944606258) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 891797396534116378) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 909835981346619442) (lf 1006706695)) (node (lf 4094009381) (lf 963882481382768716) (lf 4094009381) (lf 4094009381)) (node (lf 1679437) (lf 8043618184630142189620) (lf 1679437) (lf 1679437)) (node (lf 133056209371298) (lf 6125057697579801018376) (lf 133056209371298) (lf 133056209371298))) (node (node (lf 96216999387275) (lf 3424633) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363716799950966136868) (lf 7379472327789397770256) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 738678858701897736) (lf 16174948553) (lf 16174948553)) (node (lf 1974509) (lf 9002749776382260445198) (lf 1974509) (lf 1974509))) (node (node (lf 10268893321) (lf 783715955829489692) (lf 10268893321) (lf 10268893321)) (node (lf 4094009373) (lf 6862963500321660567580) (lf 4094009373) (lf 4094009373)) (node (lf 118211661586583) (lf 945844442769276954) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114554555) (lf 82471291338774) (lf 17114554555) (lf 17114554555))) (node (node (lf 1319071) (lf 981891932693938220) (lf 1319071) (lf 1319071)) (node (lf 46734143692805) (lf 7379535385880762466334) (lf 46734143692805) (lf 46734143692805)) (node (lf 8389369933) (lf 945863684692525124) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 8707610890496253411364) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271621) (lf 3260747) (lf 8707755023276515573828) (lf 13745036271621)) (node (lf 1433647) (lf 1080981569252753494) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 9150548930943806783542) (lf 130306960629963) (lf 130306960629963)) (node (lf 16711983305) (lf 747672312853348360) (lf 16711983305) (lf 16711983305))) (node (node (lf 82209907429036952849072136) (lf 3441023) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 7822338300747308433424) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089990970819895490) (lf 88519813808136) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1675407238955171892) (lf 78073244827662) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064576834289691) (lf 1134996726765027356) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341807) (lf 7527109337371195686940) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 1157533966891794468) (lf 8120901705) (lf 8120901705)) (node (lf 16980549821) (lf 7231862351899992031258) (lf 16980549821) (lf 16980549821))) (node (node (lf 95119098552453) (lf 1144009973803499566) (lf 95119098552453) (lf 95119098552453)) (node (lf 43435608825863) (lf 9150512888952648220702) (lf 43435608825863) (lf 43435608825863)) (node (lf 8523604059) (lf 1098987169387544646) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 7748524313849688014884) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900803498022609028) (lf 3359063) (lf 8707809067571555745862) (lf 900803498022609028)) (node (lf 3288719377) (lf 1144052856904466556) (lf 3288719377) (lf 3288719377)) (node (lf 14027448519) (lf 9371927876426256826426) (lf 14027448519) (lf 14027448519)) (node (lf 68726792233005) (lf 8707754990291166740488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295670917) (lf 954852740864573456) (lf 14295670917) (lf 14295670917)) (node (lf 3825541145) (lf 6862963498122637312024) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206611) (lf 909815644944941070) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150688575524852891828) (lf 8707809036785230168078) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10478164998020239958042) (lf 981874339568369694) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819226783) (lf 9298113862040845713436) (lf 12819226783) (lf 12819226783)) (node (lf 51133398278171) (lf 891803990382395425) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056881) (lf 891797393312727066) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 900819991971561526) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166948361) (lf 9150395803058917769260) (lf 48933166948361) (lf 48933166948361)) (node (lf 14966972575) (lf 141301337997394) (lf 14966972575) (lf 14966972575)) (node (lf 3326245) (lf 909818389160411174) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 73733) (lf 3375413) (lf 8707809049979369701414) (lf 73733)) (node (lf 11342749833) (lf 1135009371618508858) (lf 11342749833) (lf 11342749833)) (node (lf 50033081294923) (lf 9298276000423524368428) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810593) (lf 9002686722688942260232) (lf 1810593) (lf 1810593))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 1378133375436881971) (lf 7526983229984559317008) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965261) (lf 9372081028500401651824) (lf 7583965261) (lf 7583965261)) (node (lf 17114456239) (lf 7231817309306648477710) (lf 17114456239) (lf 17114456239))) (node (node (lf 118209782161559) (lf 918823944382414872) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455804051482) (lf 7526983236581629083676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 65426781003847) (lf 82471291199510) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114393) (lf 7305658333195195957270) (lf 16712114393) (lf 16712114393))) (node (node (lf 122608365592731) (lf 783720904101576748) (lf 122608365592731) (lf 122608365592731)) (node (lf 1515681) (lf 9150368773764572102686) (lf 1515681) (lf 1515681)) (node (lf 120410684874907) (lf 111061479538738) (lf 120410684874907) (lf 120410684874907)) (node (lf 3358983) (lf 909811795043631130) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 108859570569266) (lf 1543626759)) (node (lf 7315365933) (lf 1117004868713644108) (lf 7315365933) (lf 7315365933)) (node (lf 5167996997) (lf 9372062981116543303732) (lf 5167996997) (lf 5167996997)) (node (lf 1876133) (lf 7453223270889304653832) (lf 1876133) (lf 1876133))) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058213) (lf 8043555114444149587984) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 88519813251080) (lf 1728595) (lf 1728595)) (node (lf 1974449) (lf 7305658328797149446158) (lf 1974449) (lf 1974449))) (node (node (lf 119309428007063) (lf 878301993364799516) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685107373) (lf 7895981168451274506268) (lf 12685107373) (lf 12685107373)) (node (lf 999917878962176150) (lf 1157559254988521498) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139654889947322) (lf 7453376400973216923670) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1351843) (lf 1144008874291871788) (lf 1351843) (lf 1351843)) (node (lf 1459212463857246212) (lf 7896044219945569435678) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853197) (lf 1157559257807093828) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 891802890870865956) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 8707773037675025088580) (lf 40134926082057)) (node (lf 3154436111) (lf 1144031966183538774) (lf 3154436111) (lf 3154436111)) (node (lf 990906280989769924) (lf 9372026953419035902006) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16174882985) (lf 945830694041829384) (lf 16174882985) (lf 16174882985))) (node (node (lf 936836693155233928) (lf 734172510832263184) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 104465954168982) (lf 5829873772398985314328) (lf 104465954168982) (lf 104465954168982)) (node (lf 64327403610195) (lf 725164211931660302) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664576181) (lf 8707745986390446866446) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102814874558603) (lf 783715955963707422) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309023) (lf 8855274910680699322396) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 1157554857613033508) (lf 14564384969) (lf 14564384969)) (node (lf 9445872510601273245884) (lf 8707601877799440515098) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8412526040113757855906) (lf 918833290969448500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302181895) (lf 9150566932148176764958) (lf 5302181895) (lf 5302181895)) (node (lf 6376054815) (lf 945866983227408458) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 7748542328248197529636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403045515) (lf 3318163) (lf 1062958371630317638) (lf 10403045515)) (node (lf 7583703085) (lf 6420151563962208682000) (lf 7583703085) (lf 7583703085)) (node (lf 13893198023) (lf 8043735291414593568844) (lf 13893198023) (lf 13893198023)) (node (lf 1639378441399271468) (lf 8707773004689676255240) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 116560313385092) (lf 1116982327450206224) (lf 116560313385092) (lf 116560313385092)) (node (lf 12416639145) (lf 7896017195049270280216) (lf 12416639145) (lf 12416639145)) (node (lf 16443416787) (lf 1157554856136638478) (lf 16443416787) (lf 16443416787)) (node (lf 69827109511255) (lf 1098956382323769358) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990895282853224602) (lf 1116982328389730334) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516145) (lf 9298140883638609985564) (lf 516145) (lf 516145)) (node (lf 52232909840411) (lf 909818394999078950) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105585) (lf 1098962979258777626) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 963870386754863158) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 9371765739143089799212) (lf 114912455614661) (lf 114912455614661)) (node (lf 778329) (lf 5534662808028219293704) (lf 778329) (lf 778329)) (node (lf 3457321) (lf 91267384360998) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 565253) (lf 3359035) (lf 1062940779444273190) (lf 565253)) (node (lf 3959808045) (lf 918844288233209928) (lf 3959808045) (lf 3959808045)) (node (lf 120410416455883) (lf 9150404811357684154414) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105553) (lf 693629112761401352) (lf 2105553) (lf 2105553))) (node (node (lf 25840603766799) (lf 3178869) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 8855148803294062952464) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 141298384551969) (lf 7583965201) (lf 7583965201)) (node (lf 139654084542638) (lf 693632415859687438) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 117659959230615) (lf 981874339165716504) (lf 117659959230615) (lf 117659959230615)) (node (lf 1548349) (lf 8043492070646436053020) (lf 1548349) (lf 1548349)) (node (lf 65426780905495) (lf 738678859909857306) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410180837560) (lf 9002758787979561713686) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 8191210140627843104918) (lf 837764099630121004) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 7527082316872943042590) (lf 2105505) (lf 2105505)) (node (lf 1810525) (lf 134151224066098) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 9003074042152501477402) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 111058593857586) (lf 4764917767)) (node (lf 130304007577765) (lf 1117005968225271886) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 7896107283534492270646) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547845) (lf 738665113598590984) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837190414786698) (lf 3416479) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1499191) (lf 8855247882485865283600) (lf 1499191) (lf 1499191)) (node (lf 185823505580115) (lf 1157533965012746248) (lf 185823505580115) (lf 185823505580115)) (node (lf 1990867) (lf 9002758783581515202574) (lf 1990867) (lf 1990867))) (node (node (lf 1269787) (lf 918823944650850332) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 6862972507520915324956) (lf 12685058205) (lf 12685058205)) (node (lf 1777753) (lf 747687708901818404) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 7748542320551616135190) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29139809902597) (lf 900815593925050414) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412670172896167502018) (lf 9297996769550045495326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832803997) (lf 909835985037639750) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 90167872733220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92918464454789) (lf 3227987) (lf 9002956971651933814852) (lf 92918464454789)) (node (lf 11879702671) (lf 1144034163059310682) (lf 11879702671) (lf 11879702671)) (node (lf 1062970472298815684) (lf 8043681238323460374586) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131956697792680) (lf 7305793433487435923464) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 10537345157) (lf 774708755769425936) (lf 10537345157) (lf 10537345157)) (node (lf 1515577) (lf 7895909108658213191704) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 747686058359308302) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641074869) (lf 7748524301755060109326) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 837759151492251678) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 7527172387765978988572) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 141298250989604) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893308837950) (lf 7231871359099246788634) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1368103) (lf 963869287243235380) (lf 1368103) (lf 1368103)) (node (lf 963883583378350274) (lf 9298239963929923944478) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967070935) (lf 1098989370558283850) (lf 14967070935) (lf 14967070935)) (node (lf 3473695) (lf 8707809048879858073636) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1946296325) (lf 3473761) (lf 945866980341727306) (lf 1946296325)) (node (lf 11879702701) (lf 6346382602065745772560) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 9298276018015710412876) (lf 13893197967) (lf 13893197967)) (node (lf 139104127590605) (lf 945830696458010632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650343447) (lf 734172511369134104) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 7822338305145354944536) (lf 12416622745) (lf 12416622745)) (node (lf 16443482325) (lf 141296774594574) (lf 16443482325) (lf 16443482325)) (node (lf 66528440148023) (lf 7453178242589612261398) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915351) (lf 783718705078321192) (lf 52228882915351) (lf 52228882915351)) (node (lf 466993) (lf 6862945487022662680606) (lf 466993) (lf 466993)) (node (lf 12765570287955624935450) (lf 945847189870624806) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227907) (lf 7748515301152875118618) (lf 3227907) (lf 3227907))) (node (node (lf 10920724719606218145800) (lf 1116992774085738550) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399367) (lf 7600977387255553949740) (lf 14027399367) (lf 14027399367)) (node (lf 729169) (lf 7231763262812585050120) (lf 729169) (lf 729169)) (node (lf 3244331) (lf 8707745999584586399782) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1138821) (lf 3457327) (lf 8707755006783841157158) (lf 1138821)) (node (lf 97318121824393) (lf 900822190994817082) (lf 97318121824393) (lf 97318121824393)) (node (lf 14564270277) (lf 9371864818334892130348) (lf 14564270277) (lf 14564270277)) (node (lf 1827033) (lf 9002650693891923230728) (lf 1827033) (lf 1827033))) (node (node (lf 5167751185) (lf 3244397) (lf 1062964968700084306) (lf 5167751185)) (node (lf 11879686289) (lf 7895909104260166680592) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 9372026969911710318676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399366828) (lf 6124994650483552600078) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 47832446984199) (lf 783715955561054232) (lf 47832446984199) (lf 47832446984199)) (node (lf 9150418326558640242840) (lf 6198817663272125448220) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426915254355) (lf 882794047717539862) (lf 65426915254355) (lf 65426915254355)) (node (lf 13798732086666477617206) (lf 7305649325995941199894) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 86441664369572614550798358) (lf 918826693899681832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 7600833264370896437278) (lf 1564833) (lf 1564833)) (node (lf 14832853147) (lf 91267384262689) (lf 14832853147) (lf 14832853147)) (node (lf 3326211) (lf 7748524308352129875994) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1351813) (lf 3440961) (lf 1062957271447273522) (lf 1351813)) (node (lf 1417261) (lf 927853684363739212) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 9372080992216517935150) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1876131) (lf 8707556831907562078216) (lf 1876131) (lf 1876131))) (node (node (lf 9961448981879765196806) (lf 3252619) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325524299813) (lf 6420241635954756255760) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 725162012505718792) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132188794928) (lf 7453223274187839537166) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10330573028833030774806) (lf 878288799225069596) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094074925) (lf 6862945485923151052828) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748119) (lf 891801247240732698) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980533435) (lf 945838390623223830) (lf 16980533435) (lf 16980533435))) (node (node (lf 270365) (lf 954857689941966892) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 7527091324072197799966) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 1157533969039278148) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541129293831) (lf 3162443) (lf 134148338384946) (lf 22541129293831)) (node (lf 129754989985965) (lf 1135023665269669972) (lf 129754989985965) (lf 129754989985965)) (node (lf 130306155323595) (lf 9150539923744552026166) (lf 130306155323595) (lf 130306155323595)) (node (lf 581671) (lf 7748380183268449107976) (lf 581671) (lf 581671))) (node (node (lf 3288473615) (lf 3359103) (lf 3288473615) (lf 3288473615)) (node (lf 65424633258007) (lf 8043618164838932889616) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206034056162730178) (lf 1062938031873163272) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329169461) (lf 945833992576712718) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1270046982769180699) (lf 1080953531236483100) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9298010295745849426076) (lf 8043600157037493141532) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973385289) (lf 891802890870751265) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792886373586534460) (lf 1062931983351250966) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681179164676) (lf 1080959579020197934) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1630279) (lf 8043699237328807100446) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 1157540566243360838) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 9002893903664964468772) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261177481) (lf 3424597) (lf 8707773038774536716358) (lf 110512261177481)) (node (lf 1450033) (lf 1144046259834699888) (lf 1450033) (lf 1450033)) (node (lf 12322848423588720623630) (lf 8855419042361449857082) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727060930637) (lf 882780301674709000) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147990661) (lf 900809545336029200) (lf 12147990661) (lf 12147990661)) (node (lf 3825639465) (lf 7600770210677578252312) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771155) (lf 882794047180668942) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513108) (lf 8707773007988211138574) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 981886983952621706) (lf 927848736225869854) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292335) (lf 9298077833243826683932) (lf 12819292335) (lf 12819292335)) (node (lf 9150562459341049888920) (lf 882796797234806822) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056895) (lf 9002758790178584969242) (lf 1056895) (lf 1056895))) (node (node (lf 3154436103) (lf 1135014320561684532) (lf 3154436103) (lf 3154436103)) (node (lf 44535120453701) (lf 9372026945722454507560) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587351) (lf 1062964969438281810) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 1098968476951674916) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3277107) (lf 8707773021182350671910) (lf 1597579)) (node (lf 11342766217) (lf 981886984287633466) (lf 11342766217) (lf 11342766217)) (node (lf 14564270217) (lf 9150666019036560490540) (lf 14564270217) (lf 14564270217)) (node (lf 1810649) (lf 675614714251886600) (lf 1810649) (lf 1810649))) (node (node (lf 1207006483456327684) (lf 3375473) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 16174686353) (lf 6420178585559972954128) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 9372026973210245202010) (lf 7583965263) (lf 7583965263)) (node (lf 17114734799) (lf 6051225688587089690638) (lf 17114734799) (lf 17114734799))) (node (node (lf 10256777044239291965446) (lf 837759151089598488) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341811) (lf 6715326497336932417564) (lf 4228341811) (lf 4228341811)) (node (lf 52232641470535) (lf 1062938032812687382) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445950812216) (lf 738672810179985430) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014032031895) (lf 1080956280485314600) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 7600842271570151194654) (lf 1548449) (lf 1548449)) (node (lf 14967070923) (lf 141300398063666) (lf 14967070923) (lf 14967070923)) (node (lf 3482023) (lf 7748542322750639390746) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 945864778902454322) (lf 1543577607)) (node (lf 368677) (lf 963882483530252364) (lf 368677) (lf 368677)) (node (lf 44535388921925) (lf 8855337974269622157364) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941733) (lf 738665109035188232) (lf 1941733) (lf 1941733))) (node (node (lf 113809185431691) (lf 3449251) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622757) (lf 7527046280379342618640) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 1157515273314795528) (lf 14027399313) (lf 14027399313)) (node (lf 16175177937) (lf 738668412133474318) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393367) (lf 810737553593761820) (lf 12416393367) (lf 12416393367)) (node (lf 8389107757) (lf 7379472334386467536924) (lf 8389107757) (lf 8389107757)) (node (lf 122609976533143) (lf 1157540563290570778) (lf 122609976533143) (lf 122609976533143)) (node (lf 16309248187) (lf 7305793441184017317910) (lf 16309248187) (lf 16309248187))) (node (node (lf 1319069) (lf 1080958479508570156) (lf 1319069) (lf 1319069)) (node (lf 1459212463857270853) (lf 7527109338470707314718) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 1062957275004371012) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 9002758795676143108132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3293515) (lf 9002902928456405270596) (lf 22541666230281)) (node (lf 3288719399) (lf 1117010366271782998) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323589) (lf 9371909859828724056118) (lf 130306155323589) (lf 130306155323589)) (node (lf 15369576617) (lf 882780298319118344) (lf 15369576617) (lf 15369576617))) (node (node (lf 114908697059465) (lf 3506559) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642742935) (lf 7896125277042280857616) (lf 105015642742935) (lf 105015642742935)) (node (lf 1089990970954113218) (lf 141296371941384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028083) (lf 7305793436785970806798) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87421711769739) (lf 1144003926019784732) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341791) (lf 7600896313666168111132) (lf 4228341791) (lf 4228341791)) (node (lf 5973286937) (lf 909817295487451172) (lf 5973286937) (lf 5973286937)) (node (lf 16980484317) (lf 7305649328194964455450) (lf 16980484317) (lf 16980484317))) (node (node (lf 125905692598437) (lf 819754099167117364) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839069255) (lf 9298086841542593069086) (lf 5839069255) (lf 5839069255)) (node (lf 6376087583) (lf 1157559257941311558) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 8707755005684329529380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294115631236) (lf 3424599) (lf 9002956972751445442630) (lf 900812294115631236)) (node (lf 7583703087) (lf 5756068777307456864272) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 9372026955618059157562) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600868428) (lf 9002902895471056437256) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 98966516727940) (lf 963859940119330832) (lf 98966516727940) (lf 98966516727940)) (node (lf 8120639529) (lf 7527046284777389129752) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 1157536164438687758) (lf 14832804051) (lf 14832804051)) (node (lf 9298262528114529304756) (lf 945833994992893966) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12684861595) (lf 981891931754414110) (lf 12684861595) (lf 12684861595)) (node (lf 17114325167) (lf 8043744272225569259548) (lf 17114325167) (lf 17114325167)) (node (lf 51133398212635) (lf 891803996489564198) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105599) (lf 909811792090644506) (lf 2105599) (lf 2105599))) (node (node (lf 95668787273890) (lf 918834390481076278) (lf 95668787273890) (lf 95668787273890)) (node (lf 12101460473106039095364) (lf 8855256905078282829868) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114587295) (lf 1157559260491448428) (lf 17114587295) (lf 17114587295)) (node (lf 3211559) (lf 945847186716246054) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 2483101701) (lf 3391797) (lf 9002956955159259398182) (lf 2483101701)) (node (lf 11879653513) (lf 1135014320964337722) (lf 11879653513) (lf 11879653513)) (node (lf 181424653697099) (lf 9372062976718496792620) (lf 181424653697099) (lf 181424653697099)) (node (lf 1777873) (lf 675614718815289352) (lf 1777873) (lf 1777873))) (node (node (lf 17043571204103) (lf 3482023) (lf 17043571204103) (lf 17043571204103)) (node (lf 168228903354419) (lf 7600770206279531741200) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448785) (lf 9372081032898448162936) (lf 5436448785) (lf 5436448785)) (node (lf 17047617742) (lf 7305604285601620901902) (lf 17047617742) (lf 17047617742))) (node (node (lf 118209782210711) (lf 927831143637172248) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107355) (lf 7600770212876601507868) (lf 12685107355) (lf 12685107355)) (node (lf 47834326425623) (lf 88520753332246) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 7453232285785140805654) (lf 16712114361) (lf 16712114361))) (node (node (lf 105014031999119) (lf 810742501865848876) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105529) (lf 9297942726354516951070) (lf 2105529) (lf 2105529)) (node (lf 14698569883) (lf 115459526115378) (lf 14698569883) (lf 14698569883)) (node (lf 3383707) (lf 8707809043382299934746) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 945866977925742642) (lf 2617368583)) (node (lf 892973) (lf 1135019267223158860) (lf 892973) (lf 892973)) (node (lf 59929625469003) (lf 9372080995515052818484) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443613413) (lf 7748371176069194350600) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198828687) (lf 3219847) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443220149) (lf 9150359758868735950864) (lf 16443220149) (lf 16443220149)) (node (lf 50033618231379) (lf 882794046778015752) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177937) (lf 7453232281387094294542) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393353) (lf 837759151358033948) (lf 12416393353) (lf 12416393353)) (node (lf 12685107357) (lf 8043555121041219354652) (lf 12685107357) (lf 12685107357)) (node (lf 972895731106496662) (lf 84670314455066) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 138554707230906) (lf 7748524306153106620438) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 1368227) (lf 810743601377476654) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 8043618172535514284062) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 141300398473284) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 909817289648783396) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760533807327459983364) (lf 3457359) (lf 9002920942854914785348) (lf 79791760533807327459983364)) (node (lf 4228243471) (lf 1080983768276009050) (lf 4228243471) (lf 4228243471)) (node (lf 1062963875027697860) (lf 9298276005921082507318) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16711753897) (lf 1062924286098292744) (lf 16711753897) (lf 16711753897))) (node (node (lf 936845490254913678) (lf 734173610343907344) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 101167352037526) (lf 6346382606463792283672) (lf 101167352037526) (lf 101167352037526)) (node (lf 51132995625029) (lf 1157509776159227918) (lf 51132995625029) (lf 51132995625029)) (node (lf 134706483601589) (lf 9002893891570336563214) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 120407060603019) (lf 878297595452440606) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341879) (lf 9150422815860589019164) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 1098968479837356068) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 9002749782979330211866) (lf 2089087) (lf 2089087))) (node (node (lf 8412490009117514285188) (lf 927840490224205876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839052807) (lf 9298140884738121613342) (lf 5839052807) (lf 5839052807)) (node (lf 8523604047) (lf 1157540566511796298) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 8707773020082839044132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624270987) (lf 3375457) (lf 1098987168649347142) (lf 13624270987)) (node (lf 3288670225) (lf 7526956208386795044880) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 9150539935839179931724) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091597) (lf 9002920909869565952008) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 116560313417860) (lf 1134996725959720976) (lf 116560313417860) (lf 116560313417860)) (node (lf 12416639129) (lf 7896026202248525037592) (lf 12416639129) (lf 12416639129)) (node (lf 14564368581) (lf 1098966829294845966) (lf 14564368581) (lf 14564368581)) (node (lf 69827109511223) (lf 6125012669280108625942) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302559) (lf 1134996726899245086) (lf 1302559) (lf 1302559)) (node (lf 1056831) (lf 9371927859933582409756) (lf 1056831) (lf 1056831)) (node (lf 50033349713947) (lf 1157536166049300518) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 84670314594330) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663461) (lf 963877534855512118) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 7527109346167288709164) (lf 119310502125765) (lf 119310502125765)) (node (lf 778321) (lf 6051171642093026263048) (lf 778321) (lf 778321)) (node (lf 3522857) (lf 7305793449980110340134) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 4630814725) (lf 3391803) (lf 1098969576463302694) (lf 4630814725)) (node (lf 163831125229612) (lf 954873083104755784) (lf 163831125229612) (lf 163831125229612)) (node (lf 113813212455051) (lf 7527109347266800336942) (lf 113813212455051) (lf 113813212455051)) (node (lf 1712289) (lf 7231817306008113594376) (lf 1712289) (lf 1712289))) (node (node (lf 43432789811215) (lf 3277173) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579237) (lf 9150296708473952649232) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448525) (lf 141303082745889) (lf 14027448525) (lf 14027448525)) (node (lf 17047339182) (lf 6125057700878335901710) (lf 17047339182) (lf 17047339182))) (node (node (lf 963870386419859607) (lf 1080953530968047640) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124085) (lf 8855148809891132719132) (lf 4094124085) (lf 4094124085)) (node (lf 103366625961301253300994070) (lf 747686059164614682) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114833139) (lf 747680009434742806) (lf 17114833139) (lf 17114833139))) (node (node (lf 8191210140627843104910) (lf 900814494413422636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 7822230222052832739358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 7919255585) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 1062934182374506522) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3408201) (lf 1062964968028782642) (lf 4765048839)) (node (lf 130304812884133) (lf 1135020366734786638) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448837) (lf 9371846809433940754486) (lf 5436448837) (lf 5436448837)) (node (lf 16443547813) (lf 747672308289945608) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354318991) (lf 3441021) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339772796967) (lf 7896026197850478526480) (lf 31339772796967) (lf 31339772796967)) (node (lf 185823505596499) (lf 909815644542287880) (lf 185823505596499) (lf 185823505596499)) (node (lf 2007157) (lf 747675611388231694) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 927831143905607708) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 8043564128240474112028) (lf 16980091061) (lf 16980091061)) (node (lf 5973401685) (lf 1157516374705487908) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025498824900700) (lf 9002920917566147346454) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 29140078338053) (lf 918829992434565166) (lf 29140078338053) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 9371783745845017919518) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353229) (lf 1157536168196784198) (lf 16980353229) (lf 16980353229)) (node (lf 3473689) (lf 7305793448880598712356) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110510650499205) (lf 3277139) (lf 945863681806843972) (lf 110510650499205)) (node (lf 12819226791) (lf 1117024659922944112) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 7822338323837052616762) (lf 1695823) (lf 1695823)) (node (lf 136354744303784) (lf 7453367386077380771848) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 12147990681) (lf 783715955024183312) (lf 12147990681) (lf 12147990681)) (node (lf 3825655861) (lf 8043483061248158040088) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429731908) (lf 1157516373229092878) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664461525) (lf 8707754993589701623822) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 837756402579759242) (lf 878304192522305566) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325111) (lf 8043681221830785957916) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 91262820859937) (lf 14564368537) (lf 14564368537)) (node (lf 2089183) (lf 7305658335394219212826) (lf 2089183) (lf 2089183))) (node (node (lf 30239724216359) (lf 1080962877555081268) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263121064130) (lf 9372026940224896368670) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070927) (lf 1157559258209747018) (lf 14967070927) (lf 14967070927)) (node (lf 3490079) (lf 9002956954059747770404) (lf 3490079) (lf 3490079)))) (node (node (node (lf 3020038149) (lf 3490145) (lf 9003074068540780544074) (lf 3020038149)) (node (lf 11879702697) (lf 6715317483540607893520) (lf 11879702697) (lf 11879702697)) (node (lf 14966972615) (lf 9372081008709192351820) (lf 14966972615) (lf 14966972615)) (node (lf 139104127590573) (lf 9003074032256896827400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836387863) (lf 734173610880778264) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 7896125281440327368728) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 725164212468531222) (lf 16443416773) (lf 16443416773)) (node (lf 8523800663) (lf 7748326147769501958166) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696870927) (lf 810740302842593320) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 8043537107742221467678) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733439179) (lf 1062940782329954342) (lf 121510733439179) (lf 121510733439179)) (node (lf 3252619) (lf 8707745992987516633114) (lf 3252619) (lf 3252619))) (node (node (lf 10920724719606218129416) (lf 1135007172595253302) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912455614601) (lf 7896125292435443646508) (lf 114912455614601) (lf 114912455614601)) (node (lf 1056857) (lf 7305550239107557474312) (lf 1056857) (lf 1056857)) (node (lf 3260715) (lf 9002893904764476096550) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 1335429) (lf 3162419) (lf 9002902911963730853926) (lf 1335429)) (node (lf 11879653543) (lf 918836589504331834) (lf 11879653543) (lf 11879653543)) (node (lf 119310502109321) (lf 7896161321232462676012) (lf 119310502109321) (lf 119310502109321)) (node (lf 1827025) (lf 639585921796259848) (lf 1827025) (lf 1827025))) (node (node (lf 5167620101) (lf 3309933) (lf 1098993765719113810) (lf 5167620101)) (node (lf 16174686381) (lf 8043483056850111528976) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 9372081013107238862932) (lf 1712209) (lf 1712209)) (node (lf 1080994217999302828) (lf 675618012786769934) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10256632915856673923078) (lf 878297595049787416) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1531963) (lf 6346391615862070296604) (lf 1531963) (lf 1531963)) (node (lf 48934106587159) (lf 891801246972297238) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 7453223278585886048278) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798350) (lf 927833893154439208) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 7895981169550786134046) (lf 2105535) (lf 2105535)) (node (lf 122610245066955) (lf 91270270599206) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 8707755000186771390490) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3473729) (lf 1098986069003108402) (lf 1613957)) (node (lf 3288703013) (lf 954875282128011340) (lf 3288703013) (lf 3288703013)) (node (lf 981896882577490058) (lf 7896026217641687826484) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1990819) (lf 9002704737087451774984) (lf 1990819) (lf 1990819))) (node (node (lf 9961593105863934074886) (lf 3277175) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568025198314593337380) (lf 6715389541134645952528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948557) (lf 1157507576733286408) (lf 16174948557) (lf 16174948557)) (node (lf 1657395039200477232) (lf 7748371179367729233934) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 84628054252200188107210760) (lf 756694358065217564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 8043537106642709839900) (lf 4094074909) (lf 4094074909)) (node (lf 119311441649815) (lf 891797397272313882) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980336827) (lf 1062931982679687190) (lf 16980336827) (lf 16980336827))) (node (node (lf 270361) (lf 963864889196724268) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 8043600158137004769310) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 909834887673495620) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 7453232293481722200100) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133315338247) (lf 3195211) (lf 7453376426261984362564) (lf 40133315338247)) (node (lf 129754989961380) (lf 1144030864524427348) (lf 129754989961380) (lf 129754989961380)) (node (lf 121509793849541) (lf 9371900852629469298742) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175112393) (lf 8707610875103090622472) (lf 16175112393) (lf 16175112393))) (node (node (lf 5435957263) (lf 3383707) (lf 5435957263) (lf 5435957263)) (node (lf 65424633159703) (lf 7527172381168909221904) (lf 65424633159703) (lf 65424633159703)) (node (lf 981902380739748034) (lf 1157554855733985288) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675407239156768852) (lf 1062927584633176078) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1270064574955225115) (lf 1080971123422527516) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564735) (lf 9371765730346996776988) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 891802896977936420) (lf 8120901717) (lf 8120901717)) (node (lf 16980549869) (lf 1098960780370280470) (lf 16980549869) (lf 16980549869))) (node (node (lf 1315079681447600132) (lf 1116988376039227438) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 47834058006599) (lf 8043708244528061857822) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 1062958374515998790) (lf 6376087639) (lf 6376087639)) (node (lf 3293467) (lf 882795694837497892) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261243017) (lf 3473749) (lf 9002920943954426413126) (lf 110512261243017)) (node (lf 3288719405) (lf 1144050655733727352) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 9150566947541339553850) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930605) (lf 7453376393276635529224) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295474309) (lf 918823943845543952) (lf 14295474309) (lf 14295474309)) (node (lf 3825639449) (lf 8043492068447412797464) (lf 3825639449) (lf 3825639449)) (node (lf 14564368595) (lf 1157532865903755278) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040563618513076) (lf 9002920913168100835342) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286173) (lf 954852741804097566) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 8043708243428550230044) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 882796795087323174) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 747682208457998362) (lf 1056893) (lf 1056893))) (node (node (lf 3691307015) (lf 1144013272338382900) (lf 3691307015) (lf 3691307015)) (node (lf 40136939708425) (lf 9372080988917983051816) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038111) (lf 1157554860700041298) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 882796790993535014) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 106663500660868) (lf 3309875) (lf 9002920926362240368678) (lf 106663500660868)) (node (lf 11879653541) (lf 981891933633462330) (lf 11879653541) (lf 11879653541)) (node (lf 7969930299079227113608) (lf 9298239971626505338924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810641) (lf 7231799291609604079624) (lf 1810641) (lf 1810641))) (node (node (lf 1207006484530069508) (lf 3408241) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 8855234388183685070992) (lf 6715326490739862650896) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465169) (lf 9372081016405773746266) (lf 5436465169) (lf 5436465169)) (node (lf 17114734767) (lf 6125012664882062114830) (lf 17114734767) (lf 17114734767))) (node (node (lf 100615985504407) (lf 878304192119652376) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341787) (lf 6862900449926877265948) (lf 4228341787) (lf 4228341787)) (node (lf 65427317907539) (lf 1098966829831716886) (lf 65427317907539) (lf 65427317907539)) (node (lf 13872528070710259286072) (lf 747680004871340054) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 105014032031887) (lf 1116985077504344104) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105533) (lf 8043564129339985739806) (lf 2105533) (lf 2105533)) (node (lf 14967070875) (lf 108862456250418) (lf 14967070875) (lf 14967070875)) (node (lf 3514795) (lf 8707773014585280905242) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 1062958370958917682) (lf 2617319431)) (node (lf 7315234853) (lf 981896879892283468) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162635) (lf 7896161325630509187124) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007269) (lf 7231862342004387381256) (lf 2007269) (lf 2007269))) (node (node (lf 96217938927759) (lf 3473785) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 7600833256674315042832) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948497) (lf 747686057956655112) (lf 16174948497) (lf 16174948497)) (node (lf 16175177905) (lf 747675606824828942) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563877015) (lf 878300893853155356) (lf 14563877015) (lf 14563877015)) (node (lf 8389107741) (lf 7527046286976412385308) (lf 8389107741) (lf 8389107741)) (node (lf 999917878962176198) (lf 1062938033081122842) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139654890143962) (lf 7748515298953851863062) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 1319065) (lf 1116987276527599660) (lf 1319065) (lf 1319065)) (node (lf 1459208065542299652) (lf 7600896314765679738910) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8389369885) (lf 1157554859760517188) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 747687706016137252) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3342667) (lf 891820486278299716) (lf 40133852274697)) (node (lf 3288719375) (lf 1135024764781297750) (lf 3288719375) (lf 3288719375)) (node (lf 130306960629957) (lf 9150566945342316298294) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712081609) (lf 891787497708077064) (lf 16712081609) (lf 16712081609))) (node (node (lf 114910844559503) (lf 3539327) (lf 114910844559503) (lf 114910844559503)) (node (lf 855785096552431766) (lf 9372026932528314974224) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1744981) (lf 725162012908371982) (lf 1744981) (lf 1744981)) (node (lf 136905641320629) (lf 7453367389375915655182) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 102815008792731) (lf 756694358199435294) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 7822257242551085383708) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 1157536165915082788) (lf 8120901657) (lf 8120901657)) (node (lf 16980484285) (lf 7453223280784909303834) (lf 16980484285) (lf 16980484285))) (node (node (lf 125906229502117) (lf 837768497676632116) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528711) (lf 8043735266125826129950) (lf 4899528711) (lf 4899528711)) (node (lf 6376054863) (lf 108862456643654) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 9002902910864219226148) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652502148) (lf 3359067) (lf 945864781318471750) (lf 900812294652502148)) (node (lf 3288703017) (lf 5829855753602429288464) (lf 3288703017) (lf 3288703017)) (node (lf 14027448463) (lf 9372026963314640552008) (lf 14027448463) (lf 14027448463)) (node (lf 1639378441600868396) (lf 891787500929466376) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 116558702772356) (lf 981874338628845584) (lf 116558702772356) (lf 116558702772356)) (node (lf 8120639513) (lf 9150359763266782461976) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 945844441963970574) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040562678857908) (lf 9003074035555431710734) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14832345243) (lf 1080953531370700830) (lf 14832345243) (lf 14832345243)) (node (lf 17114325151) (lf 8855419025868775440412) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905995) (lf 891803994342080550) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105597) (lf 945840589646479386) (lf 2105597) (lf 2105597))) (node (node (lf 100066833784994) (lf 927841589735833654) (lf 100066833784994) (lf 100066833784994)) (node (lf 12101460473106039095304) (lf 9150404810258172526636) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9371950412022486253726) (lf 141303082827884) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309863) (lf 1062940778772709414) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 4630585349) (lf 3424565) (lf 945847189132427302) (lf 4630585349)) (node (lf 12416524425) (lf 1144016570873266234) (lf 12416524425) (lf 12416524425)) (node (lf 181425459003467) (lf 9372080991117006307372) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105561) (lf 6051225685288554807304) (lf 2105561) (lf 2105561))) (node (node (lf 25839664226311) (lf 3506545) (lf 25839664226311) (lf 25839664226311)) (node (lf 168229171789875) (lf 7895918111459421437968) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965257) (lf 88520216551438) (lf 7583965257) (lf 7583965257)) (node (lf 17047617710) (lf 7453178238191565750286) (lf 17047617710) (lf 17047617710))) (node (node (lf 100066162573463) (lf 954852741401444376) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819325083) (lf 7822131141761518780444) (lf 12819325083) (lf 12819325083)) (node (lf 65426781003799) (lf 82472030093334) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641107641) (lf 7748380190965030502422) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606218043535) (lf 878300894926897196) (lf 122606218043535) (lf 122606218043535)) (node (lf 1450145) (lf 6715425577628246376478) (lf 1450145) (lf 1450145)) (node (lf 14698504347) (lf 129753177489458) (lf 14698504347) (lf 14698504347)) (node (lf 3178761) (lf 9002956948562189631514) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 1062960569982206002) (lf 4764852231)) (node (lf 7315234853) (lf 1144026466477916236) (lf 7315234853) (lf 7315234853)) (node (lf 6241755211) (lf 7896044233139708969014) (lf 6241755211) (lf 6241755211)) (node (lf 15906676933) (lf 8707601867903835865096) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206245908618) (lf 3375485) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16443154597) (lf 9371720687753653223440) (lf 16443154597) (lf 16443154597)) (node (lf 1522266157846528083) (lf 1157532865501102088) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2007283) (lf 7748380186566983991310) (lf 2007283) (lf 2007283))) (node (node (lf 14563877001) (lf 878304192388087836) (lf 14563877001) (lf 14563877001)) (node (lf 16980091067) (lf 9297933718055750565916) (lf 16980091067) (lf 16980091067)) (node (lf 999917878962077846) (lf 88521021767706) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139654218858682) (lf 9002902903167637831702) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 1351717) (lf 819750800632234030) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 8855274911780210950174) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 909835981346619425) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 945846087204618276) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 909834884787814468) (lf 79791760605864921497911300)) (node (lf 11142112670088899641358) (lf 1117012565295038554) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1062970472298815690) (lf 9372062982216054931510) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136355549839560) (lf 1098953083654127624) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 7674638256168252850312) (lf 878288798419763216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 855785096552431766) (lf 6862891440528599253016) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 64327135158341) (lf 738678859104550926) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 882783600209592334) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073885339) (lf 810737553727979550) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 9297996768450533867548) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 1157559255659610148) (lf 14564384921) (lf 14564384921)) (node (lf 1720445434923499582) (lf 738675009203240986) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 8412526037914533249156) (lf 927848737702264884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664488512367419398) (lf 9371927861033094037534) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 6375989279) (lf 1062960573539254346) (lf 6375989279) (lf 6375989279)) (node (lf 3408159) (lf 9002920925262728740900) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624369291) (lf 3408225) (lf 8707809069770579001418) (lf 13624369291)) (node (lf 7583703081) (lf 7895891089861657165840) (lf 7583703081) (lf 7583703081)) (node (lf 14966972619) (lf 9298113888429124780108) (lf 14966972619) (lf 14966972619)) (node (lf 139104396091565) (lf 909801899438981128) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9371765728147973521432) (lf 16711622839) (lf 16711622839)) (node (lf 16443449557) (lf 1157559254183215118) (lf 16443449557) (lf 16443449557)) (node (lf 8121147479) (lf 693636809342795798) (lf 8121147479) (lf 8121147479))) (node (node (lf 17044242358287) (lf 1144003926154002462) (lf 17044242358287) (lf 17044242358287)) (node (lf 499769) (lf 9372026939125384740892) (lf 499769) (lf 499769)) (node (lf 104575551798932480008470554) (lf 945847186716147745) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3187075) (lf 7305793443383040573466) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174565) (lf 981884785264377910) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512069) (lf 8043618180232095678508) (lf 13490512069) (lf 13490512069)) (node (lf 761945) (lf 6124958618387998687240) (lf 761945) (lf 761945)) (node (lf 3162411) (lf 7453367402570055188518) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1122437) (lf 3350935) (lf 891820483057057842) (lf 1122437)) (node (lf 19998818348) (lf 1117002669690388552) (lf 19998818348) (lf 19998818348)) (node (lf 120410282221707) (lf 8043618181331607306286) (lf 120410282221707) (lf 120410282221707)) (node (lf 9445732885817342951584) (lf 7305604282303086018568) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863553039) (lf 3309941) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661834789) (lf 9297870661063897497616) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 17247944737) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 738668407570071566) (lf 1974385) (lf 1974385))) (node (node (lf 117659959279767) (lf 1116982327987077144) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094124077) (lf 9150296715071022415900) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215151126) (lf 88521021210650) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114833115) (lf 882787994900512790) (lf 17114833115) (lf 17114833115))) (node (node (lf 8191210140627843072142) (lf 918828892922937388) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 7896017198347805163550) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 10805493810) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 1098962979393536026) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79187223900077411688054791) (lf 3457353) (lf 115456640434226) (lf 79187223900077411688054791)) (node (lf 103365905588388) (lf 1144027565989544014) (lf 103365905588388) (lf 103365905588388)) (node (lf 6241755205) (lf 7896125297933001785398) (lf 6241755205) (lf 6241755205)) (node (lf 15369543845) (lf 7231871349203642138632) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310794) (lf 3473789) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 31339772698647) (lf 9371765723749927010320) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410953392339) (lf 1157536164036034568) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 882783596854001678) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 963859940924637212) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 8043591149838238384156) (lf 12684992669) (lf 12684992669)) (node (lf 5973401673) (lf 90170758414372) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025498824900668) (lf 909809596020375574) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10773132750418941878276) (lf 927837191689322542) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8412634141899923931268) (lf 8043681222930297585694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832738461) (lf 945864778902454305) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 7453367401470543560740) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261111941) (lf 3293523) (lf 9003074065242245660740) (lf 110512261111941)) (node (lf 11745419407) (lf 1135039058432458864) (lf 11745419407) (lf 11745419407)) (node (lf 44535523139599) (lf 8043699252721969889338) (lf 44535523139599) (lf 44535523139599)) (node (lf 136355549610152) (lf 7748515291257270468616) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 14295474329) (lf 810737552788455440) (lf 14295474329) (lf 14295474329)) (node (lf 3825655849) (lf 6420178589958019465240) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230546) (lf 78068681285646) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664461493) (lf 9002902898769591320590) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 981871590655615114) (lf 900809546275553310) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325103) (lf 7600977378459460927516) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 91270270042150) (lf 16711885001) (lf 16711885001)) (node (lf 2089151) (lf 7453232287984164061210) (lf 2089151) (lf 2089151))) (node (node (lf 3154452519) (lf 1080971125033140276) (lf 3154452519) (lf 3154452519)) (node (lf 117661167575234) (lf 9372080983420424912926) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114587355) (lf 141300801126474) (lf 17114587355) (lf 17114587355)) (node (lf 3522847) (lf 945846089620799524) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5167521797) (lf 3514795) (lf 1062960570653573194) (lf 5167521797)) (node (lf 11879702673) (lf 6862891436130552741904) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 9372026966613175435342) (lf 122609439662223) (lf 122609439662223)) (node (lf 130307497500845) (lf 1062924286769856520) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832447000599) (lf 756694357796782104) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416524441) (lf 9372026936926361485336) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 738678859641421846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 693636813906198550) (lf 8523800631) (lf 8523800631))) (node (node (lf 52228882915343) (lf 819747502097350696) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 6420241643651337650206) (lf 1564861) (lf 1564861)) (node (lf 14832853203) (lf 1157554857747251238) (lf 14832853203) (lf 14832853203)) (node (lf 3260675) (lf 9002893898167406329882) (lf 3260675) (lf 3260675))) (node (node (lf 97318121824421) (lf 1135014320695902262) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 8043699245025388494892) (lf 14564270279) (lf 14564270279)) (node (lf 1056849) (lf 7453124191697502322696) (lf 1056849) (lf 1056849)) (node (lf 3309867) (lf 882796794349125670) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p38009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c2704cc78eda0fb41cc838f010a09145f948ab82e620f603b800e8bf70fb43b6877318a61dbc62c861b0c2220f43328c43115617ec22d4c9d8eda1dcc629876f18b2199c5f983ed0ee2315c1cc838f05da0ba45f08c29168f072412448ab8eda1dc462b8c470ede316435f877318a620f43338bf307da0e641c788ab199218bc377824903921962455c76d0ede31643b98c53107a199462183ed0c361844204845a907b0fb43b6877118ae1dcc629876f18b21d8c6638b47231222443c588ab193a20f462386bf2337151c388483d8eda1dc462b83ed198e3274200877318a62d1c8c488910f161fc46e4883d0a9e2bdc0338be10c8a07ea64ec2ed05de2f840338af6907b0fb4663876d0ee6314c5a3918911221e2c45587bb193a1dc462b876f18b21d8c388870f0d8220f4614812701c62bda8c4c76d0ee6314c3b186a2968f09dc13c8be100ca2afa41ec0f707da1db430b86090802372429b851b189917ee1f6876d0ee6314c3b78c59076a310c3328409198d0fb631686630eda1dc462b877318a61dbc62c87630c2e1844304868323120fb42fb85fb0a82151c2a5854f189a311c61e8af7076a13fc35e80df168e0cbc3a28533117204ac3c49195111e2afc13c86a887db46243b9876f0d06198c3b6877118ae31643b186170c22466c35e86bf0d82311c61484ff01c603a41d383b515ee2d1c61e85af065e0fb43c488b90e850fb63b6877318a6125c3b88c5705de069c3b186170c121ee441e88a9024a0fb438780f70a3614cc626519b8cc61db43b88c570ee6314c3b78c590ec6186c1cd839923362d1c2d7832f23321d141bd82ed05de22e45f08af70f12223c3548497093630f455f806701b1466e3b986630eda1dc462b8c530ec6466c38888a9115622c43c4878b0f1e22e444887bf233e2bdc0d381290082465455f91a184f2126c354519f8ede1db462c876301be03746238c290b4e46761948744a3370bbc1748af701ba30a28ccc32f0b5e1c443a288a9232f22ec45c51958c360e6c1cc80d8a3271afc2a385a70e22137c89788a8a32300748c683b2a31f1dc43b98658a31b20dc3f581c6a3171fa441ac873106946263b68a011406461e35d862aa30b205c45688bca3071e443e05181845a354a8bfc07302c945f63b9876f0d0545ee25e885d80062174445877ea2f31dcc3b68694a2ef062c0af5175800601643cb8774a2e710cc11680c315591e5e4598796a2e314ac42f516f80e6003a8b6c76d0bd2187a0aac5b502aa05ca8b5c2830392086259bd16b06460c7c59b516b96560cb45ab5153894a454a8b4c76d0d2d459e1c386090339054e0a9800ea2cb18c41e1516382aa003a898c601226213828b0c6010eb6449c43a5151835a16d48a84815902a0aaa8afc36522bd23163ca88c50eb5457e13e915d83d6098a8adc1ad066a0d741ce5159835a05ca8a1d1430b31422e1c883812115455e31981d6a2ab09ec1225153876a103a8a8c5dd0c3d453e304860b073945361da85b708a5452e2d885b30785452620d8484a28f208c1be514588fa187a8a1c6bb0991450620d8456a27f003403b83df090944f61cf83c0a25344a41be513b836606d410c4b018eca1da458051398f22220289bc1eb059d44d63c588aaa26718043e688bb10ed44c643b912f9176218a43ec78f10fa1802896c1ad0b7605ca895c605090944a64109127918e2312892c55901e51ece45a87b2a24708640f8c1b503e1448645d88148f8722943e1511f8c620f0288ec54709c1446e27e82b8a2330a0c19c81c9047d445e1da84fea22b06bc87b86170739444e0e483390571444617c80eca21f18b4315510d8b7a1d4a885c75f0d2d44261888fe6a20f0c447f5510586ba0c62870c39f21c1440e44587fca203089410f50ff8856105287ec4152137426c11050fb8c6218aa87cc6370c5543de0d78138a1eb12ec879c41721e3212442d50ef914a1e9a876c6330c55206e463881aa1d70e84239842887b70e841ed50e9a1ca19ba3adc7650eb5439e45d87cca1cb1dac353837d1126225441350e38ece1dac33750e189e2132a86fc60110de231c43a50dd8c7a18aa1f0c00d07c1436e463886aa1b32234428c8c710a1217e1d083e08f0712ec42f86cb0f06227a441c8b31105434e31990d2a1af087c86ac7f70eee220c33950d3856e07623dac88b0f69428e8518418a1a3432c111477b8ef6000a867c2530445433685087c2900304ac29b47878f0e2002865c7ff0f03000c3c18780a193106484d82228f4b22d43d250c78ee61db434a83870ede1db41c790c706321cca863d0c708e619143218dd0a18f0e1c3b7876d0c2218241c785990d760c6439850c5804a003a424c8a510911fee00e81c68efb1fec0e1877d0fc91fae3c387eaa1871f843fb50c1a12e2162848c0032122071a85fc297216a12ea85ec87310bd42ee445885ca1730fdc32b50b7897a0a6485ac85f10e6203a859c02501e942c61608d18a15f0b0c14c50ad900e1f8645987e0a1570a8414b479d91661e72854c7710ede13cc37250a791162032852c4172147000c42490a1914a1dea84fc01d0385427684c83aea1371ffc426c873109942664229097916620ba84ac1c52127000c848c7e111661dd2847c8a50ff51fb645a87eca11b140425b4293860e0a4a845c1b504c5422624b82770d4d) (ReplayFast.packedGroup 6 0x32442f98c890a8221dc3eb876f192616bc0d2876310460dc417181cf021e2f742e98601018e0622411c8a90eda1dcc3b88c910be632242a091d510461dbc649832f034a1d8c1c7838706fa471c38686fb039e043c5ee834d18da0c6409d91d8a3ab0dec8cdc76d0ee21dcc6488763238e1c422f9c76d0ee6031461888a90ee232443b18113039e0b8c8e380e323363212062c8230fae1ee43b7876d0ee6324c19781a50ee232443b1861b07360e6436082e923aa2bfc8ed85f30a82151c2a58c89190a31bc8ef811102262f740e7835306fa062404980d5018a2b3a8efc7730eda298c5328d1101c206fc8eec4fd23ad03163b9876d0c2e0e541b98275018a2f940c4806717ba044487b51db8eda1dcc3b88c9105d21dbc64986c111521d8c38851d990ee1f5c3b7876d0ee6324c2d781a50ee232443b1861b07360e6437d81cf021e2f742e986010306024c06380d5159d475e8b3800ea3ab0ba40d2854f0249474e3de87f3912a1fca8e8c37d024e20943ddc8ad0f75473e412837ca39b18c432b51698ee645a23d5c7bb115a1eaa8e5cc8501d230c2854c61b0c2206fc85486350c7611428e4c6330cad471e3b7876d0ee6324c3b88c910d7e1b0464280e31861459e3b9876d0c3618441cd8399071e114c20f807500ee107464680d502e6459c63f8acf16ee2f7404e813f19a9471645891c390fe1efa8e0c26d0d5146fe03a800ea37b1dcc3b6825f0d2d46ee08990f6a33b1b048ce51b98ee61dbc8dbc6350d090fb63b9877107d922ae308839b071e22ac07751a58c0245963dd88ad10f11eb626780ee8f1b1e343d64db5911a1f5646387d4993b02cc34b4a53804e45920dfc62f037d228645a88a0837f1dbc6da81bf0ee61a0c5298c05157d294e3b9876f14a61dc434183f1056e469457b4a5395ee1dcc3b7876d0c2e18242798c9d0742188c5328a6b0d0619946e48de70a5e37bc2898a52993b36d40df8c9d0c5e30128d9c4b9216a0a528d4c61b07360e641ee806b015a03528c2d185055132762798db5037e007c57b87730ede18441cd838f235a073c8d986210c4e1b543418abf193a04ac08b80ed001e05340b94c9d8c2e182429991a9193946ce8d987710ede0adc8dac63d0dcd46ce57b90b1234a2afa8d6c395070e0b428d4c7730ee21db48d64db5873e2f826c6cdc91bce144c6f74a038c2e186c2078cc6837f2bdc3b98771072a0e1c31786590cae0f8c8be8d8d037e36d48d48bf305a2280c6b451a99b5e46963748c798ee61dbc3b68c79234a324a0dfc39903e618bc57b87710ede1db430d839b0d6e1b9c37291a905360adc26780d92366354c0df8089010a2a228d9c399071e092463c919ea317110457b4d8d95ee36642208d8c837f00740df918b07612afe6cc8def072a0e1c55f51b1836618f40eb51af8ee21dbc06f80dd07e146b68d5866519221bec64451ab8ee21dbc3b68c950df6322a8d4c7710ede1b9c8d3c0e90dc946963348c16a33f1dbc3b6861b07360e641c780d904922b448cac085182d42c63b9876f07320e3c11f868898f31dcc3b68c789b431dcc3b8865e993b36848588d8898f319943358c1098a71dcc3b8861b0c2e103c32b4be189fa2f82626cc43075d311e20483be9887462c0e24c058ee61dc410686588f631e443d84af787322bdc3b688150ede31f43b98c79071e09246028667230130f62a781289853186c1cd839900ca03625f9c6330ee61dc4101865895ef18cc40a87710ee60e541c38af71b3219646f78203157f2afc6bf4af7871e20541cc876d0ee631e43b78c7d0cce09146024abf85a2280e16181ce91230ebc417d18b03851f363e688bb0f712056316917c8ddf1e3444946e987320e3c12046618ee61dc432b45fb915e225441f43f18dde188437443ed8c5a195a0e7c7730ee21dbc3b6876318b2314c62b85fb187a125c2a5881515ee069c17781cf17e609cc33386a911221e2c3dd8a030251073e3b6877118ae17ec1f6876f18b20e641c783f10d8230a412087730ee2073c0e4866087e31db43b88c57102a2bdc1778c470ee6314c2fd8c3d0a96125c1f6876f18b21d8c30d86111bda1c4433288af18861e3441f8a03105e0fc2501c76d102a2bdc2fd8c3d0082013c8ca8abe902b280c3b6877118ae17ec61e854b07da1dbc62c876307320e3c64e8c4d01c630a419482e90e2222a41248789036e2052626ca030eda1dc462b876f189a316264ecc4714061db43b98c530ee2315c1f6876f18b22fcc3338ded189b1b040718c28988f1dcc3b885fb1939280e3b685fb1406311c013911e988f1dbc3b68c59188e1dcc62985fb187a0fb430d8611189a116c6214cc78ee61dc464ec62f0cad313633283a91b5d2f8631d8777804e0f0a2fdc76d0eee310c2fd80410c360e6c1cc80d9198e2afa3bbc3ed0c3618448c4876d0ee2315c3bb8be105da0fb43b78c590ec6186c3088c470d7e151c2d3871111521e2443184e1105f0e9c22d4777993a0fb48cf8ded0856186c308864d231217ec1f183ed0eda1dc43b786170c121bbc372829b0d7237bc6f38d99052a201c3bb882f234636bc1fb8dc90a5e144c62651a3802e0eba8cfc3ed0eda1dc462b876f18b2186c30886bf188e46261da845a993b0fb430d861108b61db43b78c59193a1dc462b8763074e0ed462386bf0a8e169c38888a90f12)) (q (ReplayFast.packedGroup 6 0x1dc43b7861b0c220e641c781bf08ae114c27e83f12372039615b823e81b70fe403540c5871e18441cd876d0ee603145bb80db003e05cc531876f14ca003c0a981550e65036e06d80eb0eda1dcc0628b7714c61dbc532877101ca0aac8ee83f085571db43b980c516ee0e3c30880e5235e03ac5318a650c360e6407482b71156115c11f91b881cb1dc43b780e501ce0fc206dc0eb0eda1dcc30d83990736036456782ab0c220e3c0628b7702e6299430b8cc9018633dc03980db15fe013c63785f3004e114c20784750852054405c45f38eda1dcc1cd8611071e03145bb817300e622e206dc76d0ee603145bb8a6314ca036a075c76d0ee6186c1cc839b01b22b3c1558611071e03145bb817314c629940df8cc9018633dc075807317ca013457f80db81b6003a155c76d0ee603145bb876f19261dc464886bf0d82472a075c76d0ee6186c1cc839b01b22b3c075838f0c2203145bb81bf02e6298c3b78c9314ca1dc4648911918621b0466480c319ee01cc0078025047d03ae57b87730eda021460840c58eda1dcc30d839b07320aac06c8acf0be61db43b8877319220e641c3838f072a031407b82ab222a2bfc177854f0c360e6c06c8acf01d61dbc649832f0b5e1e3c35f8c8510c64534637878b809e1e2a3c7c61b01d6184422b86630eda1dc43b98c9107320e1c1c78395018a03dc155911515fe0bbc2a7876f19261d8c8cc42ab8eda1dcc0208865190a0aac57f876f192616bc19788630ee232442a787cc8f1706943ca42ab90c603ac3b7876d0ee6324c19785af034a1dc464887630c3618441cc838f238e038c618816b0f9e1f4c3c5878f102e23041558745036e198c1248d1090c703ac06280f70ee61db430d86110c120e6c1c3813b03362f7409e813f18da32342cc872d10c62bfc8e390a909e236cc6ee845308662bda432c0eb018a03dc3b7876d0ee6324c19785af0ee232443b186110c120e6c1c386bf0a8e219409d819b17ba04fc646859909661d0445e8c298f1630a2432c76d0ee21dcc64885470ede324c35f80eb065e16bc0d287630c3618440b587cf0fa61e2c3c78865118213843a283a708a6462a3e6c1a505de1e5609487cd02d515de00f800e81d71dcc3b680eb0aee165c6464577818a03dc3b687730c2e18241cd83870aee17242e685c718fe2f74644819f08ea14da2bbc56701d601dc09d84110ede1db43b98c93065e16bc0d28a6314ca186c3088399071e05ac3e587d30f2a1e3c43788c10aee12cc66382451822003c012802708b60dc2699c027001d331e07580770ede1db43b98c93065e16bc532877119221d8c30b86110cc61d1421386bd0d7e112427f8c8481d710443b9876d01d632343b68773070e182406280f70736066c5ee85cd027e1dbc649832f0b5e1e260d2816b0f961e54437857a81d71dbc3b6877319260cbc2d781a50f12331c57f91c702d634cc3e9878f118203aa663c76d0ee60e1c30480c501ee0e6c0cd8bdd01f6073c1ca838705a530a643284de8f131db43b983870c12031407b839b03362f740bd8c290f123212614c76d0ee60e1c30480c501ee0e6c0cd8bdd10c62bfc0bb91c701c230a403a841f037e33da614c76d0ee622e65318a65001d218e3b68773070e182406280f70736066c5ee861701fa3224411c4bf0a651e263b7876d0ee6324c19785af034a1dc464887630c360e6c1cc86bf0a8e1d0445c88bd0f121e2c3dc887710ca1804270843d15ee106c63f848f09162b3c63780d91852018c0208be515fe0bb40944371871e0e6411f87730ede2bdc3448c79230103ae19785af0ec61af43a040c58eda1dcc1cc838f06e2031411f8c10818b1dbc3b68773192616bc06287890ec61dc464888b910c6198c8ce8c31065e1d1435f8c8501d6208c5318a650c360e6c1cc822501022b3c06a800f198e0edc8b3486390c61db43b9838f07320dc412482351821218e3b68773071e0e641b8824923023042411c3710ee61db41cc838f15ee208c12480891821208e858837190c618e48be87730eda1dbc649877119220cbc0628789117216bc3b188630cc61d1435f8c8510460dc40108a6314ca0ed48eb4863904603143c488630ede1db43b98c930b5e1dc4648861b0c22476422d83a7076a321435f911ca3b32bdc3b9876d07320e3c0448245182147563df878f11621c428cdc63f07813686331861b0c220e641c78077048a344622b8c7915ed331e3b787730c36184403a868508ad208e1b882131b410aae36082e905550dc63b7876d0ee6324c3b88c910c360e6c1cc80d9159e331c3608c31010230440e48da10eda1dcc062878910460dc46424cc78ee61db4062878911721dbc649832f0b5e1d8c3a048238eda1dcc30d83990736036456788b910c61dbc649832f0b5e1dc464887630c221afc2a387450cc6138404183a708b62bda1b8c76d0ee6186c1cc839b01b22b3c1b883b50be7020c57b43718c661db43b9861b07320e6c06c8acf018a1e2445c876f192616bc3b88c910ec6184432c80810106304457b81c908b630c4331919c818b1db43b981a50ee232443dc80c515fe153c1778124818b1db43b980c5186222a43b88c9107320e541c7838706e244548e380e31a2232142a3919b05da2f940338cc686e31db43b887730c360e6c1cc8371159e036403080630cbd0dc63b687710ee6) (q (ReplayFast.packedGroup 6 0x186c1cc805915a2035c0208401047101660728139099e01640318cd919ce00743b7876d003e03840738ca316062de4027804d0102053641783b081cb03940318cf700b21dbc3b68771192a0e541c78c870d860ae461a41398ede1db4031813917be29a4535869b19e6003c03180590ede1db41cd861b0c220e3c0a6817319aa2de409f8083191e31f420f8452829b1dcc3b7861b0c220e641c78077047e114c344413980b21dbc3b68a6914d60e6c3048399071e0e1c0ce800f029a2de411f81be80c703ac3b7876d0736186c30b8399072a018c20080d715a20b5c09c82ed0222043c62c91ab01863332176c0eb00c610041cd876d0ede186c1cc80d715a20e1c5ef809b184a098c3b7876d17be018c075861b07320e6c20080d715a2027464083d900b20e5430b82d70272047c04d8c2501ca0e3c0f582b917ce463c61a862d05da037c37481bf16f10bb602c876d0ede03943b88c95190e1b0c6ab81b90dd2305a16bc76f0eda1dc464a8b030a9e0bbc07580630802031430d83990736035c568849b04f206a43b182d701ee0bb409242d78eda1dbc30d8399073603ac031840101ae2b443048395070e067c5ef809b013a309464083d9191603f43c78ca718b2013416b81eb17cd0bb645587be80c7018c11cc7710ee603ac32b862d0ede1db432f80c518e2125c64a854b078a0fbc41f88950f7a210443f8897105203941cd86170c120e541c382ed033e2f7c0d18239199204e46668b030e1604a211cc76f0eda18241c3839b033e2f7c0d180590ee232540628763072a083437482d7182e316413982e306a61aa411c837c85db1dc43b980eb0cae18c43b7876d14d60f7c534852b05da007c09591a9001d018e3b7876d0736186c1cc8041102d016626e83f102421fd407580e50ede1db43b88c950ee60f8c5f9863307ee19640f9806319ee3374673802f002e01643cd881f106e0ebc1d8842b0d8630d40e48c790d122afa031c76f0eda1fd430d83990736018c40bc0d701862b421f8c76f0eda2c0c3b6876f0c360e641cd806301ae2b440d483f101ee1dc464a854f05de04943df887f112e031424d8279156d0fc63fa876d0ede186c1cc839b00c6035c56881a901d60f1430b8609072a0e1c09c819f16062f7c027804d18e22f9c40b83d919020fc404e8cd101f6457462c48178ede1db43b88c950a9e0bbc1ca8387191603f42e981250f6e231c4358521235631645f982d68feb018c5f98cb10c863332176ccb701ca33243b7876d0c2e184466184ff09ae321a031c1b70ede1db43b88c950082137440b87f500ca018c5f38b0305da210c0d3854f23a604a234dc76f0eda29a4535861b0c22198c34d845b16f2020c63e47f58eda1dbc56881a909ba280c40b8041036e1dc464a80c50ec61a9c4498899112a20b43de87f510862f9c0338b0305de30f2421c2ed03f913763b98771239103ae42187730ee218c432b87730eda1dbc30d8399073603ac06b8ad11512210c3188771159e19641d380c5093609e40d48c950ec6185c304838f22d21a9c0f5823f1126316460b889505c60dc445787bd10ce454c64385470e1e1c448d586c30a6e14bc61a80f70966049426e8b030b5203745bc4acf90860e6407586310ee61dc41ca82190cb12a261cc838717e6098c8b448438c3603ac3b987710c2e103c8e487df8c361dbc3b6861118a618b422d919f18f91ebe41688428d370e6c308838f02e6368400740eb8ede1db43b88c950d3603ac34d88170812280c3b6876f0f5e2b440d480410fbe21fc5678899105a1fd43df8771192a2a245f38067187a2c0a567c0c5156f1d8c3534a8983e61dcc3b8876f0eda186c3088399071e07f40db86590c5a116c1248a65a32a31f23efc69b1406205c06287630fbd280e3b7876d018a0e6c30d8399093603545684817818a1dbc3b6827704f22f9c0328ad08d371a6c3b6876f102e04ac58148178242205a34dc69b102f007c03587af8c360e641cd80d48d371dbc3b68609070e0e6c0cf8bdf03460314638849700821dcc3b887630cbe0834109806115a209e434d80cb0f5e21fc44b88170cc6468240bccd90ede1db43748c17045e33ca34dc76f0eda0e641c3809b04c630921f8c76d0ee61a6a1e0c897055721fc3d741bf8102305a075c2ed05de2f9c0338b0281cb18bc07281bf102e03ac00f876f0eda29ac27e8409078103ae075876f0ee2280c27e86b70dc903960df861b0c22039427e8453055603ac53240e58ee21dbc1cc838f01ca0fc2532c76f0eda29a4535800f004e007c5014a638c5e18aa45cc76f0eda29a4535800e915721fc3efc8970d4d03ae1d087710ede03ac3ef81bf102e18ec27e80270dca189c00748658a560462431c3a100460fe41df48178c3618448dc845a8f1f1dbc3b691ab0f1e322a3efc0eb07420e641c7823f0fa706cc86247cf834e0bbc2a791d502491f362d7832f0e8a05ac3cac8c10f2321fc3e9478f81fe34622f9c63b0c55107620e8b7516b2050c591441d8be62ef409f8c6a82ab0e8431541538f221f7a075c15300ea03aa0a9c611071e0e6c0aa81730c360e6406a841d00f20aac3b9876f15ee1a240a945f3828204f45eb441d82aa1dcc3b78399071e01e412286350d060aae20e917882ab01dc07541538eda0e641c7824502a62a240448ab682a7020c0428b3881d7) (ReplayFast.packedGroup 6 0x6a4881c49b21c9437638e862aa1a71d7434a48a99152465c3a041ff84b207fc0f650cd90ee201a862c75f033942c621891a2a153030c04750a189720a54267829b0dd5422628985171e0936ce1888fb29b4300540e14d81857607c26b1c431003a0ecc25a84169aaf226c68cc4190a02344622e885e99ef15d41ee83df08ba1404679c41921e2226a673c31119161c0c5684cdd845e10e400c8ca319b9231e2ba88c6998710c46618c6c99bb1f940e34cd9988e070a66ac02d0f0133463d087fe9993097c0f64cc7886231b400e8cc39946117441883dd07c60eba653c48107b9328e847884910f2325610f84150ce2092c5674c9386821d4a648c2bb190f07c40f7824b03e6321a647cc71038e0aec3f281f1211e3236125821e991715d444d831110b642dc84782bb0446092c0f84c8987c611741ee4c878efa087a642c6b70e921cd2640c21f0ce2092c34f8698902f1a6434a824b0eaa087c38288170ff931fe01580c300261dec3cf808e98fb211c422884b109e228444190bb0f0e1c1425e821f0eaa159c12588aa98f30a84638c29518df42b40e34c6d845e10c400e8c59082931ae1888ad098b3211442787e10f0e070c629c21f188f07cc12581ec988300640e145f3873e1adc2f94c3d86220a5c1108c35853608940ec4c31874222d2612c4d70971305e31f83c298231f7c453824b060e088a402c257100a1dd25f3c63f00520f0a5f2c235087219ca5f0c45d08292f7e01481d8918f43cc44d48bb897243041d948b583661adc86e48b388721052456c5750622106414c8811109d2296455869d113b159c22e8418913715d425e48958d4a222e37788748dbb153436e40e1834e03823e6c1a50f9922163b39192910301cc89f47af8a921eba3e7c7690f9d05ce0d3817287371d9c1cd487f8ed24672439c76b2381207e17991368e231da4388470f8ed21c3a0b5c1a502d51d663b287588eaf1d943ab470d8ed21c3239fc7670e7d1a8e3b586a28d431dac3504129834e04a2092c1a70249049e0d381268e831d9c3a047458ece1d1239ec7670e791d0e3b387428d4b1dac35247dd90fe1f723c2c81f0f09204640f88108f93207c3e447a3903e1e8a3e3c8730f8d1e8643987a090ab225442a4805912a2012436c8ad10d92066456881890e322ec438481d9176207201fc8c7007d21be463886e90f7222c44e47c591161f1243cc8a511091e7e452879e8f3322d43cc48779166226a300c8810c0121d643d8600905321e4300482790ee18023c9c8750c010df6414837c8eeb209c1be403f8f2600fa001c77500051e163c280028ef31de400141838346060a0c2c1a30309061e0d18186819706a4065418983460622344c5e70d111aa62ee86a88f3706c43cd44dd836213725eec02923350bb61cf82ec827306cc09c4bd7866645525dec02521a506fe2d181be96f31dac8d04777873e1dda529c39f14a52dde1cf914a96eb15648a94b5985f245aa59cc4a522992c8e1cf911e96071dbc8864aff85f2444a06cc1b101b1034e0d880d281a306c406840d78362035a1dfc39f077d03560d880d4884b0e8c212419f8356067a0cdc1ab03350ef61cf83bc87870e7c1e144c9874a1322263c3a5098d13161d284c4904b1dac84443bb873e0eea1efc3a107bd0f761d083dc89970e9426544cd874a1332211c3a3084510a61d1842883db06d40f644278746109a3a9c76f0ea507be0da81ee8e371dc438d41d5836607520ebc1b303ad074e0d981d283b306cc0ec4199835606620cec1ab03391ba60d886e886e30e7c1b841fb83f60df441287f1915a1fc2568c299101a088255bc7390e6910d621a8ab6959f1a7c55fc45d0d312ade215842f08622adc415c37d0c0244e44154ab79ac62f846c04a89899e12e2410c37d0626206c4104a6b90420df2416c37d105a20aa532c29904462036881880c9407062c05c48b98902217a455c7330e7219bc34f8696914f062c8bf47df80e61f7a449cc0518a521ae4468803918e200a433c2bb05311dfe3bf80029083030c05347a990e61ea241fc665188120be3b7876d0b221cba40bc88b114d1fd621586828fbf062c05f47c19656020c55447bf813a027c5c747a78152000c85087a68f5f069417581288dbb04a41f787af0f811b4636886dd0c551e6e14280d48f1f179429746e9895e0a3406b46a9893a4522353c4a50b66187a34dc76b0d4d1a260d78111033d137625680d487e31dbc17e86d90e350e6e197874286e3008c3188c4685db18dc1df42d78aa6178c24f861e8473193c328806c837f0694190814102d505ce2a180fd024904e6012915681d7000c866814481cb1ae41d284f309950386177854f0c024594092405981ca007c308861b01c203ac229805900ea22e2075c05901ca1dbc3b68a6914d60e6c3088399071e31f440a8245182e0dc4044802116f245bc0b940e58ede1db41cd861b07320e3c06c8ad101ca04e4075824482731db43b78a6481d72054072c61b01c20164308845308b6039423a917881cb186c07087710ee6185c20787df0c72195a070c76d0ede184402c8027117201cc1c7839b02e62de430d83990ee21dcc07280d915a2020460b808318fa018c318861701c219648a9911901e9039631884090cad0386318866080b303ac02c80638ee61dc41fb91cc80b303ac3b7876d0736)))) (q (q (ReplayFast.packedGroup 6 0x466a091c643024544263ee837ca14311740ba80be9b0744d44654c0d90aa21d2529c403080a18c487d87350016001c1e18c0d0b72349430f41cf87ee0f7a091c1cf0246294c5f8c6411f49294e5f88a53045e19046b88d6d1fea10c400e8ca30fca20c442d81c703860ecc44d829b03e6133c26b8f5d200e1adc31786eb0cb61c5425e86b30ace463a5f8c63114a608bc320915121f6001c8504a5387c6294c117864117e135867208fe9200e005415081c694a71024318822f0c82390400a915121f6001c7f48d61038e0a6c150900714a613f4376829107861ce4110842b21a935863f487e5217a328c25c842b099e0f0a1ddc40107ee20fa091c235039e048c1dd8fa30862328c418885b0fc60f741ef845d082a211442788830f0e19c434f8a892326188435b865b0cae0c046aec5550e352a262b384bc8fc70f8c20090b11c550eee331841107ee0f742358631004e2c8c1df84f908ad048e11781230d6e0eec3f183dd08ba2a24218910921f92a267f3910d1ff91f8e11783e3080220fc5f68fe71ffa38fc15081c718e21fa43f282c5217a1e048478f11113612f401582211eb6159c7588307114d0eee09186b70c4208bc25983f707ba0f7c67b845d08fa12048ce83bb0fd21ffc0e381c3043e07cc32e85550a6608846ae80f705221f8a1ddc84d217a10542158a8907751f8e183848108fa11ac1fb822f049635840e387e30fd21f94450884d10f222943aa868d0e0a1c1c32b4d619b06357618e834b1ac235747578ff10626093c151881d228d360e03183f705423c6c6c185270c3e009c27c8b22a33b0044850cb23077e133c2158c518972328c42d4aefa186087a091c22f18a2048c1ee83df19ee1174235847d09022bbc850822121fa1ffc3fe8431217a429c6b48d651fce12e48558297058a133c7fe829b1e2218bc37685270e92187a850d1091fce0a4466e4aef845e3144577822121fa1ff421890a705323f9a577c22f18a212cc18391091fce3ac4577803301ee14cc2aa801918e21e043bf82a1101e42ec7fe862f214144261178431003a328c20a8bed0fca20c442281c703860ecc441831d09ae13543388673104a359e3a09197111d2bbe7ad8f110a4e00645774123845e31441f183fb080220fc5f68e3f02461ffc85e8781113600b40158f5b1e223ac4039848103161f7c21ac0b904b60362091c22f18a20f8c200883f17da3f9c71f8d6707fe0fec1d08221043e0d2c8848f5b0612467478882c5005a31c43c0877b0efe45ac14e82a10fd2328c85d8123038612f4134856f086946761838fe715de0a440e387e9217a1e0425e802b0ace229c7584aef9fce35946b483a118e20a847fe862f0c56002c577852d0c3e16146064aef801627cc42f847d15dd2fb62188bec98a318c41fb806321f60f741ef8cf70016001c22e846b08fa44f41df85510b6e10ac30f90fd035a06ac68e830702b9073e28b85130e061bdc37e81cf1e263e9462891518d6e3fa4803910d85423372628cc511fd143ee1cf90fa98a308bc5298c511fea10c400e8ca30ef61f9441881c3075e07cc0248e41220704ac862c01f00dd31461178631004e0efc89e842b09fa328c803880b1569294e117866308220f8c5298bf19fea2fbe218801d17db0ebc553cca31061294e20486310806390400a8c7105360a8480384fd14a61bb42de8456907f007400a8e3e839f140442f848107be0fdc20083ff07f60f8c331883f045e073c35b8aa70ffe1ff441a884d214e358c7f38ffd156b0a8414a4aa78442087c1258aa7156a1a5c359864f182a09041bf838905a12ad63af868d05a20bdc55a4aa784962a9c62b8beb8c9e1a5a553c34b0d6e1884346871d17d60e441c482db01ae09045f68bf1154e09b4191910c97d71c6c32c8bef0506086241fce2b1f463a7400b802b2162192e84b8002839f140442f845d039e1ffc42688b2839f08bc280885f090211f41ef83a10cc6088410f81cf107e192c3158beb18a20dfc1c1875f18ab09044d94c51833a313e1688c4585ea04625f5c85f090211f450090c5023d192e125885f090211f41ef840107f6192c32386970ebe067455a811e907f3c3c1888ef4839f08bc1108307090211f422e83f708020ffc1fd83a10cc620fc315800b039e2bbc606858517d626cc649873097d71db45f54c0d8e6e1cd40b1876d18192bbe8d68c450b0a4544577861e988b1cdc0b18c85035a45b20e7c00b039e28045f5873502c630360d685c10c3d2fae2c2915122da2bbe0d5815c907f08bc10f824b04420c1c331864b0c5e191c34b876d0ebe2ad441f8835109a10646b18567096a359439a8c450b72187a55ac34b05a20e441c482db05e20bd406b824117d62bbc55a8c0d063a069c1359102907f198c2088c51189e161438f8451107e3152627c89f110e464c62784310cca12d43638ffca337464c2b38416a333094c10f5195825601ba8c9c2210ce62ade1838ab6982f00a485e884d0aea105c25d842b099e305a8c7d1152239462e0158784a2d7042c3da877ea2cf04ac0345165846a10e463f515d80561e028abc2c522a71e044078294a29b1e148a5c84f0829452639c8672a27f429c61e513983e207b40c7913785e60b4a88fc6ef0d35445618a9114a23b1adc39b87350ebe1d2c1ce4bdf8c7e2f7a88ac3170739444e2b180f2a21b) (ReplayFast.packedGroup 6 0x87c110801d086235dc24b8bed108a22aa644c7ff106a21341d788ab991210521ddc2c31c190c261178001061231f435d88ab0fd21f94426908f10f208843208643060e3fd46b88d6d0c6243ec8a8800708560f0c1df84e308060eea455c64311552c0e32d865714a70c0438d43bb8b120eea455c001061231f445586411fe922ae31886bb074a08bc331862b0016001c45588890f0e088432083071fd2294c1888f5d0b2a058c2658735068613bc58148ab8c621aec1d2862b000e08bc455864114a610ac20b86710ace1a7c15884cb0aa20ed4277865b0cae358466ec2170e35294e3188371078613bc6b048ab8c621aec1d2862b000e08bc42787870442087c3208307049635c47f483111eba165445591930eba10ac52983be98fb19043219002935709044a845898afe162430f43bb8d761cdc15885e50c3e13a426543098776000418486bb0a4614a429589ab0ffe21343218c7d1e2235946b48cdd07ba117423584190c3e159c673c4ed09953376200919b1c7d31f631883f721f60f740038a8988ba43fc1df49ab845e198c1108643060e14a429186bb15120f742358c7d1aca35a44d54c7d8a52148c35d806321f6001c59184bf09d213bc39a8753071a187a544c5290a461aec1ec83fb07ee45e46b289ab8c3e15fc39a85b909950c2618487ff109a190c7fc83f707ba117445944c587ee100472f4309845e088410f834b0c863fe46bb8d7b07ee0f747f6848106123adc127843919ba328c14e87e518fe07ec62043bb845e000442f83df093e073c1ff8401090213143ff86431d620eec8ae8e3e898b088410f830708fa12044d586bb0c8635946b4861f0afe13142dc873493573fe41298ed085631aec266420785621baa091c20b03d900060918a89135610e44638001036a19048718123000226ac21c8a890c82339c7e28c7d0ace3c1411a801b194620c43bd83b3006600b426b8ea304be081a63ec4b31f8a159c2b7856910b2134411a801b18fa117442f83dd07c6154c1d785331062179c3cf908f012208840b3830702c131f600d841518fa4272673c8c7036a339c871cf4d0742298c7aa84d710b312e442d88591092425c20a8c890759339e8e98ce71a8e352c01f8fc50ace463c7e78c51846a135c6284fc5a1e612f2673cce708ba0f741f1801b075e20c48478849082e15a42b78833217621e43cf84b909a208d4048808f21c608840d281bf091e44ca781c64b075d339e20a884b2176211484b84b9097a134426a856f00360ebc63ec415108a220c3ce82350122023c87190fd034a06fc24c9132840f07b40f8820d05e6081c71c8cad1956463a544ca8900024754544800119ce3c0c09189ab087206d41d08a631f8a08d463e8ca308ba0f742008e2f005a004c3bd4ce780022a248ea8a890002048c4d58439118e3d2c0da83a114c63f1411a8ca310b612f42b38c7d08ba0f7467384011d4231fc7174c7d9946216c25c841521fa2114427830711061e1c339821f0d7e092c6c08c7ca3ab19047de51d384160b2c0f7508985360a524d5c4390a262a240008123211226ac2ba8db3082e212c8538703239b0a647d949ab807e3ef40da866308223d3411a801b048626ac553caa7076526ae7de84b509ae3f3c53189a11356161422c4c11802e0ecc4188837211e1e14608802b1d45422609184391512140442f845d082a213c3c383df093e1bdc3318411046a115410f824b03da081c32a82431805339e0398c1122de062c0af87ff0022059c3d08090951308d45448ce702460e7c00081b50c823ecc6458f4d0872328c42d84b9099e009c591800f081201cc7188c7f1d452a26673812307ee0f7422e8439082a43f442388451096213c18388a1110642ec3c3821f049607c415d86310ce219cc34f87390cae1c1c382875515121cca6b3c4b900562172673c1230002140428981cf1f6614040e790890a260e7c0da8ce71e9a10e4013916f1d4631fc718820d0812465201fc259040e07b2000c123007e000411784390032316420b8569045e316420a845d190e0aec65187e50386071c0f981ed0496087c3fb88830ce219cc34f8277091a0ca440b869b0d82359a8e5c47d0a6547261a187349e5b083420081ed03de0f7434882cb0e36197a531c6b714c5358e106840107ba0f7c037847d0aae14ca679c57519e5000628b851308724724280822f19461f94418800118b2070c0e384171ac607cc2b385751e5a368c6d281ed03de3ddc12c82cb231e407c150904c800300740008f2ca39310e4280822f10be117420a801918b100060008011002a396c106812b03da0464034824b04be05d4060821f1d9a02943d487fea3831c6c32c403f824610e401f91c0a38f0b1455a51c18c6246e61178ca30fca00646208c5903e610540f681ef08ba092c15d821f0fee220c338869f102e1c1c32c403f8a1e145c2828513045e076c65187e50032310462c81f3082e10540f6856904961dec10f87ff0fee1e844418091011e438c0d2848f0132011401f8792a35f217425c466d899e12ea119c6710cda08cc3a051ad875e023c8d5c7a3106d125e1a5801d0fc2425c44181c703860ebc338831d05ca09a424b90e4a3531e1c10f51a385de20aa8d0c3f707b90ef601383bc9b4307e46d0519f80462c8a8cec019038d21ae4358256a337005466a5151845e)) (q (ReplayFast.packedGroup 6 0x178c4258bdd077e42ec26785510b6e127425c8d790c3d339e10181ec90cf46a4427482590ce07c2324c31114c90fa600b8e2a861310248cf42338a5645c41ef849f1aed0006000830904660fa432481b5074a198c3208fbd14c610c467384cf104a43fc15885671a22105a412c431104a1ffc41a83ad07660f8c00880171e5a38c2412c8251c6208340f6824b182308d410f48258862344420a845d082e159c00b83b3106e20444128c111e993446422909700360eca673c6bb0996159c2ca84171e9a212c42790a70f0e2092544c017005a1dea412cdb30446092c0f882bb2399192618482330d76339a273c4310765000618482330d7606d41d283e90cc643ec5318bf11ac600042678d111aaa139c21883b3191220c44248825082a0ac422e852322f20f74544824b04460c1c39a85b90c920e343a944e797e206d435d90fb09cd35de1ef82b107fe16226aac01709cf13b42738d411a861922688cbf1195632b427684e70c9122163bd8f03109222aa423c2990aff429c3bf4001861208cc1d281b514c6358c5f886bb21f60fa426584c90ace15fc28085231a2235dc2188017082e322442388451142425c44183af07660f8c1ee8235061208cc35d83e90002088410f8673060e092c39c873103e21d548b682bb0e0a355438588849aef35046a18cc29a2332ac6568cc38d76132c26485230b112fbe84981c28c93162430f852905610fa611983090c920e940da8a630d7618ac31886630c820fa46bb84cf1a2241346618bef21ff1aec25f90e38aa214dc301875d21ab1cdc39783370ea5330e6618011002a396c796c20d2329330e1178c870576330a5f7cbef056134461178431003a2a9a5f7c6bb045e06d41d2862b0c62298c5f78d109aef1aec11781b5074a18ac3188a6317de1aec2658d118ace10e420b4cc398f2407a1f4c3a5036a298c35d862b0c6208bc1f1864d0c8e0fa40f681ef209a368c6d2824b043e1fdc3fe87e1214e330c27684e71aee0ac416b86950eba344430f4d779b4a368c2c48d118816396c00a81c70542407a661c2bb0d76132c2ca8f77203e205e18882988c930c2411983a5036a298c6b18bf10d7618ac318822f1986205c1ee83df08ba148c2958c6d1aee00546438d611a22082c0f586490d2e1d7c1694d7b867a1d4a688c1ed0cbf1a4432f481784660c2435d822f036a0e94315863114c62fbc6b18cc3104a2fc41f1864d07d207b40f7824b0576087c3fb87e111060ffc11983a5061206d435d862b0c62205c6bb48258ace12fc6888418902f08bc00a81c7061208cc35d81b5074a18ac32383ff14c618c415885010a520f648bc8817104a1b045f248259b6220926bbccb7196a1624158852909da187a6b1c401041a0f741ef81ed03de148c348865f1ac30bdc38d4cc38d7608bc0da83a50c5618c45318bef198635841178015190e2fc435d81b5074a18ac1ff864d03da097435d84cb099214ac1ec91790b120e4c1694cc38d7608bc0da83a50c5618c45318bef198635861ee845d0832331e2b384ca99872fc41d281b50d7618ac31883e307fe0fa465b8cb50b12132a5f8c46b07f60f725f7c845109e31643f08787003a005410f824b03da07cc10681c11cc60a8472648a3858a0a621f4c22f17dd08ce1848001046600041f48fc1036a19047e583a114c63f7411a88a2951307b43298698914719047e58431194620c44518a89082a11741ee83e308022fc2544c431108a213c44187870ce619c410f869f04961a5c0f681f10eaa083415d8e35002e42c41d983e30d7e0f7c280870487d306d400085f307d1131631883f715120f721f4c6411f96073c1fb863107ba117411a8439082a211444186710d3e196c32b820b1ab908ce6b082330c82076c262822f1b8636fc8248431003a2fb465187e51062071c0e183b307d21b1486a44c58d7a08bc2628cc3045e321c15d8c7920451316008801d002a131472f83df1ac6149c79642339ac2190411781db198e370c6df906d209218bc218801d18da328c62c8bed0fca20c420b83e30916071c0e183b30b9207cc1f4859d0a8a21f432d87f711821a7c4418232998f08bc0da83a114c6331c82d4d618c82339c3108d611aee44348164d77845e073c1fb806307ba1174235847d087210544278c590f0e004400a821f16460efc12585510b6e07b430f820d198135ae1ee91cb07bd35860da85f320da073c28084392371339e0da90fa85b30884406829685ab0b641c082d4992b0c4485743098c860c225f8d0b11c69125e11a843919290c2624b830917e1125e321849688bf117c41347e38c620fdc1df4497861200047d484970fc63e8a64dc4cf1117192c1d947e38862222c20a845d07ba45c420087e31e0238ac41b8017005a1e12445c6bb1a7634f442290970fc60f741ef846b08fa148c2c4882599ce187a24bc0011f521aec69d8d3d0c620fdc87d8007227a0f7427484e308d64512184c001045e0c24218801d0c82190c64d8d6f1ad6328c5f687e51062071c0e183b30a8a0fa43ff87f7109a220c20a84170ce2122c2e4859d111620921f4c54505ca10c41178221043e0c741a5849704d221140fd8415082e0fa42e4859d1055326e00e84311912358435d822f043e088400e843117da0f8c1ee83df08ba11ac2918415108a220c24b91930342326c2c44d61845e) (q (ReplayFast.packedGroup 6 0x105a02ec05d01b147868cb8826a3bf1bbc3e848c5918a22328eec22d0fc231028edd159067603ca8ecc5bb23ab0cd48ac51b980520efa8cac33f0489464e1b5819ca2cb15642a883daa2171aec2ca84caa1bf0d94844c2f505a110d621a80be9b03092c6c04fc583aa075c112829b05b1355604887a38f46213a696c3230e8234ae8cb91469a230aec8444cc78862328e1d98417099e331a62bc2bb03dd314686582209847080c0f74c218caa1baa60ec20319ce07bc60dc24b057629925acc36106312a9e00d888483ff07fc35d83a5000206cc87648a58b2a0ac224bc3310631051e3bf87c5028d0abe19c827b073907fe32182af154e07fc00084970406306a24bc641000218cc3318c1b007e2fcc67381ef04be097424b8b590042229473491651db52296010801118221ffc3d088a51cbe3b4421c80c32219306e63e8ff9046a10c410f87f71912220c00b86711c8a1a7c79644c5805622120ffc2af154e000432081ff0406344463e41ff805218fc0ea8225043e1ffc42684c51b8237140ff9002983334b4695839c97d3097488541ff83fe00a431f81d503ae07b40f7833904ba0bc41ce48a588623222450c6b70dc21cd2157c641055d1d56865821e8df30b0c14a42af8c860aba24bc2030c6606cc531800921bd0eae2978118855f00045538d550df2009400086330cc61d541578fe90406437a157c0010c66228400084391fea0abc80384d7232a105c2b385751eba0eac25c885b211e21e424b43ab8c66140428b87031e2629948ea8307041e229c131836b06ca047a157c4391ada35c400081b307561c0c4638fc51eba159c157827b17790eae21c8d6d1ae200043198a6523aa0c1c108820f223a159c1d584168eab00043198c310eaa229401f820317e609740f78b5983ae07541788339073a06bc30981ad0c3228b627f80ee914b3f9c7f8843109ae21668c988311092105422e885910bd1d5631987551143080c0f782bb23a91d563aa8431046a006c644821e8eab1d541d086330366198c86f82131c7e08d421c8c7f118e3ac48b78f5a8eab18cc28087030dee1bf442f83df23aa12043498655041e098c1b28c568df30004012800119ce355455386f91fea3fa40008ce7087235b46b88755118e3f147ae85670756105422e86990d660abc62890068eab000467384390c661c0c53291d50622084c7ae8e41145a0eac00b8eb3082e00ac25a87058006425c27346f98002339c3198aa718621be47f38ff10862135c8c988311092328c8dc84148df300043198bf11862339c60d91d904261c1437c82c50eaa2d64331841108aa10e411a8be88eab0764112821f0ffe42f425c8c230cc61044610845508720ccc60c829118391c1611a8a65060e0004618821f0ff21ffc3fb87fd1142213485e8883214e12e445282950eaa1c143618ffd1c9210c400b8c88a3b3075c0ea91d5044a0ce437c82c5043e1ffc85e84b91842308e78884d71e353086331841108aa091421c8c210722308c293871a983718cc67385010e061bdc1ef91d50422194c32a86971836475e3af82d0a3ab075c0ea829b044a0a54406821e9aab00043198663005235541018ce721bf075c0ea833922a935560008d111aaa437a8e6c21303ad472e2ab852ea27f3afc1f38df8a1ff44d438850df80023d7487f913f1d6515e686f8578a3731174112869907ba194c0ea51b189420f728d4d1290eb14526424841697db1a6414680ba954f092c0008ce717da190c320824b000206cc8018633154e3acc21c91a91eba15d420b88451096220c85d84bb099e35547fa84d7200e2ef415b86b7044a45243764d558c6635547f451a98c82190c0008025145b0004801913f1fea01cc21c866308220eac20a845d0d321a743ef86b10eba3c4c29c85170fa61154516513f80e642c61cf87d2954f0004320864321fe3fd401284310c662a9c7ae8575082e44fc7f44aa78c86190487f8ff5086235b46b8824b00020eac20a841708ba159c34c86b3055e401c26b823500362a9a157d18f04220abc8d843ab886200040d988450f3a425c8589195099e135c1d59007177a0adc11290b3233f059c0485195908a425c85883e3109642ec27380170972390428b8213232a3c4a858c43121620eb472084d70426401c899c2b7027143fe00084390052024c319823518fe39041098371081201b40ea8db389521e6a6aac029182f305c640c7ff101e30f25f6c24b0002355467386431a2232047fc8eb709022fb2640cd110002190c21c9133087218cc42290971902464c26b8c31109642ec4229097074206cc75d8ff1004a44fc00780731b6532064278787108a220c7588481046a32026aac24b0002339c1258d550c86000487f8ff90862467c20a845d17db0f741f184011c8a005c11a8beca33f2114441879d046a006c338808f0d3e030c7968e44a27f213c3c3913f109543fe125843921fe44ce20a845d07ba00943319132a1ff10e44229097110643fa8c9c3ad07c60f7c42cc50110b1454642d8861211e204461e5145802e3c0a899c6330d32194c35981d703aa0ce4122510d846a023a87fcc31046a19c463f869f1e5a38fc724801b09ae139a796c6330426100432d4db39eb63d9426b83ad1aef12e46b1c3e30a020f7a6aac00119ce344600080290c7e0e8432180632342073c26283f70a02) (ReplayFast.packedGroup 6 0x61a605c235221a334410f46d38da618aa603c4050cb930163128658980316445f9c6bb09952fbe35586570db21a1257bc6ab118a0db434a48c58d561a62417c5b30b6e132a3b9c6ab0d0d0abe79284d71e3d016602c82ae84670164119477180b2463a3b6c05922391a9e02c8cc28b1301642c4466180b2445230fc0590d4d0b5e02c82d687db01648ad439d80b2187a031c39d00b301641f680630ee61db434b8c1323dd01663b980630eda1a5c8f78bf323d619843b9876d0d2e018c8f591ef0ee2016432c81eb180a302c65d8641199919868fe8d4a8c372ff45ea4399827e2d5a1c7c811052d0e1e00e8c430761018e03188c5070e0fb40128d42870f2fbc3b9876d22f21a5c22e8c0e80c7018c5f783ed07320e3c6038387036609046a18439133d0e1e30d83a1001e198403983868cc3186c0318c0717de0fb43b9876d07320e3c8bc869723e209143308439046a3002330c61b0cc20f644628399071e0fb41228063180e2bdc30d80590ee61dc4417865908022fcc0f58d4319da37526a9c5d906b645826a7c35b0eb1198602c866099f7135c45d4ced8de61bd461f4cbf963203ec56d4cb7a24e1d62656cb63178a04f462f4b898b2a057a462c06308722fba3b7cbf5165e04f45c14611918a2cba304cb07171205045c043878c3601643b7876d0c2218241c783871ae21aec18c85990e65327e25f859899072e0c5568867813a026c4334c338c4e1cbc0ad8730985f2304412c79102d5018e1f6861b00b2018c8b48de68c2f092c412439584962992031cc330c360fb46418d53096601643b987710c2e18441ca838f22f235c435b8d991bda0ae4150865700c60f646d784ff09ae30ba619c61b00b230cc35b8d7098670fb46418d531bde1dc43b68395071e37b46cc82b905421bf437b8c329907186c5f991f095ef47e457b4c7b8d361bbc4574c698052075260ac41908ba32dc42f461b982a2fbc3b9876d0c3631a48bc8697049611740ed805907da1dcc3b88399072a196432b8645043237246a58409045e369421888668c37186c304848522f131a660a90c700e601643b987710c36185c32c8657042642c42074c158c3618248bc8485237a2fbc1f68d7f03fe3622609cbf31a85303e1258866981700546434c0985820a525f7c059181630246de8c05197e00c45f98d4f002a1dcc3b8865903e60fb46ec822f17dd302e3b9876d0d2e0fb46ec8c0900b21dcc3b8865917e6018c0f58d4f1b5208bc8fa4a0380e6280a604cd750c86377a603c3ed0c36184422b4bfd98d204f45b940598eda1dbc310873117fa1dcc3b6869500b2301c02c876d0ede18843978567060e1dcc34b824b0d2a117430d8609071e0e1c049848504461ffc318862f0c66358c2ca8318980f33b424091bd1bb9300e29584cc97fb1dcc3b6869704961a5422e86211959231609f8b82905f1dc43b78c7b0cce300a3b1c5750975143600e83ae8a07135c1d840c5a14e0a52054d09b082d01666f591eb0ee21db402c8dd10152031437e86f7182903161f68dc9045e18cc6a540a98c12185c41780590a5e0fb46e48dc50c2218c431786331b4a13fc6e68d4b09ae08bc60340598ee61db434b83ed118a016411786410c66356a02cc6090c2e20bc297824b00b237141f687730eda1a5423d845d17fa363428985150a1a140c67d8037043e1fe43ff87f70f4a1f1c44180a7015230240628671092a1d8a604c82f07da3634310876f0eda199424d8763181e2bda3b1cc9f0c421dbc3b6876306b61d6c46687dd10fa06142d785a123d205225fec76d0ee61a54310876f1812302c3328bfd181f106c3974c0b87da23163208dee80b31dcc3b686970ede1dcc6418c0f0ee2304c02c882f0eda185c304824b0a5e302c379869508f633ec22e88c4990718cc318862f0c22185c41784ff1b8a0fb43b7860923fe36bc6f684d70a5e363464151ff845e47f63208d5a9bd70fb41cc838f0c660902462c059006e087c3fc87a50152029c320835b0bb209e424d88c50d35371641791eb1b8a19046f551fb90f219c28fcc0c50cca01628c0c01d21951ea63d487e897672ecc5d180ff15c545f639d882aa2d31aec6b8c3a123e235a60da862a9a8708d48c04d3d804e0efa40ac021102932de28084bc996300741d94cad8ede1db439787311127159c18390c8902b08040ea43ed902a0f8c1f64815a2d2092c3b987710ede0e641c788150c6e018c32b84090d0a089411f8bf3112632ec6b8821f002600bc86548938c8a32c410f80130062432a40ac7730ee21dbc30d86170c5a196432b81f3102a224c207821322fa1a142158225195a224469e86451a9532b64498da50c8a35a240ac81508561dc43b9862d0cb245a48f881eb17e6195c200876f195a350c65b801523f2321a656c7710ee618b432c91f117e6195c20081f30ede32b48fcc2250d0932b68b4824b112232b400b821f075e47de84b87f69123007444851f5803a321a8f9d0c1097137766de86451ae9375667d8c7f1999219e43384149ac7213420c8d4f1bba36a46ea801d1ac547c68b487730eda0e641c3826309021a528f7c7730eda0e641c3826308f61a52417c6bb105d46368c683aea3db07cc84f51eb8ee61db42398694a3d30c1c3984d63a17a20d46b151e789ae12da6b1c4d70762358c25b51e5836618e431551e3909a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc462d886917c601343d78c630dc21d4c5fe864f0b5e0e6c0fe8c65036e199c1248bf690d317dc5be83270bfa21a25beca0d141e06ac5da835316e349b461c4327835a17dc5a881ab176a0e343098327065e30ac9318bfc90d306bc57c81b1158a06841be88430caa316a421d1c30a9a49aa370c6bd0dae2ff42d787408bfb06c4562827504f22f8c3288c648bef06c40d581a115ce2dc409e832115321b842fe85f70a9215342a78bcf177e2f4c4218869171e20b413a827916fa194c5e84b8f83560bac32a8b7c90d318641c981ab11861c6c35e86d710d12dce30c839312db298c38d4843835625ac4b6834924da2e9a370c1ab16e204f44b581b1153225b41908ae7034206b43708b7d009a09d4175926f083a2e3c5e8876b16e60d245d3926d17a60bac13a804d035606b41c683970102182409482490f7a06dc3f9884296e70bac5b94b8f836206ac54c81a10d1a1a3c5e380bd171e123c3df834b192e4982937cae705d606c40d5813d15320c840d08765069e2dca370c1ab16e204f457386e105c20bbc1738ba717a62e843288b4717a1498e36c8752968f06ac09e81b115320c8430c83f11ac2498c5ea86bd0e822d1c45f526d8c32298c6b046e196e204f40d586e106960d245c78ba724d307ac932c393070a0b425a3c6ef0f551b865b8813d036206ac54c838d0c261b841358279171e2f44347909a8dc32dc409e9269036206ac54c832115ce06848e787bb24d62efc370865517a521a63a08bd48dc32dc409e81ab24ca2e8457381b1153206849348321239e1eec9358bbf0ca62f44416886911860e343098b470ea61af43708bcf0b5249b2932c1a116e204f49348321239e1eec5739265025149b6094808309c2010c0258f02968f2dc4190813d035606b41c6839724c62f541cd87410d82199c5d08b470c1149ae0278128a4d306ac3b5876917a219445e9526596e206ac09e8ae703622a640278bbf053625ac4b68619035a184c0418cad242a2f3c1da864d0c56298c35d84fea42b06b40d784cf01e12dce0268275242a04a25b8c1ad16e249945b946f18de21d6a932c1ad0c260e343a989431282298a5b8c1ab035a2c6c1a681b1150e2b9c39c832324d22dc4399926504d609e459e868f16dd499639c873305de1d9c0d681b1150e06ac58d81a1105a29ac42b8899100649948728b6f0d1a1a3c5b38b3d0bae0274233864504ad49a639c861907261c6c35b873496ab06c40d58a9104f22eda571c1ab035a2ee409f8b54873306ac0d6839895af06ac0d681af15ae04fc571526796e204f45e95265836206b454387ab091e2dbc3468b66a4c704f42d78bd495cf06ac0d681af15ce04f456e526181961e343ba525f81f60b84884818887330e645dd525d9a52496e21c8d2e990b16cc6425259880233da92bc22d038549561608106a4a706940d4808aa4a30544927c5b522b1493614280d8a49711242135249845e0882923c3df093e217a922c2212187430c0e35243868209ec11f5241884e1274214523f8d6e1d1c39a523d846a10e40544ddd802e377291dc84f083148e626780f4a46f090c4cf5177800a45da6b1c49d0d7620bc35d82b11ac6132a5eec39f17b948d655585dd084d48ce1fb86310cb548c611b8c40a45f0e4c0d58385035e0b4408b522d8c863402915c6411a0d42de28b90b6a453140408c52279b9e190c6b652258c8a19046c352238a2a0b0485b5221836206ac05c521f836206ac23a80b898df31bc14b4865835606bc432521d8c8a36e28c6c01d2319486e08c8cfca43334943208d36a42f07cc32e52158f76473a909c5d906b6061a908c32f0e81483e1a5837ca41b117405c520b899e0a6c07847998f321de28b4c20922d201c2863c4a3218d482617c82f103dd327e2d885db193d481e20083dc8f3701a403784ad0f35091e54b80fb14ed090e121838b048d481601b8461229946b621991aca40701bc0348553095a0e723d5c27909361a6a29cc2ef0a9e049c3d580ca8a6b14e43028534a403154c29751ff81360d5c0c451fd87420e8c24f8484a3f317b40cf51f5806a00ac72051f18ab215441ef51ef847a08ec03151eb8972430686083b0a3d301d423a8424a37b11ec21242cd859a07c240ac5150971080610080210c66339c0eb8815231f07bc1b282f100b145e631f81d6a2d30bd40f7515b8aa614ca88ec36f0bda067288ac6c11e5143c610182f703dd431e13f80b301a942c626b8d8ca1371ccc39b86b70ea53c7e1ee885f1ba3176c6e84def88660eba6f6c6390d1537ae2f391928f931f244274de784be07c222cc5b70739115622c860f08a9377e22482489bbb0f9c1d74dd98b220ac26eac20d03d937462a9861e9b9b106487884bc9b9316cc2294dc5888e0fd41ce4dbd8bd617b434e4daf85060ccc0314da9840619726d2ccff194a36660d881af004208040344d8d8766430425d4d8987c601c26bfd0970a19357e3228d5e9aeb009c0774d71835a06bc0774d638aa2356e2f1839c9a9716442134d43886210520a6c01d0299327664e869499db01d42134ccd8cce3332411c551104533461a482dd228d333613986a4965b02f405d85e7022a0d9c039819a955711242124a819502020c0448aaa95032cb40428a8099870a3406c4cbb8aa6158408d4c438c9a18aa609ca630ea5303e3ee887d018e) (ReplayFast.packedGroup 6 0xe4c69b87350c421aec35b871b1a620c8434f81b10356196432b86d106e62f4c54e85a30f561c2e8ef816a8da30e4c1c682b90406190c68e4373836206ac1b98bd5153e1eac44b8791037d0dce30c81ab0c26199436086bf1736445c5ce4181864e1a7c0d581ad02c205f4697861907260dcc5dd87350cce188435b8b810e3634c45dc86c103022e621b9c1ab12b62574370432783561b4419383730d1e1a4c5e44373864e1b440d58373171a1a345c84373864e1b44124817d035606b41c68613035e1c2c3df896f12e22f6c1b987528f7f06ac346896512c61b845e6470b835606b40b08c990c320e4c0d881a1035e1ce42d7832f0e6a1adc38d87bf0d1a2ebc5728a950e162f2a3dfc32f0b5e06c40d581a1035e2ba45db8a9b17b21c2e1a5826b05de1b4e412837c8da305f40d581ad02c21b44193845d036206ac369868f017a334c3858a9f013e2e52385c1b103560e3430987530e16027c46a88d70dc11c2e4aa895314c51b4e309838d03562f6c3a9897112de06bc0d683728da31ce4399845d02fa06ac0d681610c320e4c0d88d370e6a1adc68f871b0da2334c05e868f04be347493282c317511b460d581ad02c205f41248c9903621b4c3688a91176e027c3478b8a8da706c40d58a9917a21a3c3df46d1865e16bc0d581a1035e172436886d3091e20ac3478adf0e162e4a415c32f0b5e06ac0d081af15d22f64385c54f104e1b7e873816a8da706c40d58a8d0d1e2a6a368c32f036206ac0d081af0696027c54e8a6f05de06fc3c8824f06f909260be81ab035a05840d88923124a29e41248b1d0dc21ccc347868d0da117de12580b6849306b40d582490bee2c82368cb09017a2c5404f8cd28bef184c1c68753035a06ac49281af12460dce2fe86d101e1092634f81ab035a05840be8d2f0c320e4c39c8667160e1cd431086b70e3634c458f86c11616060657f865882fb17dc0d6818102fa050c0d881ab028229e41248b1d09361dac492892303420e3430986d30f56225c43e85a10b3a2c841b98b168da706b40d58925035e2b4c491854f16e62c7a2fbc1ad030205f40a0814303562494491838d0c2617dc191831d16422c2c3a985fd8dbe1b4a2fbc17d0302050c0a081ab035a172c20e85c9162a1a4c584834b035e2b4c492892316e62c7c17781b114f2092458e849b04f206848724249830205f40a08143035606b412485cb0b9210743468b14849306040be8143028217dc12481ab035a249449186e116420c8c2d08767036229e40d78ad30c320e4c0d0887d0c0223048c187410d7a17f4588804f0e161c6c58f470b835606bc0d68ad305de04a22fec5f7035606b40d88a79035e2b4c3278653163e2c14177804d025117de0d581af035a2b4c2a6854f1622193c58f424982fa06ac0c08143028206b449289230dc22c841918767036229e40d78ad3034217d42478499162a2c4434686910c9e10745848b1f069e09ac17791a882fb06040d881ab034206b41c6861315ae05f44ae8b0f1522256c2fe870b15c60bbc12485f50936123c5db8baf0d1a1a44609841d17160e641ac826b065e46a2124c18115ae1c2c571854f05de17f40d581ad02fa2c3c2d181b1152206842fb841d0b9618048c1824924d621a45d5804d0ca62dea2fbc5fd03022b5c3858ae30a9e06ac0d6817d161e168c0d0882b0c02460c43e88b105de256c0d88a9112ba1b8438883990d7e49ac2fb4869a30604a2415c17d035606042e48baf0d1a09260be81ab176e060456b870b15c6153c17781ad161e168c4ad81b11522257437087ab0732223c19791970fe20e6c35f86c10cca199c5d88b99175a0924304470b835605f44ad895d16e517f60d5817d12b625741c686130ece304c5dd45f797622eac0d581b1152206b4587861d0c26020c8c48bac84930e3430e8613072e092422d863303920ed432d4327871a184c84d417d835a05f40c0813f126e24d4370873282fb05f40d881ad030204fc53f8937126a173430c8393035606841938b530d1e1a343708b3b169a02f42fb839904d6026c2478cf10ece298c67c871b19ea2b8c384870b22f90c9e0d68181027e24dc49a861907260c9c4b68ae2864f06c40d6813f14fe126c13c876b0b9a2b5c0d0854f064e17de0d68937126a0e3430985a10b3a2d5c5a783738da21d4a193c87d112e1a6a0bec1b1035a060409f8a7f126e24d456b81ab06e60d6c0be817906ae0d4c20e8b3b16821a3c9368b5315c6126c29c804d24d22c920c0c1ab035a17dc5da818118ca0c9c1ad8357083a1a3c60f4327835a17dc5a881ab176a283c506818118ca1b845fe832f0b5e06bc57c832718ce153c17785fd03622b140d0882b083a17643ac88cd119e21f4416848f04d631843488c1e905706c456281ab176a0684347868d183e318413585d7091e20aa421c5d91a9d1fc645487108dc30e343098c12830306bc2fb8af9064e319c2fe81ad16a206c456281ab176a06841c6861302f62ff43a98a0d141e298a0bdc2790a9e0bbc19786e1030205ec3d7c37d23860492370c32f0b5e126c13c854f05de20ac0bc80e0864f17f42fb8a0d141e06bc57c832705c22dc22fec5f7141a283c0d58bb5035a0e34309876718262ff2193c5f716fa0c9c2fe81af15f206b45a881b1158a06ac5da81a1071a184c1cb837d228e473c8e18843232e)) (q (ReplayFast.packedGroup 6 0x2c6c0d88a8708c62d9c2ff809b0d262cf22ffc169035a118c5b3861b0bfe169c5b481ab077216ac65685f116a20c8c3b382eb16360d340d78add03622a1c4a089430342497c5a2926d11520bbc3ba837d0f1a1f7406581890082013c07e8b5d16da0f645ba4463835a05a430d85ff0b4e2da40d583b90b5632b42f88b5106461d9c1758b1b069a06bc56e81b1150e25044a181a1013a497c5a2926d11520bbc3ba878d10aa032c020804f16ba2ce45ba8411078a118a2ffc61b035a05a45a883230ece06ac58d834d035e2b744a08943012a198c0d08743118620b417082ef168a49b445442eb835a05a45a881ab16360d340d78add03622a1c1dc80950cc606842ff85f9092a126c65689650cf219d430d8b370e86230c41682eb05de2c9c0bdc651115105a61dc81690dc21b7c187817a8dbf06c40d583b902d204f454c80950ed61d9c4b28bd50cea1b7a370c1b103560ee40b4813d153209e44b28095035a09c430486790dbf020c5e2417b83560ee40b4813d15ce05ec17082ef05ce2e9c4548ba110562d1c4b243f18c320fc20bdc1a102d20c840bd87750dde06c40d583b9027a2a6404a8663035a02040418609195a19e43c4896482f706c40d583b902d204f454c8095035a125424d8cad12ca19e4040860882d306c4562816901022fda0b4c1b1158a02540b4827902f505a636f861b03622b1404a816902f71b8463241698ece05a40d88ac5035e2be40d58bb5141a283c1dc80950cc606840bd88a916fa2de444c882d05c249b43c546df83622b1404a86810dbd29ee37786a482d305a41dc4a2d835a06c45438b51077202541388279166a19dc4b24a298b421cf24b8d23f012925960d581ad16de04f45e848a9877222a4633461b877206ac0d6861a915306ac0d692668f170ee40d581ad18722e8c09f8b408e1306ac0d781188ad318b43558656877306ac0d68161012a18643058393071a18743098397070a22a44b8856908a60e7c31b8a7b0d76347c60c8d371452259438485330772009c89e43b9835606b40d784cf077212e4430811701da20446884709835606b40b081af243606ac0d68161012a48fc69888a912e215a430e861308a60e7c53d8d1f070a0e341c983970d76306469b86190e3628a44b281b1035e03dc16282d3189630dc5a18abd15ea312461d82ef0e120c842d1878a92cb1874309896508a528a630e861308a6140428981cf1a4915a60d581ad02c225c46948095247e28a451686211a6e15a469e896587ee190469245698726186404a923f035606b40b089711a5228a4516871b070a0e341cb86bb183234c464c81b10342184c0d78d2109fe10cc00d896518ba31cc5658b6117822bec1d98c75064217342b48081069a153c41882ef181e423c1be826b043d28a669886190c260e7c1d28d2109fe10cc4b28a28945b025445481b5221d25c645481ab035a058404a923f12e2109c2118005145a1cdc1d181b514df1a4c4aa4a2d8c32182c1c981b1035606b41c68397070a06bc31086bb1a3e306469b8a2d022e33f429982c50a2e30fc5a18083157928b61c283930c32182c0d581ad0c2606bc16981190a5e0f641df8a2c92e30e8c45481ab035a058404a923f1a6210ac2248d21003625941d98833217625c45378a7b812a1cd439b81b50cf529be1c981ab071a0e5c1c281af0d7607c460c82d3245212e24b8c095035606b40b084491a42006c215923f1a6225941d9883310f620c43cf83a3115206d41c6839712e210a403a8cd314de1a3c33d87350c421a14112823f21523664654467b8cf64372537c7330cea1a524b8c1ab035a058404a923f1a6234844b286190c2606bc4b887390cf61b2c14d8a6f0e6e1aec27f80f094df06d486e49718d261cca4b6c4731a4925961c9838d072e0e1426784d717e630624aac62d0d56443c44a871d0d0522a60d581ad02c222a468e48d78e3a43ea454c6431a6d2256355869690571aac04a47bf88f610a23c4c2790d491b8633c86df8106317a368c27909362252282c54f234509261d1862a830306cc5de417d8746479204ac09502fa06ac0d681611a5e06c41c6861d0c260e5c12282350302115c92e8aac830306ac0d6816102fa02541cb838d048a34bc11a81b115522acc53d83210b4606042e684110f1102560be81ab035a058469780950856496c6948327049232a422083711a410c9e2158426849301d40618cd2812b06ac0d6816102fa34bc11a861d0c26092422b838d072e091404a40c7836206bc1098068812b06ac0d6816102fa060419380c704422cac3ff807b09a6334c04a8780864f0c9c269c07508f64882193c1ad166a01ec669809b012a1d52063c1810b9a0d3420881ab035a05840be8d2f018e334c0c387d710e20c9c86b8075036206ac2fb43278b4215ea063c17d035606b40b081810b9a1044697809b018e087c3ff87f7217a220c193867286e7084c0ea4327835606b40b08c99072606841c68397070a1ce42d087350af61adc35d886f1a62306469b879309a6141425c424982fa06b40c0838d072e09145978bff17ea168c2e6834d06421e2443381870dbe1f5a0c0c17d035606b40b0818104920e8c309838d0ea634bc0d583970dc222d468d8241045e2542124c1ab035a05840be8d2f1a5207fc69b41818492060419381ab035a05840be8d2f0c32) (q (ReplayFast.packedGroup 6 0x6492b45f9889248d22fac1b3246d17c600990a88b9718c460345a38ece1f3204ac54f012914e62d79210892b18ec01384fd2279118e01b91f4883b176c411439b8b5e0e6a1f8c075243d0ee61b791f88403366410043998aaa35821bdc4af19850d6631f91b885d7128c06a42ab874235a2138c6ab0cb105fe12c81f082f709ec131417984da1a6a0b4c31d05ba1dd204ac2ef0e1d010e0d581ad012a198c1dc8169008605040a1817f083a05e42f885f50b922c540bd8b2106461d0c45f86ef035a06c40d58a790d1a1e2458e417b835606b41dc817f083a05a402181430282025449181b114f2249438e867b0c562c4c33e80850c1105e61dc8043061e06ac0d683b902f605a40218141035e050c569854f036229e43b480950cc60aac44c82eb0c120c7c13881790bf216842cf8b21162619d43528b1c82f3230c33181ab034206b4300874302f22c82175c1ad036206ac53c81a105d6180424a849b162619e458e42eb835606b41ac42ab82f60ee40b48043028206ac0d781ad02862b4c17781b114f21da404a81a105d6182415583598b42167c590868116250aae1dc81ad035605a40218143034205ec3b48141036229e40d78ad305de0bac304854f012a198c1558b210cee1b4458e42eb863e09c441642ab82f60ee40b48043028206ac0d781ad02862b4c177854f036229e43b480950cc606841918743105a230413c827110fa2c7430484950cf22c4a0bfc17b077205a40218141035606bc0d6814315a60bbc2a781b114f21da404a86630342172c1a7817f1642168419187431182230c43e882d092a126c1388b13163a19e4304417f80860d3c0b485cb02f60ee40a081ab035e06b40a18ad305de06c453c8769012a06840bf859f162619d43408b1d0c1209e418f91a882ff02541dc8169008605040a18179069e172c0bd81ab035e06b4569854f0ed206843c991270de105e60d681b1035629e424a849b162619d458e404b8252138489787b8808706c40d6816907720bac09f8a7f15ae05fc2cf859d0ad62d3c025804d00862c92025c095077205a4175813f035a06c453f817916a6126c13c817b15ae0bbc2a78663055605dc0938a7b0f79010e0d68b4b126e24d40d88a7f009e012c0218b491e06310c1da86bb1b550aae0d881ad14fe126c13c80cb0556225c5bc417f836206b40b483b905d604fc53f817916a617340bd8ad70a9e1da404a866303421b420bcc1ad02d20ee4175813f0b9a05ec56b854f0ed202540d0837b02f22c940bf8601230606c40d68a7f15ae0bbc2a78129009e194c5a4417f82d20ee4175813f035a06c453f817b15ae0bbc3b48095035612542478b4b169a19e4595868d04e210741ad835882f302541dc816902f62b5c177854f0ed204fc0d681b114fe068456b85cd06f605fc24a8b4b0cea0e6433c8b37009a09d433183590e8605e445e87bb024d0dee0d685a10b3e0e6433a8b4a82ff013413a817f0c021ec40654359836206b453f8663034217e424a8b4b0cf219d459b8399105a230c3a142eb835606c454883b9012a06b41758b5504e209ac3048b8b0cf22eb424a868f06f50bae0b481ab035a2c3c2d181b1152205ec1dc8ad705de1da404a866303420bac20e837b092a126c2478bad176e2ebc33c86750d2218241cc8b8b06561d0c1ac8d2a86f70ee40b481ab035a10742e58b0f0b4605ec56b87690c32182c1c98385035e1cdc35d80e101ee0b4c2998bb28617013c24c88690c010bae0b481ab035a2c3c2d181b1152205ec1dc8ad70a9e1da404a866303420bac35586d1176d0bae1dc8169012a06ac2fa866305d61a943558bb685d706ac2e48baf035a2c3c2d1895d12b6198c447919707360e6433d8a6e82f7025491f83b902d205ec0a081ab027e2ee430c83930e3505ee0b483b902f606ac0d68ae302862c7a0bdc619072625c438d4169877206c40d6816916a22a1c175827504f22c9c4b2817b02d20bac1dc81ad16a206c4543827912ca0c2c13a8b2704d62cf41bd81ab163606bc56e83850a9e0fc409380f701f6207c5a243f182d20bac516861b035a06c45438271166a02541dc8b5104f2259433c8b630b560de433187b9232e1d0a0bfc17702fe4694093430b835a06c45438275164e06bc56e804f0ca62d72175c1ab035a05a458d81af15ba2d441dc846305d605dc1858377063a2cfc1f888a90a9e04940d6816905d606ac58d81b1150e026c59e809d16ce1a4c5a883b9083a05fc1a68cb70f6d0c2e0d581ad077205a423182eb163606c4543809b167a02745b38693083a1d940bb8b51069a06bc56e8619072606841858539115217fc8e787bb024e152438d86d716d114e62a782ef23a10c2e0d6816903562c6c0d88a8705d60ee40bf846316a20d340d78add1282250c0d0804d009e2c9c5ae865511521da41778a6b224e1d6436f841c85d706b40b48b5107720c2c0d781ad02d22b7423181b1150e0bac0268b27009e2d7432a88a905de1da45a881ab16360d344a0894303420df43ee85390dbf1c746214539835a05a45a881ab16360d340d78add07720e4c0d08385083a17640c4925f01ee1b7a175c0950c320e4c17588a9247e1c6a175c1ad036205a454382eb03562c6c0d78add07260e1429c80f701f61b7e1698b448bff06bc0d6816915ba0b9c1f88b3e88c71ccc0d681ab02d2) (ReplayFast.packedGroup 6 0x330a66ac01719a943362198884996f1e0430b48478072211a607c039196d185e40787ff0c2d1f0e0168a890efe45ec3e190a7181d432626b8bf4a18310cc42c4d198f0a45ec4278d18a16b10cc11680a8964b135c59250ada1b614820f1c1e3053142a63c38c5290f321e40e150a58c864202850c2c51a3d426e16082c5202d3a0e01981771d061dfa820c22f18d533d61178b5d06221ffc67a8ad0981300cc0bb8c090efd3d0e2408cc91a5e194c1ee4eefa2b203c2743cd3b0db93a0e3da810c9b8b423c1128b569613145c58488a29b0306240a9c153119d35fe14d91529aef190c81d4d6989f61bb25cec01b1739356e3ff90ce9aaf190c7ef4d538c863faa6a7c481240d11d623a92069a6f339c10181d7231e0752698c02d0072390a697c48104be1a6268fceff05823d9a68ec03517392f8e3198be2829b08940a64b75806a2dd268dc6331ead30e618885751916140442f845d115a3604864438f85420e3c5fa4ae3835e184c1c681ad0726186427f8c3885970b2c5714c5783e6315c14c4d11a196433a67ac1e70f01185e188861699e30c1c14c4cd1806a1e12661c2c122a532de18888478582211a2fdc62d1f990fbe38785fb07dd32b63af873098cf319c5c04ca984a63266117821e991b350c84c84e698eb08b421988ab0fd21ffc5c94a8d8fd620445464c738c5a18bc7774c67886222aa632c42b0a1930de3168c3698c71404630c47310bd11fe23f846d0739317e2b390ea8f9300cc3c0414b882e1f240a54b9197220a623c5c78b076531761128c8c98a715d46294c5b8aea1e14629c861109e355a625c47d10bd1e563ca839a9893165c213465f903e18bc32f4c4382ce03c261fc4d717ed042614d8167096a03c40908108987706bc1c681ad072630e615c80f0986f18bc8384c2b845e2df25bac78116e9309e59b83b2983f10c442c4c1b8cbe207a609c50111712cb645c848104be379c6648b2d00ca0f72607c14b02060a62604c7c50295301e67b802d080239225ffca6f19ee21141f18d7e97fb098c34c4327864e0eca368c3f10da12fde3c28bf590c220dc5924327864e12ea5f1c62f1f9d2f6e019878497b308dc63f46d1a3d211d43684bd58b321cda5e9c62d206d2f462188bb6979f11845b1923a979b0d840cd4b498c662d225e5c89b07a210625b9c63116e52f2612590a0901b0c445ab880d21552efe3168bbe978f18cc3178f54978318b45e04bc5862231425dfc633177d2f063179018977f18bc7f04ba18c5a2e825dec62d0c5e3d0a5ddc62d1f1d2ee6316862f20f92ede2ba90f3176b135c3b14bb38c5e3e425d8c20d19912ebe1888bad846a08825d5d1ab01212ea6316862f20812e9e00c822d21212e8e316862f1f352e863179082973f110411b8090973b11044454b7b962a0c445bd4b9b87aa0f3c8f542eb85120baa5ccc06909ba01ba5cbc4411e052e5685682969727314c2ff4b9182961f1c4074b8f803a1e02516c78114592e362cb84289717030403646178c2e088a5c0c22f0fd21ffc5becc53213d2dee3ff822096eb1ffc8cc438f86220e3a5b9c62f0c5a417a5b8c0370f012dbe28a8b6d807645ea5b4c3112156203492447b990e21ee25b3c86116c700dc3c24b5d845e2d5e188822096ab135c4454b5386222d4610681ef183607b25a7d1f319612d3614d81c4969700c41f39144969318c43168fc2968f01ac03483e303e6224243cc8790ce12d1628a917a9683135c0a64b3f8c823b5a59ec03b0a2a250a2a4c5750a912cee2ba90a296730f5c3c2883a966f47ec4184b358e721cba597c429084a159c2158d8c896f217425b4b2b8fd222ae41a884d1156143232fd207041a07b40f783990cbd2c9e41a90bd164b35dc1d84b21906a21346634b1f85720cec0774b1d98b2105a58dc22f21212c5e17d855721ed2c5601d878096230cc415c4b0f8aea43d2585c2fb01dd21e643c87e4961342d425c4b0587ce0e1a57dc6451db5041618888110f0a041414c4af98afe0a5a57ac311045e2bce64382bb15a12bc60f8913703d92ba610681ee95cb0d7457245238c42148c8f884c895cf10a49208d5a95cb0d7c0f84ae3841207ba570c36b0d392b7e6138b9701fa2bc256ec5ab10f92b4e5698b9f01f62bca56bce8706223a0a569c10301fe2b82565c1af035a03b232fc3d90cbd2b1629183ff07bd2aa641b83b2953f0f3c3c04a9d8c823ba254dc6411d9503160e280c50fcd2a6667c864119d12a563f58811141d2a462ba8cf709760f8c8604a8d8542283a543d0cd0d9529fe2ba8311217d29be2ba8416945b1fa44078a0f838a07cc62b8294879b218441b84b9079a0ec2506c3ff0a4e0f7a4b8c4ff0aba03b24b2c5b10b6e109a4a1c78510c2226a492c575083122a63218ee08df30a8437c464787fe191c1ce85df0d2922663208ebc90d3190c756482b8b22352c6b18428904716c41ce48078fc2201c855481f88020f7a3e6c57521491ec61508c088f1745244184789862215fc8554775845e430c924476d885632c2378c55707b51b8635982628dbf11cc90343278ace0c9a36ec473084a1b4678f84288cfb00ec28a91ae8a93217425d4505834e1412025c549009517f62fe8d7a8cf7068c6a9461b834e1b720b4c34902d1031e01080c68c130c7466843f387e63712300c0430ed903863b480e08bff)))) (q (q (ReplayFast.packedGroup 6 0x330c3c0829b0fde06dc5f181b30746190c31581d31dc211ec32f86b71f11074e1298b7503d208940f981d289ab00e426a925d08e604340db80eb0072190c6b78cc30f720a6c03b8bc71d3607641128b74a2d349042df845a965f11ec597485d87461f4a26ac4d710ba498a086c64509aa317c08680391add135608684d5007235bc0ed916889a30b0401c84d09adf00146b7410d83b61914086516b803646b25f7c63517dd19ee3b2867a9d0f0e8c8c34c638c66499a624c48d02f109c6316827081b7008c06d4b8d80ee312232fc07717190c2e0d4830a821b0434016865f18c603ac6b78077234535be23987b9885210942b3842b0f71318e32f8c5e8de3158437847b9a2f63c0c28083e307b5197e08684d583f20b040168cd5108e1fa43f78da1043607a2268c77919861fb412981e903722dd20fdc2fb0571043607581fb00ee04347ae86df1c310436075810d1e9a1b7c70b410d9986104414e916918c600e43bf87b50f0a218416080eb22f645ac25c810d09aa13442e6857b0f7204a20fdc1fb0cbe3a1c7d24c6b860e05d40b2465f83f6197c62fc6431fa107ee6b781fb18c6197c635803318be45ea32fcc630072211c8bd83070ace010c36e410b8216197c14a41fba2d23acc01981faa2d300e40fd4d6f8746003c92e91690a2e47a492e8fd103f7000c3f0877b211e1e7c1168ba70bfe494c10f8221053a0a7c13481df069635bc0fd51e9807240228b4d16900720b04661878522d60a6c43081210972133c0795169a4ba12cc07b853505aa402416289f28f7f01d43df514784a6299285bc6b70c6a0aaa69bc3330631322e3a3872e98cb0f8c6324c5b88e60f7260ec051011d22ee0b388ba967b007c7204b098426100432e47c397ee3f3a33ec6411fb103ae00d87c301d600ec91a8b3d161219f41888b15099e135c407908105320a5c31782bb05361adc57486ed1cee1d1c1f38b9720fd2c263e18bf701d62c2491a803b0a2a1e1433e917b1076135c2b38e8107ce3c0c21583d708ba108a584cb530f8703ac3228b09183a18cc00b86450f86084c3208e4a983b0074603c6411f5d2c260758645246a2cf480883a30cfa0c4458a84cf09ae1ffc407901d052e18bc14d86b70dda1d1c80d8b5d116a3eba3e1c01103ae075414d82250da30c4414b880b211e2d5a32fc29b024203ca075c01b01d511d632f86d0821338ec66581058c6634da075c10508ea03ac1d0926081d703ac08284751836042492e921f0f8630e473a41098a2e0b14741921f0f863812075c10508ea0e840da80f7096603ac31781090da2322c01686b7221e316c83f831115ea30747ec46d1a40e207c200820d0bc619742aa85328213301c075c4750da200cc0bb8bdb0f021dfc5fa880f0f6a133c1888c0901d6042414b46d188ea041407b86d1216e00b4645820116123ab45468ef2a16f30e43c290c92101322e61c8e769613481c200820d03da2ba4059836522d20b4a368c4750dbe49747798e0709ae49aa23ac10508ea145c1628e8323d2451c01686d10d6e2c246458e66961318bc07b820d03da2ba41b282d324121c5437584cf16111b4636890b6a3d304145fb91e8a4c306d453151e988ea145c1628e830da2487c85bc7c31cd91b46082820d0da21f0e26b8b088da3332476f4475820a0c4423a90690aea1f0c368447588ea301e0828bf7836a0e8c5314475820a41d423a802d0da32d4c737447586221e043c4880f1fa20a5c1019260820b006c082847517ee1b441888c070a2e0b1474190b70aea3ad48a38d4f1a611b466038517058a3a0c1d08a6300161b44635ccdb0db92fde607831117ee40442ba87c324b2392a5fbcd870742298c00586dc9523117446249f5a126368223ac10501ee0b54259853524e2145c16289f513e6298a082c01b18d611d426b8a91020a2c246079010820b135c58484d7181e041421591e91d7a00cc5fb4c6b88ea135c93a8011003a005c58490091fa239bc160863318d549d623a84d7161249c6607900888eb49d400d8474980f00e48a34475a4e211d4603914688eb145c1628e83243e303c72484751d75301e01c8c07201d49d683a8643200d49ce8a88bb4a4e3303c80e526f874215da936c3a114c531ae10981d5044a31aa603c039180d49ae0168bf6a4d3094c324438f89ae0e3a5c5c01f1715499e0048d36864f218441b832691770a6c07a46d180161b42082c3b31176041441b5265842604e2931c473097612e42b3850107c30f842145261853604e28c7d2070802083400f918ea4bf06d48dfc3a3237d497603a86d0a4b71d1c34552578a2647aa91dc0351d1148de21487290d2947ae00e91eaa46b00ec8a352298c823eea90fc02d228d2c261888b08a437190c83452118f022e028fdc6411e39041e0d181a7020d47367d791cd1c9547e628984b8a3eb00743c251f380361e128efc1970171474612f88c4a39f190c81950b7858a42da8dcc47b017d46ae3208f12a34b1d1c34151a39eae3d263218f48a31f07b4863806ca3130a2406b51838d56196a8beccd5101d452617982d0a28f145c162877f22f61ed4853810d0286228a697c6ab1a5d451635b910e951b007426b8a8d17e944de397873506c60c6288bc7470dd943ce0158bf6a1d7092c46250dd8c8641fa392c7250d15436e2cc8042a1af080c0ea4cc38072) (q (ReplayFast.packedGroup 6 0x6ac8878dc70afe33a4664825f040602dc6a38073208234922bfccb9158e06b40d7802b0afe0a6414a83070536010c25f80f0958f005c6ba8da2950306c40d68a8116b62b1c0408bf899e336a400f81cb243a36a491781ab035e045c38484bf000a4a6c15d8011035a33c46bf80f0a1af18cc86b4da9839648740d581ad035e36a4077521d871a0e140218319035606b40e5815f000a06bc1c9811917e613041c6800b074a18ac531863323830ae456551b3801618aa6f1c38d070a01dc18c4da9897e04626bac1ad035e13c46ba4d598c823562678c031006e3282611c01503f24252582c4d716091eb60d681af05361eb485f46e3a2f61e042b3880f19e2010a0e5c1cb078a30aa33fc56722f5072e611867f035606bc917811702320aec28081cb099e1b8c25c829b10c22b2c4088299060e2fdc54141cb835606b41c68385035e03bc078800505360a5440790bd097a159c0e54c2b8c32182c2978708984719fc0d681af15c6009c0778acb099e0a6c371c1ab035e045c08c82bb0a0246ca36ac3f7164519fe6e0922f036a0e840d681af18462b8c33f80ef15961b8c36a862a8cff36ac571867f1aa2007c6608da90fd21ffc85b8c2b1bc536a61c683971b56354400e861d0c2606bc3d08835047e08b485b8de308b6110457683af009e4432571c6190c2613fc0d681af01de00945714c23a45e18641c981ad071a06bc0138acb01de13f438d82b90c7e0fdc6d44aaf862242d2541c0050c1606ac0d68613008605742cc4893836206b455780891505072695688930392436c039929a8e5b01cc0af43ab8c82332a0e8c5150a3637a20e4d2a9071a0e5c0e48c230756470444983ab255206cc0d581ad21b6003c0ae815f03a21cb2611d2a911260e4c1c28c229b3f190468a4ce78c82367a0e4d2a911260724673515f882645ea0e4c0052552224c0e4915f255219fc1c986190e360e341cb8271048907260f781c91595308e1698c22a1db1c6c1384b098c8a341a449cb090c160e3430e8397070a224c0bd848521d9224e449800d25520e341cb80732382436a449c1b103564ad405b922108ba092c90e81ad255a436c0ae889302bd4ade1608d9ea55b0e9435d92aca43b35cc584921ca56b2c24305861d090a0e140bd838d072e43b6462824496134aa458483a10366436c35d90eca383091467cc6bb23c92c261d092ad0c420e4c30c92a918621c6c1c28cf9012605ec0d98225071a0e5c95a8b09195e09148e0842b12a94ad631092a9044a190c5849267199533e695a92b319f14ad60398cf999b6190c67c52b3836206ac24080b8a56301cc05b50db8c160e34309838521b54abe0d581ad17114ab6954838d072e479412252ab800e00243155297838e1fa43f2884d211e4a5c20c52a9872e0e3411f52a7841a01a286dc31921b50eae30c860b035606bc1d083a50755377e1c683971bbd4a9601a80331a0147b600e81b1035e3c0c00183e30fc247b403849f5805e27d28e0cc7f19b5072e951804282fb0e341cb82450c2618741d38453047e072c35b817c8cff009415b8aca83974a941cb838d047e072c12286790cfe18641c991c0a54b184c30e83a708a60e8c1cb838d047e06cc1c2800f107a107c94952a382be0c62950c1b1035e01aa94fc3a7253b18640d68613035e2b2c07782b709fd4a6e0d881ab2533097c05b529784424a562b3830700854a4e18c8042968f06c40d78b468e5b1cb430c860b035606b41c68385035e0aac18c8b890755305685e884d18294a4627a84f90739444e2ad9112a51f0094319928e8f1710cc3c5411d8aba0472947c1391b5e07626b0c55f1ac14a362ab855d09914a2e14480d8839b07240e686ec86e718cc1b952898aa216e41ce419986ce046c0cc52878236066a154c2dd05220aa241ec3a310794a16209859f104f209c941c8710af524361e38466920f007c8964903921a240c483800ea503007c26a490f836a0b3a483c90104362412481c9030436241a486c90d121e003a93fc33f047d49f62548452a4f70a1411f495d8c7e07524adc95b12ba003a93cc2f304e149de25485bf08ad43fe87f88bca43f12bc90f5275806a1e028f5c33f00c60a0c8f55271850646528f5c28500d113ae27591ea95bf0bd456f48738dde21ca935c357030d32563a3923f0e62177c2d88598859b15fc64a425d84ba0b323cdc01f02561e6a933c01316e946ee31784f323d61ae426485db21de14da896c0ed225a03ca56fc55723752b4e5698adea4c718c4201865aa2f300a48bc5261a01a11047fb45358a6a14cc2a983dca46b0c7491a52538b824562920c6fb1e1948d61728a6aa43f0a3406a51eb8d72132a869c47d21a547a62d885510bb60e728d8c3dd0a5d46b688c865a9083210489e51a3894e195a8c3c00701e543be88986ea9ba310cc20b4131826204cc6b7c65d1987195c145913a97c70d9c1684bc7a48245b42144b03822214ca437c5e50e6d21061e18dd109951fbe26b91ea8f73189417c82fd0cb9116689e83bf0aa21162288c6251605141e1fd91b10cad13560da800e864f43bc42041d3845a2dd2083c01b020d043626b8326820f191416080eb0072104426a810d09ae1e143bf888b10c220dc3da842b097612e41d881070ace167c28885070922109c2bd807710de349c3c9410d89aa043416080eb0072) (ReplayFast.packedGroup 6 0x9468186cb19fa0c6486d83110da235d414b80ef1a0a114c40784cf08662b0441a807d07651b2e0e58b6705360e1c66784211a1202f467f8d03004a1c246158ac70ace0c1c3d68d0a817b06c40d58019045a071c3f487e5109a423c110821f060e092c021889d017910860e5838709a6333a1c3c6cb1566108422e8b670536072c5618d05070e340c58487811116203c2158433052e2a046848077062233f2584c1cb00562ca21c3c1cb036206bc5d3802b194a007c034806b03e60f8c1c34ac38d962acc5b3829b039632bc6ba8d0b0f0a1e04430880f0976159c0218307052e340a365c1cb036206bc00d801300321b2a559c4cf1afd2a060e58433084a3422210cab3036e072c0d881af0842006c00986cb96123412210c1cb1566340c54081b1071a0e143658cfd16b634241d183190622010c56184210fa52d6e0e58ab30d9633f40db8d7f099e34445ad8d049a23133c0e58caf09e215246854b5b88660ecc4458b5b106d1b2e3658877835606b403b87258b2e057a365c1cb156635fc5b384cf053607243928845109e425c43b86cb0e7234441d98d05195e1e12688c1cb1a1210ac21c8ded1a191c960e58d09039206cc20a8419085610e421985671a1a34140218639073e1c943154ab396ce0a6c0e58cff00322acc69f8077045a4a5c6844ab3839633fc00c86bd16ce0e346bf8a81053618640d881ab0c260e5c67e8d11038e1fa43d0808b011e361c68284ff0866342411f8a8b027e16445594d87995e1e026bfcb670536072c6738cff1ae2007c6528d5f80562e9a69fc019035606b40ae8307045a4912673c1ad035e00940774a818396030c652801f1ae22a045b384cf0396030c652801f053606c40d780db1a0a01a4035801b03e60f8c1c38ce707612a060e580c3194a007c540822506e634460e5822d19fd2a060e58d07006e030c5b3829b19e236945404cf180324242673c837039636949528784981306ac0d68c0896cf2d9c6738cf108561af430c81ad0c2606bc07884ff159600146a54cf1839634142198d0899cf072c6738ccf242a2d9c682801b15960ecc00f883723163292673d21516ce072c68281b103562b2c00280b9016e1174673843308f63422673c01b03960ecc418884919ce341c1f884151a11339e0e5864504be3402615c1ab035a30aa657c1cb036206bc0158037194a036c6834c2b80e60572604c59317e701dc0af4b67804e2b2a5adc1cb23162ca66d292a4961332946d280db15732c246804aa3839634846728c091a092a8615080c4950319146804a73a56e361a3fcc60b0c260e8c1d285988e5b1e6402b457f806a34420e5c57f00860e341c281cb06321c260d581ad0e59072e0e58ce1072e2fcc1c98ce70ff208641c2826318562d9c5ad81c90afe010c18381b1035e1c2469d8cab0c8a094c0618d47154629cc02983f715711c260d881ab035a08b411087ff0f421c246578253154a2dfc594808310cd1c26116860b036206ac30e81af01861c242f88a8b14e22a84051842b1126014c24283f715011fe66738c2b16ce0e7c5ad8bf3039215fc0218307039606c40da8d3f196608b401580c304422acc3fc87ff0f4a1e842f8842b082610e40538d9704962552673cbf916cd30ae5ad81cb1b252fe6011840925412d9e309861d16b6114c5f981c90afe010c0e581b1035606b41c683850632364c6c58d3f19c2057c8b98433045a00145b34bf396b607242bf8043035606b41c68385245e0c640af800521ad2e161c2831896b715fc566c043035606b41c683850632378c0af4ab180261e02391c01324e91c26061822d15491aa65428ab101122b320e2c01d038915fe2bf81cb16b6165c3848d8b073e364c0e48567170a06cc014916f19c22fcc20b884f0d521c8c9508cb30026462a391c1ad035e0ed407746a98c7e0e7c0d887231b2e08d43548aac97e718fc1cf842b0872365c391c68b0e4647925c2cb5b0b2e072c3848d8b1b2607242b38d3f170a2a0c1838727045a48f40548d97085618dc3454b85839634fc1c9838d003208b45c2842b0872365c31b868b0e8e47025c2c567039606c40d58417108a213c3ce8787011e087c12592b10d53159c20b884f0f0e087c422879d036206ac0d78ce10be2219c659809f1706036c3548b848e13072c5ad83a70362187430981c91b26114c2198709109601cc670857f253e34fc116917316cf2d1c659484b8c2618741d384531b2607242b381ab035a05741838727216a48f469f8ded1b2d1c260e585671b262d6c2198417109642ec309861d074e114c0e481ab035a0014384815d255e140418387271b2a479c85a923d1b3634fc6cb863d0d152d6e2bf8c2b03962d6c6c5801b0afe365486d8567035606bc1f8811919c2140425e88610f0a00ac36f8cb296b7072c2bf8d9521b6159c0d881ab035a06bc5ad8d8f07e2036c6708cb30056004c3c28861004e03bc08c84cf21192d6e0e58bf31a7e2d9c0098b5a96cf072c5f98d3f0052072c6ca90db035a06bc07784d3099e33845b384ba97e70e341c981ad035e06dc0138acb223603ba5adccb31b32357a432c42b1e0515fe0e5886519ce363a260c38d070a164402183191bc64aba0e5c1cb003e36a20e5ccf1039621940d581af245e045c08c857f098613045f9457f857615fa563c073255d15fe0da83a50362))) (q (ReplayFast.packedGroup 6 0x114c03f83f11b4609245b7805e80ff184403f82498032004c1248d4080ff339403f8d2115461fe61888d8a80ff184c30e807d08a601fc3e0c1ab035a057a308c07d08561844672801f004a32d46a0876f845a31fa308c0110c26187403e845300be0f6e1f88b6f1b4503c60d681af159603bc14d84cf217e362a03fc41b00be00cc8bd85010a2a217c6d1407d80fa2e341c683850ff2017c078807d171a34841ed8ce502ee072c1c981ab070a362c30880190026350465a8d991aca0b3c160807f1749184607883db00fa2e34690831115450f6e564807c85b302245384145836206b40d7814715aa0214536407d839201f207cc05f00661dfc3e2814480fb03c46c581b1035606b41c683850c2201f4690831906221f043b7407d81e2369c1ed86110e12362c02f81b105b236c403e8b091b5a10e40a38aad01f603e407e88670dc633945638daa85b303c46c581ad035e03b435e829b15c61654021830705b11846078822d046a35046d68b0915c613061d28cf887b703c41ed801f19690f6e0788da7039200946a0801100be362c016919b00061fa43ce83db1b5a10e411b8c41028e013404743db81e22c246d882a1174d03c600d805f071a0e5c07883db098205dc384823f048a1844012929c8c2318e40d98e86898303c426080f1171a017c1ed803307260e341cb83851832212c44086110ace378c021488180be140428a8c611a49212e02f8033070a0e341c983971832109421385670c2214544b64611870a0e341c9839722f630621edc0f1171a017c1c9838d072e0e141ed8cd300ea0fc46768d4b1a4a159c5b78c1887b703c402f83db00ea130467780eb19c10f6e0788d4b07b62b2467743db81e2109423980f100be0f6c28a8ac919d10f6e07884270ace017c0d881ab16da33a425e917b10b600b444e908f016e32e46cc824b0bee351a149c88107b503c6308805f071a0e140e4870914ea051c07c8785109e03c469487f9082d03c602f81c90e1229d40a380f901e2326c88540f180be07243848a75028e03e43c0880f01f606ac0d681af1116133c07880ef05360014541815f0526212a53ac1c90c2206ac0d681af086611046948ac11bae2c245718b890b2a00146c9804301da0c1c14d8af88e131c245454147835a06bc56c81b1035e2bb40408a74828b05dc0a29295028d1c260d881ab035a1c24589808115251c260d881ab035a02240428a788c231c240e48b29161206048f9884f035606b459684331ba2159c2ba861101ca08b46a84b2d835a06bc6eb8d4d173a482c5d34b299652339c61d4b298e1247cc41b86190c26133c27f8b9d074a1aec5948cb10866376c3c48d929653222c2198d4d23ca375a584c63524b51fe62b392928e1304ec3058613161207245608709060e010c2cc8307035606b4219876f0d7604ec02187f900be00b401d822d046a2cb45948cab23ca3312596c6bb00be00e469d91e51af92ca66cc8b2d1a8d2b060d881c900be00b401c81af197a35cc6cc8d4d045a2a2c07c8ac08e13072402f803902762ca444e84330e120e8411682351a7635f467c90da96532c2494d81c9000a435c0e4805f005a2ca46558433045a1c22594c005036206bc9534b0980be00cc0168039036206bc66d8ca119d6366466b8b09000a01a403581f307c610cc286883715961fac5a64b0980be00cc01c8cdb005a328401d8ce907424a02583c02d00663282185c54d06152b2603a91bc9587007c8df4ac1956629c2545c1b1035606b45c18b0701062a2a384c05f035606bc1108aed17061c243ff4ab9836206b45648bfb01022d7a559c1ad035e2b540418aec954b017c01990d08f33017c0198798950308946284a7da186466244ec05f007200ec6b64147806605dc0a347ad8f0a0432384c0f90f0101fe0d881ad010e01fc53e46cb835606b40ae438780221352193c3270ef509261b98cb4815308b4406407d803600640c08d4080bf072c03e8d0f049218ec0548d0900be10ac0e4843924b63432124c1cb0152342402f84331a0902a60e58d0300fa343c054805f036206b41c6838510ee33f42f983190622238c04189348153072c03e8d0f0d6e072c054800b049102a60e580a91b3e341a124c07d1a1e017c68284411a1a18d412440a980be10ac0e58d0508e62a0202fc1cb015234241c98385070e333c3848d05113a31fc65287ad23da4a9401b86cb1a0e316c02f82d303dd1eb60e587ac913b072c11687ad99fe072c0548d090746072c03e88b51a1d1c263d681cb070e333c0d881af1a2a08b438447ad839633fc01487ad044a435c0e5922d1a291eb60e58d15070e333c0d881af0e1331fc65280db24551b2e0e5802b195e2c246528b471a0917de116821e870f072c0548d09036206ac03a9299039602a468483f1157102a6054838688430e7c87c4387870e10440e481cb00fa343c0d881ab0c3a184c6678421036a17cc2298c828843072c6678411039206c40d58397070a34041318253154a219c5bf40a9870e072c68181b1035610840218567082e02a442783110f0e33f410f80730bed10860d881ab071a0e14183831921fa01cc9064387839610440e4807d1a1e1874309822d046a33fc68681b30c7a1d1c34585f308a502f631a862a80fb072c2108d09070e333c5b3829b036206b41c6861d0c260e140d780bd19fe) (q (ReplayFast.packedGroup 6 0x6b400280ed053606ac07c856702c20c1c14b8d8e8343051403d80c7008601cc3098785109e036c0bec42b17c1051e03e80db008606bc0d68005028e03ba0a2c07b018e010c039861300ee01f46ba878510c206bc0d6800501de036c1da84cf00be182c30e8dd3102a12e46dc85010525010e0be805f0392036c0d0807b00761e14427842b018e06ac0d68043060e06c40a28d928363072c30583c50c3212cc298805f0a2a00ec03d87810ffe06c40d581ad035e1b8c65f824701020882021c17d00be072428a807b007619fc02141c9818e072418386ca839305f403d805f00761e0440780c7035606b45c48d95114637a20d0c0c7035606b4392417d81f2159c1c24145828a105a0a3c3b507b905162b3815e81b719b406d8147098633a4309807b00be072c30c860b19de14c428a8785109e0514566856702f905160d681c919d606840a28417010a020c599414781b619b430980c700fa072c30c860b036206ac0d6838d072e051c03b8c09159a14c42b380f90462091411f8aab08ba0b640e88bc31632020c54b42d980fa0d641f181b1035e0b640e8839314ed07460e8805e872706b40d78adb01062bf216cc07b00be03f459c423180fa017c384814501861f0407e837109a5051e03e81cb0c32182c30e81c9090a1c2436a809d028a35d4298414580be1c240a280fd036206b435440db8cda184c063807b035606b41e280f90ace0584183823101b643441e280f90ace2b340e4870900f6184c02f8785109e1e043ff809b0146051407e80fb0dc606ac0d680c7078a03e42b38161060e08846c984b30396186430581b1035a105404485331509036e118807d0cda35d406d4145836206bc0a382d902890d5e35d90fa81b70f1407c8567035606b40638161060e06bc03e81b101b6184c03d8393071a33040618799154a092c1298d7903da07cc02b83e302be0d6424a8005057203b2118c3c501f2159c566866d0342130c67741a18c2601ec3c0880f0ffe325c0d581ad018e159c0b083070276068467581c90ade1c24868822104ce0d5c935823119c21f54535829705ba0a62309c07d00be06c40d7803b0c2519b60638073035606b4336815e8f83051c0428ab28dab06b455c8893010a020c598466d8ace03e40638073253648921c2c7c1018d03e607c807b0f0a0e1436a886100fa06b40d780271aea370433680ee8dab01f425bc501039d0f6e31f8c6881f3031c03e81b1035e03e406d84b707b50e1606388770709184e01983db01b633a21c2c0c700f606c40d581ad070a01cc5c486130f0a213c05c845d22f610646e94613818e01cc03e805f036206ac0d7802d0172117430980db25362272309ccc11b9a32f21c2c07d00be06b40d784c30c2633a46e08033004e03bc26783848c2701f40d881af01b60f6c03e81ad035e009c07784cf070a01f40d781ad004e03b414d807b00be36548a982c51bd1184640788a289a701ec8bd8cc0898735d403e44b780e64aca1c2c07b096d05f603d917b19dd03e603e8bf902f9031e1c29219018e134c07c43ab804646fa07cc38500fa0eac07c864100be01ec5ed8861004e35d46e085170972133c6b840f980be0eac0bb807d0362031c30c81cb0c160e1429b807b0356373c07c8d7503a23a0c54b8083018602045e18ccb170e377c6cc8a7287570e1454c40f188c21052063c0f10c16031c03e438580fa072c30c860b071a0e141d580070632010c0e78533098643ea1f8c47323410eae1c68385252601f40e581cf083a1b52124c8e103ba23720bec05f007600b465c40c78c2635d42cc407b80fa01ec00c801317f232aa03dc0c700fa35d40098cc11966017c0e586190c160e4c1c282d30a66332c28b82c5036206b45a1807b157901fe355868480fb092443b807f02fa092403e838d070a0c641ee841b008501fe124807d0ff205f41f8807f08560f8c20083db1e0505f603e861d0c26116c03e807f02fa184431c83ab004a07521d5c6110756080c91346118756351c03f807d003610ac0d881af0c2207cc433889d1ada3c0c0fc884a90cf017c03e861100fe006c215822d10ce32e40168a891e061e7c60e486783960e4c1c282d315d1212e6c48cb88c2301fc02f807d085606c40d785ff045a1fa44488cd507c632e400f806a875701f402f807f02fa06c40d7803b0ff21e1441b83ab06e618441f18071041a4892308c07f00fa10ac2868d5886e700841b943ab8ff201fc30883e707551fe600d807e8c23017c01d807f10ca01f220fc6bb221d0f6e583805e849301f430e861308a501fe309861d00fa114c03f8567035606b45f9807f0ace03c6021838d170901fe03f8dab00fa017c0e58393036206ac0d6861d0c260e142298c091a4203c40088019002635046c58cb5036646fc6cc8ce51aca0b3c0bb82c1161a01ec54740f180fe36ac309861d00fa114c604859100860c1c3df8aa280ff01f402f861d0c26114c03f83f11b4600ec28a917b01e23484309861d00fa114c03f83f11b46017c00c80130ff235046c58cb51b32488c6b240f184920044078424980be184c30e807d08a60f6c03f40f18c26187403e845300fe01d40d581ad01e2057203fc07d00fe3394215822518fe32d4259838d072e007c94e823e80ff184c30e807d08a6184403f841f008603c618380f080ff1844309861d00fa) (ReplayFast.packedGroup 6 0x19ac3078603036a13ec26184ed1ffa40548078575216919ae0438007036a002c3358fef054203d427684cf12ca404c53f900c8cd7021c00386250e461a2c33580f5036a183c301800b12ca3fac26184ed1fce3fb42198bb68cd7021c18882a1037e273a16fc62705be19ac391877506661e642d887348f33021c3a8c00701e91c8e04386e3800e19a2335c0870c4a06d4116899513620a843628fef134a16dc34546698b6e03d216fc2df010e001c0da901909f603d216fc087000e18940da800b01ea13ec2db85b11eca1a2c0b181bf86661dd2043c0871046001c0d986270f32189433486e505fa0b7c642833101de16cc397836300c60c6418381bf0ea20a6c0da8235045a1b8c3358faa8dc7002c0af8175024206cc3718fb9052e202440787b30e461fe47854723831604ac75487231c6d1fe601c92548dc71894335c6af0d09170e3578698837f1d443cc89b1104624a419782df0b6626a431386690d7a166c0058c850e5e14e4198836311820c643c881bf02bd0b7e41187990ea2021c00386250786170c34582df0cd6267c4cd85830b0a1b8c3b883111efa10cc7c74771a04a10cc81b46e3888210e481083111ef119ae3cc88230cd61b8c4a5466b85be19ac50388231276021c3cc87510c4a1a2c2e187710b0a08d43fc813d12c244743ca88e7015e086c4de466b8c4a1d443cc868b000e208c04385c3078619ac40a47718c4e1cc216fc3310ea21e6404388230b8619a435e872b0b0a0c641b082df136224a44d989510a7222dc893884285bf0cc43cc80871046170c2c2831906be0e0c1a391050b06001c31280ef0ea21a2c1e1860f046a1dc449d8a3513da26f40d2832b07361e543b382671186239c41680d905be01844c248238c4e1e6419d85b502de1b7418c83630e5d19a63cc81b30cd20cec2da816f05720e0418c86dc8f831afc3f846dd8c4e1cd2334c1b30f321d440438627000e189407782fb05720cc439a87310b661a2c36e89b1146a284c411866914be1a3c10d89c88dbb001c3a881b3010e03bc17d82b90662189c3cc87350b66161436e831b07160dfc30786030b361f04460879102d61e544178089140e239c09e80d910562582417c60f0c06266c46d813d01b22544415c12b03351f063a887990366021c00380ef05f60ae419886270e6a16cc36e860d073614e43e089a50d7e1c6c4d747c18c1a19ac51386bf0e3628ca36ec7c10f321d443128929128216cc345893b0dba208e003862516ee20562c187708ff306cc1168f528f8306cc043800701de0bec15c83310ace189c39a8799810e001c0d9833d0b821d2458582b88f2b0204041899e8efb06cc12147758c4a06cc3ba82428ea30ce42cd86250366090c93d823f0cc609941c8828705721af43a886830b7e16cc3ca879914aa2964477832f09361df43a24799867206cc93d82430cc608fc1c18265050e0e4415c86bd0ea2189434185bf0b661e540d28087000e03bc313882f0c1a180c2cd800b0f82168c52288f514be126c3b5879902be1f9c5818a4e8fcf171c25a853d185220a23e0c13b0f330c6464247959282252c4698945093628a43beca7b117d021e31281b30b6e16e4070808704860ce43bac683050e08fa384c5c909124a12070c60f0c06130a043c7090b7624a42db899f0106236c3ba85b1135218942dc868b001606d4043843308263fec4d190c71326094c76980b112a2057c09f8f7c810f06cc00589650c4a16e42db868b0eea1c244cf87250b7624a404385b11352133c14d859b036a403481b9053087a071c3f487e7217a429c43d84fb20fa13b407187b120ee240436480e10b8e12e23bac5bb0e1224a42dc85b10b6e267c00589650536183c30184c30c4e06cc2208439010e3efc3ba83070e691c2600585bb0b6e16c42dc89650c1e180c2cd84c309da08d4312868b0e1224ec3b8c1b3045a1c967e184331fa91c260d986250d160cac3718089145e08b47ed8fd50aea1e540b546e3811228d236ec94b0cd624ea0dfc1bf02d6266c09d86d586c2125a136c26d241d1b2e13c80ca8087009c27880428d5308b45c946a790be491c2ee80da8cff001409580ed067e241a336c00d236519860958118841341f41508fd4840b081410480628c8f127420183be8c3f178c1df849d08b113be35c84ef008518763be8220883f0e9420f4619880201b2309c5510a5d182e7af85898c863e4a299cfdf0c863ea2298c7cf135d010e02184c88a47286450d862a89a71884601852b00f9010e021884088b3010c22c44c380864a4223fc043251110d60218bc687e7010c573439d808647a21cbc043251d0e4e02191ea871b010c6314105808604121c2c04308fd0b66021882a85af010c323429380861b72123c0431e3d08ce02191ee8463010c90141d18086358a0e5c0431b5d072602183f280b3010c02c41b1808608ca0d7c0430ee106b602186a68357010c2c441a1808619820a3c0430c3d051602182d681f3010c8b640db80860e72031c04300c5031e26b90f480fb010c42f85dd248e1324291882280f700a44ae863306b219e432d405f80e6064421a4043818e01ec02f81ad035e010c00280730c2603bc267878510c203e440a80f9028a01ec063804300e6184c03e8d750f0a213c06d842b01e233ba07cc1a1028e031c02180730c2601ec3c0880f035e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170416a824b0e8a024c2e282c112b229941a68311030e1f74466875b0eba28023a2c22310be1c92111c6dd0c4e002c0d985db0bce179405f824b0e8a1d447dd8755060e088c39787f70d2a1ce4441869f0d56410c117866e8eab189c39b47518c4e0b0453283070e6d1d1600586dd0bce02fc12580b904fe17942ed86270e6e1cbc183835f066e088c8a787fd214e1d4429687450576191414c90328ea3124c1ee85b58b6a3ce23a2c5e7025a045a392c64520651b7631381b50dba176c2f287250d2a0a04131835f0e6d1c9636e86e38bca1a7236ec64510be3b84129803503660dec7e8466b87fe036a334c3fb2401183e313860e8cab06d408c85c1023e1a7417a91d68ca709f4131460f8ab2154c26445f5810e0f7c1ee85e308d6036a2e0c1b50232437c08f4493836a3c7424985bb8c8a3ce22dac1b50c8a3c72265c3fb01b5124e0da8f1d092600bc2008e1489270f8c1fb84011e62385400b84331e050dee11680190ea90cce027804d13a219544be42df8c4a12948d14251800e04dc07742098c4a158417f8cc2837f046c0d98a431482245c4f880ff24810666141913a82df28ec1e38a1e81c306640ce4087810e16e431285b702de06fc345800b12ca133c070860f0c0606d40d982091f563f5426184ed0e4a3f0c7ed864510b23f32104c08709f205bc0df800b010e25942db80e1036608d44cf844108723efa0dfc0870b7216dc0df416f810e16e440a4087810e001c2e08087000e05bc07a41f783660b7a0b7c6270c4a0384003800b036616fc2da83c3084e132c0fb8fc11f623efc0b781711e961dd418885750d1628bc91e872483ef07dc10486270b6a132c00585bf084e189400383c3010e1bb407081b302de05c43ba868b1fb63f847a98725176d082600585b50b7e109c31280e1036609447ea41f78c4e16d4265800b0b7e109c31280870dda03840d981f71fae3f4c26b8441144d07de31385b5099618942df80870dda07dc07081b3086228d45178a270d8a3f740b785751ea907de334862703ee16d40b78171226d07de04387510b621b7404385bb125a16dc2d8862503ee0ccc34541f7810e16ec49685b713a61df4044899481c3021c0d981f70cc6194c0438007092607dc11780e10542198c0438627000e189400581b3048617d433489b10cca26b4104837b07861bb42209055084e16d407a437b8cc617d422081b30cc6090c2dd8929001625943ca88db06f60dc427d9054841308240fb4669810e001c33540e1810e001c33480e10cd716e42e0c5c101e919a60fb8663010e06cc329c243045e2652249c5bf0cd10a8e14386988413198c11b84390be903860fb8087000e189400580e101ea05c42df85b50eea0f0c2138209087211048104209845e267a070c00b12ca082407084fb2071038607085b1099e07dc31384fb204e08bc2494209854a0a8c10444e7803a139a104c1f7045e16c42dd85b700162594267860f0c06166c31384c309da082481a902309271cd400e8307044209b68fb84e6841306d41048d771fd5082610481ff20510826117801d08622f442738c27127620c43b581a502d6423c3c8822104da087a0fbc625036607dc2df85c104120946341868b050e49fa104c1f70b7e002c2da84270c4e16ec2658625000e0f0c04385c10dda06cc128816f0486194c150820921063e6c11685751351094604381b3048620220fbc087000e03d42498251010e07dc2db85b10dba2024199c62706661cbc1b1866a8d4306cc199823e83ef094404386270c4a35a40fb8251010e183c301800b03661a843a889650b6e130c32982a10412417c11684330be91a8604380070c4a19a43414653845a1dc42fa42e78c4a195a0fbc49304a207dc14582e70ca60bfc89d806111ea06cc0418081146a26c433c82428ca7021c2a5c00701d90b9e0fb828b0926021c32886530a96287c350839b117a1eec17386e314650b9e307808311e64a2c0208061123e0b9c09446a1892607dc2a2854d1486247c2db82ff146644ec030808311e5152e2cd86a10a96153c2a38911143a0bfc2db913b1432018404188e4892707dc043859b125a124c128894b0ca2194c4a489390a961a86174887f0d8243fa249c1f70c4e18940d9825109261a0c34285b3050608fc19987348927021c496825112960ca44a281f70b36002c3a889650b6e24ec3cc849307160e2489d83710d42223c8cb874505421dc23ccc087125a09444a58329128a07dc2cd800701da03d417f85b11276124c4a586270e6a1cbc3a18363117e018c13e8873125507de043800703ee16e407a4677868206cc33b82df850e0902128c0070b72021c07a41f7810e0b7c3cc85b11046278c496897d065e06940fa81f7010e278c3b3859b0c4e1cbc3a188bf11861bbc4168251136a1a3c35189dc8cd719ac18c482390461e642d885b70016259416f8625105607d40fb81b9037e1a2c4d88929133e26a40d2882f0c4e1cba417c3290ece166c41789ad0d1e1a344c989a304a609442e48489082620b442b8464905f0ca424986a321ca223c128919713261d1434982a11346104c81b482b845a06fc4bc48238f3220562d886dc901308b44ca47f98912104c23247b386660c64391c383047d19ae04389d3062a02243ba899485bf021c0da82df0cd61d4439184fb1fe11c8e188800b12ca) (ReplayFast.packedGroup 6 0xe6a44bc545075244c243bc4051645219e466875890af0d340c348418de61d6a417c6d70e3520ae11682351ea5088e2a3822286070c0c2b190f68fe70d840cf47bd8bda066a3ccd17722dd1b2e2db864f894a036a21bc4a92499106e2b183030e350ede380875a870b173c486433389361b2a17bc22d046a3f32124c49d0492106c22983b70d09092624e914083bb0cc41af806283731aac34a40d797e22b1406d8529189502ce251928a809f18b48c1404d86020bf417b83030c4e1c5402781b90666181c30285dd0bd617a42f18249099a10dc026890b0f32193c3de404d809a03f447e8103123101360d980b301ae0134484892110ae246206bc1b311f223b442b88de8167010404381b3072202cc06b83850fe607e40ee8f0d13961c044e147f3836a06cc3aa8f011e1e3c6c15089da8f7b01041c8890b009a238464e80d6886f0ccc38a82f7037217a42f18303049217ac003830105fa10dc034806f01662faa21bc1b503661ef40fe843715a6382a3dec1b31216273407e88408e33157c2a6c49f01b50eee44980da866706e4043862506021c6444b80da8373219c003830106060e440dc83330c9e01bc06c41fd83fa0eec70a43338722219c0dc830305fa1c5438c80d90a22021c06d8627000e102434a85e50bbe133427f80f284eb001c00589028493045c2f3811a8373219c043871901b60ccc0278715000e06d400581b306020bf417b830300d206e471e8437139a22f4417908b23be382a0dcc867010e1c6406d862700160e241c081b9017217b40c885e106321cda0fec1b5105e0b1c72c41b9809e0bdc845824905ee013c845881506060c0436e800700d20ccc38a81b305fa0b6c1c483910d32193c0dc89cd136e027c7028df5054237e20dcc275036622f40ee89bb0a9a04a43de87f3047e06e40fe481593de07744df46dd8dba242a199c867009e021c181871901b623bc19988d100a224443278815001602e42f686948667219c043871901b623bc199804f0e2a0bdc181882b0c9e21fc02688e10c4e06d400581b310be046c47680ff10961c0447c85df0bda133405c87552116077443b48ef8722219c02080d88d3723343ee921286670104433804f010e0bf417b830307222424199805311be274406b855f01b61a6c32789dc8d3717144ea8909139a1a7c13b848d10fe276c07f8699012602bc4ab869b06a636d40c448bd91be27540da800b136a02ec0ee809f1bed22767f986411fd1224631286b10cb521de482804d11b9219e181886705fa001c07986150c0e1c54043800b06020bdc18183810d6220a42889263211612b427f80b9114a4a1a433c2fd0606001c30a860705ee0e245f888290a6e422c08b818b225920a63588698886f38f472482a11c55049e3588694809f1c5418082fd05ee0c0c4be889d10ce10dc1808867130e1c5444e804f060623fc0d382fd12fa0bdc4bf8087001606cc16d839101b6171443b864f131a1dac246887f023626243be85431096049c38087b70f7626443ea88290bbe17b4214898b129e22442b68353030921fe2f2869490ef171447f897f000e01bc4c188770a9a17942f381291322253c43f87b706aa03ec06a87d501260622433c89d05fa0c044be87150c4a0bdc181889710cd227602782fd060225f438a800705ee0c0c2aa855f00de21da44bc49f1127128432d48919e7a3c1c1508f22910312bc34a487f91b2001c034898711fe25fc0058117129e02e407d809d1be521de47f81b302361df4420ce091c1a0a84709404f86020c0c47f804f10821c6417e897d05ee1c5421bc4370c0e23fc0d3897f07120e045f886b10d3214dc4c685112116045c3b584ad0316236418c82790f5626043778168886f261c24388ff034e26242e785430d621a644c6851121161dac25684a5012623644c287ab111a225c428887d086e1192027c71905fa0c044be830311fe0bdc4bf8715010e189c0da81b301b6219c027885f023626243be884b0e0226442ef84cd0eaa21ce16185139e42144c792404f8e321c54180830305ee0bf44be8867010e036c2e288ff12fe179c2f2894f132203ec1a9804f1306193c34a404f929e010431283e3009e196c46c86e9012606243ee88cd1085219e47f897f010e06cc06d80f90bd6178c4c8811701fa262442bc70110973cac78682a11e8d2106251849f11b2013c4c1482f858a0b04725482b809a014c47248238bca1cba40ad08b0d31202609e8ef6837325ec0dc89928f3325fc02989ea8f23179c297477d92fe03fc4c4477593460f1c4d340fd81fa27cc07d896881fb03f407f89588ee324e449f83c7127902ce059908a8dc7178c37147559e263c742898f168dbb23fc0ee8904861b0c342ec86dc8ea306d417991d68e8b06d48a446dd8622054e0c281530eb51b0e2e985d914a1088e36182e90e19065e32281970bba181c043860501f217ac2f182230dba047c24983df1e711b7631381b505aa046417a82d106ba1cda1cac35d2111088e0cb8607010e181407c85dd044619141ca875108fa40ca1cac25308fa3b82111c483032f189c0da86dd0446217c3a287550bc217b40cb8191099a0b543b882c113e627dc1ca8f8b0aea41ba1cac2c10a2a3e6418883950d391dc636e8755032e088c42f85ba8eab088c42f86dd001602fc2e085b5036a088c00586dd017e)) (q (ReplayFast.packedGroup 6 0x189c003800b0b82047c08c895305ea0e54398895b04362544111c6770d2d04964bb89690c4e06d426784c90446049439b896b096a16a416a85dd988a0e522d4c969036a047c4ac8701207e138680b82c11e81088e4bb89690c4e1cc44ba8223009a0e5408f895906aa1c041db88c91196465c3dd84e10d7a1b14588895689c30e544ac89750a7a133c3138625069e1bb429c892301ba218c47e4395836a23da111c975099e25a43138625036a1b944b986bf0de6088c1a78395023d0d3e82281b5203a0b547a382c112b1088e0da811911fa0b5407e8f46824b25a429e89770eca174400381b500161c9c4ad834f0bba25cc37988411192232c466912f226a1eec111895709c2046447e82d501fa0bbc09244e1867a021c0d982fb01ba0ae449186bd0e8e06942d4887d09c2121c21e83a708b625822eec9770016001c393895b12d206d40d9804d0bba1c044ac82d505a2170408c837f0706254c20d87470482086c4a845dd83661b644ab800b000e1c9c4ad8627099e13244b485dd023e25641488f2b207e03f428a88fd2066195640f83028bbb25dc4b485d10016001c393895b069e1d6c466853d0eca06d416a81190ac619542ee80871066036c4b084870946169455288d496531aac3a949c5936a25ec594827704de271433b8992965326e491a897a963f26cc58cc21b13952c4e290886d0fb12bf60ab8afc8f2742b43c941538d860d6c0a94b1183662c42583c46f01b52bf619a831895131dac3b48a5c85fb1aac17e4a6186da0d7c398459b95fa3ada17ec7470c6a1a0c35b86e50e26166c530894715122c1c88c82fd0cb6129406d8b0d00b22312586c7350bbe1cc2530c6b7010e443a4a3c49d106603e454248f786ba0b4202cc35f00b11c8e2ce87e68d4705d428080fd0206242a2d9c5d91b021d5a2d1c5d9112d166e35586b70e8e2a2431a86e505fa2c1c1cf83a30d06166c0e682330cb6129422985b3190a0d8c542459b8e8e18d435b86e50e26166c5838a890e8e18d43418339047e44641c1827b0cb61a5c462849f01f234dc642459b873e0e841d18a89160e0ce435b86350e8e1b9417e86630d7a04ec586868316262c6458f911922661c8c389865b00c6103c229927b04ca01042cd86030b7e23148fe809311ee1cf42d188bf128e1bbc35148f794c20f0447b4b1f86da016258cc39f074637245424b138e8e18d435b86e515120bf45838339161a1a0c25291ac961b1d1c35b8287034232b40314b0b8b66176c06d4b078c6a1d1c03f4b039eba19047b34afd9d1e3abc74280eb1d61025604a854f238a0492576c2350be101c6204830924ca084c038487b8f0a20ec427887b07992b9e2c8842295c708d47544aab86222a1e1508a87215517e631b8449155617e45714ae5906a42f45924ae38eee34f424f84c280e3038c03840c78862031a56dc4d717361e141e64ad9874247ec7894ad5856e42ca569c8b3002610e406188450f3a4432566c213081201ea558c03115611d263a3874908ad187e1fb861e95971d1c8db4ab982562ae2277c63b09dd2b1e00a915c958b1e7484b80910766059c91c4ac1846e10e42f84abd878e02747704ab9800a01aa559cab31572169c2d48b6495732acc5b085af18ed2ace2d285ab0b5a2daa556c0af1bd52a960d4887c8b731b5c2dc84fe8db30cf436c4aa38752169402548978922169444b4a998eca46a236cc2fd0db20ae2065c35b0eb5025e023826b012e032a54bc5530aaa15a2549c1b30c662962547c4a701b52a2e22180da95131adc31a9116950b1adc6454a7b88460e7442f417f86622b940bf8a7a950718c40214a7f80ea0b6253dd20900c529e624f84ad0171187e31883df0c3e0f724e4c6311391131e35d804288330f9c00b803107ae106428085670762133c2634a77800a0a4a53ac575109a42f45e54a738c8239da538c2b300c529b610781d494b31aec1d2862a94ab3b4c76b81ff1d9d28ee7cc8f9503fe3e32514c615225501b6106806c921b17848c9487b87ae12d420c481d863a0a44304881d0625218e17080ff0249072e1af81ca9067177424e80da8fdf157c38d46478c62008c40f830910c6481c2a885b70bc6191c06d47b589ae00743f782a107622fd4419881110f60a5437d86c882171ed4853810a871b18cc0d9838d0c5501b60f6839f0812008c1b8806d09521354055890c944f0dfc1c582628e2f110411a8672840f1adc38b84f7040d27260e791a107ee178c4e44a1d873e003c31291f12279286e2208ddc94330a8400c822d18e1284e13e82190702098a4f1c2f105a20dfc15c49dda2f201bc0718bdc81a30a2406849d5818610e460549d18186302a4e4c027077e44f424e84c2932b16fc077498d8fd207124c5cb1f01e51fce0af87f302c5261e1c583910571260e1f381f9189925f62158b8c92e33f2c150906c92db13cc885495da3b603ba066c0cd017101f6310807d0999252e42f924701f11ef61b787bc9083174442043b78ba20eda4a0c7d5030924f612291e5047d24e63b3834d1a590e16245838492570bfc10c4467891a312486c8466923f1d6c6c1870e921b09fc06a49098d06490c34349078c6242e491983011aba073a336c66d0525240e1ae81ca80130e941cf800912e203d21e0c7ab07820cca47cc30100c523be35c84f3099122f60d285af23c2) (q (ReplayFast.packedGroup 6 0xc1c15d811f02a6040c52880cb119a1f740d981b505823ebc08083530346484c00c877f21a2429c12781bd052d054e0a381b51e3a06cc78680190c8a3ce492e857f1d1502860a581250d8606d40d980a105760d4c08f81531a3e060c7868f1d06fa0c441258a0b142e282429e80cb119621b4290803d003243420c1c1030622282a0a9c627024a028415d811f0e6e002c0ae859702a6282c081814682a70a440a380fb0206246406e89da828f06d479f84931e3a0f7c2dd40a18c4e1cc439b814b036606ec0508fd902a6051c83f8747143242020a3c1b31fb208bc8208f9318e2163c0a34153837606d4050901103663f640a586270e6e001c312829b0542420487786a70c8a41a2050c14b0c4e1cdc14f8567024a1b0c0cb80a105d2060c407829502a606cc14d86270e6e001c07986451fa20c361ef85610d4d054e36186270e6e159c0c1880f05320d3414a831d0536221c3ff87310e72068c003862503660a74150830d069e0bf487782430d4e08b483989b3007a2d140a9434f834637c4116821f16ea0934884926a861b08bc64c86730cde093421790e4830742f43c084bd097600e401a803d0a7a2c4c0c142e98c4e052c39b85670e621ce40da81b31f5e286480e82fd20362f9421c91e3110d065e0da81b3028e163c0cb8faf1ece00541888e4b13d2198416a4147800e18940d980190036004c71d8fc7078644f42038146853f189c26481b5202e191483783df07fe1a9a0ddc6270e6e04942cb81bb036a002c0d9829f062227a450b829905aa0d6c40580f70b820df48478faf16ba007480d85f91ffd0a7e0d980191ead06ee31387370b2e04940da81b301423d5c7b381bb09a2094c0a98eff0b82272a0ddc6270e6e165c0a584c91f3206d47b38567024a1b0c0058e9b24ba3e2c0dd88570fba23340658a0105aa17048dc41bb942e488c0a940a18d8606d418889e9142e0a6416a835b0196203c07b85c1119a1e044dc87dd014206220a5c1250d86189c0a581bb0e620a7c50089f30196232c46688cf224e44d43ee89e9061a1a8c07189cd063a0d6c3b281a30622484c04982e905b60bfc845882d049e2712174c0e3139a157400581b3105e037c4fd815d0a820ba47ab82a10e190a7e31381bb0e6e159c398814b099e04940da82d501ee170408c82f50aba0b44417834706fe0e0c14f834f06fb0c4450b89b904a616ca1a7c739036a06cc7d78311155640743a3901b048208bc4cd429f8d86068c0da81b302a6061452889cb142e299c3ec87d50ed2150489a886d0a3e12ec4308811052a0c741748a6b0e1a09341508fae837706ec115c5dd023d06ee183814b024a1b0c0d181b505aa28044f9876506b6032c46688cf0fba07d435180e3139a06ec9099147012606d40d98faf1ece0a7414f8317105a09941278263136d06ee0a581b505aa04944f986a301c627342ae81b303763ebc150901d09e613f480b80eb1ffd06ee0928177036a0b544f986a314020d6c36181a314ca092c12681ba837b0a7414f8a98837706d416a800b03660a64423880b211e06ec4bf82ff21ee088403081bd016e3ab20ddc00b03660b940dd8a991d5a0c6c19280b724f626620fac6c3036a0b5450080cb119a1f741ad8f1d02a6062409d809304a6072c4db414b824a1b0c0d181b503660aec1a9811f03ea29440818f1d1a2e3c3415e834f076e04ec2d489b3044e150c115884b14d60df44f387d52386052c12981888a8706cc786822f044e345c35e854314d20cb4695873e8b5306cc3d9454383663c3419b874706323d141c1822f18a90ede1838a51099e1b0c77f8185114a1f5c3ec8f41232e44d42a186bd0b521b5c1db8a668b53189c3978a6902ae14e44a6454383663c343138f47109642fc543856716690d3e0058a1705220c4441989e683eb133c3618627036a06cc06588c91196439c89a834f1e3a3c340a981f5057a0c343988a0b0e722aac7a386d714220ede2a0870c869f133c0da81b301f6040c16089191f5e038c4ed82a1053e407427984fd01be426c7ff893f01d62d3c2d6816a83eb0c1c36180cb119a1f7446587bb119e1d941a981a3036a06cc78e8f0d02a6062415e813b0126094c01a814b039626d4425829f105a13f41138f31230208720e5c1b502e70d7c513831882970cc4071831906be270c0b98904824b06d44b489770eb60b544ac8355076e232c3dd812511fa150c431412592ee04944b3875b1082052c4b481b505aa25641aa83b7119e1c043b2862703661574071895705ba072c16085a91f5e361480482a1053e1a9c1a7882d0e5e2a141328227066e26aa0e5c1b505aa256416e81b31a263c74786829f105a093411381f512a625444a782ff039516a64b481b505aa256438081b3058214547d785a9054213cc1a7414b860e25a40da82d512b20d541db88cd0e021d942e88d9d1e5603f447e855d11ee40cc28a85090b5222946ec82b103563dd481d85670e4e121c0a58add12e923de0da8ff3010e491c42f80db032e11c481d484192d225dc0da875b05aa25641aa83b7119e1c0409289670eca189c003800b03661cc44ad884101fa23f40718957063a0b741488d9d1fe63eec4168265044e07d44a8894f0cee24ac030896f04f22352353c0870d4d2106005800712b606d416a89591e560a44188895710673bfc074815c8eb7) (ReplayFast.packedGroup 6 0x24fc09e81ba8457189c31281b30676469c15c41bd836a0b544f98a0b12d2002c5248165024a050c0ddcef505863bfa0a9c9690202282c1a681a30142189416d804d149a054c48c81bb13b60bc417c80fd131208ac0de831f0646269c52786770cb108ae134827713861a3c52541bd8a9e1da43d741bb836a0b5414d815312320134526810114160284313862513e603f414881250e3e293c0c2c6e72229054e0268a4d0202282c05086270c4a06d417a82fb13e6276c14881250e3e293c37386c11e5204fe7f882c7208904965058969036a002c524816502863dd477b82c71eb104060508721149e040409f812501fa24640a9804d05f606120a9c10101421c84527813f024a03f448c86bd1622276c360841b149904fe080896901420d8c3958a49027e17343908a4f0b4206ec526804d121e27cc07e8353123206f44ed832905ba054a0dec00b0662037495141bb820225a405083630e56292409f85cd0e42293c2d0812513e603f41a982e3123206ec0a98329065e276c06e893e82a71d9c0d181b50e8222dc46187d5105a061c1328093049e054a0ddc767034606d417d82ff13b626241948741116e230c3ea882d030e09a41378093138605ec4d34185949a1b044ed410192d202841b1872b149204fc3908a4f024a06ec4f986bd0202061209fc13b027e0c6419a893e830b0d4c2e685a1030a1f5c3ec919710e220643a0873d0af60ddc0ff82c8837702844b4812513e604043908a4f0e560d8c0058f290376276c5888331009a0c64526815f0d7e03a452041bb9e5206d47878721149e021c003829b0d822934889894b0c8a3c82092c1b505a904061a9872b14921c841b181b30202049415e81bb037a212c4ed41bd9622013417d8a4d012a24620ddc5cd149e168418386bd0376276c19883190276061414b87d71016465c8478741065a08820ddc6bd149e1d9c0d186270c4a06d414d83290dce1d0402688b711861f54416818904ca0934049815380c6289c4e14125836a3c72080c6270e5613343908a4f060e06d40d982c31e023c5c0808f1b054242ac4ed880f162242f402684b90d7e2932080c1b50c4e1cac2668f1703663c043908307010e1894080829b0dda1b9c2ad894b2355040614b880f101642f484784b92492133c17e8f18814302840a9810114a206d416a86ff13e50406092815314a20d6c08086c301ee047c08c82f5072a0a7c5054153820202840dd81bd0dfa06d416a822303ea013431381b314020b0c162822b13ce2c4436c86db0e5e13240a98754845706cc0da8f010c4e001c14d82a11e3623bc88987550caa054c0e780f30b721cba0dec0a1036a06ec16a822303ea040431381b30e621b640de8a01142e0a444f341bd8dfa02820ddc101014204943618627036a06cc07b85c1023e046417a839505a21cc41a3837f070606f43a38241037608ac15f86d9053e273a15fc22b03460a7c4dc899b04ce0c944218a99119a0b943ee898123fe44ec03088e2853f0c440c287dd10cd08ae58f8a16837706ec11586f31632285a115ca110436271a0dec1b5023e046417a82d107060d1c1ca85c101ee040405081250d86068c0d9841b13c606f43308219053e1d943798a11138e263c188822a853f068c50b89cb14ce26441888769045709a44a09234837b279c37989e0820302843208100837726cc37989ae820304040508125010e189c0da81bb05aa06f41ef885f044607d402681530fde1c6432a872f0e8e11c43518f2703fe3c8a111c6f30df628020faca670e0227ea0dec1b505aa189c0038f2102ee145c3518a01205a1bcc26489fb01c646ec20d41bb8202028431381b50366170408f811905ea0e5416887310e6e0dfc1c1830d1f6606ec4e586f3138e106c3a3902f048208bc4c941bb836a3fa404382531d821a74241846f032f04bc06d41018142189c08081970b82047c08c89c305ea0e543988a0b0436088c4d3419794a2021c0da82d513e61bd40bb8a4d07be217c23e871882ef06d479082c71fd1054e1ef855f0d4d052e35e86d70db6037c52789db127e0b7419491850a71040632080a081970be458840a1824a1b0c0da80a11fe6040408f8f2b01fa052c08182bf1232294406588cb226a054c47b872482a714ec2b1870f1499052e0508101023e3cac09289f30d46052c7ba88a5207e145481983df0ac223da0a5c1250142040408f8f2b029628044f986a30c4e04ec0a98931027e27dc393830d13fa40cc2d785150a1219ec81f8487251a06aa0a9c08723a9052e4f986a30c4e1cdc4f4830d2066145481f88a509923dd409e80df1261040605081b50c4e0b5408c82f5072a1cdc08c830d206606d43228ff2814304940a580a1020208ac183862709921b0c0da82d503ea28044f889f30d46032c46687dd02a6484c0bb8515096a27dc1869147201105de0da9147202d054e36181b505aa280406588c9232e0d6c4f981f50d4627c418386270992068c0438629036604ec0bb8153202e3f7c7768a650496093434e81bd08f6120c4e6914301ba27dc09f893082a70c1c25a829913ee203c40587270f8e423c4fe8149175a0e6a080c0a1060e189c0a584c9024a021c0038625036a0aec08f84e102a603ec08182c11232040407581771ffe3af41e1913d085612942b088c701b640442c684790bdd040609286c30142)))) (q (q (ReplayFast.packedGroup 6 0x6bc35880a30d7a0dbc10a81b505a2099406783b90236037406f822b0473238446f88e302ef0c740bb422b890e06a40a580850456269a0a5c9ed1462281c0a589d2845726b44d4899f134a1dac2cf87e6844f019c05186bd06de07f411342298d62189432c865704fa127c41440a38d621854312871b0a221964051849f04fa1a62113c6b100ce085424381bd044e08a449d88d3010a24a2114c5390f2a22fc88f88f0844f1ac430a826506f2018c0d080a3068a1c6c36d8ab30e8222fc37782270f2a08a446d4227928a1eac4694215894604f4057869883fb002c390871f02c506fe35886150c4a06d40d9841b0a22196424f8a130d3106f647a8a35010a26c20ddc931014227f20bbc34905520a44409881b0625052e3b58349103904f60da84a301f21a62092c8550dde119421c8b7882071fe42cf8c0c820311bc00580bb095e1a62067c46f0016096c06780ba81fb40cc28a903e81c7292c4768a4f0f5624fc44791970a71028e3588625036a06cc32c86570816086204ac6bd063618940da81b30cb6086402082b5012a028452f83c111e9028629c85af185d025649a892d12621dc4148903280cf18940da80a101c6025430a924702020494033804d05aa1c6c2da80fd060604f4205865b00c20854051836d0d260332051c4870c4e18940d9875f1052018c24e831b0e960ad434186ed01be090c05188d5124602044a840a38346174c08189f913d627b44fe853f014503360da800b036609f410c80cd04c5028e2d5876b0cca47843a1409d813a254c04f88d4813b028c04e88dc827b12bc003823880cf05dc0a5812502020254923861501c606d416a80fd01f60bfc87b804100ce018409e810313d6238417384a1157a27ba09ec13d0c4a25644b9895f05c6195c24384a112c60f1c1f74177812a0284312800b14f205dc347865682ef002c05b84a3017d052e04a81250202491c2da4125824a028209ec5410a7e287a080c0a1036a04f4080811e827b0254923848701c6028431381b505aa06ec25988a51bb20ac4264871f0e56052c07e851b0a32142c06f81bd02ee3dac4ac89e9027a24c20dec1b3058a25644fe89e90ece24c409e88bd00023e0a0a5c70302950626312849d09421a0a0a5c1b505aa002c4ac89e9029627bc34984a3136e238405b809b15ad052e4ac834d036a062456b80a3029506264ac85d30016024c53c818913d61f6429f83c710da14720ddc1b5012a491c0dd80e2829702744db88e106da03e613f8262812b02540a5818501f106ee3218182830b158c3128137027d060e3aa81832012145480b40f981f202820c1c5170a36400a0b7c2c3058e144a0a5c0950142021c2b08152823306d43aa8873037902560508087012a0f7c1ff894a812b046407180fd023e060c0c281830296189404a86570142046407180fd023e06d40df81bb02de3c4a0dfc14b0c4a025432b80a10232038c07e811f02de3c820ddc2c31e7205be346816e830b06d437d85bb1e39060e08c890b029627ec071809513d6189432e865703e6028407e811f03061a344f7418385de06cc1e3848b1e423c143e782a1018a005430d40f9810e054a04ac14b0142046407180fd023e021c0038147012a1c7c39585df01b614ec2ac8877081a03e448589fb13e227f44f482ef0646169c3e040f98c4e189437281b50eaa06ec0fe80f90306290c0df8a450df607e43608f39160a3cc20c1c1bb055e135c1618f3081f33ca41618f46812b038c08c80fd036a028408f81470eaa052c0438007001603e421a84270ab221dc206842b030606ec0c284b51236025452b41859486245c04ac6fb05c602520c1c1b50eaa06cc4fb89f1230e12d414d8f091e6a3cbc0c18e1081f306d43aa80870c4a002c0d981bd0a260b0c4fb818501f21a4c2f4868d090a15642068659016e461c17c8289224506f62498f3e83773d041618f24830b06d43aa8087000e06cc4f7875d01b6156443b840d13e2461c25a829b1e123cec79a8f2f1c22104c0c1c01d1305052e05080870296054e3ae80da8297013400381b30ab61c4c4c541478562183c0d540fd8d4603f447e4119836a051c17a811905a9051e0508369036a0b420a1c561026104fe104865c81c702840718125823e06d4080c369189d03ee312865d09563012071c1530202282c4b481a3014206d400581b305aa27cc0718a4d024a1c7c52780fb027e0a444ed8311037605742cb833b01ba0ae448c80e90d7a0b8452082fd028e169c12182c31272269c1138f00827f04040718a4d0142049438f80fb036a3cac3218f0e81f7282c5278323036a0b544f989690c4e189407d891908361af409f814b14821bb42d380dd0e8224fc460813d104904fe4b481b505aa27cc07d89191416002c16082c50522060c7b389db01ba0572092c1b505aa27cc5058969001629240b28125027e06f2071c1b505aa27cc0a98101141625a4050800b030a038c38f8a4902ca049409fc1432141038e38381b505aa27cc50586270c4a293c07189db0dce0a44360813e81c7293c4b481b505aa27cc07d89190e0e282c31386250016038c1158a410dca057449f86bf027a42847b941858e0e054c0808a0b12d2028400581bd0e3e09340c2822b02ba202449f4185949e1c1c3138625030a276a126c1b505aa27cc505896900160a444ed822b02ba) (ReplayFast.packedGroup 6 0x62c0da818f02320b3c096815b034207f403183390d1e0904098831b03ee197c09d8095030609e435581bb0df60b0407e41bb810e24c44fe89990376022435f89ed13e2130c228427984f227a44db821b133109e642f81b50306090437d85ba8483271c508821b135d07f60fe812d012a021c06d86250482158432b4241821e019c0c78119026207dc2a541fd80ce0464087818f026207dc0ad81a100c60d140d982430d1e23120adc00b04b62fb2098c08703fa0d0c031875304b6170a087c095010e04b406d806702b60ee4120810f02610906033815b07720dbc10ac119036a06f6168811a82b7019c04a8087025a036c08c813302622b840cf41318c4a046c65d8563026104ce0da8be2825b046404a80670c4e002c2f585e10bda0904214872f06c20cdc18c814f229e1a54043828d0cee03a433a8456823302540338087036a0e041c88119025a04cc2b0815a82670464026862505fe1972096c11907120e0404a8067010e2d6412080db0266066a08cc12d0712019c1c08b5904824a1c02692790231056e10a80da825b01340968271023104b6033800705f204b411180ec825b0be404a8067010e001c2f680db224a04b20a3c47b0cbd04b6026856902330e241c0809500ce021c31281bd025a17b408c80db05e64a1c0fb82070ea504b61c4809500ce021c312815b04461d4c5ac82070482036a08cc095009a189413c865d028e06f41c48067010e189c0da85ed0d1e1a3406d885f0a7615642e5812d027605440fb865f0ea6114437582f10236046413d89190dba060a13dc85f034e0a7c5268a49147209ec515429f834e06d40c1881501fe27ec4fb89ed04f71da4384411982360462096c12d0f7909e60de8389009a0e04033808704f21d4c0ad81f70bda4a1c3a88c0484f306f41c4838100ce09e4179827b04462d64120928684f71894313804d05f21bac04a8067010e17b406d85590cad046647f897f13121df408c4279809a3012120c6270bc217b439b41bd87120e441c080670c4e06d412081bc84ef001c07742738ab203ba137c04d049b189432e41bd812a021c06d81bd009a001c31280ef0ab21972120c5e10bda1cdc18c82158322098c6de41bd800e444204ac1bd09420254093415b87120e0431387310e5e056c18c41fb836607ea0dec095042a019a071c0e3122903a60de80e9133d08ae31291a48447189c0a8814f0e6d085631281b50d2e1a54237836b093e098c13e865a83eb08540fa8a4c842b088c52886f513e5038e0d989191222038c48040e9837a03a449441bd842a02040de421591a6021449d41f78c4e054412041bd81d2239a0b7c6250cb503a63ca816e81bb06cc12180dd147901860da81b30512018410c40df836624a43b882f681bb06cc52789b101c6288204ac6b1012a013406e8389072218a431380df127a26ba06fc095009a0374074808505be28ca06ec09501d20854115824d04de019c080846f0dde0134544836f03ee03741c48391090e037c21581a9010e18940d98909047e1d4c0de85ab10ea173c04289a284df0e241c881b3010a08fc4d340df836615042a7854712322904041808501be08fc494424d80ce0dbc04a804d072218940da82630d32127c32b412d800e04b408d82f101e508ae10a809507120e4431486270456093449e899e849b013416f422b911e465c033836f03ee037404a804d07120b7c1154241829e1cd2115c225010e189451886870ea628d4333832d07361d0c49d85a124a228ba10ac0e9012a08543d5804d05be28c210ac0e9012a019c1b781f701ba0e241c88085010e06cc10a866304821d4c4d6866513610856314862716f224f44d640e9812a019c1b781f701ba0e241c886290c4e23b4074893d11b503a602688f311e20e2424380870c4a089413980e911ea1d4c33186870d4a1274252888d0d3223a447288512116024c1c240e98cce0cb4666888f232e1cfc1cd86c10d7e234c46f80e911d507de257821481bb02541c492470016037425084a709561a3c35681f7017608ac12689a7010a28aa126c00b084a06cc126899d1346264c3ba809f1dc23b740008ed8849b189431381b305ee021429183c7144908ae0d988ed11b623a447280e3878e0bda06ec6bd012a013416d83890722121c0d980dd0e8e090407188ed11e223cc46d854104e608aa07fc0ff023108ae63d871081c706cc04a8389072203743a382410e42013454486bd05b6189432c82f305fe0be4115824d1496282c4d389f301c6276a126c5410e2222bc45886ef23861eac4fc8863123908ae54489fb14ba28444d780e313c105a60008e3681c70c7c13c81a9052205a430486ef22422de411782a681bb025402686270c4a1b9c17c80fa812b181c033836f010e189c31281b505a21ac410a80a30d7a02543de911d250e033c031831b0e96037456482b511de1bb42cc80df0c0234dc0de80e311ce234c0b7c08911b5038e07187ab111e465c39f85390cca24ea071ca31010a26b206ec625036a06cc252865b0256086204ac06701461af41b786b1042a06d416892470c4a04ec45280dd093a129434c865b04fa018c0d081af04c60c6c3a581510126062c0718183012a05bc0dd40dd80ce028c1b786b10c4a06cc06e822700c61d2c3418242844f09ec1418829093e224206ec13b00ce028c1138151029e)) (q (ReplayFast.packedGroup 6 0x1894040854b0daa03dc4ae855101b6020c39a80fb897e327c27f8443077d020e00380810366152c042806b0106189407d40f78102152c042800700d6020c31281b301ee03ee36c865c81ef019c2f380810a961b54042800700d6020c313862500161cc439a911d02de03dc372839d193e1284253842481ef021c2aa80db0d1e0402070c5550cb9025603380870c4a1d1c17e8b090d0a15445474083810e001c0da81b305f202d410c89870db62572040c007010203f40764081810a001c035809501c2020488880b4810306cc46c8927010225e4121867901062612070c0850c4a485a04ac2e7010b019c04381450bce154c06d84ab0d32019c2f380870aa6036c07080850316063408d81b50452098a042c0850262019c2f380870aa6036c08d800b028a129431381b3012a2d6439a8737223a02ec92180e8812b179c043855301b60e2c1c48119227603ea042c131022a019c0708111010e189c8c3808522b247648e4408580ce038408881150bce021c2a980db0956046c08780f7028a129404a81b5036604ec0c6818b01ba053c0fb812d04861d4c35e82390d32098c13280ff02960214298412d8c4a06cc0964131822a019c07081110016021c0a285e70aa6036c2528425000e152c0a88c9f23b504b648486988237046c0268067010e05142f3855301b612ac6ae8699019e2fc48c9896d2401046e026811500ce021c2f3855301b6189c312811b06de35740318bf10e96480427986ec8237019c2f380870aa6036c25581450d2904662a9840b01b5045600580670bce021c2a980db094a051408a84ab0c4a06cc36c868301c2044421280fd02321d7c34a40fd809a019c07e8d5c822b019c2f380870aa6036c25284ab0c4a0454115868715fe03ea08ac11500ce0384088800b010e05142f3855301b6129421284ab0d2a0dbc08cc067010e189c003895d01c6327c4508d7b0e69045603385e7010e154c06d84ab028a03840c5818d036a06cc08a898717f9045603380870bce154c06d896d0cd103fe0d982431202244c04288d081fb001c0d986db0db207dc07740e180ce179c043855301b60fec29b409580ce06d408a82d4811311b41ee4067812a021c09680db0232019c0998131030a03f4044812d00ce021c31380e1023603fa098c0fd01120254043812d01b6019c31385611976038407fc7bd179a03fc23d8bd481ff1ef4570819a81fb022404a8087025a036c08c80670c4e1324946860f09ca156c099811b250e1ef45e6837f0e6215a43a940e3800e0c6419a833101d902d63128cc28113019c044822306de046405a833f00c60a0c0fb8677012a021c09680db0c4a038c2af865a81c7019c044822306de046405a833f00c60a0c0fb86771809022604a8087025a036c00380e304e6038c08c8067036a02240c681bc811302d408c80e3000e022403383df01fe02c403581990c4a196c34681a481c70254043812d01b6158407140b5812a021c09680db0c4a02d407e8563028503f603380b5031a085205ac095010e04b406d80fd0ac202d207ec0fd016903fe044812d012a002c24285970fe502d605a8089012a021c09680db0232019c3138007001606cc07680ef09ee0ae4588837f067a058c0cf873101621a3412480e881fb02d404a8087025a036c071c55d04a2158c312813e816b022404a8087025a036c08c8067044603741b78063016a158c0cb819f0d1a038c09b8208816b019c11180fd012a021c09680db026215642af806704460dbc08c80dd00c609940a78151011222940da818b016202d4167814711721a341208a8904ea063c07f89a71416086c4e1418f93e626644f489b713f227dc47089f1063e0d2c2e3859d09361412087c1a9021d04c6033822303ee022404a8087025a036c0d981310aca1b648c341318c4a156c3468656821f069c46840fd8232019c1dc81330235038e05880b5051d022608c8067021e063c04480df82b6018a044c095010e04b406d80890ab6001c2b1806701de03761a181f6811306d4033810f031e04640c582cf0cbe229404a8087025a036c07e813101ba088c61987470e9202240dd40dd826203f435e862700ce043c0c7811910be0254043812d01b614ec312815b0342018c0d7831b0e96054437386e50aba15645f7865701c6037c06e868f0b5e090417787f0826303f43138067021e063c08c862502b6018c1a083390dcd03f608c80fd02621a540d2c6270cee0a1c0d08730826306d4033810f031e04640c582cf01fa07d404a8087025a036c29d8131149a27cc5288a3905c60d542ea891e8263043c03380fd0232063c098815b0c4e0684031874f0e6104c603380fd044606d4087818f0232062c167865f114a0254043812d01b6115c044c1f5026203a405781a5135e25240448a32834b14ec3b482e303fa268c4948993133e26cc2ea81a506a212242d6916083fb217c0d982f703fa1dc42b080ff11f507f60d2832b011228944de8a370baa0d441338a98826324c44cc808913d903f6033810f031e046432f8095010e189409881f702b6018c0fe833901fa1a6434280af08ae03a20ddc93f134e022451540fd83fa019c087818f023206d40c582cf02b6018c19c831b034204c40fb813b0d1e09043b480fd13e624fc5278a0b1386269c17181a50b5e0d2413386d281fb229442f8067021e) (q (ReplayFast.packedGroup 6 0x18c09d804d0205032e0338087036a032c06d80ff01f21b8c066c35f0dc1032e03080851612020404381b50366121c35886950d321d7c8458a2701ba0b4404e89511346236c4d6899f1332175c09283530fb603a40c3813b22b102761168ae281371a64257809a811302040338087036a002c0d98089013a178c06d81190946128434b8a13028a001c03385f5100201aa058c31121a102760448081010e002c34e827d024e036c07f8131022a0d7c03180d5042e4a2a044c08100ce021c0da800b0bca1d7c3a880db013a09f43498263019a29e404482ff022e14da04ec08700ce179406d88290102021c03385e501b61d440da81b309461274235878f0a6e045c04e812b12550276030808707160274051c96d22b1027604280e88107068c0d388fc80c30184041809d01c602040338087014604cc08d80d3165203e204ec37f0139028e03380870162019c2ab85510106018407180870c4e1cbc398815701963bba041c0e30102019c04380070bca1d7c051839105fe0be404140a380ce179400381b30146154408840a3810e028c06d4083810603ec06d411b810e002c06d8119027e04560da8114823311bc44080d4822b0d7c329410f80ce178c098811b0229018607181190196019c003814301da0184071808100ce021c2f2875f021e036a030c00b010e020400380670286038c17f806101aa052c313814f0e5e057c19b81cb112a1d4a0a7c41d073a04ac0df414b800e03bc07a82fb162104660338007023204cc0a1c5570aa203ba09bc0cf00d504ce07f80e30102019c04380db026e0dfc1c580828233019c07f80870102038c3af810f01b615442ab8276821f020c1c880a2810718543a28087036a002c05182ff022e050c04140e380ce06cc00380810232043c0a5862705720cf45888735029e155c1bf80e3130e021c0da800b028604ca0a7c117083a262a0a5c11901c606cc4c3808100ce021c0da800b07021ee40a1c1450aa6040406d80b909562ff2071c1b3130e02040338087036a17142f185db0bca034c07f813101f21a746bd86d903ba07ec1af82630cea038c049813b0207040c4b08a370d36210a08cc067010e04640a281430bca034c09881b90ea5040e0a58103030e1f6c3ee8855119a1d6451f87f914b5052e4b1896b0b3e1fe4209928310a5040e0d1837506b60d4c51f8a6714b62804244810305ea153c4904143810e019c08c855301b6002c0a284ab010229e434c908b014504b62208c0a8233021c08c838b112205bc357875301a6036c07080668233019c08c8557025a04c4099412d80ce04642ab808704de018c3af814301b6178c09641438ebe04dc1af813f8d2e128434e4137810a021c31386250e621d4c3568695093a1a1a08ac08100ce002c2ed8114825b03fc08dc35f0d39046608d8119025a018c033813101c204ce043889101b504c6069833701fd02761a1809c825b0134182411b8702019c6ae824c8233019c31283990cb9045695180fe8223155c4c5410f836a06cc4f141018aa612b406d40ff80ce189c2ed886e81fb036c07cc5e310fd038631280e081bf00745ba40d58172120c58340af90861d5c4b986f512b10276313872f15fa1cc2042c081010e189c0da800b0366090c04286790d02034c057809d01b6062405c869914c205ea057c09d015d034e03386270bb6208a057c1b30486021434080870c4e0a1425486a1161a036a04ec1b30486021433c80af00cd02160d982430d5606cc12180670c4a242404285e30d31026e04e896311d2026c4df408580ce021c04280db015f15542a982e6810b06cc12186270c5218943418341044e24f2040c0d30102001c04380670bce02bc06784ad07ba185404280d50b2a14ba06ad21f155a1a62069c007010e019c2f38081015e034a042c007010e019c2f38081015e0214069c4a3019f036c2ab80d2810b02bc06a808106de019c34480cf0bce021c00380df0dd20a3411882170109037e06a80af01020dbc06e869881ab020405786270e6e0d8406e869c81a703540698289046103760da80f8819f02bc03385e70c4e067488e83610e6d02c654b8752815f019c06785510c4e155431280af0dca001c2ab81b301620e244c540b180ce033c2a880af000e155c077808703ee4562057c0dd010202c4057836f01fa0cf406f40fd80ce033c003855701f7154407940dd8102019c06785e7000e185404385570aa20e4406c823105f203ca057c081016202bc34e40cf810202bc03385e7010e040406d40858016018c0d080dd02c502060338081022202142ab85e7010717d429b408180ce179c043862703660204041833b01f601342aa80fd0db2036c36a873106de4474067806281f70214003806b010603de31287b91add020e040808500ce179c04386270c4a020c1a180f701f6442c08786eb0ea603fc54b80da821f15542fa879081f702040418343010a019c2f3808708fe03ec3a980ff009a357207fc6250d6a195a07dc06701ee179c041847f0aa2021436b896d05ce12848d840f78102020c1a1925281070204042800700d6019c2f380870c4e18940da81b303ee461c2a880db01061b9c02680f70e6244740678219112103de1b080e28107019c2f380870aa2036c0fb8627000e1894041872f0e6a0dbc07140838aa203ea040c08500ce179c0438627000e) (ReplayFast.packedGroup 6 0x1e1c5be406b87ee329a030c22d086617dc028c0190ffe1fdc3d088350fc2023c286805103850026068800906da097c39585df0e3e09f4031869303d616c408b8061023e04740cd806b236101863118060822f165425f818f023d0346004862306da097c395871f04fa018c0f580d100c2045a068c1eb0d261c7c06880090c460db412f872b0bbe09f4031812f00c2047c32691b081a30024347825f0d2607ac2ca84c90a4a30040c781ab022e04ac326815101a212c20a8c1b500f2014c316845480c306d4486815902a21f4c1a2910f0485002612f85df03d606d431582ab074a066c48681510b0a018435e800880c3097c0f585df055606d431583a5033624340a8813b0e561c7c030893701122852030c27d06da018c38f81eb0bbe0aac0da862b074a097c34783a325561a4c03081770331066e08b91cb023d066607a817102da16620bbc3a5074616c43098599023e04ec0a8817713fe02244994061874a0e8c4eb806113be27940cc85b10c26166408f813b02a20224497419993ca0c6c4ec85a70e8222fc3778ccd132e0cfc07a4061891a122c2478c2d00c22aea08ec5510239065e00a802b0f11063e2f6825f2325062614188f8830f08bc0e041858066056a0bdc29b003e03d20adc4d70a2e46ba055c4d724ad01be161926880d300140378069015609fc26e415780ee0b620a1c0770b2e059209fc6c90d8e0ca43a1413d90f60ea41e640df827e2f0406f8bb9177e2dcc00e843318ea30dc0a18835109a04f41d7814f879610520a1c7e90ffe1aa209fc0df17722dcc5df8143007a30dc21988ab027d050e09e813f8ffe1fa45df85ff03be17da09ecbbf171e2dca088c433165617fa06fc111029e189409e8bc101be2b0c63940df977e08b406f8b72827b04440a78143177e2dcc00e822d027e055c5d1813d177a2ea4188815b18e600dc61b84d317422fd4267801f025603cc14d816f972a1fea0adc111029e188c03a9280827b00cc01d813c82af04440a78623029701dc940413f977e08b4088814f16e6007431280030ef61f8484785ff03e607b4125821d17520c445d1801f1079044609f8bbf16e60074849814b18e604fc5df8b73003a1de43bd87ed211e04445e081f904a607140f490cf05222ea2088c13f02222efa0a5c13f177e2dcc00e925d186e19145e0814580061f840884143829631cc92e8c370286052c639807502ae05140a741578c464a020a5c8110fd62efc5b9801d0c4a024c0a5802b006600d40a78bbd17822ea4507829b003e04ac41e912d071617fc0f98b98829f18bc3168e7c82972efc8fa8b72828b2efc5b9801d027e1e120a1c645178104fe0158031027b31cc92e8c3682671dec3c28849026320dc663412986624412093c2f903b902fe03980be824b18d4376868b099e1db208dc8c502fa04663168772822b08140f6411186f6311c2ff410f8c6617ea081c47901b503fe1fc8ca681fb03fc01c80fc81ff03fc742802f1be503fe01a803301fd04060158a2c81ff00ac70540fd806600b46fb40fb858a3a0a07bd04f03fe412a074ccd91931038e321902881c3190c7e340dd846e33c206ace6316d23982069c03322a5033e2158b0e819b0a148ca40cb8afa036a05ac00707424512057c22d1d4d028e01384f11645028601189dc8137325417e409789ee43ba04ac3f51439017e303805e81130cbc05040678c5e019a043c499012d021600e83b081070bcc48140818ab21b2a035c3fb05ad019e10587150cb1019631586cd0d05018625680652311014e1cf8d32809b007411787e90ffe427c0e38221043e0b9413482a1054a0d2c410404b8c823ffa005c2371b41001e003804d00ce002c2aa85530c4a1a4432b400780c2019c0058625010a181404a8553000e185422c808700d6012c22d89bc8097019c005855100d627042d2855313760ea42ab89050aaa271c17780610d7a1894103804b0082014c05a897a80d70134030862700ce002c2aa86250aa21b943a580810aae020c37580850c0a02542a980070c2a116429d86bd010e022417c80b5008201ac144865700c61a341a3845b0146026c1ae80af133e25845198a37140e099c4218769019902be0578a2314ce032c52340af8eca02bc4af899d143e28144218267019b0bbc18f9128815f02bc4b9896701970bbc55140af8eca176442188971196290c89a82ef0e21028e04188fd1222245c58089210b46244a04dc09b02521edc8e19127116202bc3888a6681370b8417789fa8113019c005855301c10136033800b00c218142aa86250c4e154437586e50e9601342a980070c2a021c32b865d0f720a2c031875f0d3a0984067404d8aa6001c2ab855500d603da005c04d0d620134005809300ce021c06d80ff0dc606d4066404d80ce021c07e8085009a181c00580930d2a1d7c09e8089094a06d4040809b144e019c5f8920101d2018404380a2811302240b7404d8112019c04381450bc6036c31288928017022403380870c4a002c0a285e30775002e030808100ce021c0da800b009a032c25380db1616179407f810f0dc60fcc542835f24ee0a0406a8262819701340448067010e189407c80db094a196a026c0890102019c04386250016032c06a804d01f2040432d404d8016020406580bf04c2021c06a815b00ce12bc34780db0b8a176c07f81310632))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc0f440d3858a034a0d6c1ad038a085c10280650336085469a8d391f023e740268f9e842b081410b81ad042a19047bb421580ca066c35d82910c820852148c6411f0d085e0d68207038b085c7cc41ad840a035403281dd01ae3dec51d8f971ede0a847cc81f51c4606b477e917d238d06b63558be9007e18b48e98a0d0e36018c138874f03e61a0c0e2842b1655035e5f880d709da06b2147cf8118ce3e72102c2051ea10a363208f56832f0e940cb420580ca08147ab428b805e308a143c22d030d01762049102800f001c02e4053800e014a142c00711ad02f600380bc82ab001c0aa4283800e1e62140c007075509fe003916284f7001c41e4279800e49ba13bc007237d09d60038e8684e7001c4aa426f800e15da133c007221d099600385fc84a3001c87d424d800e45ba007c007001d0926003862a848b133c26b82fd1ea90136218804d106a2134273850d1a86105c26c84db091617242bc4215803a349c6918f8916420132103c0070c5e29620fec22f030d069e01b81a681ab081c06a80651ece07f47b3839f048a241c7b386ab0429091e002861e848b07dc10a42078c8603544e482068483009c5918569009e13d45294239800e17ca118c00706ad08ae0008f9a8453013c66e8568844f001c210422383e608940278c65023108763208f4c843319147c242178c823e1210ac0011ec508261f181be840f19147c541bd87c606f2102c19b03f5035606a82051f1619147b3420581aa190c0fec6411eb906fe0f9910281df00047b840d583ba03540778f571ece3e047cf84d7003a3dd40f78bf503c247d2077c0ef00ca077406a81bf1e92190c7ac8f6500fb1ed40f781f300f9035603280d51eae3d9c7c08f99003a1aec0cd81b11f3a3bfc01c813281ab019406a81bf800206fa0fdc0011ea506fe3218f6281ab066c06a41bb80023df2085c4cf021501960df8f9300ca06ea0fbc007228901964e480651ef101f61f1804e80cb3d3c7c9806503ee3e443208f830c16007403e8ae5170107de7c981bb03bb001c93640659f263d3c7c781dd00ca38840dd860b03eb0834200804e80cb01f47c884d700ca3e3c7c9801d01563e0c5dd86ab15ca1fa444f909f044a0464342842b0e7233ec37b86c683df135c00e82a1164e26320eecf8f03ba3e4a032cf8f1f26182c0f9806503d107ae0278d6104e107a602782711ac207ba032c1f3003a07a4710860b19923a5c0278065080200dc7c141e983e600743058cc91d2e00ac032c007009e0f8c13886ab0c6a19047c183a110ca01920eec60b216e06ea0cac195016d02b60108213240e3cb430c80ad243d072e2de845281570f9c05541c187ce021203ec07d03823e0a03ec07d1ed90726014861e80fb01f47a781bf8b123d7c051c025020901f67c6807d037e3de41fb80a2837f03647c986431ebe18bc5d98c1b054206fc710407d9f1a001c03e86bb02a907063208f92837f005c2958efb005a455a0ded0c5083619720ddc6411f0506d600d8b968367094c01a837a83573a6c2308f928353000c848829b1589050621c8235188200643f4861d0f4221340488141082d065e0da8196834f118459c41998e721a0a081c4690205032e27480cb01b6066426640d9800e296202dc2890952016c06c41a58046135204ac0230129068e11a822d1fb506760ce84e915ce15341df419f800e298a0cec4471515066e003841e8333176c2f18422832f1ae405e405da2de01cc3ef80b904fe01720c7c84f106e10541e483ae8263213c0984187802a27d20bfc6431cc905de3218ed682e311040b841738c863bb20b8cb37075d0566321903e8197161c06541538c864172097c01b17560eba004c4730012108c2c6858307ba31842a984ca822f00640098e2e81df190c7ad40d58c863d82040c01d002e38d2004c0d50dbe0024239865f14ee31840408b17132a257206ac6df08560024239865f000e29dc92e83a307ba217c2968527031e091c04081c9089616fc2de80ef14c6044c06a87330d3a05fc0b940d581de0bec1ee87ef10be044c09083e322e21d7c09787350c420354159811702a329b403140d58a020a6c0a880d51c5e3f0c750823518fd03560bb81f101aa3b5475f8ed316d23a4a06ac0d510563d6c9338e1c81ab054c06a8e4c82a700ac00a8197000607e43ce8aed1ff505460a88159003605c40a9818703e607bc7818035005638aa0c3c01b030e1ffc0cb8c111c6d065e0159174830f2b943c0802b1c71054e12581f102a505c604e8e9f0da23a320a9c2531f5a38ac26b8d6682a3006c0a8824b03e2056475382531f5104be3af8496801329dc239818706fe0e2c1c4812f01e603d43788335068605c400483dd048e12940a98732831f0f7442f852d0c9d002623986f124ba108c2c683dd18c2036c25583fd0d321a5487b8adf04c61ca400481ee81030f741da8080830f29dc097818681030f748b284a5048e02042db85290bca116c54284fe825f11cc1f8812f17e229ec2db845a830f11cc32f80f522b2493c2df842282ef092c39a87330c421a3c32c81f302ee398482f8ed31efa065c8124177845e2bbc0c3415182a20566116918c82a33f6c75389d11c6904be239862d03721aac097866d0e3a1a0c222844b0cd60f72097c47301f2177c1f0411da3ba1fda08bd15505460912068c22d0fd6) (ReplayFast.packedGroup 6 0x7d6321907a80bb00d48168781101e082c83689710f6242541458f3503e60174734417b815e02540bd81f503560fdc67b41f582f622a2067c4cf019d05ee0578095037e05ea0e8c4b7113506fe1cf819f01dd06ce7288e750df239da0bdc17b006a000c3cb9275101e1524267830905fa0a8c0d986f905420a2c73741b3806a393c0fc80c304820f8c02b417ba4ea203c09d906920561be48579067060e026e35b809a82ef10e43e640af815e06cc0bb40af815e05ec0df81b302e506fe21980950aea1f340178035027601e413c8aaf1bf105ee057809502f63b8c93a880f037e41dc81a80b520f22ad4161907a837f00d4001879d24ea1fa411b800b08822e5c918808f1ce20f8c0f98b8a82f702540bd80350357190c774417b815e02543c080030efe1fa43ce90972176074c5928ee7016a3b9411b800b173a2e7c8488dff099e059c0bd41478f0a06aa057c095015e00d476c8edb086615d48588edf1d82363426782fd051902be04a8785109e051c0578dd120c502be3c2884f1ba21dfc85d87810fd240ac0758f33097602bc26784d720ca0bf48334147812a1e144278781101e051c76d9063086615cc2b6888b1e060f8c2a2902d03a241b44b887b11846425479a81bf1cd107462678dbf1b861af417e84df20d644bc22f88b2828f159c3bf90bb0006425c3c0880f0fd215d42b8856b1b7636dc81580eb1e6602bc83281d120ce135c61286f90a06051c65841d185fa48fc26783071962021425c90af028f124429f8792815f002c9188b970412399a04ac645012a0afa053c6451f95025605381470129029e04a8a7f012a07d4053925d0431025605382c70cbe2e342cb81d103662bec16385970cbe2e340e881b3014e0a4c7688447093a01dc23880db012a02ba163c0a703ea0a4c1638645059d0b1e7b78645056a0b6a149c645014e0b445c685970cbe0744163865f0b2e117403b801d05250b460fa8645003a074c0048e94858f002476d40a78c8a029c15f429384a600d48688c6b05ad029e1688645058e029c92e829285a3051c05342ab8746067a053c645014e0aac16382cf00322e3422480770746002417b81e903a6061c6fe42ab814e0b445c6844900120bdc00c82aa85a30b1c16842938c863e2a053c2c7014e0b6c5c68077074608b4004842b1d9a31fc1378e5a814f029c163829300ee0b3e1d1800905aa0a841674293874609bc149822d030e00741d18dfd19a204340cf8e6c85af00d412987a6859f067c7c440a7859e0b1c053807703663a42053c2c705ae197c22e82931c9e3b0401781f90186094c2ff87a9014d0b5e1498f6a859f0b1c16b82ce85b700247bb42d780ee0b4216ace95006a2e9a168c0091ed50b3e1d1826e858f191416342cd80363f0a164c01b1f8d0b1e0fa82bf8c860afa160d2750622356a15fc0091fa10af63209028856b164435d90e085530e8c22482b0853f179486a41f58c8a07d2057c0af030e3802147c02f006a37ea0fac009003207d210ac807038d07d61d1819f042a07d417b82a9056a0ae40c382bd053e0a0414742bda03e0a0472742b980ea135c59742b5a0ea40c483882c320810aa61d1819f05520aac14682a114f90aae5ba8ec085530aa481841f58746099c0fa80750d5611ec91b41f58746067c10a82b1085611240fa8ecd209e01bc80f41f5a39e0aa426b82ab03e90ac6355862d055f242413942ab9022334437c8ee0855341d40378ede854f190c82742a38c8641d214fccf520950a3e67a8e6a851b33d476e422b805e0b3206ec2a101b9085610a8009043b190c83742158746067c0cd800914fe085476f8edd16d23b0210ac2f700322dd2105c4fd05f907ee27982fc83eb20dc65841e98046003a0adc7e90ffe03a2077c6ab120d035607780d500ca07a40ad8f571f163dd40fa8f9d045e08e47cf82a100da38a400a8031212107d61cf81f71f3e0a840fa8031174d056e10a821d073e07dc31b806d03f6082c150822b02b6190477c82c522a600b470f422b802a190470f415ba3a6190412e803f0d56018c115874f0ace056a105c6411f1107ee3208f6a83eb01b471441e9939203ba0d6c22d2339063e218818e8357213c6e840ef835a03bc0f481ab0c823e020d5c0d500ca06ac3208f9d003a10c45a58e29041a2e046648b711d3506ae320801d00ca06ac0fa8e29041a33240278e9b07c600dc43d41f580620f9c43d41e9851a03be0d681fb01de3ddc7c580d500ca00047c380650d563dac316801d007e07d42b3822b0416019c0f4422b97d23dac031874f0d0a089469b8c870c020aec50c8f8883eb00740ad87390e8e3e2426b82a10f05056e34186850856089458e40ef81aa0194077815a837700ac68c415b82b63e02080c2a10201056e0dd90b71efe3da4150815b1a5e3a4a0adc1f51c3a040600a810081df06b406a83a100ca056c14780ef151a067c115415b81aa42dc0ad8f9f151a3dd20adc0d5216e18b400e8065053e2a3469781f50d5600fc7488e1b17d200ac0ad8ef723a62834031871b0e9e15a4138868507c607cc1128b40853f0e8485b801d1a5e07d474c8e27158e00ac3ff8885052310ac122c11918ba09ca0fdc1ad1e963d347ab806503f6035400d824517ea1e1469781f51d1a00ac70b4217807604ca10ac001052108165908b80835711748e881aa838b)) (q (ReplayFast.packedGroup 6 0x2bca02dc07508f6097c56480bb00b607b2174c63904661a1a0afc16507da057a056c0ad1d590b9e7e880011f990b8e03b810d0f850b7e2cb807724960bda15fc0811fa5073e01581ce850f1904756421580ea003a073c3a501cd07f63208fc683df004c71d41cf80260c9a081cbad0026432a065c4490c6e1aec6a58c0101960014303819c81a701d40818428817318ec35c804280fb19047ef40498f0a0122030c42b0edd0126430884f07ee073c8d0850108ba12e420a84cf08560ef2022c9c9023a02e4208800b01a60afc03e804900c20b7c11684330089018603e80810742067c2408ca707c61ed4000806121d640620c8c4d7218101260c8807d01020e8475e80011d7207dc75d81ef05421ed402481fc832301f4219819080fb0204208800b0742392c0008e4703ee01f205cc0d31ffe2fc4208800b1c7e0e840cf80011ffa3fec31681110152054c92680d51d62120405c407d9c96392403e8e4681a731d406941f58ffe0a420c8c01d0989034e069819103bf08b40ef41918102104461c80d5039607d40c88015045e00040ad8c590f42466c4598439221a3cc422e80c1140507d652a90b71da9072e00a811980560512069c41100160e84732811903fe39845f8819f0c5a1aac6978e6321a637ec15080d31c1e283406d874d0d0a08940ef41918742067c82f8d2f1daa054e015822d06f631fc125821482331044005811682231aac0e581188103035c0408d571392035c0408fa901ae02047e084330822002c71a8013110a00ac7538d2f01ae02047e08411001638d47ed8431110a00ac7a18ea6810327240a98081050e005406b8ff9086608b40888045910a0124022916a8103104400580d71c8a397c040819082a727240fa8c7501ae08b40ef815283eb07d400a80d705c6319c0ad87a115823d0c76842e381ae31d482c41f58822002c06b8c751392397a044c22d003203445c0844111121e8433980890121074e00c81d282170b1428b80330efe042c8d741df8032075e6488a1883670adc0eb4191886632242fb81df0221051e00d81468017002c058c3a1003e093400f80d7103e100490381b30bc635ac30a80b08017002c01080d4826f08b411040dd80662f6c3e48003109e1ffc3ce82928133026404740b980e6035c501885f0172064429a40b18aae183409b400b8c8e002c058903b231e354a058c00b0162037432180211fb10376058800b231e0b8a058c1f501ba007418880b103ce079453240dd801607d406e8d4f1d9d07d60fa82e705d200741c742e9801607748c7900e85cf002c8c78ff685c700847d341f581ae002c8c7900b01ae07d2005c64700150b8600d8dee82a742dc82d400b9a9e008400540fb81ae054c7fc400ba4b2035c005918f0a65002e20080fb141a035c1d0800b231e067c80b82290002404a07dc0d708ea207c280920708ba4964170813b0a66002c00e8f17202e166c07d8fec85c333cc7fc811d1f810b7e7d7901102223ffa16dc01b05b50b7600d878a85af0b5c71d42db886642746e842d798ce39fa0e5c1cb0d090b5600d80191f7d0b0e00d82c285a3006c0098e3e859f0b3c00e80171c590b3e7d880151c990afe41f82be858f004c70542c380263932160c6430026006c73242bf87d23e8a156c0191f45075e85981d724e2076209cc2ad027109663218fba822b018c12c8114854729c40ec4293916610e4608809f221902b60008ea880430e8401080ad001d056e117815a833b138c0ce40cb89c6032a120c495048105c600d817084fb006c68e41178036045a093c27d024d0a3600d8ac4851708b40fc42838b0213aa13cc01f0499039e2ca80e72215001e53c800684e715d41888649115a2f245c8417380e605ca073c24d01ce0a0a11bc22d08664642111cbd301b108663208e58800f062c0034215885609ca07cc0f90a5d06a621981a88413467c0b141fd8f0a20dc84882232129078e8258001209d02c618887810162203c0f141f98542085208ec019023907a6263906e83c325b4779411d823a074e3c087e906f6077c2ff411d83ca078408e85f683a347d45fa41bf8fd220d485e8cb1010a12e425d85c70b3e14fc2488826836709e4903840115720bac88141b180061e743c28889087208dc339909101220a8404441218536048462141ab800240ca0bfc41521320eca0b9c39f03d1002e322800b02fe05cc00a802f0462066c0d587850c863b5c00a86bb02623bc20d5c09502fe06aa0b9c01902fe002c04a81731bfa076c6ff86bb0462066c0d88dfb1c0603f4099417f836605cc005801d002a1aec541817e83670b04005819b006a1dec8478ca90c86410a0c3c19f20cd05ce04a800b027605ca0bdc433155105de133902e82e70e9403c826e819f0dc406783088017006400540dd80de415a005c645001502be320903a80bb15d45e740238a92133c1e1842b0f99002e057805d0016074c76d8eeb03fa191c700400b80ba02bc04a80dd0046025432383f7001600bc67b8dfe80473b6476e8439046e05dc0c3803914de37f4744884500461e743f0808f246203040f9916681bb0174057809501ba00d4005c77f21761e0440787e90c8e0e7c0cf81d10366002c86e40dd80ba02bc04a80350f02203c11c80dd02ee40bc83986f920e10376832902b01ba419a02ec17b02e605ec05781bf00b9) (q (ReplayFast.packedGroup 6 0x2165c682df02ed01a65fb8085015a0434080820d15d2375415d836502120b646ec8069026a044c1694109943241b2080c1690212066c0804109845a042408a818f005604a61509090822b39a40ab8e1e821b0214056810d0746069403b82b520da02a47c2410d810a02b43188275020325c46af8e68810b2fdc04240ed81861cb2042c0ad02022ba415d8085143203b2042cae9057601b450c808481db3e24075c07702190216188813b209a372c00e80eb045a057c79b87a1106a42f4165825d20ea0454086800518de0a6c14e812b0cfe03cc07684cf02ce0cd425c84bb010a022c575850f0ad60c2a086c3a325010406056815d02520434080818e821b387c03b810c831f39b47c48061171905de2158c7e82530c440948ac702bf1fa44078c570bfd057600c82a9045a04240eb8f8912fa057a084c311021207e483841418d560aba094c019051639b2086c1691cda043472d410996d22d747368ac70ffd02fe2248b8c815b02fc00481091d4a04a40ae90b7015904a611c8ea501de02b2084c3a10212067c0228140821308e402281df1dcd02fe06b89c90012002c0948081017e0afc7388109005605dc85b921120ed05de06b8081001639c40bb82be82532724004800b0252063c85b81a303da00ac08b915d00061e143ff879d109e43341498fc283db068c0158fbf1faa006c001879d08822bb20d1ce2f1c6638dc00082d6831f0024005818f022e00ac3c087850346000c427879d0ffe4334149803f17e23f0c5a481110d56089411f83410fea17c20d1cfbf21923f5a0c7c00b1c5e38cc0c88e388253272400481dd0016045c08c8045025105ee26b90f282c7165c5c6807722d2058a0bbc10120f105a600e80151cb5057e7368bd920e1057675080d71d4e0644755414181ae3b9c7678a8d1dc504a606b8e5d1ce22a3473a412597ee3b7a091c01f02560b2c1c980ec818b10cc146405b802233240f9825f01ae03140918fb30d76016c1d28129203e04940bb412984620042091c01100b6031491486bb04be33240f982510c8240a4092819b2085031612f8dd5002203646f382bb018a016c20880d703da035417a82e70cc6043a062c25f1baa004406c8cc903e6379c15d805b082207b406a812902460314150904101bd04a600880d90c62045a091c6170c821e040188e3a8237062c0ae405b80b6004406b8123199207cc6f382bb0252046c1508019018904a600880d70252016c18990668253081c0084123815e40aa08dc05b0022035c33e8fc880233d0c00840bfa0a2020481140b3845e19ca03fc2fd20610046008807f05e240b203fc05b0022046c83180bf199207cc6f382bb20de02cc0ff904920d6007403f89710189046e05f8cc903e6379c15d801100b6046c091807f003a2a843209086824b00741178c6d08622b3c43c4123824608bc32090848247007466481f30c3a0c440f880d48237048c17980b39bce0aec12f80b301aa0c4430b8ad1109a089408d81a28247379c15d90510472286483c40bf802201f47e5404d96d2013205bc0d10866452a055c01d01a205ea041c07300a5004602d80110106097c05f807f015640ac81880b7203e057c06a8bb510b621245488924816f40ac12f80b3016e0352055c07f0246097c055815f01aa23146ea845d059e33cc1ea8b3a8157408481d903901560492091c0b301aa097c05780b78c6e225446286ab050a11743428019124a089462c40b382e607b203fc25f024633246f386b7017a01fc0068169016e0a2405981ae817f00449148fb28107004402d8129010640bc0ff9032810704a418c8083199207cc0c78cc903e6097c0a080d502e602fa0c7c1ff045e40a484f801d0fd6063a18ccfb903fe3eea094ccc91f6a40ac00c81450062083472841259baa394204dc78102b5020e32090428023016c00883190636035412f8de70576020c54888ac810733246f382bb01aa3f241888299101e20d40418a1920cd020e11c86b701361d1c82381290106049218ec57505fa133c58784bb0856216c6e28b0886370c640afcde704be048c664807302d2057a18cc01100b607c406a8de705760c6c17a831886373f248209064863315d47e6831124790c3603181a10609004602d8011061a0bbc06a430d80e60c3412f8de7199205a4091815f816e0a240af80b3912a1aac3168dd50e3e1a1421b86828023004402d80b301aa379c15d825f06220a6440782731baa29ca03fc09b0c6a1d1c041807e81670c34008805b02d2097c09180731bce332405b828902be16140d0815d03e60aec059817324fa0b5493f80c516120a84189c64121010c36008805b03e2035417781f101aa379c15d90410c8241fa181c94305f30f4459d4273802a0be2084c01d002a3972008c05b021200420b4c25f060504266f382bb04be23146ea845d017e0354456867c8023016c12f8dd51bce0aec05f80d506220a644078011156238cc0b4810880230c4414c880f002200143c08273006238ca182c16d02c5034e2c680d2821b0a8454a810c8607062c89c42ff899e070217dc44116950be6018878085eb0c4414c880b211e0c4409b42f38c82417215fc2bf1f6d0bc6320903e8167097c05941f1976207b612f80bf817e062c05940bf83e22bc41b380b380e602fc05b80b303d90bbe53a861680b7016c92f42eb845a) (ReplayFast.packedGroup 6 0x545fb8a9c80ab022c1038015011601540578461006e1af43c28b71229a428c41b842b0ace02cc11c815b1cf237946f0905907ce10b40e08723034d02be01b8461229a10ac8518567015e02ce91f8b09060e2a02057c037047211848a68785027a19045b8815b20c1015600a808b00ba02b402a80370f0a20dc05782fd099e02cc82881c11ce102ce31a86b701d902be41b8bf720a241dc50d8e7080ab2dc440780370f0a20dc43086b700aa18d43a382fd099e12ec8fc8567247e2a14183829705361b9c2ad80af20ae070473b40af80ee259421a405596e21ffc3f480370f0a20dc05780e920a6015473940af8d6e222435e8597171a10ac07680df045e02cc55b8c50815b08e4045c015016e077c045409b8c6e0502045c6411de5017600c810100ba00540568e9080bb040402e80619536005202ec05d040e005402e810100c208e40458113015d022e0878e5080c32fdc02ec101002a2a6c0458101002a01740308b630136030c2308837109e20ec068841902410346230884f1a860af2061c09b16e21ffc3f48b63111220dc01b8d91207240845a581c1024a088a04dcb63109e394472684611a86066c72a406182020174045801516c6218441b810d022640e481a80d120410176118808b0202005410c809b00ba0e7c31880610281017681b805d2079022e08080150116030c6fc82b51d7e00c43c288370215030e0458101002a04540618119043104860cd902482332d8c41b811880ab0f9c02a411983364094085c2ff1801030e04d80148117040400a8115011637e47648ec5227e3afc018810a8117040408a80150232408c72983e7006e2d8c41b80558382133c001879d0f2e030c1168ba70116048402a4125845e2c6c64c843b03860b9415286c5049e0954874411996c620dc08c864120520344822412387ce042a04dc037013503a611780e88233395c56d8e4c822b040400a81db022a338c66f8df91d9200c413987e90ffe04641548ec6823308bc58d8221043e070c17282a5061e09a440241158202072c10c80148227118401b82bd07ce21ec178410f80ba394a086ce511cae394c5da8e4c8217192c28141018032005405b81010213190474d4101816e040400a41038c823bb2080ccb700620292076c3a30491034626b81c0816f0054056c037028902ae5b88616814b1904703408d97e20442044c5670056000c3ce87790f4a030c0e780a5082605d4046816702c101fe1258abe80d322cc3d18ac080cf092c02bc45d039d014e01580ec809b01dc0294015809a00547d98e9f00ae00240058e2d00560b3c7da8fb1086622147da4057802a01344e48fb2802b013400a8ec100ae407c00e80692056019c81686bb033608148174067802a01347608057203e01a4815807f205e019c055407f80d206ac815406980fe40b40cd902f1802133c034407f97ee40c426b8069205e02647278ac70fd207142ff4069888232c4068883680cf133c26b807e80af013400a806d1c9e072c760401583ba013402b84110016019c7648df9002a272475f8c671d8e035c76284d707422b940fa885880cf015c02689c90822002c16781190822002c63a8e4c80af035c0268057001240d202bc04d00123b0c004800b1ca200ac02b9037002a40e481d8bd30d562fc44e490d32042135c0c28f23141a474c38d80db04e215a43a681f307c6053434240578012015c4e4902080af002c7288015242101360568069009a015c03382071f95019e7e482e7063a3d3401fc2fd099e18d4355803f00ce46940d7842b0ace43d202bc0ad009a015c7e5819b0111015e056804d1d46022402b8fbd0c5a1aac7e784d71fa20264718801b005645748d7888b113e1bdc21581990d8d026610681eb15d1015e7e88ea300da38c401580c30026000c3cb80270482042c1f184051e0a015c8e981f321d9022602680ad00d202161738fc8809b01a4056804d010a1adc76c80891dba0bf411384cf01563b32044c0011dc10216056804d03be3b7a026c085011201a405680b7009a066c0ef8098809b0064121845503be013435d80d9040e037c102904c809b08b4824804d086626840cf40b7a0c60e940ef81868133412483682fd099e02aa026cdc31b7e4124836804d20d5022603480ad010a040c317822d0d6e1af400c8c8f0536022417e8747099e1b9c38a8145190e00ac15d8ad1060e48fc39885670ebe1aac25d82d31596218409180d11cb502261168019020204ec084810d011237540a2824b0bee078c3ff8433016e1e8404c410d805631fc0d884332095022673580891cb50426823808920c9040e00c822d0206323c14d82a1209a10cc63f8e6d1baa007c125828d0fee17da081cdb71b76411c83382a109ae07e43fd8311037d021611c80848203035418882ea810b01a4056839f003208b403681d720ce41d4736800102a641c2034c0ad00d23a8c09282a1003208b40e387e90f4207e418383111d2a165c5c6807708560822034c0ad00d22fdc0428fbd02023f2c0ab82751e9a0c440cd810f05ee11045a88c7f1c6104060428fbd1f9e0e8c0808e3116a6052c7a6410189ae006c6a28d4900561e043c28b9d1116203c44f8861106e0b8c21f843d184a12ec2818f4d0b8e0fac1888fd110fa0a6437d88c1027d02160368e31020202147a6410180560c4408182a91f99)))) (q (q (ReplayFast.packedGroup 6 0x18435580d30d2a2254235824b22020442030c2c10c863cc476b80dd20c1003e0318411001a0e84012800f00f2015c31980ad141a01bc0fb82670e36141c35580610ad2034c34a823307b222541b2818d023d01be02b800d00c602bc3218ed71cca037c8304063801a015c031806f0012006c01083a1004a003c04b8073021e000c3bf909721762c9486e81f72149025e00d807900ca0264739822b20fd01be02b8025001a018c1d0800f0c860024220801b004201bc039810f1116135c618908080df110400d83a100f222e40cf850119f64202031c6430012415a02cc01b051a000a006c0ad0c66016435b818122660adc109806300de1d1c17e8233236a13dc27d8a610ca207dc8d2800d086e251c05d406f80c6016432280970c8644cc155821320d241cc737802f002e1c14267806e812f015c02c82ab0c8a03dc823406f856e1adc0128633012e067c00691330426060405681cd0dd603d4079874b0312033487b82610329018e02b80592266084c0c082250c8a0a9c3218ee11cde005c5ba40598c66015c037809900b20e8c03a8ac908f61efc1248583246e1ac422d40598c8a087402b864500de0a9c3218099015a18cc012906920ea41cc93984d7018e3e2c2b380730206117405b826104b601640314103886218cc6a18c8d108a005c84b8e6f075a084c0de40b78d321a74359875f0619018e182806280df19140568633004a076c05b83a30492042435580d30372225422e824b00b204041b5814302063e1476d806f20dd040e02b8121020e190c7708f390206073c73741219d9a413c0378f7682131914090821c816f191410e80ad004a015c0ed8121016e040457b8a29021104863228057054e190c83a8ee120e6135c13e41098e3609c42b48213093e103a081c37304261e6a080c633046629b41314099815a18cc01280990ebe08cc0ea81d9041e29c2069c75f0e3a08cc34240b78d56225408688c50ebe121424e82e88133026444a4059815a18cc012835f016e049c02c81d4813302b4319802504c2096c11982a280af009c02b811d0c3e03aa038c035005e381a02bc9c900e2046403880ab004e040c04c8acd0c8a190c7708e6f0eba094c02b81b880e31914084809b0c06034c038864302023b84737823524cd042609080a10c8a024c31f8643020204240f48e6f087208d4009802f00061dec8a68883211e21243388c11082e15bc233412180e21914321810102123b8406f8e6e81a7181406941198156009c08180990eba120c0dc41178d6e18fc27e849522660adc610411584660542089c03d007248ea087c035005e37fa086c8c50bd22252085c10301310426322921a81bf094c06f4099804e0262081c44d08060bb204dc09b06b22f9c20184c28203190c32290728143084c20480a081db009c1cf821481d7076c32180771fa101c61b883731b6601c2074c63f182d037e00989d480a7004c02940db81ae0afa068c01b055902de0568396808b06dc02240b380223ea202dc05b002902be208800a815b084409c40118022005204ec01b035101f603e801510d23a7203ec07d013a0054299409d813a005405680af03ba3e92057c0ad002a02747d280af015a027400a8fa51f5a02cc7d184d721823e8a059c0ad013a00544e48fa4815f00247d340ab8c6e02aa056c09d18be0e840cf809d18be025405689c91f7e3f5c16a8035187d02b604a800b139200d408b80e1015a190c7f240ad88662d52055c44f09f21dda04ec01500ed026e0138443088e0266261887701b5022e7d780011f5501f600a80d700ee317c7d240778c8a301a030c0090221013678480d71e0900fe26b801d03a1005600a803f24520054026803f050d01360268015007e01dc0cd8061011601f416a82cd00020b2203ec19b0d7600dc33e81330c823f8a030c015007e01dc06c804d006e055c030801b02ae03645b886410c2e346a030cb491e9608d41888061178901de03b8015007e01f203bc04d00ee005401f8641059101de0458015007e013403b80a50cf9022e00a803f009a07f203bc1fd00ee006c0458f51171a10ac5a580eb1c69022e1d1803716e21e14407883706220a6415d8ae91c6a2d2c2158a1b05623f6a03bcbf70746022c03b8387006e19043d68fe48117006c5fb808b15b63d52045cbf7006e2dc4407808b15d20aec40b408b8c8238ec0918fe480c32d4408b40558622052445d8296809b01b40268015007e19040f7404d802a00dc026877b109200fc2308641082a10ac030805515a638ea030c39f0135015601f8fe2809b005401f867d002a00fc0558641009a3d5a01fc019016e018401f86bb074a099c00a80b7007e026404e8c87057631e432081e0807f02b402a808b016e00540758103015e1904774803f1de231b41e99210815f190456d8ef2815b02dc00a8a9b013302dc02a801516a60422045c0b70116015400a8ebf015a3b440758ecf14aa00fc04c40ad9d263b4457a8ed305de0c4476783a303ee0a2c76a40a588c200dc3c2813d2409022e036805480bb13a42c88dd9053e067202ac01900aa017400a8df90062051202ec01500aa072c10c4055815e0154045805d002a02b405980a5167e19040cb80310d7204cc77840b3814a190477680310f02030c01f80b2818700c41f3887b16960f448af40b382b63b4a057c0550116) (q (ReplayFast.packedGroup 6 0x213c0be82448183430471f40bb81ae013c00840ab811e027e027805a811f031480180ab1f4a18e40338ff50036038c01084d7004a0334003843319f60ecc0bf8831106e1e7c8478811011e08940ec829b052a1c0c804408f88ba023c10f80c1013e092c05d801481c71d1c35b9133056e06048da823b047a0c040c481a11959031605584c11f4902ae0338ff50156400c0ab910b000e133c11b82a103f60082055c0671fea02ac0038b8d085608b408183a323220a840fb80208157019c7fa80ab004203e405fc6350d6e133c16e82370ace0a6c91f830725560312055c0671fea0a8426b823680cf05640a980e300b608e403380ef1fd1019e0a98159023e038c02d80bf000e011411c810f1c82009c055810b02321d74086801500ce06e20acc239023a038c0a9864301de3f420a9c64501c6016c0a982390041054e071805b00d6047c071805b0d7a046400a864102a62b1c3f4803e82a7043c725411f81c6046403e40e3898201ee05580290c6e02b4085858f0296048408a819302ca091c006807b0c6e00a4056814b0156042c2c78121022a064c8bf80150ec20e7c10586050e36028405f800708c62bdc44a80e30ad21174125836507c6047c0c1815307ae20e48478849052203c20a9c1cf1c81052e18a83170229052610984628283035c44e412581ea3fa205ac0731c162b641374065845a42a41104021824640547f880b51f5a18cc012812500ca3ff40109007015e392400b8141002a45746408f650056032c18381bb011210cc10d8c7e828302d47d680250c6600848038123202a3fc409288b900e214047b29151113502d605a80070042401c0228ff0824b001c05ac0090169048e06b80b58042401a032c0211392401a02cc42b0fc50086320901c800f056400381231fed001e7f580211f4e016480782a1028240040ad8065000e3c540928d31174d01660a081dd2001008601081491fed00861d3814b201e02d48069261046a008401282b700b100860a5900f016a050480080211c8640340158015004a0adc0388097220e01920a5c02502a6050c805814120020e840108e43002e052c133415382a605660a1900a82a7403435e815902a640020acc4d7004a00840ad8e4300ca01c400a802b1739052e0ac8065139201c40a58ff6816b050405a9000828b00dc00a403f854206b2003c0d72016002c7218007002a00ac01f814482b7135c0058e43002e3fac59387ff101e056c0548fa682b700945d78c3d0c7240320acc1251c86188435b900f1fd6004c0548fa7004a45446408835164a05120a4c1410291055602f8070824b002c0924153a01e054600d8ada824740444e48122829b00940d940c9846a005c61383b310621e7c847910d0be2087c5d680c90f560d2c435414b82f600520a4c1c9200105164e48ff68287035c09241418c82404209ecc071f4904e663e9016802b00541d08138802b050475881431d6a067c75e8015027905064e48138802b00540a081911d6d050e75e80090279005600a81351d7500560518014808718fc021414181ae04e209dc13b002a04fe35d838c820f18f431c8106827b1904759413b81ae04d409cc8991d6504d6006811d00f904ae1888610824f035c7f64125a022048e320900082431d3c11e82b302da0d1206ec6bb14fe0e3400a405d81ba0172088c00d0129013e1c682030d6e09c4878804e821f0c2420485690ab608a205dc073017501ee1019179073e479403d827121e21b3c3f7410997ae0f6c0938bde81fb324c6bd8bde80d719047f9404980923c4c03580fd1e223c4c06b8f170212064478d410995b222d207ecf131e0200240228f1480933c4c024806b80123c52024c06b0c8e03f406b8f17058e0122083c5910d76035c26690e3180100ce01b80331e25040e26784d701f1040616d83cf028d03e617e900681ef012c7fa40f5823a003412c40f3823a037a062c22d026e03143fb40e38d562a5c07c40df801a03aa02ec63f00b9001e039800681972be461a8c5080bb13bc35d80cb00ba300202fc00501ae120465388b9000e017c8ad40dd800a0b62003c18b0742329c2408006812f2eb411a8441012d034e14d86d080df034c0c080e500de0cfc92740d3874a0094072827f00dd0336012827a818f10cc55340b795ee02b408088c4812f0a343fb4079906a2134031400d8c660364006406f89e62b52031c01b0866328a006c063001a0562031c00d00c601bc32183a1004a015c03c8277049a002c161800b1eea3964017878518a640ea03cc63300120e8432180211cb2005c0568079016a4794822903b0d56135c069869508ba10cc0bf40798c8630c400b8079046a410a03cd043208a3b2c81d84d704da4662038c3a1049901be00686430e49013e02787ef04e1018e006805701c5003e3218645209d0036006800f0c86018c02b905d015e39ec00b802f2199018e007800d0c86002483d400f801a003c03180af0742009402b806f049a01c431c80b50582433401786431d0249cc714407180c60034057801b219a00bc03881e503ce1922038ce2503fe38a2037c00d00c6003c02b80af0582190c03890cc80c33054640400f801e026402b8063001a0e840078025049a0184319802522a2304c44d40619efa07fc7c0400f801a018c0078057015e0a3c2088633015a0b043c087ff02aa) (ReplayFast.packedGroup 6 0x402201dc049008e08c401a8039040e00840ab803b16d2016a023c231009500f6094803980662a4c03e4033807200cc0068047022200f2023c645006500e608e8033806a066c0238fef006a0134208819b1526011c7d5822d0066039c06a8039101a0252026c0350099011e118805d00c600d454980d1012608d45d68c510ffe1fdc3d088351106012c11a8441075e443433880470781018e019831101ce00ee01a80d71eb600ec7ae4039806a066c06b90051ff600e47b1405d8096016e01a803b01c1012e01a807a809300d40cd80d7017a4012021c035028100f60cd80d7010900ee02480390076136c0218c11007a2eb2021c2350882006c3ff87f70f42220c88680910e2e19c43d5873b0e1500f6220801b007a0d2c024803b09b6191411a84410072006c886809104d60c840b587cb0fa2200c3c686ef04ae1eac576804302e100ee32282350882006c1d98c27019220c441b879f00764432024c441003608d4024812f01221e7c06540498882006c0248717110e20d454f83ae809308d4220801b0a7222fc5a5878d00920ebc0b881b5106200dc3cf83332219012629c88bf0dde1e342208b4b046a006c1f28043015644343d0888702f219c2021c23500861ffc3fb8b7111060ccc3384043846a30440438781110e1eac338403d8f3e036a01dcb63078100e632080390ffe00ec35d801b03362dc409d807914fe41fa01cc03b0072066c01e822d027e3f8a01ecb57208500ee01c803b05f61aec01c803d0ffe01e406e8e76807b2ebc72c403b8402016a01cc01b033600e4006803d01ea2f1411a822d1fc500e60cd803902860134600813b099e406c01b8b9c80731aec00d819b20363fcc0988787175d00ce01980358146016a019c049007600cc02180350072074a01ac00d01ae01f43df85931e9a038c01a40438c8a00ce01d80490066010c208804b009a01f2025c22d02ae03044068b7b004202e4068404381b200ea019c03b0066035c0218fa5074a017435d8c011fea133c5ce91e52009010e06b8019045a2f140ab8f5c8067035c01d8049074a00cc016807504de390201dc0d70076012c003806300863e92037c0032009010e35d80d70086017c7fa406381ae00ec025804900de008450c82c52011012e0248039001a00ec06b80e30f0a1e044278837101e03943d88fc900961aec03140e5801a035c08e806f1f9d038e006801b0032012a01dc64500922a4c11886411ffe00ec00380d10d76066c099901a81b3041c06c404d94fe001a024ca930092016c32291fa809312cc0248a9300b50126024800d023a0132025c0d70966012c02b8fbc80d3005400384610c82392c0018068818701f413c8e2a817b190480d40b5807600c401e80b5006501be35c83a504ce01bc072858b11de13cc14186b901ae0e9431785370aaa030c13286e480df01bc05e40338066044c00a40e181ae049205ec05b01aa038c08e86b901aa038407180d7074a001c0758fe9013240241629041017a4012075c01d0d720e9432080bd1e3a085c80d40e3817212cc07180d100963c047d08faf162a04aa071c0d701bd038605c80e301c23e8a071c0b901aa035c08e80d11e223fd47f38b150622203c4518ffe81b720c41d780cb879e1dea062c575018a032c679406980d2406a065c3d322f503161ea82f881871ae427286eb0aaa1322060cf670c8200247ae40bf8882401205dcac9002902b6219801b106a21343c0814f05c102ae00d812c806b303c07a4033806a00ca039c0730235005e00b80c280b301643b740a79aaa105a04fc013087208d43c288890ce102660248f0e812b02e40914089820a0042040c009000d01ee06b80f68053104400580d71c56020471f802901d2386403d8e4703fe392a040c3a70822002c71f80811c8e0b4404a85750112386204ac4332162023e61880208103198c60f84cf09ae008431e814c80cf035c0408fec800b017c80083a3033e3fa4010900300be400400d862d05723acc0478f5d062202a47d2885d000a3f140a480ca80bf10cc00d804f00ce211484b83b3099e03e426b805e80cf023c7ae8a6f00bf066c801404fa00a07fc804404b8166035c7d2400380ce000c027805f013e02540108151009502560018095013e0aac0444095813e000c035805f8006017c033809f1fce023c0ee8021009e00240c88006809f0264053804f0129029e0cd80a70132000c0278fec814f026402783c50006029a04cc00300b602541e28099014f02240ab8138813318b402d800301b23fb204ac003011e017c0934003801a047404a800301b618b406c80a68007047400680950006190c079800b1c75000e0018067023a00340704003802e00bc3c288610006425c08e800d01d6190c08e800d03ba2c947f2408f811e3fa2044c0070112005402f803700ce026402f80670036012a04cc785109e190407884331ffd022604c800700ce017c04480ab0042012c0688adb0c82066c80b40ab8156019c025805e815702fc17e4089980e017e0558009015602ec03380b105a20e840fb802101ae001c022862d018a017c06d8e45004a02b4038814b002a00ac2198c7f028e032c10d808880bf0e84060805f0499030626b82d1002a05ec06040c58c5a02ac05d806701620b441d08e3f1f460094056807102960054090802b22ba04543c287ff15ee))) (q (ReplayFast.packedGroup 5 0x6c03988a702ce159c053401b800e0f1404c80c7005a00660228e3c802f004c0018005001206dc00380d500ce10cc5ff40138002005c0128003000a004c00d800f000e10cc00f8019002a01c464480211fda3d840118b570c66404c112808c80430644047401f80020014007800b000e38f40148e448033000c00780070866001400d84c4802f000c0028081000202cc1d08191004207dc045400f80120012001c013001e3f9c009800f000a002400380af1c7e005c7ad801900063fea00cc0af087208d463f81550029005e009800f000a002400380fb062215d4032923d1f463fec012863900c1003e321800d002604747e34005800a037c08e80058002001432090170026003c009801901a200143208adb004201dc11682ab000e031400b80ad0202029406a8e4b0ffe159c00a801f026e027418388a7016900660098005004a003c00d81b715b6008415b863d226607cc32091cd07ce2d2c00b8053085602ec003400580263fd4002805f000d001600c8fa5004a04940098ff5019a3d7401180052009008e188823501a6025a002c0010009006609280131fea017c0038019060e0c447ae800302c5006600080131fea0494116816f0536001409b822d200a02fc04b80511679003e00780f68027015c013801300da00ac011864708121254010889d003202a401f8f5d0fd21f9400181730f4221348479005002a09ec1498006804700ac009806d00ae008c7d280ff00f900ae00980a10026015c018807d050200aa018c057002601b41168409092a0084320803105421b447b38173028a2e9a018c057002601b4035402b800201b40038041073e02cc06180cf01a9008e05080138002009c044801307e2008c02b813d0026009c13b8013013611dc3018117004e02dc07e84770eba163434e81090e65004e4e48057113a008c02b813d0066015c003802701d22c0c001804f0c82392c80d801300622ac411a8439013e1ffc8a6869f00fe087a011c01900ae008c003805704720084004802701da0054231802b04f62c0a015c7891139008e02b80231c9619044e48e408047104400c8631036e00cc0138057006e190401c8015005600d401180d50ede015c21c806e80731904208822d036e272404180d500721ff45ab8124807315d401387c5214e42ec3b184cf00aa049201bc411003206dc0198057004e0e7c01b8015139240240188303049a035201bc411003218c40db8033004e015c049802b0046035401a8069201100d601380588067015c4e48139000300cc09a83a5033e08c401c81b7006a03440108049006a00ec0038033002a00e40db80d7045e010c01e80370002) (q (ReplayFast.packedGroup 1 0x2c321800d001200bc71d4009818e3f62003c005001200140018013002e02c400d8015000e0064219876e803708b400e8009000e10cc6448137060e) (ReplayFast.packedGroup 0 0x10006028c0084003800a000c003800f023a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38009 : (runProg 6 (evenMask 217) (s38009,get4 s38009 0) p38009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h119 h123 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s38009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,Z7597,(R u1 Z3 1)⟩,⟨Z1018,Z4510,Z1018,Z1018⟩,⟨(R u116 Z1854 116),Z5477,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2471 48),Z6741,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u6 Z261 6),Z3764,(R Z7815 u123 123),(R u6 Z261 6)⟩,⟨(R u96 Z1236 96),Z4758,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2022 119),Z5837,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2780,(R Z6881 u123 123),Z2780,Z2780⟩⟩,⟨⟨Z529,Z4062,Z529,Z529⟩,⟨(R u96 Z1457 96),Z5055,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨Z3018,Z7307,Z3018,Z3018⟩⟩,⟨⟨Z740,Z4270,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5211,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2328,Z6437,Z2328,Z2328⟩,⟨Z3325,(R Z7451 u123 123),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7689 u89 89),(R u65 Z64 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4582,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1912,Z5553,Z1912,Z1912⟩,⟨(R u113 Z2508 113),Z6785,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z317,Z3852,Z317,Z317⟩,⟨Z1316,Z4784,Z1316,Z1316⟩,⟨(R u112 Z2064 112),Z5958,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7085,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z565,Z4118,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5071,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2214,Z6310,Z2214,Z2214⟩,⟨(R u125 Z3135 125),(R Z7344 u89 89),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z777,Z4336,Z777,Z777⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2351 48),(R (R Z6528 u89 89) u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3378,(R Z7490 u89 89),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3658,(R Z7724 u89 89),Z141⟩,⟨(R Z1143 u85 85),Z4650,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u6 Z1943 6),Z5677,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6809,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z353,Z3878,Z353,Z353⟩,⟨Z1374,Z4850,Z1374,Z1374⟩,⟨Z2112,Z6002,Z2112,Z2112⟩,⟨Z2959,(R Z7119 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z628,Z4170,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5127,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2248 48),Z6362,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3181 u61 61),(R Z7381 u123 123),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4394,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1762,Z5278,Z1762,Z1762⟩,⟨(R u112 Z2390 112),Z6574,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3439,Z7524,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z184,Z3706,(R Z7761 u123 123),Z184⟩,⟨(R u119 Z1194 119),Z4716,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨(R u116 Z2680 116),Z6843,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 Z500 74),Z4002,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1419 32),Z4924,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2162 u10 10),(R Z6126 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2991,(R Z7143 u123 123),Z2991,Z2991⟩⟩,⟨⟨(R Z667 u73 73),Z4218,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1601 96),Z5158,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),(R Z6407 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u125 Z3253 125),Z7416,(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨(R u51 Z946 51),Z4458,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5362,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2431 112),Z6633,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3488,Z7558,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,(R Z7603 u123 123),(R u65 Z23 65)⟩,⟨Z1023,Z4526,Z1023,Z1023⟩,⟨(R u116 Z1860 116),Z5495,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2475 112),Z6765,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u6 Z267 6),Z3817,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u96 Z1244 96),Z4767,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z5859,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2784 u117 117),Z7059,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z534 u9 9),Z4070,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u21 Z1471 21),Z5059,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2198,Z6262,Z2198,Z2198⟩,⟨Z3055,Z7313,Z3055,Z3055⟩⟩,⟨⟨Z749,Z4290,Z749,Z749⟩,⟨(R u96 Z1648 96),Z5217,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u125 Z2333 125),(R Z6444 u123 123),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3331,Z7458,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R (R Z7695 u89 89) u123 123),(R u65 Z71 65)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4596,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R Z1923 u117 117),Z5597,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 Z2520 113),(R Z6791 u123 123),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z326 u5 5),Z3859,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1330 u10 10),Z4802,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2071 112),Z5970,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2866 u52 52),Z7090,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z591 u10 10),Z4130,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1532 32),Z5088,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,Z6318,Z2226,Z2226⟩,⟨(R u125 Z3143 125),(R Z7350 u89 89),(R u125 Z3143 125),(R u125 Z3143 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4350,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1723,Z5254,Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z6540,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3388,Z7494,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z151,Z3665,Z7734,Z151⟩,⟨(R Z1147 u70 70),Z4674,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1956,Z5693,Z1956,Z1956⟩,⟨(R u116 Z2667 116),Z6815,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R u6 Z365 6),Z3882,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨Z1383,Z4868,Z1383,Z1383⟩,⟨(R Z2133 u73 73),Z6020,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7125 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4178,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5138,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),Z6367,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u125 Z3190 125),Z7398,(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩,⟨⟨Z920,Z4414,Z920,Z920⟩,⟨(R u51 Z1771 51),Z5288,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2403 48),Z6584,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3449,Z7531,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3715,(R Z7774 u123 123),(R Z188 u67 67)⟩,⟨(R u32 Z1206 32),Z4730,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,Z5745,Z2007,Z2007⟩,⟨Z2750,Z6849,Z2750,Z2750⟩⟩,⟨⟨(R u74 Z504 74),Z4018,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1426 32),Z4933,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2167,Z6134,Z2167,Z2167⟩,⟨Z2995,(R Z7150 u123 123),Z2995,Z2995⟩⟩,⟨⟨(R u6 Z679 6),Z4230,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u96 Z1605 96),Z5173,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2300,Z6412,Z2300,Z2300⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7434 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z957 u17 17),Z4470,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1831,Z5422,Z1831,Z1831⟩,⟨(R u112 Z2435 112),(R Z6646 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3495,(R Z7579 u89 89),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3561,(R Z7610 u123 123),Z35⟩,⟨(R u116 Z1030 116),Z4542,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1871,Z5505,Z1871,Z1871⟩,⟨(R u112 Z2479 112),Z6772,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3828,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1255,Z4773,Z1255,Z1255⟩,⟨(R u48 Z2041 48),Z5870,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2823 119),(R Z7071 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z545,Z4082,Z545,Z545⟩,⟨(R u21 Z1483 21),Z5063,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2202,Z6284,Z2202,Z2202⟩,⟨(R Z3078 u52 52),Z7322,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z765,Z4310,Z765,Z765⟩,⟨(R u96 Z1652 96),Z5231,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u125 Z2338 125),(R Z6501 u89 89),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3339,Z7465,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R Z7702 u89 89),(R u1 Z92 1)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4606,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1930,Z5649,Z1930,Z1930⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6797,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z335,Z3863,Z335,Z335⟩,⟨(R u74 Z1349 74),Z4807,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2079,Z5980,Z2079,Z2079⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7097,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z600,Z4142,Z600,Z600⟩,⟨(R u96 Z1546 96),Z5094,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2237,Z6338,Z2237,Z2237⟩,⟨(R u125 (R Z3153 u117 117) 125),(R Z7360 u123 123),(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4362,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5261,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6558,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,(R Z7512 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z160,Z3680,Z7741,Z160⟩,⟨(R u21 Z1159 21),Z4690,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1971,Z5702,Z1971,Z1971⟩,⟨(R u116 Z2672 116),(R Z6831 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z400 u70 70),Z3974,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R (R Z1408 u89 89) u123 123),Z4903,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2138,Z6108,Z2138,Z2138⟩,⟨Z2978,Z7130,Z2978,Z2978⟩⟩,⟨⟨Z648,Z4194,Z648,Z648⟩,⟨(R u32 Z1577 32),Z5143,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),Z6374,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3201,Z7404,Z3201,Z3201⟩⟩,⟨⟨Z928,Z4430,Z928,Z928⟩,⟨(R u51 Z1782 51),Z5303,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2407 48),(R Z6596 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R Z7537 u123 123),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3735,Z7788,(R Z192 u67 67)⟩,⟨(R u32 Z1215 32),Z4736,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z5788,Z2014,Z2014⟩,⟨(R (R Z2757 u50 50) u53 53),Z6856,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4034,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z4979,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2171 74),Z6150,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u51 Z3004 51),(R Z7165 u123 123),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u74 Z716 74),Z4240,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1628 32),Z5184,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2308,Z6416,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7439 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4486,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1844 u52 52),Z5452,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2456 48),(R Z6703 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3510,(R Z7585 u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3575,Z7624,(R u6 (R u1 Z41 1) 6)⟩,⟨Z1036,Z4554,Z1036,Z1036⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5512,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2483 112),Z6780,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z307,Z3832,Z307,Z307⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4779,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z5895,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7079,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4098,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5067,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2208,(R Z6288 u123 123),Z2208,Z2208⟩,⟨(R u116 Z3098 116),Z7327,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z772,Z4322,Z772,Z772⟩,⟨(R u96 Z1656 96),Z5236,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2343,(R Z6516 u89 89),Z2343,Z2343⟩,⟨Z3352,(R Z7472 u123 123),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R Z7709 u89 89),(R u1 Z102 1)⟩,⟨(R u6 Z1115 6),Z4626,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u6 Z1934 6),Z5658,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u113 Z2555 113),Z6803,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3874,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1355 u89 89),Z4816,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5994,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),Z7102,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z616,Z4150,Z616,Z616⟩,⟨(R u96 Z1556 96),Z5101,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2241 u123 123),(R Z6343 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3158,(R Z7368 u123 123),Z3158,Z3158⟩⟩,⟨⟨Z894,Z4378,Z894,Z894⟩,⟨Z1756,Z5265,Z1756,Z1756⟩,⟨(R u112 Z2386 112),Z6570,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,(R Z7517 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z165,Z3697,Z7749,Z165⟩,⟨(R u119 Z1181 119),Z4702,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1975 u70 70),Z5707,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z6837 u89 89) u123 123),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R Z405 u70 70),Z3986,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R Z1412 u89 89) u123 123),Z4912,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2150,Z6116,Z2150,Z2150⟩,⟨Z2985,Z7137,Z2985,Z2985⟩⟩,⟨⟨Z659,Z4206,Z659,Z659⟩,⟨(R u32 Z1581 32),Z5147,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),(R Z6394 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7412 u89 89),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z934,Z4444,Z934,Z934⟩,⟨Z1796,Z5307,Z1796,Z1796⟩,⟨(R u48 Z2411 48),Z6612,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3463,(R Z7544 u123 123),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3760,Z7800,(R (R Z244 u70 70) u85 85)⟩,⟨(R u32 Z1221 32),Z4751,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z5813,Z2018,Z2018⟩,⟨Z2776,Z6864,Z2776,Z2776⟩⟩,⟨⟨Z517,Z4046,Z517,Z517⟩,⟨(R u96 Z1450 96),Z5007,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2180 74),(R Z6162 u123 123),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u51 Z3008 51),Z7298,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z736,Z4254,Z736,Z736⟩,⟨(R u32 Z1633 32),Z5192,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2318 u61 61),Z6422,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3319,Z7445,Z3319,Z3319⟩⟩,⟨⟨Z992,Z4498,Z992,Z992⟩,⟨Z1848,Z5464,Z1848,Z1848⟩,⟨(R u48 Z2462 48),(R Z6737 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3519,Z7590,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3536,Z7598,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1019 116),Z4512,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1856 116),Z5478,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2472 112),Z6743,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u6 Z262 6),Z3810,Z7824,(R u6 Z262 6)⟩,⟨(R u96 Z1238 96),Z4760,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2023 119),Z5841,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2781 u117 117),Z7053,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z531,Z4064,Z531,Z531⟩,⟨(R u96 Z1458 96),Z5056,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2191,(R Z6250 u89 89),Z2191,Z2191⟩,⟨(R u51 Z3019 51),Z7310,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z746,Z4274,Z746,Z746⟩,⟨(R u96 Z1645 96),Z5213,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u125 Z2329 125),Z6438,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3326,Z7453,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R Z7690 u89 89),(R u65 Z65 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4586,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1918 u117 117),Z5556,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u113 Z2509 113),Z6786,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z3853,Z320,Z320⟩,⟨Z1322,Z4785,Z1322,Z1322⟩,⟨(R u112 Z2065 112),Z5960,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7086,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z574,Z4122,Z574,Z574⟩,⟨(R u32 Z1523 32),Z5072,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2217,Z6313,Z2217,Z2217⟩,⟨(R u125 Z3137 125),(R Z7345 u89 89),(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4338,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5247,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2352 48),Z6534,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3380,Z7491,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3660,(R (R Z7725 u89 89) u123 123),Z146⟩,⟨(R (R Z1144 u70 70) u85 85),Z4662,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1951,Z5679,Z1951,Z1951⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6810,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u6 Z354 6),Z3879,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1375,Z4851,Z1375,Z1375⟩,⟨Z2121,Z6004,Z2121,Z2121⟩,⟨Z2962,(R Z7120 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z634,Z4172,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5132,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2249 48),Z6364,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3182 u61 61),Z7389,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4398,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1763,Z5279,Z1763,Z1763⟩,⟨Z2399,Z6575,Z2399,Z2399⟩,⟨Z3445,Z7526,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z185,Z3708,Z7769,Z185⟩,⟨(R Z1195 u85 85),Z4718,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1999,Z5733,Z1999,Z1999⟩,⟨Z2734,Z6845,Z2734,Z2734⟩⟩,⟨⟨(R u74 Z501 74),Z4006,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1420 32),Z4926,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2164,(R Z6127 u89 89),Z2164,Z2164⟩,⟨Z2992,Z7145,Z2992,Z2992⟩⟩,⟨⟨(R Z669 u73 73),Z4222,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1602 96),Z5160,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z6409,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,Z7418,Z3264,Z3264⟩⟩,⟨⟨(R u51 Z954 51),Z4462,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1818,Z5368,Z1818,Z1818⟩,⟨(R u112 Z2432 112),Z6634,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3489,(R Z7559 u123 123),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3557,Z7605,(R u65 Z29 65)⟩,⟨(R u116 Z1024 116),Z4530,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1863 116),Z5497,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2476 112),Z6766,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z3823,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨(R u96 Z1245 96),Z4769,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z5862,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2785 u117 117),(R Z7066 u123 123),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z536 u9 9),Z4074,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u21 Z1474 21),Z5060,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2199,Z6266,Z2199,Z2199⟩,⟨Z3056,Z7315,Z3056,Z3056⟩⟩,⟨⟨Z761,Z4294,Z761,Z761⟩,⟨(R u96 Z1649 96),Z5224,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2334,(R Z6494 u89 89),Z2334,Z2334⟩,⟨Z3333,(R Z7459 u123 123),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7697 u89 89),(R u1 Z89 1)⟩,⟨(R u21 Z1100 21),Z4598,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),Z6793,(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩⟩,⟨⟨Z329,Z3860,Z329,Z329⟩,⟨(R Z1333 u10 10),Z4803,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2073 112),Z5974,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7092,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R u74 Z593 74),Z4134,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1533 32),Z5091,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2230,Z6322,Z2230,Z2230⟩,⟨(R u125 Z3147 125),(R (R Z7351 u89 89) u123 123),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4352,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1727,Z5258,Z1727,Z1727⟩,⟨(R u48 Z2362 48),Z6542,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,Z7496,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z152,Z3666,Z7736,Z152⟩,⟨Z1148,Z4678,Z1148,Z1148⟩,⟨Z1958,Z5695,Z1958,Z1958⟩,⟨(R u116 Z2668 116),(R Z6816 u123 123),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z378,Z3883,Z378,Z378⟩,⟨Z1394,Z4869,Z1394,Z1394⟩,⟨(R Z2134 u73 73),(R Z6022 u123 123),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7126 u89 89) u123 123),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4182,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5139,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),Z6368,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 Z3191 125),Z7401,(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨Z921,Z4418,Z921,Z921⟩,⟨Z1772,Z5289,Z1772,Z1772⟩,⟨(R u48 Z2404 48),Z6591,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3451,Z7532,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3716,Z7777,(R Z189 u67 67)⟩,⟨(R u32 Z1209 32),Z4732,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2009 119),Z5746,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2754,Z6851,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z505 74),Z4022,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1430 32),Z4955,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2168,Z6138,Z2168,Z2168⟩,⟨Z2996,Z7153,Z2996,Z2996⟩⟩,⟨⟨(R Z694 u10 10),Z4234,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1606 96),Z5176,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2302,Z6413,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7435 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z4474,Z967,Z967⟩,⟨Z1833,Z5440,Z1833,Z1833⟩,⟨(R u112 Z2436 112),(R Z6648 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3496,(R Z7580 u89 89),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3563,Z7613,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u116 Z1031 116),Z4546,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1873,Z5506,Z1873,Z1873⟩,⟨(R u112 Z2480 112),Z6776,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R (R Z1275 u9 9) u17 17),Z4775,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2044 48),Z5871,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2833 119),Z7072,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z548,Z4086,Z548,Z548⟩,⟨(R Z1489 u61 61),Z5064,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2203,(R Z6285 u123 123),Z2203,Z2203⟩,⟨(R u116 Z3092 116),Z7323,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z766,Z4314,Z766,Z766⟩,⟨(R u96 Z1653 96),Z5232,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2339,(R Z6502 u89 89),Z2339,Z2339⟩,⟨Z3340,(R Z7466 u123 123),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R (R Z7703 u89 89) u123 123),(R u1 Z99 1)⟩,⟨(R u21 Z1104 21),Z4610,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u6 Z1931 6),Z5651,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6798,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z336,Z3866,Z336,Z336⟩,⟨(R u74 Z1350 74),Z4808,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2083,(R Z5986 u89 89),Z2083,Z2083⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7098,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z601,Z4144,Z601,Z601⟩,⟨(R u96 Z1547 96),Z5096,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2238 u123 123),Z6340,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u125 (R Z3155 u117 117) 125),Z7362,(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4366,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5262,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6560,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3424,(R Z7513 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z161,Z3682,Z7743,Z161⟩,⟨(R u21 Z1160 21),Z4692,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1972 u70 70),Z5704,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u116 Z2673 116),(R Z6832 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z401 u70 70),Z3978,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R Z1409 u89 89) u123 123),Z4904,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2139,Z6110,Z2139,Z2139⟩,⟨Z2979,Z7132,Z2979,Z2979⟩⟩,⟨⟨Z652,Z4198,Z652,Z652⟩,⟨(R u32 Z1578 32),Z5144,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),Z6384,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3210,Z7406,Z3210,Z3210⟩⟩,⟨⟨Z931,Z4434,Z931,Z931⟩,⟨(R u51 Z1784 51),Z5304,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2408 48),Z6602,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,Z7539,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3756,(R Z7789 u123 123),(R u65 Z231 65)⟩,⟨(R u32 Z1216 32),Z4737,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2015 119),Z5797,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6858,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4038,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z4985,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2172 74),Z6152,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3005,(R Z7170 u123 123),Z3005,Z3005⟩⟩,⟨⟨(R Z721 u70 70),Z4242,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1629 32),Z5185,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2310,Z6418,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7441 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z4490,Z989,Z989⟩,⟨Z1845,Z5453,Z1845,Z1845⟩,⟨(R u48 Z2457 48),Z6732,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3512,(R (R Z7586 u89 89) u123 123),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3589,(R Z7625 u123 123),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 Z1044 21),Z4556,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1899,Z5529,Z1899,Z1899⟩,⟨(R u112 Z2484 112),(R Z6782 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z308,Z3842,Z308,Z308⟩,⟨Z1307,Z4780,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z5902,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7080 u123 123),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4102,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1519,Z5068,Z1519,Z1519⟩,⟨Z2209,Z6294,Z2209,Z2209⟩,⟨(R Z3101 u123 123),Z7329,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z773,Z4326,Z773,Z773⟩,⟨(R u96 Z1657 96),Z5238,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2348,(R Z6522 u89 89),Z2348,Z2348⟩,⟨Z3359,Z7480,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R (R Z7710 u89 89) u123 123),(R u1 Z103 1)⟩,⟨Z1134,Z4638,Z1134,Z1134⟩,⟨Z1936,Z5666,Z1936,Z1936⟩,⟨(R u113 Z2556 113),(R Z6804 u123 123),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3875,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1360,Z4834,Z1360,Z1360⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5996,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u125 (R u113 Z2936 113) 125),Z7104,(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5104,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨Z3176,Z7370,Z3176,Z3176⟩⟩,⟨⟨Z897,Z4382,Z897,Z897⟩,⟨Z1759,Z5266,Z1759,Z1759⟩,⟨(R u112 Z2387 112),Z6571,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,(R (R Z7520 u89 89) u123 123),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z179,Z3701,Z7751,Z179⟩,⟨(R u119 Z1184 119),Z4706,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1976 u70 70),Z5712,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6839,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u74 Z496 74),Z3990,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1413,Z4915,Z1413,Z1413⟩,⟨Z2153,Z6118,Z2153,Z2153⟩,⟨Z2988,Z7138,Z2988,Z2988⟩⟩,⟨⟨Z660,Z4210,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5148,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R Z6396 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3236 u55 55),Z7413,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z936,Z4446,Z936,Z936⟩,⟨(R Z1812 u115 115),Z5308,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2428 112),Z6618,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3464,Z7547,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3761,(R Z7801 u123 123),(R u6 Z258 6)⟩,⟨(R u96 Z1229 96),Z4753,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2019 119),Z5814,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2777,(R Z6867 u123 123),Z2777,Z2777⟩⟩,⟨⟨Z518,Z4050,Z518,Z518⟩,⟨(R u96 Z1451 96),Z5022,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2181 74),(R Z6164 u123 123),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3009,Z7299,Z3009,Z3009⟩⟩,⟨⟨Z737,Z4258,Z737,Z737⟩,⟨(R u32 Z1636 32),Z5197,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2319 u61 61),Z6423,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3321,Z7446,Z3321,Z3321⟩⟩,⟨⟨(R Z1014 u52 52),Z4502,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1850 116),Z5473,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2465 48),Z6738,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3521,Z7592,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7600,(R u65 Z20 65)⟩,⟨Z1021,Z4514,Z1021,Z1021⟩,⟨(R u116 Z1858 116),Z5480,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2473 112),Z6745,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u6 Z263 6),Z3813,(R Z7825 u123 123),(R u6 Z263 6)⟩,⟨(R u96 Z1241 96),Z4762,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z5849,Z2025,Z2025⟩,⟨(R Z2782 u117 117),Z7055,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z532,Z4066,Z532,Z532⟩,⟨Z1463,Z5057,Z1463,Z1463⟩,⟨Z2192,Z6254,Z2192,Z2192⟩,⟨(R Z3022 u57 57),Z7311,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z747,Z4278,Z747,Z747⟩,⟨(R u96 Z1646 96),Z5214,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u125 Z2331 125),(R Z6441 u123 123),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3327,Z7454,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3616,(R Z7692 u89 89),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1095,Z4590,Z1095,Z1095⟩,⟨(R Z1920 u117 117),Z5586,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u113 Z2510 113),Z6788,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z321 u5 5),Z3854,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1325,Z4799,Z1325,Z1325⟩,⟨(R u112 Z2067 112),Z5966,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2864 u55 55),Z7087,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z588 u10 10),Z4124,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1530 32),Z5077,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2219,Z6314,Z2219,Z2219⟩,⟨(R u125 Z3138 125),(R Z7346 u89 89),(R u125 Z3138 125),(R u125 Z3138 125)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4342,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5249,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),Z6536,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z147,Z3661,(R (R Z7730 u89 89) u123 123),Z147⟩,⟨(R (R Z1145 u70 70) u85 85),Z4666,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1953,Z5690,Z1953,Z1953⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6811,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u6 Z356 6),Z3880,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨Z1376,Z4854,Z1376,Z1376⟩,⟨Z2130,Z6010,Z2130,Z2130⟩,⟨Z2965,(R Z7121 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4174,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1570,Z5133,Z1570,Z1570⟩,⟨(R u48 Z2253 48),Z6365,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3184,(R Z7390 u123 123),Z3184,Z3184⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4406,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1765,Z5280,Z1765,Z1765⟩,⟨Z2401,Z6576,Z2401,Z2401⟩,⟨Z3446,Z7528,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z186,Z3710,Z7771,Z186⟩,⟨Z1201,Z4720,Z1201,Z1201⟩,⟨(R Z2001 u55 55),Z5743,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2748,(R Z6846 u123 123),Z2748,Z2748⟩⟩,⟨⟨(R u74 Z502 74),Z4010,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1424 32),Z4929,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2165,Z6130,Z2165,Z2165⟩,⟨Z2993,Z7147,Z2993,Z2993⟩⟩,⟨⟨(R Z670 u73 73),Z4224,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1603 96),Z5163,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2292,Z6410,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7420,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u51 Z955 51),Z4464,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1819,Z5414,Z1819,Z1819⟩,⟨(R u112 Z2433 112),Z6635,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3491,(R Z7564 u123 123),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3559,Z7607,(R u65 Z30 65)⟩,⟨(R u116 Z1025 116),Z4534,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1864 116),Z5503,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2477 112),(R Z6768 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z3826,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u96 Z1247 96),Z4770,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z5865,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2821 119),Z7068,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z538 u9 9),Z4078,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u21 Z1477 21),Z5061,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2200,Z6274,Z2200,Z2200⟩,⟨Z3075,(R Z7318 u123 123),Z3075,Z3075⟩⟩,⟨⟨Z762,Z4298,Z762,Z762⟩,⟨(R u96 Z1650 96),Z5227,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u125 Z2335 125),(R Z6496 u89 89),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3335,Z7461,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z7698 u89 89),(R u1 Z90 1)⟩,⟨(R u21 (R u6 Z1101 6) 21),Z4600,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z1925,Z5613,Z1925,Z1925⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6795 u89 89),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z330,Z3861,Z330,Z330⟩,⟨(R u74 Z1347 74),Z4804,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2074 112),Z5976,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2869 119),(R Z7093 u123 123),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u74 Z594 74),Z4138,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1534 32),Z5092,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2233,Z6324,Z2233,Z2233⟩,⟨(R u125 Z3150 125),Z7353,(R u125 Z3150 125),(R u125 Z3150 125)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4354,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5259,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6550,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,Z7498,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3668,Z7738,Z158⟩,⟨(R u21 Z1149 21),Z4682,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1962,Z5697,Z1962,Z1962⟩,⟨(R u116 Z2670 116),(R Z6829 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,⟨Z1403,Z4870,Z1403,Z1403⟩,⟨(R Z2135 u73 73),(R Z6024 u123 123),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2973,Z7128,Z2973,Z2973⟩⟩,⟨⟨Z646,Z4186,Z646,Z646⟩,⟨(R u32 Z1575 32),Z5140,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),Z6370,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 Z3192 125),Z7402,(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z922,Z4422,Z922,Z922⟩,⟨(R u51 Z1773 51),Z5290,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2405 48),Z6592,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,Z7534,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3719,Z7779,(R Z190 u67 67)⟩,⟨(R u32 Z1210 32),Z4733,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z5749,Z2010,Z2010⟩,⟨(R (R Z2755 u50 50) u53 53),Z6853,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4026,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1431 32),Z4957,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2169 74),Z6140,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2997,(R Z7156 u123 123),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z703 74),Z4236,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1607 96),Z5178,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2304,Z6414,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7436 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4478,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1839 u52 52),Z5450,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2437 112),Z6680,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3500,(R Z7581 u89 89),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3564,Z7615,(R u1 Z38 1)⟩,⟨(R u116 Z1034 116),Z4548,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5507,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2481 112),(R Z6777 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z305,Z3830,Z305,Z305⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4776,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z5872,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7073,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,⟨(R u125 Z1502 125),Z5065,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2204,(R Z6286 u123 123),Z2204,Z2204⟩,⟨(R u116 Z3093 116),Z7324,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z767,Z4318,Z767,Z767⟩,⟨(R u96 Z1654 96),Z5233,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u125 Z2340 125),(R Z6506 u89 89),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3341,Z7469,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R Z7705 u89 89),(R u1 Z100 1)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4614,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z1932,Z5652,Z1932,Z1932⟩,⟨(R u113 Z2553 113),Z6799,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z346,Z3868,Z346,Z346⟩,⟨(R u74 Z1352 74),Z4810,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2084,Z5990,Z2084,Z2084⟩,⟨(R u116 Z2878 116),Z7099,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u74 Z605 74),Z4146,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1548 96),Z5097,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2239 u123 123),(R Z6341 u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u125 (R Z3156 u117 117) 125),Z7363,(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4370,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z5263,Z1749,Z1749⟩,⟨(R u112 Z2378 112),(R Z6564 u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3427,(R Z7514 u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z163,Z3684,Z7745,Z163⟩,⟨(R u21 Z1162 21),Z4694,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1973 u70 70),Z5705,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u116 Z2674 116),(R Z6834 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z403 u70 70),Z3982,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R Z1410 u89 89) u123 123),Z4906,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2141,Z6112,Z2141,Z2141⟩,⟨Z2982,Z7134,Z2982,Z2982⟩⟩,⟨⟨Z653,Z4200,Z653,Z653⟩,⟨(R u32 Z1579 32),Z5145,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),Z6390,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,Z7408,Z3211,Z3211⟩⟩,⟨⟨Z932,Z4438,Z932,Z932⟩,⟨(R u51 Z1785 51),Z5305,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2409 48),Z6604,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3460,Z7541,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3758,(R Z7794 u123 123),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z4742,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z5799,Z2016,Z2016⟩,⟨Z2774,Z6860,Z2774,Z2774⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4042,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z4996,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2177 74),Z6158,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3006,Z7294,Z3006,Z3006⟩⟩,⟨⟨Z724,Z4246,Z724,Z724⟩,⟨(R u32 Z1631 32),Z5186,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2313,Z6420,Z2313,Z2313⟩,⟨Z3317,(R (R Z7442 u89 89) u123 123),Z3317,Z3317⟩⟩,⟨⟨Z990,Z4492,Z990,Z990⟩,⟨Z1846,Z5455,Z1846,Z1846⟩,⟨(R u48 Z2458 48),Z6734,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3515,Z7588,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3591,(R Z7630 u123 123),(R u1 Z45 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4562,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1901,Z5533,Z1901,Z1901⟩,⟨(R u112 Z2485 112),Z6783,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z309,Z3847,Z309,Z309⟩,⟨Z1309,Z4781,Z1309,Z1309⟩,⟨(R u112 Z2058 112),Z5934,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7082,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4106,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1520 32),Z5069,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2211,Z6298,Z2211,Z2211⟩,⟨(R u125 Z3132 125),(R Z7330 u123 123),(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨Z774,Z4330,Z774,Z774⟩,⟨(R u96 Z1658 96),Z5240,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),(R (R Z6525 u89 89) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3372,(R Z7481 u123 123),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R Z7713 u89 89),(R u1 Z104 1)⟩,⟨Z1139,Z4642,Z1139,Z1139⟩,⟨(R u6 Z1937 6),Z5671,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u113 Z2557 113),(R Z6807 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3876,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1362,Z4843,Z1362,Z1362⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5998,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R Z7105 u123 123),Z2946,Z2946⟩⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5110,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2243 48),Z6352,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3179 u61 61),Z7374,(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨Z900,Z4386,Z900,Z900⟩,⟨Z1760,Z5267,Z1760,Z1760⟩,⟨(R u112 Z2388 112),Z6572,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3436,Z7522,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z180,Z3703,(R Z7752 u123 123),Z180⟩,⟨(R u119 Z1192 119),Z4710,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1977,Z5718,Z1977,Z1977⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6840,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3994,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1414 32),Z4916,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2158 u10 10),Z6120,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2989,Z7140,Z2989,Z2989⟩⟩,⟨⟨(R Z665 u73 73),Z4212,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1599 96),Z5152,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R Z6405 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u125 (R u119 Z3251 119) 125),Z7414,(R u125 (R u119 Z3251 119) 125),(R u125 (R u119 Z3251 119) 125)⟩⟩,⟨⟨Z941,Z4454,Z941,Z941⟩,⟨(R (R Z1814 u67 67) u115 115),Z5309,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2429 112),Z6620,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3465,Z7549,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3762,Z7809,(R u6 Z259 6)⟩,⟨(R u96 Z1232 96),Z4756,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2020 119),Z5816,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2778,Z6875,Z2778,Z2778⟩⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,⟨(R u96 Z1452 96),Z5023,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2182 74),Z6234,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u51 Z3016 51),Z7300,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z738,Z4262,Z738,Z738⟩,⟨(R u32 Z1642 32),Z5203,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2326,Z6430,Z2326,Z2326⟩,⟨Z3322,Z7448,Z3322,Z3322⟩⟩,⟨⟨(R Z1015 u52 52),Z4506,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1851,Z5475,Z1851,Z1851⟩,⟨(R u48 Z2466 48),Z6739,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3522,Z7594,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3553,Z7602,(R u65 Z22 65)⟩,⟨(R u116 Z1022 116),Z4518,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1859,Z5488,Z1859,Z1859⟩,⟨(R u112 Z2474 112),(R Z6746 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u6 Z265 6),Z3816,(R Z7830 u123 123),(R u6 Z265 6)⟩,⟨(R u96 Z1242 96),Z4763,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z5852,Z2030,Z2030⟩,⟨(R Z2783 u117 117),(R Z7057 u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R Z533 u9 9),Z4068,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1466,Z5058,Z1466,Z1466⟩,⟨Z2193,Z6258,Z2193,Z2193⟩,⟨Z3052,Z7312,Z3052,Z3052⟩⟩,⟨⟨Z748,Z4282,Z748,Z748⟩,⟨(R u96 Z1647 96),Z5216,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2332,(R Z6442 u123 123),Z2332,Z2332⟩,⟨Z3328,Z7456,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3617,(R Z7694 u89 89),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1096 21),Z4594,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1922 u117 117),Z5592,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u113 Z2519 113),Z6790,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z323 u5 5),Z3855,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1329,Z4801,Z1329,Z1329⟩,⟨(R u112 Z2070 112),Z5968,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7088,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z590,Z4126,Z590,Z590⟩,⟨(R u32 Z1531 32),Z5083,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2224,Z6315,Z2224,Z2224⟩,⟨(R u125 Z3141 125),(R Z7348 u89 89),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4346,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1712,Z5253,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z6538,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3385,Z7493,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z148,Z3663,Z7733,Z148⟩,⟨(R (R Z1146 u70 70) u85 85),Z4670,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1955,Z5692,Z1955,Z1955⟩,⟨(R u116 Z2666 116),Z6813,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R u6 Z357 6),Z3881,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1380,Z4859,Z1380,Z1380⟩,⟨(R Z2131 u73 73),Z6012,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7123 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4176,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1572,Z5137,Z1572,Z1572⟩,⟨(R u48 Z2254 48),Z6366,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3189 125),(R Z7395 u123 123),(R u125 Z3189 125),(R u125 Z3189 125)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4410,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1770,Z5287,Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z6582,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3447,(R Z7529 u123 123),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z187,Z3712,Z7773,Z187⟩,⟨(R u32 Z1203 32),Z4726,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2002 u55 55),Z5744,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2749,Z6848,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z503 74),Z4014,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1425 32),Z4932,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2166 74),Z6132,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2994,Z7149,Z2994,Z2994⟩⟩,⟨⟨Z671,Z4226,Z671,Z671⟩,⟨(R u96 Z1604 96),Z5167,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,Z6411,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7421 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u51 Z956 51),Z4466,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1822,Z5417,Z1822,Z1822⟩,⟨(R u112 Z2434 112),Z6636,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3493,(R Z7578 u89 89),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3560,Z7609,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u116 Z1028 116),Z4536,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1866,Z5504,Z1866,Z1866⟩,⟨(R u112 Z2478 112),Z6769,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z3827,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨Z1250,Z4772,Z1250,Z1250⟩,⟨(R u48 Z2039 48),Z5868,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2822 119),Z7069,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z544,Z4080,Z544,Z544⟩,⟨(R u21 Z1480 21),Z5062,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2201,Z6282,Z2201,Z2201⟩,⟨(R Z3077 u52 52),(R Z7321 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z764,Z4302,Z764,Z764⟩,⟨(R u96 Z1651 96),Z5230,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u125 Z2337 125),(R Z6498 u89 89),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3337,Z7463,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7700 u89 89),(R u1 Z91 1)⟩,⟨(R u21 Z1102 21),Z4602,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1927,Z5632,Z1927,Z1927⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6796,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨Z1348,Z4805,Z1348,Z1348⟩,⟨(R u112 Z2076 112),Z5978,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2870 119),(R Z7096 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u74 Z595 74),Z4140,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1535 32),Z5093,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2236 u123 123),Z6330,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u125 (R Z3152 u117 117) 125),Z7355,(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4358,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5260,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6552,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R Z7499 u123 123),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3670,(R Z7739 u123 123),Z159⟩,⟨(R u21 Z1151 21),Z4686,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1967,Z5699,Z1967,Z1967⟩,⟨(R u116 Z2671 116),(R Z6830 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z389,Z3886,Z389,Z389⟩,⟨(R Z1407 u89 89),Z4900,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨Z2976,Z7129,Z2976,Z2976⟩⟩,⟨⟨Z647,Z4190,Z647,Z647⟩,⟨(R u32 Z1576 32),Z5141,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),Z6372,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 Z3193 125),Z7403,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z927,Z4426,Z927,Z927⟩,⟨(R u51 Z1775 51),Z5293,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2406 48),(R Z6594 u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3454,Z7536,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3733,(R Z7780 u123 123),(R Z191 u67 67)⟩,⟨(R u32 Z1212 32),Z4734,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2013 119),Z5785,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6854 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4030,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z4963,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,Z6142,Z2170,Z2170⟩,⟨Z2998,Z7164,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z704 74),Z4238,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1608 96),Z5183,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2306,Z6415,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7437 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4482,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1843 u52 52),Z5451,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2453,(R Z6684 u123 123),Z2453,Z2453⟩,⟨Z3505,(R Z7583 u89 89),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3566,(R Z7616 u123 123),(R u1 Z39 1)⟩,⟨(R u116 Z1035 116),Z4550,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5508,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2482 112),Z6779,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z306,Z3831,Z306,Z306⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4778,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z5883,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7074,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4094,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u125 Z1508 125),Z5066,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2205,(R Z6287 u123 123),Z2205,Z2205⟩,⟨Z3094,Z7325,Z3094,Z3094⟩⟩,⟨⟨Z768,Z4320,Z768,Z768⟩,⟨(R u96 Z1655 96),Z5235,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u125 Z2341 125),(R Z6514 u89 89),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3351,Z7471,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R Z7707 u89 89),(R u1 Z101 1)⟩,⟨(R u6 Z1114 6),Z4618,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u6 Z1933 6),Z5657,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u113 Z2554 113),Z6801,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3873,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u74 Z1353 74),Z4812,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5992,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u125 (R u113 Z2924 113) 125),Z7100,(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩⟩,⟨⟨(R u74 Z606 74),Z4148,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1549 96),Z5100,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2240 u123 123),(R Z6342 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u125 (R Z3157 u117 117) 125),Z7367,(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨Z883,Z4374,Z883,Z883⟩,⟨Z1755,Z5264,Z1755,Z1755⟩,⟨(R u112 Z2385 112),Z6569,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3432,(R Z7515 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z164,Z3688,(R Z7746 u123 123),Z164⟩,⟨(R Z1173 u55 55),Z4698,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1974 u70 70),Z5706,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z6836 u89 89),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z404,Z3984,Z404,Z404⟩,⟨(R Z1411 u123 123),Z4910,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2144,Z6114,Z2144,Z2144⟩,⟨Z2984,(R Z7135 u123 123),Z2984,Z2984⟩⟩,⟨⟨Z654,Z4202,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5146,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),Z6392,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3233 u55 55) u61 61),(R Z7409 u123 123),(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨Z933,Z4440,Z933,Z933⟩,⟨(R Z1787 u33 33),Z5306,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2410 48),Z6610,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3462,Z7543,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3759,Z7798,(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),Z4745,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2017 119),Z5800,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2775,(R Z6861 u123 123),Z2775,Z2775⟩⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,⟨(R u96 Z1446 96),Z5001,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2178 74),Z6160,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u51 Z3007 51),(R Z7296 u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z735,Z4250,Z735,Z735⟩,⟨(R u32 Z1632 32),Z5189,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2317,Z6421,Z2317,Z2317⟩,⟨Z3318,Z7444,Z3318,Z3318⟩⟩,⟨⟨Z991,Z4494,Z991,Z991⟩,⟨(R u116 Z1847 116),Z5459,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2461 48),Z6735,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3517,Z7589,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3613,(R Z7688 u89 89),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4578,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1906,Z5537,Z1906,Z1906⟩,⟨(R u112 Z2487 112),Z6784,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z310,Z3848,Z310,Z310⟩,⟨Z1312,Z4782,Z1312,Z1312⟩,⟨(R u112 Z2061 112),(R Z5946 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,(R Z7084 u89 89),Z2840,Z2840⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4110,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),Z5070,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2212,(R Z6306 u89 89),Z2212,Z2212⟩,⟨(R u125 Z3134 125),(R Z7343 u89 89),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z775,Z4334,Z775,Z775⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5241,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),(R (R Z6526 u89 89) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3375,(R Z7486 u123 123),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z113,Z3656,(R (R Z7716 u89 89) u123 123),Z113⟩,⟨(R (R Z1142 u70 70) u85 85),Z4646,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u6 Z1942 6),Z5674,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u113 Z2558 113),Z6808,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3877,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1368,Z4848,Z1368,Z1368⟩,⟨Z2110,Z6000,Z2110,Z2110⟩,⟨Z2958,(R Z7118 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z622,Z4166,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5122,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2247 48),(R Z6358 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3180 u61 61),(R Z7375 u123 123),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨(R Z904 u17 17),Z4390,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1761,Z5272,Z1761,Z1761⟩,⟨(R u112 Z2389 112),Z6573,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3437,Z7523,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z183,Z3704,Z7760,Z183⟩,⟨(R u119 Z1193 119),Z4714,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1981,Z5720,Z1981,Z1981⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6841,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3998,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1418 32),Z4923,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2159 u10 10),(R Z6125 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2990,Z7142,Z2990,Z2990⟩⟩,⟨⟨(R Z666 u73 73),Z4214,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1600 96),Z5157,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),(R Z6406 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u125 (R u119 Z3252 119) 125),Z7415,(R u125 (R u119 Z3252 119) 125),(R u125 (R u119 Z3252 119) 125)⟩⟩,⟨⟨(R u51 Z943 51),Z4456,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5312,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2430 112),(R Z6624 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3467,(R Z7550 u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3763,(R Z7810 u123 123),(R u6 Z260 6)⟩,⟨(R u96 Z1235 96),Z4757,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z5834,Z2021,Z2021⟩,⟨Z2779,(R Z6876 u123 123),Z2779,Z2779⟩⟩,⟨⟨Z522,Z4058,Z522,Z522⟩,⟨(R u96 Z1456 96),Z5053,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,Z6238,Z2183,Z2183⟩,⟨(R u51 Z3017 51),(R Z7305 u123 123),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z739,Z4266,Z739,Z739⟩,⟨(R u96 Z1643 96),Z5208,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u125 Z2327 125),Z6432,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3323,Z7450,Z3323,Z3323⟩⟩,⟨⟨Z1016,Z4508,Z1016,Z1016⟩,⟨(R u116 Z1852 116),Z5476,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2468 48),Z6740,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3524,(R Z7595 u123 123),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38009 ok38009)
