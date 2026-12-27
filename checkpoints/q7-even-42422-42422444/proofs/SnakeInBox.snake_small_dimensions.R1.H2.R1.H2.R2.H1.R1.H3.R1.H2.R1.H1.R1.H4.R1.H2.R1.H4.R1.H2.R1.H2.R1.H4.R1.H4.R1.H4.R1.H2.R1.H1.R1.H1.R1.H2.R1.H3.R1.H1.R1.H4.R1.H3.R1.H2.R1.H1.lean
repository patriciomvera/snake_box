import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s36238 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 1378133375302656034) (lf 7379517376979811090472) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 50033618231379) (lf 1107974028549603342) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 7305712378589747757082) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 927828394321764486) (lf 981891933633462330) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416524441) (lf 9150485876150976970798) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195859) (lf 141303619682342) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186097745982) (lf 9076743930354720194596) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 102265185861787) (lf 6420223621556246741008) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564861) (lf 9298086856935755857978) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 9076437672385918910476) (lf 761945) (lf 761945)) (node (lf 3260709) (lf 8560199086184591867974) (lf 3260709) (lf 3260709))) (node (node (lf 2751782949) (lf 6862972507520915324956) (lf 2751782949) (lf 2751782949)) (node (lf 1486237360290627659) (lf 9372026969911710318676) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 200119438377004) (lf 7748371179367729233934) (lf 200119438377004) (lf 200119438377004)) (lf 3539287))) (node (node (node (lf 145140367032336) (lf 1134986279256350736) (lf 145140367032336) (lf 145140367032336)) (node (lf 11363716799950966136868) (lf 9298059825442386935848) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704738771155) (lf 945844442769276954) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440393785) (lf 909811794506760218) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537345157) (lf 981897974504865827) (lf 10537345157) (lf 10537345157)) (node (lf 12550824091) (lf 9371927869829187059758) (lf 12550824091) (lf 12550824091)) (node (lf 138003407855819) (lf 1157562555134066738) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105593) (lf 97863917256742) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915343) (lf 7600959357463881646096) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 9298077857433082495048) (lf 1630403) (lf 1630403)) (node (lf 2105553) (lf 8560027917512914272268) (lf 2105553) (lf 2105553)) (node (lf 3457327) (lf 9076743951245441122378) (lf 3457327) (lf 3457327))) (node (node (lf 1425580) (lf 8855419025868775440412) (lf 1425580) (lf 1425580)) (node (lf 114912724082829) (lf 9372081028500401651824) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753663295664) (lf 7453286324582622838798) (lf 140753663295664) (lf 140753663295664)) (lf 3309929))) (node (node (node (lf 9887797121270329483274) (lf 774706000279396382) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 65424767508519) (lf 9298140890235679752232) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577667287) (lf 1157533966891794468) (lf 16577667287) (lf 16577667287)) (node (lf 69827243499579) (lf 891802890870767652) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12282224793) (lf 1144034160575987747) (lf 12282224793) (lf 12282224793)) (node (lf 12685107373) (lf 9372026952319524274228) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 141300801060938) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 1126010965704917030) (lf 3482023) (lf 3482023))) (node (node (lf 270361) (lf 6198817661073102192664) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 9150512914241415659596) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 7748434228663000907788) (lf 15638257863) (lf 15638257863)) (lf 3408193)) (node (node (lf 34637770711055) (lf 9150404802561591132190) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 909815644810723340) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 9002920913168100835342) (lf 66528305913909) (lf 66528305913909)) (lf 3506545))) (node (node (node (lf 1171471) (lf 1135001672419213347) (lf 1171471) (lf 1171471)) (node (lf 3825655849) (lf 8855419034664868462636) (lf 3825655849) (lf 3825655849)) (node (lf 8120901705) (lf 97865192325158) (lf 8120901705) (lf 8120901705)) (node (lf 8389615677) (lf 7453376408669798318116) (lf 8389615677) (lf 8389615677))) (node (node (lf 1515673) (lf 6862891436130552741904) (lf 1515673) (lf 1515673)) (node (lf 4228243487) (lf 8855419040162426601526) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 141303619682414) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 891810590136778802) (lf 3408153) (lf 3408153))) (node (node (lf 95119098552453) (lf 6198817663272125448220) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047028807) (lf 9150548944137946316878) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803241) (lf 9076842996352382992396) (lf 136905372803241) (lf 136905372803241)) (lf 3293511)) (node (node (lf 7583703081) (lf 8043744273325080887326) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 141296773939214) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618382004) (lf 7453223280784909303834) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3506553)))) (node (node (node (node (lf 13020217476) (lf 3539327) (lf 13020217476) (lf 13020217476)) (node (lf 133603213631667) (lf 9150404808059149271080) (lf 133603213631667) (lf 133603213631667)) (node (lf 185823505596499) (lf 738678859909857306) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310323383) (lf 801725403449671706) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1187857) (lf 918844288233209928) (lf 1187857) (lf 1187857)) (node (lf 67624059232307) (lf 9298077843139431333934) (lf 67624059232307) (lf 67624059232307)) (node (lf 67626072629275) (lf 141304022384678) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153061709118619870) (lf 9076843009546522525732) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 119859250970779) (lf 9150341744470226436112) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105535) (lf 9298122885732774887482) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 7305604284502109274124) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 9224281872839343685702) (lf 3211559) (lf 3211559))) (node (node (lf 7046766631) (lf 6863008536317934354460) (lf 7046766631) (lf 7046766631)) (node (lf 1486237360290619402) (lf 9371927891819419615318) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826438094895) (lf 9076536752677232869390) (lf 69826438094895) (lf 69826438094895)) (lf 3440993))) (node (node (node (lf 5033271307) (lf 878288799225069596) (lf 5033271307) (lf 5033271307)) (node (lf 103915996995749) (lf 9298077839840896450600) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443416787) (lf 88521021702170) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554793) (lf 8560235090792355086362) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14295441541) (lf 1144027563506122787) (lf 14295441541) (lf 14295441541)) (node (lf 9224227824150620029082) (lf 9372062977818008420398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1044943976006484038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 909835981346619430) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550798350) (lf 8043708236831480463376) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178126521466952) (lf 9371873840927309676616) (lf 178126521466952) (lf 178126521466952)) (node (lf 1892581) (lf 9224110704167666089996) (lf 1892581) (lf 1892581)) (node (lf 3277107) (lf 1098989367538335818) (lf 3277107) (lf 3277107))) (node (node (lf 4094009381) (lf 9372026939125384740892) (lf 4094009381) (lf 4094009381)) (node (lf 114362968260748) (lf 17247879201) (lf 114362968260748) (lf 114362968260748)) (node (lf 16443662547) (lf 9002812826777043746830) (lf 16443662547) (lf 16443662547)) (lf 3244397))) (node (node (node (lf 112709673787525) (lf 954849988058570782) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437260579666835947558) (lf 9298275998224501112872) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14430134471) (lf 1157536165915082788) (lf 14430134471) (lf 14430134471)) (node (lf 1702429936633724986) (lf 90167335764004) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14429905049) (lf 1144046255204073507) (lf 14429905049) (lf 14429905049)) (node (lf 12685058205) (lf 9150485880549023481910) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 1157562556744679498) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1126015363751493670) (lf 3211529) (lf 3211529))) (node (node (lf 1319065) (lf 7527028270378879615000) (lf 1319065) (lf 1319065)) (node (lf 127007083520135) (lf 9298122895628379537484) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642313) (lf 7453376395475658784780) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 11142328850567662002214) (lf 9150422816960100646942) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122609439695047) (lf 1044923633632083980) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675405039931916340) (lf 945833994456023054) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3277173))) (node (node (node (lf 43433863553039) (lf 1080959575597105187) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 9298276000423524368428) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 108860308766758) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975676) (lf 9002902910864219226148) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 32437673631771) (lf 8043483056850111528976) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 9372026953419035902006) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 141304022384750) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 7748542335944778924082) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 7379409283991684235292) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 9150566958536455831630) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063144) (lf 693632410490978318) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244363)) (node (node (lf 11879702673) (lf 9371927861033094037534) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 891801246435426318) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 9002749782979330211866) (lf 2023543) (lf 2023543)) (lf 3195259)))) (node (node (node (node (lf 1171591) (lf 702640709056036880) (lf 1171591) (lf 1171591)) (node (lf 133053390684339) (lf 8855274917277769089064) (lf 133053390684339) (lf 133053390684339)) (node (lf 981902380739748034) (lf 801729254693158938) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9372063017957968363702) (lf 7748524308352129875994) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 5436219409) (lf 954875276826345507) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751533025091610) (lf 9150512897748741242926) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003542139083) (lf 1157536166854606898) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153061708849987774) (lf 1125990074984284196) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10478164998020239958028) (lf 7600842263873569800208) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105533) (lf 9298140900131284402234) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 693631315811188748) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 9224317901636362715206) (lf 3326247) (lf 3326247))) (node (node (lf 128105521160357) (lf 8043618171436002656284) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860459299010) (lf 9150666044325327929434) (lf 119860459299010) (lf 119860459299010)) (node (lf 1648386740299874350) (lf 909805195020779534) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3162467))) (node (node (node (lf 1155085) (lf 918820090991108124) (lf 1155085) (lf 1155085)) (node (lf 16443154611) (lf 8855364989270316662824) (lf 16443154611) (lf 16443154611)) (node (lf 65426781003847) (lf 1157560354500165658) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 1044919783328120858) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14295670941) (lf 1135023662652096547) (lf 14295670941) (lf 14295670941)) (node (lf 8389107771) (lf 9371765743541136310324) (lf 8389107771) (lf 8389107771)) (node (lf 9224362949183415074970) (lf 1157559257941311558) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 1098987168514752550) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 9372026932528314974224) (lf 14966579355) (lf 14966579355)) (node (lf 21743960140) (lf 9150566955237920948296) (lf 21743960140) (lf 21743960140)) (node (lf 1892547) (lf 945832893064986636) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 1044950569653698642) (lf 3424565) (lf 3424565))) (node (node (lf 11879686285) (lf 9150341752166807830558) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 738678858970333196) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 7748524301755060109326) (lf 16577880243) (lf 16577880243)) (lf 3211631))) (node (node (node (lf 112710479093893) (lf 1144001175226703902) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577405111) (lf 8043618180232095678508) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061571270) (lf 141298250924068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663513306) (lf 7305712384087305895972) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 14429905031) (lf 1144052856904466556) (lf 14429905031) (lf 14429905031)) (node (lf 16980091037) (lf 7896134305132256542774) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 1157559258746617938) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 134148204118054) (lf 3244301) (lf 3244301))) (node (node (lf 417827) (lf 7527109335172172431384) (lf 417827) (lf 417827)) (node (lf 8486466157489772093634) (lf 9150666036628746534988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621361844068098120) (lf 9076689873965052117004) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3227973)) (node (node (lf 1450033) (lf 8043681222930297585694) (lf 1450033) (lf 1450033)) (node (lf 999913480378728646) (lf 1107974028415385612) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104933028021) (lf 9076842997451894620174) (lf 139104933028021) (lf 139104933028021)) (lf 3252619))) (node (node (node (lf 9961593105863934074890) (lf 981883680853491747) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639513) (lf 7896026214343152943150) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 115459526115366) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 8560199067492894195748) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 7379409277394614468624) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 8043681238323460374586) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 1157562559697469558) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 9076707909254282559538) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682362613892) (lf 8855148809891132719132) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127557309112518) (lf 9298239990318203011150) (lf 127557309112518) (lf 127557309112518)) (node (lf 9150666052578913616040) (lf 7748326143371455447054) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490127)) (node (node (lf 16174686381) (lf 7379481348182792060968) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 945844441963970574) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 891797393312628762) (lf 69826975031351) (lf 69826975031351)) (lf 3309947)))) (node (node (node (node (lf 4899151889) (lf 918813493921341456) (lf 4899151889) (lf 4899151889)) (node (lf 64325255864357) (lf 7896107275837910876200) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 909811792090505242) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 9076689881661633511450) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 792721505079378060) (lf 1117004865827602467) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 138001394393243) (lf 9371900848231422787630) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245066907) (lf 97867340300338) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056889) (lf 891810587452260390) (lf 1056889) (lf 1056889))) (node (node (lf 12684861581) (lf 9371765723749927010320) (lf 12684861581) (lf 12684861581)) (node (lf 1450145) (lf 9298276008120105762874) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 6567779557548658819084) (lf 1810593) (lf 1810593)) (node (lf 3457325) (lf 9076897071433748742214) (lf 3457325) (lf 3457325))) (node (node (lf 127555698294953) (lf 9371783744745506291740) (lf 127555698294953) (lf 127555698294953)) (node (lf 5167996941) (lf 9372063002007264231514) (lf 5167996941) (lf 5167996941)) (node (lf 7584210993) (lf 1098956382188912654) (lf 7584210993) (lf 7584210993)) (lf 3309923))) (node (node (node (lf 24740957921293) (lf 981891931620196380) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685058213) (lf 8855401018067335692328) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415315) (lf 141298250334244) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 1098962979259269146) (lf 2056315) (lf 2056315))) (node (node (lf 116560313417880) (lf 1080983764853276707) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094009373) (lf 9371864822732938641460) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 1157562556476244038) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 1044946171204288550) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104910) (lf 6198808653873847435288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468220762757857351) (lf 9372062992111659581512) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 1107962482066243596) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 103915460010125) (lf 8855220868584682405918) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 76974471299084) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 9224263827654508593166) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309935))) (node (node (node (lf 918820095555379332) (lf 927836086473162787) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16577454263) (lf 9150503889449974857772) (lf 16577454263) (lf 16577454263)) (node (lf 5973401625) (lf 1125990077601628196) (lf 5973401625) (lf 5973401625)) (node (lf 1144052310303523002) (lf 801730901007810596) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 117659959230598) (lf 7600743184681767469072) (lf 117659959230598) (lf 117659959230598)) (node (lf 8523341883) (lf 9371900852629469298742) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 1157559260223012968) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 1126034055449444390) (lf 3244303) (lf 3244303))) (node (node (lf 1315075283132653602) (lf 8043699234030272217112) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 8486466157489704943750) (lf 9372062994310682837068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 909804097925365772) (lf 136904835915945) (lf 136904835915945)) (lf 3162439)) (node (node (lf 7583703087) (lf 8855364983772758523934) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378695822) (lf 1157509776159227918) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104664461493) (lf 9076897040647423164430) (lf 139104664461493) (lf 139104664461493)) (lf 3375481))) (node (node (node (lf 96217938911367) (lf 981884780365135907) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622839) (lf 9297996778346138517550) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 7382286369) (lf 1794139) (lf 1794139)) (node (lf 69826975227999) (lf 9224281854147646013476) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10404369013426501148682) (lf 8855148803294062952464) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325151) (lf 9298077849736501100602) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 6567680478356856487948) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 1044932977467654194) (lf 3522847) (lf 3522847))) (node (node (lf 1324083581899038754) (lf 6862945485923151052828) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 8389238829) (lf 738668406764765198) (lf 8389238829) (lf 8389238829)) (lf 3277139)) (node (node (lf 1466419) (lf 8855220874082240544808) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 88520216395790) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537855774774) (lf 84669777625114) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3473789))))) (node (node (node (node (node (lf 17314365450) (lf 3408255) (lf 17314365450) (lf 17314365450)) (node (lf 1378133375436873762) (lf 7896026211044618059816) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1522266157846528083) (lf 1157560353694859278) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204310421719) (lf 7453286331179692605466) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 927837190414786694) (lf 1080966172666970147) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622825) (lf 7600977388355065577518) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694859) (lf 135250735710246) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711701987074490430) (lf 9224317882944665042980) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 119857371906203) (lf 7379454313390888255504) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564857) (lf 9371873833230728282170) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 6051225687487578062860) (lf 1056857) (lf 1056857)) (node (lf 3309861) (lf 909835983762571334) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241189) (lf 9371729701549977747484) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175256455500821782538) (lf 9298276022413756923988) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 69826572574799) (lf 8560027918612425900046) (lf 69826572574799) (lf 69826572574799)) (lf 3318163))) (node (node (node (lf 145140367032344) (lf 1143993478645309456) (lf 145140367032344) (lf 145140367032344)) (node (lf 101716973740197) (lf 9371846801737359360040) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368595) (lf 1157540563290570778) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445950812216) (lf 9002920919765170602010) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147990681) (lf 981897981551394894) (lf 12147990681) (lf 12147990681)) (node (lf 16845856947) (lf 9150666020136072118318) (lf 16845856947) (lf 16845856947)) (node (lf 120410684874907) (lf 1157536168196784198) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 1098976173398310950) (lf 2105585) (lf 2105585))) (node (node (lf 52231030431771) (lf 8043699229632225706000) (lf 52231030431771) (lf 52231030431771)) (node (lf 1663171) (lf 9371864833728054919240) (lf 1663171) (lf 1663171)) (node (lf 1712289) (lf 738667312084975628) (lf 1712289) (lf 1712289)) (node (lf 3506479) (lf 1044946171607187530) (lf 3506479) (lf 3506479))) (node (node (lf 1523884) (lf 9150566931048665137180) (lf 1523884) (lf 1523884)) (node (lf 121509793849485) (lf 9372081032898448162936) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011328954544) (lf 7748434229762512535566) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3342697))) (node (node (node (lf 9887797121271134789642) (lf 783713199668355102) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 34638307680295) (lf 9371927866530652176424) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 909817289648668705) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936701104218) (lf 909817289648685092) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 14429708441) (lf 1144034165206794330) (lf 14429708441) (lf 14429708441)) (node (lf 12685107357) (lf 8043618185729653817398) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 1157559258209747018) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 1044950569250865190) (lf 3514795) (lf 3514795))) (node (node (lf 270353) (lf 6862900447727854010392) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 9298086866831360507980) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 8560090967907697573900) (lf 16577781959) (lf 16577781959)) (lf 3440961)) (node (node (lf 61027123585063) (lf 9371765731446508404766) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858300615) (lf 1157536164304470028) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 9076707889463073259534) (lf 68727329169461) (lf 68727329169461)) (lf 3539313))) (node (node (node (lf 25839664226315) (lf 1144008871808172067) (lf 25839664226315) (lf 25839664226315)) (node (lf 3825655833) (lf 9298140892434703007788) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 141299189956646) (lf 5973286937) (lf 5973286937)) (node (lf 8389566557) (lf 7748524313849688014884) (lf 8389566557) (lf 8389566557))) (node (node (lf 1777817) (lf 7379400270195359711248) (lf 1777817) (lf 1777817)) (node (lf 8523341871) (lf 9150566945342316298294) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 135250735710318) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 9002902918560800620594) (lf 3424537) (lf 3424537))) (node (node (lf 125905692598437) (lf 6641539521041959993372) (lf 125905692598437) (lf 125905692598437)) (node (lf 663625) (lf 9298122896727891165262) (lf 663625) (lf 663625)) (node (lf 132506789159081) (lf 1098955282677874700) (lf 132506789159081) (lf 132506789159081)) (lf 3342663)) (node (node (lf 7583703057) (lf 8855419026968287068190) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 801718802353233934) (lf 7583965261) (lf 7583965261)) (node (lf 9150688575524852891828) (lf 7748371185964799000602) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3539321)))) (node (node (node (node (lf 1155205) (lf 112163272884259) (lf 1155205) (lf 1155205)) (node (lf 102266796671155) (lf 9371765736944066543656) (lf 102266796671155) (lf 102266796671155)) (node (lf 120410953392339) (lf 1157515274522755098) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 9002812833374113513498) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1140973581) (lf 981894683016511560) (lf 1140973581) (lf 1140973581)) (node (lf 67624193450035) (lf 7896134300734210031662) (lf 67624193450035) (lf 67624193450035)) (node (lf 121510733439179) (lf 891810593559330866) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118619838) (lf 9224416962136467374116) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1286173) (lf 7379472327789397770256) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 9371909862027747311674) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 7453178237092054122508) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 8560235114981610897478) (lf 3227943) (lf 3227943))) (node (node (lf 7046766629) (lf 7896026204447548293148) (lf 7046766629) (lf 7046766629)) (node (lf 120410416455883) (lf 9150666042126304673878) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740367253582) (lf 9224110705267177717774) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3490145))) (node (node (node (lf 1812062219) (lf 774704900767768604) (lf 1812062219) (lf 1812062219)) (node (lf 134702859460787) (lf 9371864816135868874792) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443449557) (lf 141297579835418) (lf 16443449557) (lf 16443449557)) (node (lf 136905775456441) (lf 945840591525789722) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295670937) (lf 981901273039798307) (lf 14295670937) (lf 14295670937)) (node (lf 4094124085) (lf 9372080992216517935150) (lf 4094124085) (lf 4094124085)) (node (lf 8191345281055680184474) (lf 1157552660871446598) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 945864778902454310) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613844549646) (lf 9150512881256066826256) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 178126521466952) (lf 8855401035659521736776) (lf 178126521466952) (lf 178126521466952)) (node (lf 1990885) (lf 801717702841647116) (lf 1990885) (lf 1990885)) (node (lf 3309875) (lf 1107996566927294538) (lf 3309875) (lf 3309875))) (node (node (lf 3020201997) (lf 9372080982320913285148) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769868) (lf 141303619682337) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16443662515) (lf 9076599803072016171022) (lf 16443662515) (lf 16443662515)) (lf 3309933))) (node (node (node (lf 112710479126669) (lf 981871586225446942) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407855654) (lf 9372062974519473537064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650899) (lf 945846092506480676) (lf 16577650899) (lf 16577650899)) (node (lf 139105067032763) (lf 1098968476816818212) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12282224775) (lf 1144046259834699888) (lf 12282224775) (lf 12282224775)) (node (lf 16980091061) (lf 9371846809433940754486) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1157552661676752978) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 127550731649062) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 8043537104443686584344) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 8855419052257054507084) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 7748524300655548481548) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 11879702671) (lf 9297996769550045495326) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 1157552656979132428) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407238955171892) (lf 9076743918260092289038) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3309941))) (node (node (node (lf 25840603750411) (lf 1135002771930857507) (lf 25840603750411) (lf 25840603750411)) (node (lf 8120639541) (lf 9372080991117006307372) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 141300532297766) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 9076689887159191650340) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50029859676187) (lf 6198817656675055681552) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 9298276005921082507318) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 1157560360539963508) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 8560199075189475590194) (lf 3391773) (lf 3391773))) (node (node (lf 810742502202318980) (lf 7822131141761518780444) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107668906183) (lf 9298140911126400680014) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855486620552901755048) (lf 6567734522651896659982) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293515)) (node (node (lf 16174686383) (lf 9298239963929923944478) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 1157533965415399438) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 9076536759274302636058) (lf 69827109511255) (lf 69827109511255)) (lf 3219847)))) (node (node (node (node (lf 13355835527) (lf 711647908310794256) (lf 13355835527) (lf 13355835527)) (node (lf 133053390700723) (lf 9150422822457658785832) (lf 133053390700723) (lf 133053390700723)) (node (lf 1089988771796639938) (lf 1157522971104264218) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9372063017957968232630) (lf 8560181047596826542106) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 82209907429036952849072140) (lf 963882476215304227) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107379) (lf 9298086850338686091310) (lf 12685107379) (lf 12685107379)) (node (lf 121510733373595) (lf 945853789087875122) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 9076897052742051069988) (lf 2105473) (lf 2105473))) (node (node (lf 10537361549) (lf 8855220860888101011472) (lf 10537361549) (lf 10537361549)) (node (lf 1515697) (lf 9371927876426256826426) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 9002704739286475030540) (lf 1810649) (lf 1810649)) (node (lf 3424553) (lf 1044943972583931974) (lf 3424553) (lf 3424553))) (node (node (lf 101166882300068) (lf 8855274910680699322396) (lf 101166882300068) (lf 101166882300068)) (node (lf 119860593516738) (lf 9298239996915272777818) (lf 119860593516738) (lf 119860593516738)) (node (lf 1974385) (lf 945833992576614414) (lf 1974385) (lf 1974385)) (lf 3195235))) (node (node (node (lf 15944059559947) (lf 927827290380066844) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416622757) (lf 9150512894450206359592) (lf 12416622757) (lf 12416622757)) (node (lf 12618104422856315822162) (lf 1125988427864424474) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445854497302812229816) (lf 9003056027753991962650) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14295670917) (lf 1144030862041055267) (lf 14295670917) (lf 14295670917)) (node (lf 4094074925) (lf 8043618184630142189620) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956382669815962) (lf 1107994370789785670) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 1107994367903711270) (lf 3285391) (lf 3285391))) (node (node (lf 122606218076303) (lf 9372062961325334003728) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 9371927884122838220872) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1044912086343532556) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 1108000964973805650) (lf 3408183) (lf 3408183))) (node (node (lf 12684992677) (lf 8043555122140730982430) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806795) (lf 1157515273583230988) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315731) (lf 8560181040999756775438) (lf 16846315731) (lf 16846315731)) (lf 3244399))) (node (node (node (lf 112711552835717) (lf 918826688060915747) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292339) (lf 7527172396562072010796) (lf 12819292339) (lf 12819292339)) (node (lf 5973401685) (lf 1098968479837356068) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663513274) (lf 7453286336677250744356) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 100066162573446) (lf 5756068777307456864272) (lf 100066162573446) (lf 100066162573446)) (node (lf 4228341815) (lf 8855364996966898057270) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1157560358258262098) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 135247849963558) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 8043618169236979400728) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 9298239989218691383372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361844068098088) (lf 9224263826554996965388) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3260741)) (node (node (lf 3288719405) (lf 8043699237328807100446) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 1157560353560641548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641205973) (lf 1098956382189502478) (lf 136905641205973) (lf 136905641205973)) (lf 3277175))) (node (node (node (lf 96216999387271) (lf 1135006070465789987) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639157) (lf 9150404811357684154414) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 141301337702438) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 909817292064899108) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 50031738740763) (lf 7600770206279531741200) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 8855337977568157040698) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 5682236762817187397644) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 9224281861844227407922) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682631049348) (lf 9150296715071022415900) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127557845983430) (lf 9372026966613175435342) (lf 127557845983430) (lf 127557845983430)) (node (lf 8389533773) (lf 8559982882616152113166) (lf 8389533773) (lf 8389533773)) (lf 3162451)) (node (node (lf 11879653521) (lf 7600842277067709333544) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 1157540562485264398) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923154006) (lf 909811792090546202) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3342715)))) (node (node (node (node (lf 4899282961) (lf 927820693310300176) (lf 4899282961) (lf 4899282961)) (node (lf 64325524299813) (lf 8043681228427855724584) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385299) (lf 909815645750247450) (lf 5973385299) (lf 5973385299)) (node (lf 2039929) (lf 9224263834251578359834) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252850316) (lf 1135019264605519907) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325107) (lf 8855401021365870575662) (lf 12819325107) (lf 12819325107)) (node (lf 138003676356811) (lf 141299190448178) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 909824986230177830) (lf 1056881) (lf 1056881))) (node (node (lf 14832345229) (lf 7527109330774125920272) (lf 14832345229) (lf 14832345229)) (node (lf 2105521) (lf 9372080998813587701818) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 7305649320498383061004) (lf 1777873) (lf 1777873)) (node (lf 3359023) (lf 9224480031222948347974) (lf 3359023) (lf 3359023))) (node (node (lf 1044936280432255140) (lf 7527172387765978988572) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5167996941) (lf 9372081016405773746266) (lf 5167996941) (lf 5167996941)) (node (lf 111225898279995991730552880) (lf 1107963581577871374) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342691))) (node (node (node (lf 42333143965709) (lf 1080949679992365084) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443154597) (lf 9150548923247225389096) (lf 16443154597) (lf 16443154597)) (node (lf 14564384979) (lf 801730904430362660) (lf 14564384979) (lf 14564384979)) (node (lf 69827377979483) (lf 9076897047244492931098) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 116560313385092) (lf 1080983770423492698) (lf 116560313385092) (lf 116560313385092)) (node (lf 8389107757) (lf 8855392017465150701620) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 945866983227408458) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 111058056986662) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 6862891440528599253016) (lf 1318945) (lf 1318945)) (node (lf 179225630408775) (lf 9372081006510169096264) (lf 179225630408775) (lf 179225630408775)) (node (lf 16443547813) (lf 1125976880844161036) (lf 16443547813) (lf 16443547813)) (lf 3506491)) (node (node (lf 846773498580074636) (lf 6862999530218191224862) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 801729253753634828) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 7748542316153569624078) (lf 2007157) (lf 2007157)) (lf 3342703))) (node (node (node (lf 918828891648401540) (lf 954857684640038947) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974287311026) (lf 9371864818334892130348) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 5973385289) (lf 1157562554194542628) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 9002812838871671652388) (lf 2072701) (lf 2072701))) (node (node (lf 117659959279750) (lf 8043465042451602014224) (lf 117659959279750) (lf 117659959279750)) (node (lf 4228309039) (lf 8855401025763917086774) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 1157560359734657128) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 7453376416366379712562) (lf 3440913) (lf 3440913))) (node (node (lf 1315079681179164706) (lf 9298077831044803428376) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 9076707888363561631756) (lf 128108608430249) (lf 128108608430249)) (lf 3211591)) (node (node (lf 3288703017) (lf 9150512888952648220702) (lf 3288703017) (lf 3288703017)) (node (lf 999912930287337614) (lf 738678859104550926) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134705544077493) (lf 738675003834531866) (lf 134705544077493) (lf 134705544077493)) (lf 3408249))) (node (node (node (lf 113811198697607) (lf 1144021519950659638) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622761) (lf 9371783754641110941742) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978131) (lf 10805428262) (lf 67626206978131) (lf 67626206978131)) (node (lf 69826975227967) (lf 8560235096289913225252) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 102815008792731) (lf 9150296708473952649232) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 9371864826031473524794) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14966972575) (lf 7305550241306580729868) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 9003056040948131495986) (lf 3178789) (lf 3178789))) (node (node (lf 1324087979945549858) (lf 8043537106642709839900) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 50033081294923) (lf 9150566961834990714964) (lf 50033081294923) (lf 50033081294923)) (node (lf 200119438671948) (lf 6567779558648170446862) (lf 200119438671948) (lf 200119438671948)) (lf 3293523)) (node (node (lf 32439284441139) (lf 9150368779262130241576) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 141296774529038) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538391) (lf 1098962979258679322) (lf 136905775538391) (lf 136905775538391)) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 102816619602099) (lf 8043600163634562908200) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823237144659) (lf 1125988427059118094) (lf 185823237144659) (lf 185823237144659)) (node (lf 135805995245751) (lf 7748434236359582302234) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 927837191354318991) (lf 1135009369000722467) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 8043699246124900122670) (lf 16711622809) (lf 16711622809)) (node (lf 50033349713947) (lf 141303753916454) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889951) (lf 1044925280886259748) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 981886983952629915) (lf 7527028265980833103888) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 8043735281518988918842) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 693631310979350540) (lf 729121) (lf 729121)) (node (lf 3326245) (lf 9002920943954426413126) (lf 3326245) (lf 3326245))) (node (node (lf 3288670247) (lf 6862999529118679597084) (lf 3288670247) (lf 3288670247)) (node (lf 1486230763086635018) (lf 9150566962934502342742) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69826572574767) (lf 738668411596603406) (lf 69826572574767) (lf 69826572574767)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 918817891967852568) (lf 1006739467) (lf 1006739467)) (node (lf 12416622771) (lf 8855355982071061905448) (lf 12416622771) (lf 12416622771)) (node (lf 134705007206611) (lf 1044923634571608090) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445145505848) (lf 9076707896060143026202) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14295474329) (lf 1080977167783411747) (lf 14295474329) (lf 14295474329)) (node (lf 138001260109979) (lf 9298239972726016966702) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855771) (lf 945864784204152902) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 1107983372787269670) (lf 3162371) (lf 3162371))) (node (node (lf 10551960966121102983182) (lf 9298077826646756917264) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (node (lf 9445732885817342951584) (lf 9002749775282748817420) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162419) (lf 9003056054142271029322) (lf 3162419) (lf 3162419))) (node (node (lf 1523886) (lf 9298140883638609985564) (lf 1523886) (lf 1523886)) (node (lf 120960239378634) (lf 141296773898254) (lf 120960239378634) (lf 120960239378634)) (node (lf 16577896691) (lf 8560090969007209201678) (lf 16577896691) (lf 16577896691)) (lf 3178861))) (node (node (node (lf 86321394720901) (lf 900827138461597726) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 9298239969427482083368) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967038163) (lf 909817295487451172) (lf 14967038163) (lf 14967038163)) (node (lf 1702429936701104186) (lf 945846087204519972) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 12282175623) (lf 1117024657037197347) (lf 12282175623) (lf 12282175623)) (node (lf 16980091067) (lf 9297996782744185028662) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 1107996569813041226) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 115456103563302) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 8043492068447412797464) (lf 1319071) (lf 1319071)) (node (lf 113812943986823) (lf 8855392030659290234956) (lf 113812943986823) (lf 113812943986823)) (node (lf 135255501365446) (lf 801717706868277260) (lf 135255501365446) (lf 135255501365446)) (lf 3473729)) (node (node (lf 61026049777679) (lf 8043618172535514284062) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 945844441829752844) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407239156768852) (lf 9224281842053018107918) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3178869))) (node (node (node (lf 25840603766799) (lf 927837185984806947) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 9150666019036560490540) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 108856349081633) (lf 8120901657) (lf 8120901657)) (node (lf 8389566525) (lf 8560181053094384680996) (lf 8389566525) (lf 8389566525))) (node (node (lf 1269787) (lf 7526974222785304559632) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 9298140897932261146678) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 141303753916526) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 9076689894855773044786) (lf 3490073) (lf 3490073))) (node (node (lf 125906229469349) (lf 6715326497336932417564) (lf 125906229469349) (lf 125906229469349)) (node (lf 729161) (lf 9371909873022863589454) (lf 729161) (lf 729161)) (node (lf 136904835670185) (lf 9076897039547911536652) (lf 136904835670185) (lf 136904835670185)) (lf 3162443)) (node (node (lf 11879702701) (lf 9150566932148176764958) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 801729253887852558) (lf 5436416017) (lf 5436416017)) (node (lf 9298262528114529304756) (lf 8560027925209495666714) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3162491)))) (node (node (node (node (lf 11074117765) (lf 119859854393379) (lf 11074117765) (lf 11074117765)) (node (lf 1089973376620331187) (lf 7379535391378320605224) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 133605361361107) (lf 88521021112346) (lf 133605361361107) (lf 133605361361107)) (node (lf 135805189939383) (lf 9076599809669085937690) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3288473615) (lf 1144024264971190307) (lf 3288473615) (lf 3288473615)) (node (lf 67623924949019) (lf 8043708253324154880046) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 1157533967831318578) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099733975230) (lf 1098968476817408036) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478164998020239958042) (lf 7527046280379342618640) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548465) (lf 8855419042361449857082) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 7748326142271943819276) (lf 1827025) (lf 1827025)) (node (lf 3260711) (lf 945864780781600838) (lf 3260711) (lf 3260711))) (node (node (lf 89464347826477860678582308) (lf 9371765730346996776988) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 981897982156300482) (lf 9372026971011221946454) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1648386740367253550) (lf 801718802353274894) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3514795))) (node (node (node (lf 5033287691) (lf 878304192388087836) (lf 5033287691) (lf 5033287691)) (node (lf 12148170917) (lf 7896134297435675148328) (lf 12148170917) (lf 12148170917)) (node (lf 1098999269854716114) (lf 1098966830100152346) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641238713) (lf 9002956948562189631514) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147990661) (lf 1080980466318344227) (lf 12147990661) (lf 12147990661)) (node (lf 4094124077) (lf 7600878312461798129716) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 108862456578118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 1044943972181000230) (lf 3227907) (lf 3227907))) (node (node (lf 10671579279) (lf 9371873810140984098832) (lf 10671579279) (lf 10671579279)) (node (lf 21743894600) (lf 9150548940839411433544) (lf 21743894600) (lf 21743894600)) (node (lf 1876163) (lf 891789696731234316) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 9076897073632771997770) (lf 3326259) (lf 3326259))) (node (node (lf 11068316686594672459788) (lf 7379454321087469649950) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120960038027404) (lf 725157614727577612) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846348531) (lf 9224173755661961019406) (lf 16846348531) (lf 16846348531)) (lf 3342701))) (node (node (node (lf 112711552868493) (lf 981891931754414110) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639155) (lf 9372080988917983051816) (lf 12416639155) (lf 12416639155)) (node (lf 135804653068487) (lf 1157540563961659428) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578660539) (lf 1107975676205776932) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14429708423) (lf 1135043453861691427) (lf 14429708423) (lf 14429708423)) (node (lf 12684992669) (lf 9371864823832450269238) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 115459526344786) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 1108013059601661990) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 7600842268271616311320) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 9298140910026889052236) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129453998121) (lf 8560181039900245147660) (lf 62129453998121) (lf 62129453998121)) (lf 3178821)) (node (node (lf 12819226767) (lf 9371783745845017919518) (lf 12819226767) (lf 12819226767)) (node (lf 122609439694991) (lf 141296640311308) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664576213) (lf 1044913186258354190) (lf 139104664576213) (lf 139104664576213)) (lf 3342709))) (node (node (node (lf 43433863536651) (lf 1144009971319816227) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825541145) (lf 7600869301964008489006) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 111061479538726) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606779068) (lf 9224263839749136498724) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 32437539397643) (lf 6641539514444890226704) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325179) (lf 9372062982216054931510) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 1157562559563251828) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 909824988646293554) (lf 3440925) (lf 3440925))) (node (node (lf 1026919682631073957) (lf 7895918118056491204636) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1044953874766045382) (lf 9371927887421373104206) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9150634525732254580904) (lf 7305604285601620901902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342667)) (node (node (lf 11879686313) (lf 9372026940224896368670) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 909815644944941070) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 9224110711864247484442) (lf 69827109511223) (lf 69827109511223)) (lf 3244411)))) (node (node (node (node (lf 1630343) (lf 774698303698001936) (lf 1630343) (lf 1630343)) (node (lf 1482805) (lf 7527172394363048755240) (lf 1482805) (lf 1482805)) (node (lf 1089990970819895490) (lf 891801247240732698) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9150697582724241866934) (lf 891797395997245466) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 97316511015053) (lf 981896874993221667) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107355) (lf 9371873826633658515502) (lf 12685107355) (lf 12685107355)) (node (lf 122610245066955) (lf 1157540564901183538) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056895) (lf 9224471005331995918372) (lf 1056895) (lf 1056895))) (node (node (lf 12684861595) (lf 9371729694952907980816) (lf 12684861595) (lf 12684861595)) (node (lf 1515681) (lf 9150666026733141884986) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 9076491715581447454732) (lf 1810641) (lf 1810641)) (node (lf 3375405) (lf 9003056051943247773766) (lf 3375405) (lf 3375405))) (node (node (lf 1044936280432255140) (lf 9150422815860589019164) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 7584211049) (lf 1044913185855160334) (lf 7584211049) (lf 7584211049)) (lf 3228003))) (node (node (node (lf 42332338626571) (lf 954848888546943004) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702591025317) (lf 9371873823335123632168) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856315822150) (lf 1157562553523453978) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854497302006923448) (lf 9076843004048964386842) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 98966516727940) (lf 981902372551442467) (lf 98966516727940) (lf 98966516727940)) (node (lf 4094074909) (lf 9150503893848021368884) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 1157560357452955718) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 1126008766681628710) (lf 3293443) (lf 3293443))) (node (node (lf 12819095695) (lf 9372080975723843518480) (lf 12819095695) (lf 12819095695)) (node (lf 47834058006599) (lf 9298239987019668127816) (lf 47834058006599) (lf 47834058006599)) (node (lf 133056343867586) (lf 76973196230668) (lf 133056343867586) (lf 133056343867586)) (node (lf 3424567) (lf 9076897090125446414440) (lf 3424567) (lf 3424567))) (node (node (lf 11611185293) (lf 7379481342685233922078) (lf 11611185293) (lf 11611185293)) (node (lf 44535523106831) (lf 76968364351500) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846315699) (lf 9002902898769591320590) (lf 16846315699) (lf 16846315699)) (lf 3260783))) (node (node (node (lf 112711552966797) (lf 981877083783626787) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322675) (lf 7600977387255553949740) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973401673) (lf 1157559255659610148) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663316666) (lf 7748434241857140441124) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 117658348617862) (lf 5829855753602429288464) (lf 117658348617862) (lf 117658348617862)) (node (lf 4228341807) (lf 9150512902146787754038) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 1157562557281550418) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 137447141654566) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 9297996766251510611992) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 9372026965513663807564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621357445551554600) (lf 7748542315054057996300) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293509)) (node (node (lf 3288719401) (lf 9298077834343338311710) (lf 3288719401) (lf 3288719401)) (node (lf 936862535504150670) (lf 1157562552583929868) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641074869) (lf 1107963581578461198) (lf 136905641074869) (lf 136905641074869)) (lf 3309943))) (node (node (node (lf 113809185431687) (lf 927841584031383587) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639145) (lf 7600896323561772761134) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 127554154201126) (lf 14564270233) (lf 14564270233)) (node (lf 69827243663455) (lf 9002920925262728740900) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 50031738707979) (lf 7895918111459421437968) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819226783) (lf 9150485882748046737466) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 6051171644292049518604) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 8560235103986494619698) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 9297870667660967264284) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766045382) (lf 9298276019115222040654) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8389533741) (lf 9002704740385986658318) (lf 8389533741) (lf 8389533741)) (lf 3195219)) (node (node (lf 16174686377) (lf 7895990182247599030312) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 1044923633766301710) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923153974) (lf 945840589646381082) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3391869)))) (node (node (node (node (lf 4899282969) (lf 981863889644052496) (lf 4899282969) (lf 4899282969)) (node (lf 11363464596172608782372) (lf 8855337967672552390696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6241820755) (lf 909811795781828634) (lf 6241820755) (lf 6241820755)) (node (lf 66528440393833) (lf 7748542322750639390746) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 936845490254913678) (lf 1144026463994478627) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819325083) (lf 9150548926545760272430) (lf 12819325083) (lf 12819325083)) (node (lf 122610245001371) (lf 1157559256599134258) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105599) (lf 945853783786012710) (lf 2105599) (lf 2105599))) (node (node (lf 8117414157133615939724) (lf 8043618164838932889616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105505) (lf 8855355999663247949896) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 7453223273088327909388) (lf 2105561) (lf 2105561)) (node (lf 3408175) (lf 8560235117180634153034) (lf 3408175) (lf 3408175))) (node (node (lf 12550791341) (lf 8043681221830785957916) (lf 12550791341) (lf 12550791341)) (node (lf 761933) (lf 9298276037806919712880) (lf 761933) (lf 761933)) (node (lf 140753663492304) (lf 1125977980355788814) (lf 140753663492304) (lf 140753663492304)) (lf 3178857))) (node (node (node (lf 42334217707533) (lf 1134992876326117404) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 8855419032465845207080) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 1157522971775352868) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979451) (lf 9224480007033692536858) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 116560313417860) (lf 1117012562409111587) (lf 116560313417860) (lf 116560313417860)) (node (lf 8389107741) (lf 9150566944242804670516) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1157540566511796298) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 1098989367538040870) (lf 3416479) (lf 3416479))) (node (node (lf 270367) (lf 7526974227183351070744) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 7822347340931912024140) (lf 179226167279687) (lf 179226167279687)) (node (lf 134155989721252) (lf 7305712370893166362636) (lf 134155989721252) (lf 134155989721252)) (lf 3350935)) (node (node (lf 1433647) (lf 8043591150937750011934) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1157522970164740108) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867093) (lf 8560199055398266290190) (lf 68727597867093) (lf 68727597867093)) (lf 3457393))) (node (node (node (lf 918828892453732493) (lf 981879282806915107) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515577) (lf 8043708252224643252268) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 97859890626593) (lf 8120901717) (lf 8120901717)) (node (lf 8389615733) (lf 9076599815166644076580) (lf 8389615733) (lf 8389615733))) (node (node (lf 1253401) (lf 5829873768000938803216) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 9150548930943806783542) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 1126027460996972648) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 7748524321546269409330) (lf 3457297) (lf 3457297))) (node (node (lf 1315079681447600162) (lf 9372026936926361485336) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 7047028807) (lf 8043744299713359953998) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 945832894944395276) (lf 136904835899593) (lf 136904835899593)) (lf 3227975)) (node (node (lf 3288702993) (lf 9371873817837565493278) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 88520215805966) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513108) (lf 6567779565245240213530) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3424633))) (node (node (node (lf 113811198828687) (lf 927843783054671907) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 7600959373956556062766) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978123) (lf 17247879206) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138711704186634747966) (lf 945846089083928612) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120409073885339) (lf 9297870661063897497616) (lf 120409073885339) (lf 120409073885339)) (node (lf 516153) (lf 7896134307331279798330) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 7453124193896525578252) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 1098976173398802482) (lf 3195173) (lf 3195173))) (node (node (lf 1324087980348203042) (lf 7379472334386467536924) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 43435877294091) (lf 9150666041026793046100) (lf 43435877294091) (lf 43435877294091)) (node (lf 200119438671916) (lf 7305649321597894688782) (lf 200119438671916) (lf 200119438671916)) (lf 3342675)) (node (node (lf 11289668611578937106466) (lf 9297942731852075089960) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 8855378520966094717072) (lf 1098966829294845966) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672215) (lf 1107970178647638042) (lf 140204444672215) (lf 140204444672215)) (lf 3539325))))) (node (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 133603213615283) (lf 8855256902879259574312) (lf 133603213615283) (lf 133603213615283)) (node (lf 185823505580115) (lf 1157562552718147598) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310323415) (lf 8560090975604278968346) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 927837191354310790) (lf 1144016568389681187) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1531963) (lf 8855355985369596788782) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 137449758998566) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889919) (lf 9003056033251550101540) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 119859250954395) (lf 8043537100045640073232) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564833) (lf 8043744288718243676218) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 6567734521552385032204) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162407) (lf 9076707920249398837318) (lf 3162407) (lf 3162407))) (node (node (lf 3825541159) (lf 8043591149838238384156) (lf 3825541159) (lf 3825541159)) (node (lf 1486237360156401674) (lf 9298140915524447191126) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129856700463) (lf 9002749776382260445198) (lf 62129856700463) (lf 62129856700463)) (lf 3408225))) (node (node (node (lf 1812045835) (lf 981868287690563608) (lf 1812045835) (lf 1812045835)) (node (lf 134702591025331) (lf 9150503887250951602216) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832804051) (lf 1157552657918656538) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955257345633878072) (lf 9224281848650087874586) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12147957893) (lf 1135020364117164067) (lf 12147957893) (lf 12147957893)) (node (lf 16845856923) (lf 9298276001523035996206) (lf 16845856923) (lf 16845856923)) (node (lf 138003407790235) (lf 1157540566243360838) (lf 138003407790235) (lf 138003407790235)) (node (lf 3187075) (lf 1125997771565187110) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613844549658) (lf 7896134284241535614992) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5704884297) (lf 9150512912042392404040) (lf 5704884297) (lf 5704884297)) (node (lf 2900002) (lf 9076536751577721241612) (lf 2900002) (lf 2900002)) (node (lf 3195187) (lf 9076843030437243453514) (lf 3195187) (lf 3195187))) (node (node (lf 1417261) (lf 9371927859933582409756) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 88521021857818) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846332147) (lf 801718806379905038) (lf 16846332147) (lf 16846332147)) (lf 3195245))) (node (node (node (lf 95117487743109) (lf 927828389891694622) (lf 95117487743109) (lf 95117487743109)) (node (lf 65425170161703) (lf 9372026945722454507560) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164807) (lf 909817293339967524) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702428837122097210) (lf 1044925280483065892) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14429659271) (lf 1135039055815114787) (lf 14429659271) (lf 14429659271)) (node (lf 12685058221) (lf 8855337975369133785142) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 1157560357721391178) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 1098993765584617510) (lf 3178761) (lf 3178761))) (node (node (lf 1319069) (lf 6420223625954293252120) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 8855401037858544992332) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 9076599801972504543244) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 11142112670088899641358) (lf 8855274911780210950174) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858267791) (lf 1157540562351046668) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768820) (lf 8560235084195285319694) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3228021))) (node (node (node (lf 43432789811215) (lf 981880382318559267) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639465) (lf 9372026947921477763116) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 108862456250406) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 891802893555384356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044376608779) (lf 7600761199080276983824) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325111) (lf 9150666024534118629430) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 137449758998638) (lf 6375989279) (lf 6375989279)) (node (lf 3293467) (lf 9224263847445717893170) (lf 3293467) (lf 3293467))) (node (node (lf 99517413499013) (lf 6862900449926877265948) (lf 99517413499013) (lf 99517413499013)) (node (lf 860233) (lf 8855419053356566134862) (lf 860233) (lf 860233)) (node (lf 9150666052579048063176) (lf 6051225688587089690638) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195211)) (node (node (lf 11879702697) (lf 9298140884738121613342) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 1157522970298957838) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040562678857908) (lf 738675008666370074) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3187075)))) (node (node (node (node (lf 1351813) (lf 139651063988259) (lf 1351813) (lf 1351813)) (node (lf 133053122248883) (lf 8043618178033072422952) (lf 133053122248883) (lf 133053122248883)) (node (lf 133605361377491) (lf 141297579245594) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372063017957968363734) (lf 7453376403172240179226) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5435957263) (lf 927853678659469347) (lf 5435957263) (lf 5435957263)) (node (lf 11584834534455804051482) (lf 8855364992568851546158) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510733439131) (lf 909824992068845618) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118423230) (lf 1107975676206366756) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 85837127663781805736280076) (lf 7379481334988652527632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 9150566947541339553850) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 8559982881516640485388) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 9076743949046417866822) (lf 3309863) (lf 3309863))) (node (node (lf 128104984289445) (lf 7379535384781250838556) (lf 128104984289445) (lf 128104984289445)) (node (lf 113263389532354) (lf 9298276023513268551766) (lf 113263389532354) (lf 113263389532354)) (node (lf 1648379043718479918) (lf 891790796242862094) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3539297))) (node (node (node (lf 5033385995) (lf 900827138327379996) (lf 5033385995) (lf 5033385995)) (node (lf 134702322573477) (lf 8043708250025619996712) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 1107974029354909722) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 9076743924857162055706) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14295474309) (lf 1117009263874179107) (lf 14295474309) (lf 14295474309)) (node (lf 4094124061) (lf 8855256909476329340980) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 141300532625478) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 108859033698342) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 9371927853336512643088) (lf 12819095707) (lf 12819095707)) (node (lf 21743960136) (lf 8855419050058031251528) (lf 21743960136) (lf 21743960136)) (node (lf 1990887) (lf 909804095509151756) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 9224480033421971603530) (lf 3391797) (lf 3391797))) (node (node (lf 11879686309) (lf 8043537107742221467678) (lf 11879686309) (lf 11879686309)) (node (lf 120960239378572) (lf 725164211797442572) (lf 120960239378572) (lf 120960239378572)) (node (lf 16577880275) (lf 7453376396575170412558) (lf 16577880275) (lf 16577880275)) (lf 3162479))) (node (node (node (lf 95118293049477) (lf 1080950779503992862) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669491) (lf 9371765739143089799212) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650887) (lf 1157552658589745188) (lf 16577650887) (lf 16577650887)) (node (lf 138005018534075) (lf 1125990074983694372) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 14429905055) (lf 1144052852273938467) (lf 14429905055) (lf 14429905055)) (node (lf 16980091053) (lf 7822347328837284118582) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 141301337931858) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 1126027458379579430) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 9371765728147973521432) (lf 319523) (lf 319523)) (node (lf 127007486173319) (lf 9371927886321861476428) (lf 127007486173319) (lf 127007486173319)) (node (lf 66527500509225) (lf 891789699415851020) (lf 66527500509225) (lf 66527500509225)) (lf 3195205)) (node (node (lf 104465417232526) (lf 7600959365160463040542) (lf 104465417232526) (lf 104465417232526)) (node (lf 122609439662223) (lf 1157559254048997388) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028053) (lf 9003056021156922195982) (lf 139104933028053) (lf 139104933028053)) (lf 3211639))) (node (node (node (lf 43433863667727) (lf 918833285130780707) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 7600878309163263246382) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 141300800765990) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609204125884) (lf 7748542328248197529636) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 50029725442059) (lf 6715326490739862650896) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819292335) (lf 9372080996614564446262) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 1126035157578367094) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 9002920932959310135346) (lf 3473693) (lf 3473693))) (node (node (lf 1026915284316102788) (lf 8043492070646436053020) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118761216090310) (lf 9150666037728258162766) (lf 118761216090310) (lf 118761216090310)) (node (lf 9150666052579047833768) (lf 7453178238191565750286) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359055)) (node (node (lf 11879686289) (lf 9372080983420424912926) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 1157536164438687758) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 801725399423041562) (lf 66528440148023) (lf 66528440148023)) (lf 3277179)))) (node (node (node (node (lf 2751668241) (lf 783705503086960656) (lf 2751668241) (lf 2751668241)) (node (lf 64324987412517) (lf 7600959370658021179432) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954113218) (lf 1157533966220705818) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9372063017957162926262) (lf 9002902905366661087258) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 114910844559501) (lf 1080976068271767587) (lf 114910844559501) (lf 114910844559501)) (node (lf 16845873339) (lf 9298113871936450363438) (lf 16845873339) (lf 16845873339)) (node (lf 138003676356819) (lf 1157552659529269298) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 9224480012531250675748) (lf 1056893) (lf 1056893))) (node (node (lf 14832345243) (lf 9150404794865009737744) (lf 14832345243) (lf 14832345243)) (node (lf 2105529) (lf 9298239979323086733370) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 738667307253137420) (lf 2105565) (lf 2105565)) (node (lf 3391789) (lf 1107994367904038982) (lf 3391789) (lf 3391789))) (node (node (lf 127555698237604) (lf 9297996768450533867548) (lf 127555698237604) (lf 127555698237604)) (node (lf 630859) (lf 9298276025712291807322) (lf 630859) (lf 630859)) (node (lf 7584211025) (lf 78072707858446) (lf 7584211025) (lf 7584211025)) (lf 3260771))) (node (node (node (lf 42333143932939) (lf 981870486713819164) (lf 42333143932939) (lf 42333143932939)) (node (lf 16443187381) (lf 9298113868637915480104) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748167) (lf 90170758316068) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 9224416956638909235226) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 116558702772356) (lf 981902379597906006) (lf 116558702772356) (lf 116558702772356)) (node (lf 8389107765) (lf 9298077846437966217268) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 1126008769299300422) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 945866977925742630) (lf 3318163) (lf 3318163))) (node (node (lf 14966579343) (lf 5829873772398985314328) (lf 14966579343) (lf 14966579343)) (node (lf 1468220762757857351) (lf 9372026963314640552008) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443580645) (lf 1098955282677284876) (lf 16443580645) (lf 16443580645)) (lf 3473719)) (node (node (lf 12684992653) (lf 7600842271570151194654) (lf 12684992653) (lf 12684992653)) (node (lf 61028197556295) (lf 88520081588236) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 9076689875064563744782) (lf 16309182643) (lf 16309182643)) (lf 3285391))) (node (node (node (lf 774704907479523460) (lf 918828887084204067) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16577388723) (lf 8043699245025388494892) (lf 16577388723) (lf 16577388723)) (node (lf 8120901719) (lf 1157560355171254308) (lf 8120901719) (lf 8120901719)) (node (lf 1135045111048782010) (lf 8560090981101837107236) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 117659959279768) (lf 6862873421732043227152) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228341791) (lf 9298086854736732602422) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 141302814326888) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 1108019656671526950) (lf 3211535) (lf 3211535))) (node (node (lf 10773132750418941878306) (lf 7527172385566955733016) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 8486466154191170060422) (lf 9298276018015710412876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598065704) (lf 8560199054298754662412) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342661)) (node (node (lf 3288719377) (lf 7896134291938117009438) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 725164211931660302) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664461525) (lf 1125977980356378638) (lf 139104664461525) (lf 139104664461525)) (lf 3342711))) (node (node (node (lf 113811198713999) (lf 954863182198259747) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639129) (lf 8043618181331607306286) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 141302814277670) (lf 16711884953) (lf 16711884953)) (node (lf 69827243663423) (lf 9076707901557701165092) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10404369013426501156891) (lf 8043492064049366286352) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17114325167) (lf 8043699252721969889338) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 639588115450806284) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 945853785665323058) (lf 3490079) (lf 3490079))) (node (node (lf 10846928735012546469922) (lf 9371657643955939688476) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127557846040777) (lf 9372062995410194464846) (lf 127557846040777) (lf 127557846040777)) (node (lf 7583932461) (lf 9076491716680959082510) (lf 7583932461) (lf 7583932461)) (lf 3227987)) (node (node (lf 16174686353) (lf 8043564134837543878696) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 1157552657113350158) (lf 16174948553) (lf 16174948553)) (node (lf 1684412239320891446) (lf 1044919782924927002) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3416479)))) (node (node (node (node (lf 145140366901264) (lf 1080943082922598416) (lf 145140366901264) (lf 145140366901264)) (node (lf 93091568025198314593337380) (lf 9150485872852442087464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433491) (lf 1157536165243994138) (lf 7852433491) (lf 7852433491)) (node (lf 66528440393817) (lf 8560199061995336056858) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 936845490254913676) (lf 963883575726948387) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16845889723) (lf 9371909855430677545006) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356763) (lf 1157560356110778418) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105597) (lf 1044932977064558630) (lf 2105597) (lf 2105597))) (node (node (lf 1302559) (lf 7527172381168909221904) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 9150503904843137646664) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 7748371178268217606156) (lf 1777825) (lf 1777825)) (node (lf 3440943) (lf 945866979804856394) (lf 3440943) (lf 3440943))) (node (node (lf 12483674284) (lf 8043735265026314502172) (lf 12483674284) (lf 12483674284)) (node (lf 630797) (lf 9372063014101892137072) (lf 630797) (lf 630797)) (node (lf 140753663492272) (lf 7305712371992677990414) (lf 140753663492272) (lf 140753663492272)) (lf 3211625))) (node (node (node (lf 42334217805837) (lf 1144000075715076124) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 9150566937645734903848) (lf 1499191) (lf 1499191)) (node (lf 14564384967) (lf 891802896977936420) (lf 14564384967) (lf 14564384967)) (node (lf 68727731871803) (lf 801730896981180452) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10671562887) (lf 1135026961187029027) (lf 10671562887) (lf 10671562887)) (node (lf 12685107381) (lf 9371927873127721943092) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 1157552661139882058) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 1107996566926999590) (lf 3449251) (lf 3449251))) (node (node (lf 270365) (lf 8043483061248158040088) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 8855365009061525962828) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577798375) (lf 7453286323483111211020) (lf 16577798375) (lf 16577798375)) (lf 3375425)) (node (node (lf 26941189316623) (lf 8043600158137004769310) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 891801246301208588) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867061) (lf 909805197436993550) (lf 68727597867061) (lf 68727597867061)) (lf 3482023))) (node (node (node (lf 918828892453707908) (lf 1080958476085461027) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655861) (lf 8855392013067104190508) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 97867339808806) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084797) (lf 9224173767756588924964) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1261056277933719577) (lf 6198808649475800924176) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341879) (lf 9298122883533751631926) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 1157562558757945448) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 8560181060790966075442) (lf 3490065) (lf 3490065))) (node (node (lf 99517413531813) (lf 9372080980121890029592) (lf 99517413531813) (lf 99517413531813)) (node (lf 598087) (lf 8855401038958056620110) (lf 598087) (lf 598087)) (node (lf 136905372803273) (lf 9076743917160580661260) (lf 136905372803273) (lf 136905372803273)) (lf 3260743)) (node (node (lf 3288670225) (lf 8043735266125826129950) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 78073982926862) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618513076) (lf 7305649328194964455450) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3449251))) (node (node (node (lf 783713206245908614) (lf 981886979388424227) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16711622837) (lf 8855337970971087274030) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905995) (lf 134151224066086) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711704186634616894) (lf 9002956954059747770404) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073901723) (lf 9371657637358869921808) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 8043708259921224646714) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 7748272099076415275020) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 7748542346939895201862) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 8043555121041219354652) (lf 1384489) (lf 1384489)) (node (lf 50032947060747) (lf 9298239993616737894484) (lf 50032947060747) (lf 50032947060747)) (node (lf 200118633070636) (lf 7453223274187839537166) (lf 200118633070636) (lf 200118633070636)) (lf 3359063)) (node (node (lf 1378131176279400482) (lf 9371729708147047514152) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1728595) (lf 1157559254183215118) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 1125984577425555482) (lf 140204444672183) (lf 140204444672183)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p36238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d47f6c2a30ca5302e34f869d0a5e194c1518c0a9faf3d9c3b94c0b83fa2ab423c8c0b1ec53f1e7eb84089ec7053c7accc951f8a3272605c5170a1e2ab4255869f0a5e0c240fe8c130a520c8c0a786a1063617742ef8215047602cc61e80090022073c5f381a10056069c534c0031eb205720fec5170a1e2ab4255832308f2053c350869f0d3a3d8c294852f0ca60a1c5348c0b1fba33442ee85df03fa08fc1228cd30a8614fc3098ca7199610bc7f68fc70e1e1adc3b08fca9fdb07145f98011016600227e3c14f1fde05e20fec5290a5e1a7c35085df042a17740fc814f0d4614742878317061207f439287270d4e1aac3a687090eb61f3c7f9825b19a63fb47e3842f08a2332c2fc85f706960d1c56981770a96153c5634ad38b1216145694ff38a5214bc34f86a10bbe053c29f8ccb02f63fbe0c1823b18993fb67cb8bf308320c8c18b830904b63f1c2a2801307960e3c1a9839506b60ca27eec52f0a52053c350869f1fda1024203842f083217747f78fdd04053fc60c4817a9f2f053c7cb4fef8d421a7411f82450c2633aa7f6c52f0a52053c350869f0d3a1dd43bd86ab0d6e1d6c3958203040208fc12282150bbe33ac2a1853f0c2632c466c8fe3885e3f2a605c6a10d3e333c67085dd0bbe106410a8fe294d30a1c2978479029e1a8434e8c0b14d2149c7c68f410f2e339411f86b30c261de47f5c42f08113fa61228fe788623f0a7f2c5bf0b7a3f8e1008fe19f7e101a7efc7830ef529a61438c0b14d23f7639486b30f2e3d5a534c2870a2e143c2558479029e1a8c350869f0d3a08047ed8fdd173a2e8c2c28583154e2dd40ce838b14d215dc5ab4fdd8b823f627ebcfd70a4d3f6e2e18fd98a4e101c7ebc7971fab1edc3bc4f8b801e05ca605c52f029e1a8434e8f8b0a8614fc6538ccb181608fc309842f1fa73f2c7e8c75b1f9f1aac7e6c7930a4d3f2e1b0833c9f17053c7c58cd29f8f14a40a786a30d421a742a08ca702f605f40bf857106b60cec2c3858915d13d8e5568f630b4e16b43278fc719a609147e54fc79f8e3f2e0a785270f261aac0d28709037a05f27e4c5270e121fac3c94fc788f2053c1228ceb1f8b3ea43598779083e101a7b1caad08f2053c350869f0d3a194c1438c0b047e09143088cd31f561a8434f87290ef208042038215083217847b14fc38812080c7dfc77b0f061caa7cbc1c502f93d8e20f8cea9817053c7a04aad88f21a7c34e831706120c942d984a10ca60a1c1518aad17a6096c6058f631f2d3eee3f587269f2f3e5c7c68cc69f2f3e5c7c68c309f2f00bc7b883891f1a3e4e67283b719693e360a78f8b848a3d062938f930405302e184831717a6096c1928479029e3d8c7b78f4097a71a8434e844b0c1d2ab634f869d0b66194c25082a3155a304c648802f08f23e2a556c5b309421a7c34e865308f23e341438c0b1f2e14a419285210a1e2ab410a8fbf047e09147dd800f001205cc00a8011033a0f445e94fbf955a08542d984a10d3e1a7432984791f1a0a1c6058529029e003c7df4fc18b862baa7dfc17102fe05ec7dec7090d561c9c1014fb5801e02f2556c5b309421a7c34e865308f23e3428b828718163e5c188831d023a2ab47da4fbb8b661a8434e844b0c253ed6192800f016e104c7d1c0c700112ab623c8f8d050e302c7cb832508163edc28b800f08320c4418e811d0a520a1c5568fa302de06747dd8aaf1f693eee0a7854300260d3c5e982451f3a07f27dac14f0d421a742a28613047e07f47da80110e4a07145fb8fb98d4e0d9c3a6832e955f14a435186a10a4214742a0836f0ae12ab629482870d461484287831b062e05c40b980b5033a066400a8011018a14fc1e88bd3048a3ed4557858715593ede00780089f6b053c0fe8fb382fa3ec67a187269f4708540bf815f1f4606827d6c1ff0e4e1aac384817a97a7145c29083ab198e300c5e983bb038a0e6c5414fa3850e053c0de81790e121aac39382009f2f0c942908517074a3e8a605c529029e3e5c6058f9d1f5a33ac7d7c24504053eb666186a30a42143c18d83170a8614fc1e88cb1032a3dcc66c83b70b2a28c2605cc0b1f3e31227d5c6b31f531e5c2934c0b8a4e1e5c3598729072e3e6c7bc802f18153e9e3928fa58fce1bea7d1c31b061200340da805b0342073c7d0c07300113e7e7cd8f9d9f26149a7cdc21704013e367c68cc08d9f1f9c3674f999e8a1da27cbc6a10d3e10a42ee4f9584023e4e3cb8f918f6e1ca27c6c4791f193e3e00781ba8d5b1ab40014f8d985600bc7c5c14f1f130e5c7bc4f878a7e33927c2c5f115513e0e2f78b769f031a8434f822f0bbd3dfe7b783889efb0e243b5c7830ed53dee1cb83869ef33dbc1c34f778d561c240bc4f75802600227b9cc55030633627b8c14f1edf1abc3b44f6d867e3dae7a887669ed31d947b3c7e70e993d96350869d088e183a7b1c0150892104c06c8f61815200227afc01100113d7611885de9eb7000c7acc6fb0fce1a927abc14f0a4d3d56293833f1ea71e4c7a8c7eb0eb53d3e6158cc1090a333a357c6af1e9b1e542934a6d8d421a7c5368a910b7e2a4a7a5cb6d0b0a2d9a7a4c449082d3d1e2bb857917253d163e887949e871fac3844f419936304c6488c8d005e0edc1c44f3f829e05f279ec15103f93cee0a881fe9e730c6c18b81949e6f148428e834106d9) (ReplayFast.packedGroup 6 0x85434f86a10bc2106415bc7910d4e1d34194421f8d3a1a7c5ad86a116b209ac15b85bf042a07fc29c8153113a1a4c527821f0e5e1af43ed862708c22c8c007852702e2156c3bc4a4f83fe1a8434e8b590d3e2d6c2df889d14161de42934a0b83f20c5c184853f190233ac12d898d848a04823bcc7910d4e1d3435081ff0a721a8c2b3822186b60cb20ffc6a10d3a2d6434f8b5b0d462d542ba8a5b03fe14ec0b48cd90b7e2ae20ffc69d0d3e2d6c44e86a116b2088466c85bf0cba16f466f898d0b6616d42d68ccb192e336c7d587290ef207fc2f78404931b1a7c34e8653050e0a8c2938f95192d088634f86a10442426a330c7910a4d08862dd869d0d3e2d6c0a986a116b2169c2d48cdf0476198455c85e1083209ac6658693066208843a6872f0d4e1af43b987db080a115c313494f8a4e3e641c247bd8d821ef22f3cafb0c7e2d3a2b8c5710a5215ba2f0c5e70a56178248cc00d001121ee18d86db862e0662090c69d0d462ba434f8aef155a1a743518ae90d3e2bbc2b98acd0d3a04844a7887b15960064850891882431b6c34e86a315d21a84576887b15961524230869f15de1a4c18d8311149e282c05580a51562263415b826b0c4e04843ed81bb0d7a054c8354a0b8db61a743508aed0d3e282c5774a4f8d3a1a8c574869f155a2bba505c5bf14150486018869d0d462ba43508aed10f62b2c2a484610d3e2bbc0908573123201345664a0b81562ac236dc69f0d3a2bbc3508aed15b21a8c574887b159615242908517062e15cc56683af006215d4527804d00aa24644c686db04de09ac5059077156142b635186a10d3e14dc2ee852f0acd21ee34e86a315d21a7c577887b0ae62b32855c00b138521ee34e86a315d21a7c577887b0a42147428b8575149e0ebc1b780531387005400447dd80160022090c69f0d3a2bbc15e84c10d462ba41f381e302861a845768693063a048236dc69f0d3a2bbc15e84c10d462ba41f381e302861a845768693063a16f422e81218c4e1f6c3ee86bd0d7e1bac36d8789021e024c28380e50242018483789c2a1530cbc853cf670eb142962448cbc8feb1fdc3fa50a18a420c7418d90a0a1472abc2b450a1809a027a84fc703213b1e0c3aa509b8476177a84cc32d212f149c3a690958fce1e42849c311061207f4154507d8b6641f2848c5b5054a084a847c52b042542360168384a11732e41db8ce8a11314ec7c0c5ab1f01421e00187790f6e1ac2842c12d0205420e290851d06ed420601087070d8f1f9c363507f9f9205f283ec69f0d3a194425281fca0131c44804833ca0f7112483a5079802a41d283bc1ed02be064a83ac32106b141ce1f8836ea0a7415c08841978332065c0f69052a0e3143c1ec506f8612143c09c506d8a0e19fc3ff8784a0d71cbc1105069828e0b0c173831e939f273c25550678a7205c22d1c6a30b4541963a082fea0c716542c749cf8822104c2d984ae936b273c03480671369273e4e7806514f9414682882fea0c3057c0cd505f83ce067a309c6130a5e185a82ec5b1042114ce2998008a0b71b143c750598d7e1f7282bc5070dd61fdc3c347178fee1c5a82ac14709a6015408e478b8d861e2c28350538a7605ca828c73f0fff20043ff4e839d06121473c504f8fee1cba826c22105fe1cbc3fb8740a097144c1bb50498b6a084a823c15f037541162b28636a0872ecc5d8831ea0830b9c0d2503f98b2316c18f46ed8222088437687318fbe1cc281ec5ad0a6940ee2d38534a073057c163823ca06f13443375035845a0842819c22d016940c62da85348eef1acc3bb502f8db21d72812c2bd20491c2e38586d98fa21b62816c323072540ae116820ea0530a8c0d2435186420d42341c69509ca1a0a813c6950d05409634b84c105fe04443a087f70dd5408e34d859b05fe1ef43df8744a0431ddc80fc7d10fd940760da8056a03714ec29a477f90021dfa3b7c8010edd1e963f387a4a0331a9c3d2857aa02f3f240bc4a13890e3fea508c521063a0c6c026809a941b1a8c3508a13141a15245084bd38b5e2f4a800d001067540563c18760a02708fc06d46bb8e22102435d877c97171a8c3508b8aa023000c35ac6b70d69403e1c48f6b0675403635d8710a0171c4419f90098d761d8a803c75b067d1b5e3f586d6a00b112400a80daa007106405e4fbd829e3ef40be4fb3829e09147d98faea0031d843c1870e9fe31c9c355c6ab0e123fc27ffc11f01b52b9e35186a10a9a153c5734b8b8a9a153c5c54ffd86c20cea7fdc4311ec70cfc20487698eb61fac3ba46b38fa21da20fec14f0d3e1a740fe86550ca214ac29785330b4e16b42d985b51ec6327464f8c95083e1acc2934ff9804e3fde1988c0b8e9a1a9c352c6a500051ace3c887970d4e1acc3a68779080e1014605842f08620e446468395002a0ca41ad83569ec7145c28e842d06220a1c0a7831d1ec63e3429387970d661ca41008f9b042a315c7da800f023a3fd60da81729ec7053c67582451ec53ebe0a78fae9ec73d0464e4c0b992212146094aad8aea293a0fec69f0d3a11e455681fd181614ac32982a31ec51c1635d87049ec714ac0a78c951ec614dc29d8c97187a3fce0c18f598d421a7c29387910f2e1a9c35986fb0ef2056c203821508321782605cc0b03fa145c2878aad09560c8c23c814f0a6a169c2da8f589fdf)) (q (ReplayFast.packedGroup 6 0x12c188869d0d46232c18d81bb09cf003c7af426586360c4482340c38bb607fa047c2570c25023634e86a30a420c6c18e804b013e24c404686bd0dd61a7c5d082bd0982145c047803b075e156a047c13f0221023634e86a3027e1a845cf86e1011a2574232827101bd0236025869d0d46148418e831b011a027c498408d8d3a1a843518b9f01862e3422b87870dea1a7c5d084c1027e1a4c04682fd04ca048406089ed09c6141c047812a811b1f6c34e86a3011a2b043508b9f01862e3422b88cb0d262bb405386230bde0484062c0c50011030e34e86a3011a2b043ed87410d3e2e8415e813f00961a845cf86930a420c7418d80c3019227b4090826505ba0bfc57680ab013e2e04498845d03be07743138a4714ce151c55c408d8dea1b8434e86a3027e012c3508b9f0a420c7418d84e712ba1afc27f8457171a030c06489ed02420b740958061013624c434e86a30d422e7c35f8457171a13fc37084e712ba09ac3a086f50d3e2e8415e813f0d26030c06489ed02420b7417f808d02551afe34e86a10d462e7c135869f174216fc34987db0c4e151c34e86a10d462e7c18d8317210606644af44e784d604fc23280de897b002c0da816e81631f7c37140918e860bfa025c69d0d46002c57d869d0d421a8c5cf809112ba09c4232869f17421a4c27384c1097212f44d48b8103fe02c40258ac1126216fc35386270a8e005c43d8a468d4f05043f086c30d4d139e34e86a10d462e7c048895d04e211940a080310d3e2e8434985210a1e0c74008801501be1b8437186bd0d7e1bac3c48a231352044c83789ed1646141c27383d916e52c8e34e86a30a420c6c18e809d126214741f2836f166d0246018869f0d3a1a8c5d086a1173e1a4c290831d06362c8c05f80c5018e004455889ed02422e3404e89a9027a099416e845709c624c426082bd204a02448294b2380161a8c34e8afb91960022576c69f0d3a1a8c5d086a1173e16f42df8b8101562b02558c69f0d3a1a8c5d086a1173e02945588b810b7a1a7435086a3173e031406381210c262e342f78cea95d304fc07584dd20ae043a56cc7e10dcb1e343724acd995632fc1db8cd694470af4088495f8d461a74511854912bd288e351869d14462cda55cc31b062e4182535c6f30f091b7637187df0f111b0636086dc949b0edc5bb46f390021bca3e7c7eb0f9d24ce1468f408eab05340a88c3c8d6f1a8434e86b68d631ac400146b7889e183a0cdc14f1f59065e0ff81970d6e1d5428e852106de066a3aac36715d91ade28e852106de1a8c350869f0a6e15c42b387910a5e426a0cdc6a30d3e1a745748b3a832f1a8c3508321033614dc2a085690ace05fc1ad81970ea9176e351869f0d3a24cc2ed8ba0832f065c0ff86b704761f7418d8311037624cc51546b782fe065c350869f0bc210640a881ff0d461a7c34e839f0d6e1f747db8bb28eab29340cb81ff073e1d545de891918792936350869f15711d560a6819703fe1a8c34f869d149a106435bc32f0eaa1adc38181590aee15e45d04a4d8d421a7c2f08231073e1f745de419b8642065c0ff819b149a029c0044a4d8d421a7c7b085e092bf153c52347798a7605c20cdc32106360c5c3bc8fb703351de6290851d06ee1a7c34e8acd0ae62cec4af801d1499065e3bc8197156229ac0ff831b062e066456c4aef872e331a56cc5210a3a0ddc56c4a238a96288a558c6a10d3e029405185e08ef3065c290851d0ef200541b74a6b802a1a7c34e86a117461a8c5d085210a3a0dbc3bc8aef1675065e0cb80050d461a8434f85210a3a0c6c18b8a6b047614ec2ef8171002a14bc0cc836f0acd29ae00281ff14d601645154a6b8d3e1a743508ba30d462e84290851d063a0c6c3c8809d149a004c03980750a960dbc5558b790ae2161c66b4a2b8d3e1a743518ba106360c440dd85db8aee29aa0cbc00503fe1a8c350869d0a42147418e831b062e065c05e823b03260054008836f013a42b457d8573173d065e0ff85db032d24ce351869d1455065e00286a30d421a7c290851d063a0c6c00a801106de02740cb85371561065e28e852106de1a8434e8317032e2bec59c8a4b003624ca57dc51d0a420dbc351869d15f62bbc523801b12612bee351869d15d315cc59b45db83fe08ec2ed80ab15d12bbe2a48aed86be32aa574c6a30d42148428e831b062e064c57490a306ed2ba618b831b03262b662b98acd8d461a744ae8a47003a2cda515c5730af2299a3bcc5370d461a8434f90ad0ace02c43bc46a78dca037a0ffc6a703fe1e4618b831b03251a9e34e86a10d4628ac2b8835b065a1d343538791113a149a565c331213e056a55cc5ab1eb9156e18d81ff0d3a1a7c5ad86a316aa0c440dd855a945707fc350869d16b21a8c5aa8ab91456152c627818118ed2ae60ff8f389563159c3bcc52f0bbd1bb609f86ec83ff07fc350869d16b21a8c5aa85491646151c841472f8a7608ec7c5421f8a420c7418d809e83ff1a7434f8b5b0d462d5410f8ab90e5e07fc34e889d0d422d6434f8b5b0d4615c41ad8779155b16f415bc2b70a4d296e34f869d048a33c4527c65314170a9c0fe477983fe1a8c29c86a10ad21a743bc821f1572282c1168c9c8ef31a7410f823b15711cbe0af855b8aea296a10fc6a10d3a1a7c10a81ff0a722274351821f0bbe14bc2b3852706b6) (ReplayFast.packedGroup 6 0x303c243828d08122c345878b130eea15242c187eb0eb60cda609cfe71826402464a4fe78a623f9c7bb900707620edc1c98cbd183e40262438780a00f053c7aa4f77829e1a8c3508c2b199e0a342438409161a2c3c3ba854b1eed3f9e351869d19ae309c665828d090e2c4c2048b0d0eea160c3f59006941b10bc18883090552143c28b84ad19aa33a461a8cdf191221ec5948fe7031228327f3c95f029e3f9c51e80f5090a2b9c6648b2f876240b251ec6a30d422cbc5c8854f14793f9e0a785830f0203d45734af586220c2415481a5037a2bd47cc8c631fce303a57ac31106120aa40d281bd1f32322256ec6a10d3a2bd456e8f9493f31a8c35089f895bb1484287860d1ec204b41e88adc95eb14fc350869d06220c2415481a5037a112c309823f002240248238f9918ee318c57a8c0ea0a70a346135047991230d45ea9025829e009c0be86b580061ad438750098a621f7257ac28d0d4221ec5948a0d150215342a58af49fcf05444994fad955e04927a9c0111ea52b7e184831704b61a7c6748c7d19ca326c667814f048a10c40908adf0c7a3eae31d8fc2971331cc60786730862121c5c44aaf8a8a14c418d831700222abc7db81929f33053c83f498d86120c5c12d8caf197232d4635898d19192b1e29380030d6a1e6237cc531063a148418d8011025a0024563807e824b1a8434e85210a1e0c6c1888309180e2f845f58be7029e3e140e783d9034a0a1c154812517e61be43c08f93885e2e9654e86128f03053c7e346f98a6211e4241839317dd10ce3518f92824b03940d28bfb0bd22e94298852f0d461a8434e83ff1f3218347b0841717de03fc1db89b714e2138c09286f90e961e04219845716ee2a442c28b6e94e31a8c34e8a7115153e66350869d1f2b112c3094f939f7a2b4c0904f859eba301a59cc63d15d52cd60de8fbc96572b442f68b6094731a8c51c4b159f26331a579cc971956336c0618fe719952a064af86a30d42292c31e8a0d162a153c5794a4b8d461a8434f8b34948b1a8c34f81750b0a291431d8a3c947328e45c58b2a92bf1a8434e804b12be292c2a68b3894ff1924810840893eb1a8c35089f493fb152c2a68a8093ef1a7c34e89ff13fa18ec4fb49f9954627e42a78a7e9ecb18ec7b14f618a6214bc25184169ebb0c2418b825b17f62f846018be7131b19cc4c64f53825a036a61ec12d0022002408080a101a92a7611f8f4093eb2a744fa854b15352ef6297821297671d6c59b4ae7867e000c3ad87eb0d512b762988ac9863a148418d801100120204563c00b013d280635186a114022b9c563854b15911dee3bd84088d7733c46508cd5048a10c435d817c95b733c47d98ca0941331dc0618a079f7a325a500c6a30d42281c5048549140128ce7e4817a814f029c0694a0395b6280c2a58adc946328c45198549142d292e350869d12be292a5cfc6730b212e3605080d294cf1a8434e8a6694fb1a8c3508a91151e152453e4a7196ca16145af4a6794ce2e342f685eb14e12e3634e86a114ce04842f78a9e970f0044096808697031fac3d84b79862e0c2412d80c3024128ee2a48a3a96e7091464a4b5b970e18f45c44b558a6214bc5aa479b8f36149a5acc189197d2d561088b3b802204b400480ad02012cde217833e966b2e74522854f16692ca6290851d06e92b1634f8121158618ec5624b238c8218fc37a4b03825a0422580cafb16da18f45b54afb8d3e1a7457f8b030c762c0257cc69f03fe2be431d8af69227160c489806713712bb6528863d14c52b662c4858700952b06615848919d12a860a7901693b31a7418d830917f62f6460383b709122fac2a181cf180619cc0258587154126de351869d13ba27642c289b695732d345a5857514ad2ac62938f53067529560ff86a30d3e2cfc2c18a550aea2d0a555ca7d165216145924921936a24822e6c5cd0bae14d2539c1ef013529ae277869094cf29cc7c28a9c86e70fec0fb809c86e30dc428d8372948f0b443364a2b87e21314292459b8d36166a511c69f04fe174431949ed8b62105a4d4c5090a1a0eaa4aec01100fd23462838a6b025512fe00790668223050c01d84bf0221232e2d483250852105236ec27108ca141c36e80de8deb1bd4008869d0d3e257446888cb0011257634f869d11a2002c4ae49998b5a194a4aec95d001125de804817a92bb004437a47db8a861f6a498c5b70a691f6e2d78f648deb1bd43ed88cb801e148434f869d0a2e0ebc5158b5a8fb71f6c34f869d11a21f7237ac6f50fb7005434e869f0a420c6c18e809d126a143c18483d9039e1a7c34e8b7900962aac2c3869f0d3a2de4555806917f51b7e3c686de8e870c74290831b01391d060f183e701251bd634f869d11a20022378c5a50a6e1bae29f85348dc7112406a46e1828209c423280df15b2189a362c78d0de11b0e2d2853486b30c84290851d06b20d4c35fc54106ed099613289a7133203cc4bb426584ca27340758b128d7b0c841e583928bb70c842d48f488ab71b1437c426581e203a44f44197851a3f0a061cc7719b6091464b408d8a2e030a025c04b0a2e0234061c521075d023634e86a30a420c6c18e804b013e24c404689a91196030c523801712ba0284558800881871a74351852106360c74025809f1262030c0cb869f17421a845cf8265158216fc5e7808b17fe))) (q (q (ReplayFast.packedGroup 6 0x326c6678cc1029e091452e49d98a2e143c25485430a821a841888309055227646788cdb193e30c480586f9051a2c3c2a58a0e93b30c4418482a90a2e143c2548543062e096c2a089d91912337c61a8cd5199232842428245140927662a18309062e096c2a0900b155e030c5c88bbc82cf023c2a085310a42147428b850f02ce29044ec84af16662b8c5728c069667059c28b850f011e27642578a410a86150429885210a3a300c572c013079611241bb835295c72b940b385170a1e023c4ec84af14821504339804b15c616545fb4ae380262b8a4ecc31b06122762572c08f02ce290428b850f17f6004c85c84af15c70f2c55ec44906b1290628b850f06360c2425689d9854206945aa81ce82cf023c298852f1e92023c2a18ae30a821a8434e8167205a0d0c1e58c0717f62fdc6018bf317b219cc243804b173215245994167811e150c57185410a6214bc350831b062e0c4418489d9180e322466f8cf1186a3354664801310f6053c2428009177a2e445028a41040a068c0b3903f030628fc7ac8b5a948314bc29486a10d3e177c676861d157a3f6c5cb49d9811e150c57185410d421a7c80589d919b63214669887b029e2ef45728ceb014e0a1c31e86f91482152c5cb4ae5829e14bc8448ff318ad2b8e18d8309157f0a84521c1a51606073a4eccae30ce6023c2a0900b13b221ec5218bbd1995276634e85210a1e0f5c5f789d916d9290e33985410a621a74009887b00122ef45218c7715ca2afc10281a302ce06046274abf8d3a230437a852f0a521a8434f85df157e3f6c66c4ae58ce614bc1098121050e2b9453f500b96f642946114b7b890e120c60f4ae3811e33a463e8cc1199e120c570c14f199e150466b85430a5e2b848448ff318a12b866678cd719ca1a8428e851719c21874216841f16f5281635186a115c62b842a58a04977b1a8434e804b1732152c5214b918d461a842f885ed170a2e4451f8347166315345984b5b8c3a33b2562cac516462aba572c6a10d3a19cc2f78b98955f1a7c0908ac50c7a2b9252ec1210d421a7c2418ae515c618f42f58fc28df31a8c34f804b172618f458641258d461a7c025863b16e1023e298852f0a521a8434f869d011e194c14382a3054e07f45f08c6302a200440048f9d040208542ef8c811f36003c61c408f824a1be4557808f0542095c5de49f7a1761d72047c1250df2023c557844b2001029e32e85270c8e407c3ca408f955e14fc28b850f095a023c6578cb91956329c60b848710f62ca42ca8a3c811f143c28b84ad155e14fc350869d10f627dc6448c35014e10bc04740a7829e33a429f8cdf165214c42978a5d0c1a083c008800916b63324816839107622b9c0138bd500a6029c0d04a5d92be1a8434e8613147208fc2c2858316b927de29f8b290a6221ec2979001085e18345de820f002200244fb819d014e2974566895f17d60edc2c18cbd183e121c51e4beb98fa333c6158f4f1982053c204802f210d029e2988011001240b403e80a694bb148428783d114ba402c63b8c2717d632fa805c6a3200e31cc60784870b2a2d9a52ec6a30d3e3d3c5b58b670aea29724fbc5310342059c805902d0722014c1d886a1217e42f452289f713fa27e285ecc77184e42f45e54a4592be28042c28a45147a31cc2438c0ea17f31f46158bcd217b053c0138ae6a0171484287831b06220f44041804703754006350869d011d2d768058f3e95571a8c34e8aaa96171a7c34e8b6316ca18ec5ae4b09a0023cfa57ac69f0d3a2bd45918b0b0c762c2285dc7d10f6542e61508b5497131a745c48c7ca16f333c5098c2a9f5b1a8c34e8ce5198e334c1db84831f5942862878517095a32246788cd5029e10c485990a1205942ce859908b199142d651e8b310a9a28fa859ccf119aa30d466490b1890a3fea857cf430e9d42b62b981fea147064c2b84b5ba1162d6a850c3b11ea9426e1ad817f0ae141ae6138cbf20af00bc244838897d7053c5adc02f15cd1be609285210a1e0c6c1848c0717c22fac37c853f039e2fec1ec8bf7034a0a845ec905708f22d6c1438bfb0a7e2fdc0a786a30d421a74309823f0a4e1e4c3ca87eb0fa21d6c38487ed02fa05ec3248ad90b0a0cec833c54f16dd415e29886a30d3a0e4c5f783b709123eb67a58a8c96b710bc0d28287029e1a8c35084790a4e1e4c3ca87eb0fa21d6c38487ed067e0cf43248ad90b062a8c2a7817895eb1a7c34e8b5b160d1be609286f9180d2b7605580d68df3300c5f58be1029e14c434e85210a1e0c6c18481cf17f60f640d28673050e1be41c98bef076e2db4150848917b11be623c86af8c920cde35787ec824b14c4350869d024a3eb456e8011066e31ac646814f0df2184c11f8933025a002457a80d49267323465c8933182d1be6653814f002214c4217860d0df204b400480d3208f028408184791f8d1be66538cb9182e121c7e3433795ba004429886a10d3a0cdc09680090df2184c06a823f01423f9c080895d050e06f47cc8c63201305447a046f98a620044004812d0a7e10bc30686f901a606f4050810308f23f9c04083b1200e31dc63e8c730b2a10242c78b810ee93f9e005821e98273f1c6674af581420404506c2871e810cde56e853f0d461a8434e85170a1e0c4418482a9095a06940de8af5047e184c2178a0d182631dc63e8c6318e6) (ReplayFast.packedGroup 6 0x65454dc161001128b6047806104060c2418d81cf13ea10bc2a18541145a29040a781c513f2336c533823f20fd290618b830918ee32144af85f10ce62804644902904b528b6047806104060c2418d81cf034a27d42a185410d420c5c6728ccf19ae257c2f585f11402096c5cb82a1148233a461584872169280e25381fc93eb080c18d8541062e066451683b1011e018410183090636073c0d282870a86150429889f5068e280c56c83bb13f232fc63b8ccb0726053c23c8a41192e030c7e14a41972e2902501c203068e150c2a083170612339463e8cd71406096c64d82451401280e1018ccf18fa143c047806106120c6c0e781a50a2e2e5c1508ce9095a30ac2438ae093eb28b4047806106120c6c0e786a30d3a27d456c8a9b0b062a7a4faca2d011e018410183090636073c2a18541062e339463e8cd713ea01bc555825b193609145014aab999e023c03083090636073c0d2831d0a2e143c5cb82a119d212b48378c2b090e2782516c2030636150418b8199011e018410183090636073c0d285430a821a745b18a2d068e2d7c4eb8c7719b6071454a86731416337a4ebcaab0d461a844eb895e96bf150463e8cd714e306245184a2d8d461a845168b5f16c229c42a58cd696c7023c03083090636073c2a185410d3a0c5c1a1834b143231dc66b8cdb038a299c54f825b0ce62e5c66f49d794622e4453e492793ae01944934b2b96562d92599ca3b19c923d6034806f11e9227e350869f0d3a2d9444f8b6116c629c46728c9b199e33a42f68faa940f143c28b84ad0a3a114435186a10d3a06f45038b5b20162da45b38b6d0bd616146724a0794e22bf467449fb8c2608fc7de42038d3a1a845998c03085e184c11f808f00c20c2418d81cf034a0a1c4fd853f165221ec10189f9140e31da101cb330a7e27ec43d8b290d3a1a84601842f0c2608fc047806106120c6c0e781a5050e2f640a781c51936335c7f882029807023c03083090636073c0d289fb0a5e1a7c34e8c030ca20a9c23c909318d631cc51f8f629807023c030830906362ccc0e781a50a1e14841ec89fb0a7e1a7c34e831105522ca443d8c0313f232ac66b8cdf19960ef454a8f65152527e635089f89807023c03083090636073c0d281a10a7e2f640e28b8b19ae183450c4bd980c20c2418d81cf0a1e14841ec86a30d4231f463b8a3f1556257c5188b918b0a419a5c5c50f0a42023c03083d90a7e14c40e28cd7140205d45188a0500d201bc1c78393142203fc4754a318d461a845184b33811e0184184831b039e143c29083d913f60c5c12d851d08a21a8434f869d034a0a1c599898d17122b7c51c8b5b077a053c0e28a67152a2a445498c9f19a618ec7f28fdc9667023c03083090636073c0d289fb054e2ccc8498a3e97130184184831b039e143c29083d90a3a11444c68adf077a29c2501c6a30d42280a5bdc4a70ca12d6e65c8b8b19e128e651c8c8494b7296c6504b559956336c2188cca94371a8450d4b3393f614bc34f869d0ca20a9c23c909318d62d6c6424a8d82a2325a51fcc6b077a31f24fec50f0a42023c03083d90a621a7c34e8393140a2a545498a8d14da18ec67649fb811e0184184831b147e073c287852107b214fc28b8b97034a0a84256902d140a2ccc306887b13f627f2599d001147d28165ec8b33195d27f62878517095a1a8c3508a8f15222a344f9900b0a96337a4fdc50f0a2e12b4290806107b21a8c34e89fb18d631f46398c89077a2dec7a549fb8a1e148403083d9038a32bc66b8f4f198228141dc8175145d27e64fc89fd13f615244f84a3f96aa32d404780610a42145c287831b06122e5c67883d9039e069415084ad205a3eb250dca3d147e152450d4b0b8542084a57ec69f0d3a145c2878b6516c62c2c31e84ad05422bf251ccc6b086231ca50cc6a1147228625adcffb18e52d5628e850f08a2023c03085290a42145c18d830916aa3e045cb83d9039e069415084ad205a2e245c8823f040a2d6c5ec835f18d632c40e28a6c97ef19cc32e86f497b30eec1de8ca2972f14bc34f869d1fd92e46297902a96ab023c030831b0612073c5aa4b8b886233525aac51d0a1e114404780610d461a84290851706360c5c0d29029054212b45aa823f040a15141ec902d17122d6c1ad90a29713143c290806107b233a46578cc114760ee45854b5b8a1e145c2568521011e01841ec902d0a5e1a7c29486a10bbe2d6c6358ca3196207141dd8a6c96b7143c28b84ad0a3a114404783bd21422e240e28b08947732bc2188cce94731a8451c8b8b14752d5628785172052069415084ad0a3a11440478a6716aa07146358b8919112d5628785172052069415084ad011e018429083d919d232bc81690b716670ee46604b2d9956337c6138a1319952b960a88202959719cc2ca804a943328e4596854b143127660ae86fb8a4e425437d4167829a2b2a047c52f0d3e1a7404781670ca60a8c15381fd17c2318c00981511f3a318c0a882870a6214bc29486a10d3e080410a85df19023e6c7db8c3882cf023c2a185310a5e145c28783170612059c12d8f8500262764224841715c60d4c1e58f53095d2b8e1a1835893b314c400980090a2e143c4ec83cb072612b4557c12d155d276629880130012150443d854306120c5c12d89d91ea604b41a58aaf9fce020252ec67318fa)) (q (ReplayFast.packedGroup 6 0x31ac64289d7122e3db20dfc17d06360c5c0df81c18a8206620dfc1bf0382023c51f814f02fa05fc80b41c1837e023c03083090636073c287852107b205f40bf886503820ed429f901719090ed618d86db02f907060df8b97011e0184184831b039e17a431085470a8906fe18e808f00c20c2418d81cf034a0a8483781a10a1e14841ec817d0a6214a435186a10d3e1a7418b8311124e281451f806900de2b641c781c1037e2ea46578a1120aa0ed447e88dd11f223fc47d82bd11de3e1c0ca8f8102be33842df88ec91df17a42f6854511de151c102902304d623b2493c08f063605f418b8927136214fc0cc49b1990a07146724927863a023c03083090636073c0d282a120de06845cb850f0a420f6410185310d421a7428b831113ea12bc1c78a1120aa26c4102892b125a17ac4db8926925b2774032892c9257276c032892a93eb023c03083090636073c0d0820302fa14c42978317082e26c40688161801205840c949b1811e0184184831b039e06840be852f062e41dc10749178d421a7448b8f830241245e2f585f115a918862878521011e01841ec86a115221a4c0f0862113fe245c5458205019229b4370894c922f1a7c34e8a95152629d44ff863d19122d7465c49138b2a32ba0bec08f00c20c6c18481cf02f90d668298a088697245c5ae43478d4628c41a3854f0a962c921a3c6a30d422dbc2a68b26868726c450c417d8406023c03085310d461a8434e831d034205f41a385410a86321466d8ce5038a27e41a189f30776331c1c7865f142241bc48989f4868f05f404780610a42143c1a58347190a14fc1ec8a3f13e631da1a3c34b02fa0694101808f00c214c435186a10d3e1a74290850f20fa0d1c84983d90cbe281454a89f315260d6429f8571196a33c4663835b0c7600b48074359811e2814101907d0d421a742a28cab19ae337c65f863b005a0e243b387eb0eb61c2419f8f97069f10bc11f8612868f023c0a7817d0d461a841a3853f0ae23e1c65a835b077a2ac21a5c17d011e148428e834b190a14fc1ba8bd8869705f40d281a10406023c03085210a1e07147c38347212615141ec8cd7069618345948f61140a29c21a5c54521262ca45c54347868e095c2a2434784061a8434e8f950a8905f61a3817d069e17a418b830904b6080c2248015034a023c030831d054241bc1a58358869f080c2248a668697080c298852f06960d3c4e0841282fb0d1c2f4808f00c21a74290850f062e0c240be83d918fa28fc54a81e10ce6096c5cb8c8882fb0d1c2f481a50406023c03085310a42143c18b830902fa096c84983d903c2281432fc4a3072505f6101907d011e0d1c0d280610a6214bc29486a30d421a7c29085170a1e0a845b085470ae20f641ad817d040a177c4fe84af0cbe0e3a4dbc0c9081602e232fc51d20e505f62878521011e01841ec820320fa14c429785290d421a7c34e8a6702fa078450283bd072632e420586730bba1bd45548a990b7a32c20f0c62114dd05f6533842f0a1e1484047806107b2080c83e814f0a6214bc29486a10d3e1a745d48caf19d20cf43ad87610fd61e0c3b3870f140205f40bc8393048e090420585dd19c218841da81e10bda1bd42de8a9883c31a8c350869f15462a9c0f0865e8c431a8434e8a950bda2a421a3c1a5011e1a8c35083470a8215c41ad8621136e31ac51f8c63067605447e849d7811e14bc34f869d06220c241548c0f0ca22d7c0158479071231ba4dbc5e906120c5c12d86a10d4615c41ad8541050e080c047907d038a424c4c68c9b048a26dc2178a8f067926de09082030a1e1484047806107b21a847b08a0515a2245e2f58ad48c430d1c2a0850f0a42023c03083d9034a1a7418e831b172e0a84837862118fa28fc64489b70ce6019404e892c8c430c740478061034a0a848378203172e1a8435183470ae20d6c2a0850f0a420f642a381a10a6214bc294869f062207145d48caf19d2275c217833d0eb61fac3b38a01071e0e4c5089055081617746708621040a032405c4621837e07040e286a30d421a7c48b8621145a01a403783b511fa23e432fc65f204528b634f869d145a2b5c2de8ace945b05d42f68a34940330ac0158a0519822b041c449d7811e01841018b970a1e14841ec85310a5e147428b8417095e41cc1c749098a42145c1a4c1b5075d0d1e2f481a5011e018418e831706122d84484825b140231f463b8ad9145a2aac4eb82a706920d1c83780da945b31f41a18a4116c528062f48309062e096c101808f038a112466b8c9b048a28041a48ae292132d842f4808f172e242463e8c7719122aac339834312bd242618e808f00c20694150906f04062d840d081c519ae242400a8abc9213023c03085310d420d0c1a78b6312be00242f58a2d031224225b0c5e90a892d7e101852f15c31a7c34e8a9f89421942547c75b0fd61c9c7d747d38f6e1f4a0aec14d02b91fbe3db87ee9383002405480d4936317c45004917921205d44e08065122d24264d88065121128b618e85210636011c04d49f38d461a844f98a910a962a3a4ffc6a10d3a2a542f58a9093eb012c554854b13fd080e101831b0a820c5c0cc8203145a0d2454f89f5085e0d62555c6a10d3a2b640e28c77190a3224339804b16ee152c51a4a9f811e018410183090636073c0d085410a620c5c1a1834f145a) (q (ReplayFast.packedGroup 6 0x2fbc58185170a1e18e4254869d2016307c37c828d0b062c4a103cafb1646081a299c50f011e18e429083d10d421a741888309050e0aa44c68a0515b20edc6488bef1f7a004411f8611155e14ca4c6c63906220c241548287029e1a8434e85270f261fac3ad834f067e06f40e2842f170e23be5d28be691db04944c58cd7011e2f4c6678cc10906326c28b850f0c7212a429083d111de081c5028bfb034a06f458186a10d3a30ac7bb828d11d923be0478bd3199e33042418c9b0a2e143c31c84a90a420f440a786a10d3a0c441848287055226345028bfb170e06f47de823f11de304a4c6c08f0d421a7c4518b6b16d214d47f285a519c1262e09281e1811e1a8434e81e09187183c21790068e13257c2c18a808c43197466c42078d3e1a745804203809616545bc4125840e080c192808f0a42143c18b83090a6a16dc12d81250cbe128c1ec8011025a00245c68102824b0c2418b8207011e0c9429a85b704b616a483e86a10a42143c1e88125199232846788cdf19da422c122861d15a90496290850f07a2081c83e808f064a14d42db898d06120c5c12d85a90d421a7c3108cd719ca338444f81250c3a2ce40904621829e1c2466d8cc7076e1882384c309062e096c350869d0ce62de40908245193a324430e8a4c824b16dc64d8f8d19c9030e290850f07a20c2418b825b158a030c44f859500961be43398b150249080e384909303fa06940de8203116f0624550489f993609146724709840e0c9404789308d7732bc65a8cab1972244c339804a840f148428e820706da1c2435d87ed0a3a14841b68709086606923f6c309062e096c28e850f08a20c6c3f646bb83fa1aea384c3230a2e143c18d830902c212a455f86bb8a2e143c19184a90d3a1aec6578cb5197219cc80588c28d77145c2878323095214841e8851d08a242cc805888b11460cd445b42078a3a143c228831b062e0c24103870904b60ed43f681a4876b0c2418b825b0a3a143c228814f0a2e0c440fe84ad131a06940de820303460ed465090b3186a33c456d8b5b0d760e4412280f120aa262a1dac50f0a2e07f42568309062e096c35186a115ea2b141da8c3119a6327c1468487161e2c342a58aa08e13023c29a86a10d3a145c28781610b56275c256889f0e11275e103851d0a1e114418d8309136f069461e81ce913f0c2418d820702c206940e781bd0a1e145c256851d08a2227c1c983b100f601f44db8b5b20262d724dbc20702c20694184831b039e143c28b84ad113e0e4c03e807b076206f428e845115ea2d5459480db10f608fc5508a810a9a2c2244fc50f0a2e12b428e84512166402c57a86f9166616545aa42078a3a143c228831b062e0c24103825b212610cc3f6cf53039d10ce84982a70a3a143c228898d15be0c2418b825b050e053c21987ed205a11e4579889f077a3d4c7c2489f931a1474287845115be1fb418b831b170e3e140e2819913e51fb6184831704b6147428784510a423d4c83844338a3a143c228898d15be0c2418b825b0a420f443f68ca119e2091421947ed8a2e143c2548adf06120c5c12d8fad14ba299c0908ad9076a227a103c08f0a6a1a8434e85170a1e058415085ab095a081c384ccaf196a32ac65c8c17194e32c4339861d090e2e62103c50f0a2e058415084ad011e14d4104851d08a214844db8207072606841ec807b00fa036a103c9b702c20a840478535040e08242d58287029e42cc4eb900b037a21ec0b685270f261e543f587d10e121fb40bc86470cba3dca4dbc50f0a2e058415084ad011e14d410485ab033a26dc3f5875b13ae0e4c1d8833b067e21ec1ad8b3316aa2d6c52289f893af143c28b84ad0a3a1144350852107a242cc8058fad14ce281c5668ad91476338430e8b84936f1e4c7ab49b1811e2f4a47fc5af054223fa496c5ad0ca1185e7a08527047e1e4c30b87eb176524ae15089278b6223fe12b821291fb0c6c18b831106120a1c0ce82011f3608547c5903e91f708fc477c42f0c2d23b621789fa869f1a8434e875b0e120cfc1a78f3e90eb0a9c32a4711990a0544635869f0d3a1474287845118e628e419f875b0fd61c9c3ba8409080a11e43888201050e2c8c32a8c888e231064350869f042a1784640861d0b862e3a36dcac5050e3ef2310cfd11ff915be34f869d054e280c32a43b588622dca0dfc539037d0d661438fc28687023c5e98c6318e6303c63b86a10a42147428b850f06220c241548c89095a0a3424386f9161e15241b68af08407337c1ac8c96837f0c6c18b8193037d059618d831702ca06520f0c5b10383095c30841bf811e1a8c35085210a3a0dbc2b7417d8686257a0b0c69f0d3a3fba047c08f062e05f418d81c0811f06fc101808f00c214c4290850f06360c241ec81cf034a05845028a3f0cbe424a0b0c08f00c20c2418d81cf034a0684287852107b206fc0be82030a6214bc18b83b50a7e188432f82a7131a1b6c0f080ff082e03340b046db8a7e023c03083090636073c0df817d02fe1a7c34e8c9f136232146638cf102a22a545498179005a18ec38883890e7a1db20f0c08f061206fc18b853f04b6018418d81cf02fa05fc35186a10d3a0c7429081e1122e0cfc3b087830e1e0274496892b0bda21d4569817b18f9188618481bf062e0ed429f825b011e018418d81cf034a143c29083d92126) (ReplayFast.packedGroup 6 0x303c3cc802f1ef90d2e48b86a10d3a2caa0bec17d018631dc5658c84832f3dac1c4417d818631f20b2c05300110496191853481a30a8425640c38d3e1a74092852b018603445278cb881a30344047814f024a030c4ee86a10a561a74308823f0c1e10bc0b28ce881a3030c092852b029e0c5c18480d104b6065c83e8cf119d2296c1a5817d085e05920bec0c3024a41f466f852d0a560c6c18b841709462ca4849817d0346058c0ca434b824233a435186a10a42143c1e88cc915a6422c1a54197832e0d3c1dac56f03f90d3e068851d0a1e1144184831704b6030c092852d08663d4c1a783b4832f1474287845106120c5c068825b0186065c3f68f53086614ce15381a488672d6c5c48f84832f07f485940d18186058466f853301860584678887b19be053c5948a1912be17c429386ab0f25030e092852b029e023c350869d01860344308860f047e10bc0cb8c8d17a6329c1acc5270f323d043c18b230ef5065e35081250a56023c34e80c3032d081e0e781a081870494295814f011e1a8434e80c30c22183c5e9823f085e0d641038b2318250d660a78164840f1a84092852b011e1a740618611047e081c0a78f411935030e10380c3034a06f445b8cd719b619cc5bc40c3840e030c849834f09460d62103c1250a56023c350869d0382081a0b2c43302ca0cfa219c14f1fa1081e092814f040e0a1c84781a50a4e08fc0de87931e863cfa103c20706b211e40a7843319ae336c30bc6730d5d10ce2198533885e053c7e94433824a21ec103852d0a561a8c2098b2912be28642998433066a160c0c48a1c8a67257c3508ce50bd610cc19a8189143d10ce20c835d06eb42a419d435981860494296852b205a0e4420a841707620e5420c842f067e1d641a3c7e70e9a0cc2103c1250a5a1474287831b0612114410382a1136d081e28780c30c7204942968517095a40b41c883b1072a081c18ec35d1ffa429c1964207965a336a061c639024a14ac0a7808f0d421a7428b850f0186328c06886110c1e08fc217820717a632342548ca71266120c1ac89d6840f1a84092852b011e1a7406181978382034631c86ba818718e4092852b029e023c350869d0a2e143c06186110c1e08fc217820717a612a4068898d13ae333c64d8cc11582065c61540d18a561a8434e808f0c1e18445e980cf01a2145c2878639095210bc11f852107a214b40a7831d06360a1c849810300120d1c50288ed0102011404f4347811e14ac350869d1185081e092852b0d421a7404781c10185059656c907e818718e428b850f02ca081c25790930185081e0a781650a4e1e4c3f5875b06120c5c12d85210a1e0f4431c831b040e0cfc19d842f122e0d6c7a98ce519b6073c7c281c514f9081e290850f07a228145668f85116e06f45c34165824a14b4295831b06120d1c1088165040e069459d81ce840f148428783d10c72145c2578207159a2ca43848374869f424c3f68432868f148428783d10c720494296852b0a2e0a84257834f082e2ca42178347159a0dd41db8cc70ce621ec4af43758a2e143c25786a119822b0443d8a1b147a152c59843478a56053c19f875b0ec21fac3c187670e1e41ac1a3817f02ca05ec11f820e869f145c31c850f095e402c1a78acd06ea0edc663867310f62ef21bacb3317d50d3e28e850f08a214841e8863915fa2ccc4cc8b54824b023c28b850f024a262c5e98533064614d42d68617069e0e4c25688fb024a023c4c58533064614d42d6861719be0d3c6748cb90a42147418d8309039e301c0e283bd06ea29f21a7c08f0a6a16b465c814f0a42143c1d883d9069e27cc0d2434f802216b465085a519da053c849812d00123f9c03f81bd11fa3eec1a74617824a023c29983230a6a16944c5814f0c2e32ac65885270f261e543cb87eb0fa21edc3d887a90e5223bc1c78395122619742bd48ef995e148428783b107b2004447781a5037a244c2c748ef991a053c1438f9b1f6e310230bc125011e14cc19185350b5a2f4c28b850f06360c2447781a5039e185c1c984ad11f704b45644617834a06f40a783b10c2d23be092808f0a660c8c4c58bd3029e1a8434e8287212627e44fa839308f203fc56488ef077a2fcc5f38f4111f61e02477c14f0d421a7429387930fd61d6c1a7833f038a10bc47749f5824a262c8498533076227d24fcc125011e2f4c29983230a6a16940a7869f0a42147418d831719ae33844fc83b1072611e4609865d03320dd419a8189144127e6092808f0a660c8c4c58bd3199e326c8498287029e1a8434e89f5072611e47c98f6293eb0c8c0a785210a1e0f64008812d00123f9c03f89f3837a185e7e7834e8c0b034c30280d48a6714cc0928617197227760fe89db854e22ea30bc5330a42143c1e88125011e2f4c28b8617117633542548cc919d2275c66f8c35090a422c4cc49d786360c2452149998d461a8434e8b6d16d22d9c2a58585154122ee34f869d1331185e2998125011e262c0a786a10d3a0a1c84982a71992328484586168a6714cc6518125011e2f4c65384831956145c2878639095222ec48986f8917714cc6518125011e2f4c65384831956145c28786390952053c35182871226029c45d86c3196123b65f78bf317ce120c7e14533931604940478bd311da14cc4c6c5170a1e18e4254852107a2081c50283b71922))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8a5b5cf5f02712da62da903496cb07ac2d04b6385ea04e25b0c59514d615fa5afc5b3094a10525aac35b0ad52cee007816e9673021c0408b3383d2027a598c3b707092cb6218833e96571acc1c24b298cce1fd483245518b2a15442f5858a964f0e5c592c331070e106423c8414962b09140bd4b09885e2c0620c841295fb129452e4afb864a002257ac2c703ca0c7a545c6590ca6131c5454af3978e2f1418f4ae99846308418f4ae38c3a155a56fc2451e752b6e30e85c695af07c42d04ad5842a05c2526c24502f605fc5264ad38fa61c32526ca4d02e12b46069846d08a12b3e11f817a959b10c419e4ac987da0d52340d0510d012b161b387c495831acc1c34abf845e083a55ec419155f11e42034aab885e1012554c405154f0d6c2178356954715041aa4a9f8026364a54ac44911860d5c1f58a9495330e5c1984a9586ae29741b5849695231ab452d86b3122d2a3e32c8651058a19ba545c2cb0cdd2a0613c8632943328642e54a7d86be1f1253ac32d213e0562539c42f067929c60c4817a94df109c20a491786b6245a24bc48d092e1492536c6570cde0c043484a6b8f4a198237dc6fb1469299e7d28a3494bb16cc1a74095812a015a52dcc0b0659293e80a833e949b085479d4a4787e61682522c3ed0b41290e80a833c948316542aa4a3f8b4e14dc29a49d9890a276251dc38514733da41964a3583020562518cfd1145f0edc19f4a2d9faa1022123c6f705fd090612382410e9128861cb894e943f11e42044a1b842e3cea2fbc5f70a9e05ea50cc2870f291fae3f5852694230cf4504c7690809281e3958f3a940b04b44ae4a0187ea02724ffc477017527f611c817293f708540b549f9811601024fac35f067927ce11887f6922f245c1aa49ed831605624ecc3890eee1efa4ebc2cf0cdd26de2028fbf1e751b4604586ad0da201024d8cfa702b926663a887990b01263620f840493171e2c403495f8cb6164c2bd49338226017a48cc0150642246248bc3b107091fde2da82a504211fae7ef84048fcf1ddc1c347df8b4e406a3e8c32113851f26396876c8f8b0e5c19647bf890a10223dbc3b9067d1ea62fc84090ce211e432c479f829a276236ec1410db91bb615a86ec8f1b12dc5744783829e3fa2370c6990dc11dc635090448c4f1a6431346258d321892087c13f021d043609f810c8cff1a5433f46818d2a1a0233ec6950cf9188e34c862282b305340ac4157829a055a0adc14d02b5024e0a1809281bf050406f46678d2e199a39ec78d0ee11bde3c686f680071cf4001472d8e7a1cb236ac73d0da91b3639e86cc8dcf1e0c37346d38f061b4a365c7830d951c863df87208e331efc38c47358fbe1cd239cc7f70e711e763db87c88f331f443d446d18fa21b423c7c7eb0f3d1b263f586c88f131f9c3e247878fce1e72293c7990a4d141e3c785068f0b1e2428347478f0e141a3a2c7850a0d0bfe3a382fe8d731d1417f40038d72000a354c6a90005049e09e8126825304f4094491382a23e6a100c151040105ee0a7817a82ef053c0bb4179829e05e2095c13d025523f634e8a6a91f71a7c52348ef829629ca476c32513d91d060a187409187005483d46b7811e1ada45dc46f20e5200613d90768fdb003480e47b38d3e40da3d8c27b2071027e0a5809e8133052c04c409d8296027204dc14b013504760a3811c871f0c8c1c745a18d4616822cfc6a30b3d1676351859c88270c942094411864a10421abc32106ad0d4e190835286ab0c841aa4415864a10521c6c32307190e4619183908cdf1a7c33746378d4218da348c69d0d2118d635086348c671a8431946318d4218c2317c6a10c5d04e60a281388d1f1a74347468d8d3a1a32345c69d0d151a2634e86888cdb1a7c336466b8d3e19aa334c69f0cd10dce0a583728f2f0b3482a47138fbe1c4a3cac65b0cad1d2617f850720b61d223c9c113020d1cfe39f82fe8e970bfc3a587488ef704b40404761802641d21a5c43106950f6e2938f450f650f561ed850d07a91d6e0178f888e9b06f40d24729885e3d4a38dc5a90a691c4644f8c7c8e13200438d46bb8ce63322357cf510df91aae0a789768c0b06ec0d041bf885e3f1a061c0c3011e1a8c3508605037e159a302c5210a3a0dba1a1c28702fb069c0d140c3818631ac1a189b102f915be15081a488671a8c34f814d1872422464084178cba1654463434382fa030c04786a10d3e1a740f083430b5a22ec32886110c1e0a1c23c823f085e318c639839382a23f0a1a5c4831ec50d0e287852106860f640be81e101860c6c1848c7d1912318c63981cf17c20ef40d28287069610bc7b18479090640b4637434b82a21a8434e8ba486870d2c191817d03c2030c1a18c8918c631cc0968151002200241c9842f06b2411c302435982a2023c350869d0c2208fc1ac439382a21a8434e8613187a08fc506434b8a2e143c254852107a2030c35186a118fa31dc6448c7318de120c1db8b6716d2152c43d8a2e82fb1a7c34e834b072605f42d98a9e82fb05f40618c8887270d2c1918433072611e420b80c318c628e463981511f8d10ce1d88417018631dc3888c62882f05f4061816119110d2e0be80c306950d3e19284168697148428783d10d3e1a7428e8317061231f46428c6f19120edc0b0825b18c605441a584510b66194423c84a50a4e) (ReplayFast.packedGroup 6 0x15440f086050c721bd45c881c1115a069c351869f118e15ec1ca833714d528b6350808f0d3a14ac2a886390c0a078437a8b910c1e07042dd85370a7633c42ca857b072a0e3c79c8f371495078645681a70aa21a8c34f81e10b2a28b44638f4d0f32407c2bd8a97872a29ae0d18391050e11e43234a2d8aa207842ca804b0ce622b40d3808f0cba15e42198ceb0a76315c3c0c14d1e9a198406190bb1ece0cb40d0835b037a305c1aa83b120c510ce2ca804b0c7614ac04786a10d3a183c2178433145a29aa219c6a1011e1a74295860f085e3f1c0a78432868f14ac047869d0d42183c2178781190107862a888ad034e14b40f085370a720d1c32e8c5503562f3c06181a1182e1f721a3c5510dea19cc28b81e10a6e1474302842d0a7222b4351869f152e33ac62b841f029a2dfc3308577068d2a5e061852b011e1a743508611047e078429c8537115a069c5528c55029a1e6c54b835917892a96295808f0d3a1a84307842f0a7203443aa8c1281a314ac047869d0d42183c45681a70aa218e430285170a1e309c0d180d120592a4e37a86a30d3e2a945494c278a721a8c350831b062e0d048514359837a06820f0c5510a56023c350869d184e16ec310867319b6183c217835903c2325a613c8ad034e154466c853b189e05340d18f810dea19cc66d852b011e1a74350860f085e0a1c1ac8f4d192e407c1508647090e309a7c0c52b011e1a8434e8575009619cc31d8cdb037e183a678cccb0a6e334263bc00b022602f20e0c6050f3214ac63b81c1192931de0a88f4c97b31e0454bcc770a6e3202456c52b1f0222b2535c6a1011e1a742958611047e183c217865d0c7a0e4c64e853b0eaa3ea2456c5510c0a22b41ca83910c7222b45bd8b910ce6023c351869f0a3a145c23c8cf119d619745358539085a315c20f814d16fe149c2c280c317b2305c54b4a6b8d461a7c66d85950afa231c5354cf18a6e14ec66d8c571943053461ec6611f4a27b25bdc04b0ae61bd2456c6a30d4222b433986f50cba2dec29b853918aa05343308fa51ece056484d832c96f7012c2ca86a10d3e188429d8c4f029a19847d28f6702ba0cc45adc21508321782456ccd3115a33ac29d8c57029a1ada456c65d0b021eac84e841f0661188602586f50b2a188235bc66116c21e9466d85810a6e197467545518aa20e4435b890916b51ade2a880c30d3a1a7c295865118b61adc4564b5b8aa2030c81683cb06360c2410348ad829a15441c88395205a0ec4302869d0d3e14ac3288cd50cc23d347b390bb115a069c0d081bd20c6337c1988537083e33b2456c14d16c2337c29b8c3d19d91546302852b1f0615444568b7b19e22d6c62d814d0cc20a840d18fa504222df60d3821502b92d6e66a86a30d42147428b853b0a7210b46768cdf083e165430e8b7c915b154430285170a1e058425645519f0611e4302852b0d3e1a7428b850f0aa212b43298a03050e22b429d875516b522b6351851d0a2e328464a8c9d16b61d5429c842d192e107c2ca88ac994305445adc79b0a4e1cb47ef8b5b1942318c29c8f85080e107c7a24f8599a2244c6264ca18a4e3f7c3cd872d18c640241008c730d461a8434f8409080e32842ca804b0be233ac7ed85c11739328666c8cdb1fb617c437a4b5b98c61a8434f8201042a178420c840718e515467c184790c0a023c5bd8cd519e232840a886611f9a3ea43c38b811faa1024203842f16b600541ab907506b60ec42a8841f19be14dc6764f838a563e0635b80c29efb053c7e48f968383023c350869d03812dee295869f0d3a2dea7bbc2a102113dce3398a7e811b1f740464f6d89460e427b5c3af0226040a4e6c63b1399181604786051186030a302c6050892030a5b1c42908251816296852b069e3da4004838b0946104c287831b06222704007800b16c618127b4c01501853d9667287db199d3d862178338854b16d434f869d0a2e143c1524f59811e3d5e2d985349e97023c7a54f4f838a2a827a5c3210a69156e1cb8cc88a0f156c28345f38ce617ca7a4ca6b0b013d1664081fd19d929260c181788a930d6c350869f149615342a48a489e833f5c20249db81861f6c28b850f0952276c2554cb987622d7265acfe1040132c620f8bd2995f05e4655d00d0f45329e11f8215041d0a963298651054a12aa56ac17f15a9328e0a68bd2991b3d9c1974c6b8762310683a842f143f287c8164ae18b662b825d4c7551f52149c7c8909d0662107c6268ba9192930f6350869f0d3a05342938661213a3e94198815d083e17042e18b91174530e61968c35a13e0572618d075081e40b2615d0150675308e29085170a1e0c6c81684ad025a027c0404c1786360c2400981ce931b10bc4c64c13883e1faa601c7ef0c912fae28e8517081610b25f3c1c502f12f86015901097b33f7c84e841f17b22a9c1974bd9883e100a5e9d097065d1d1e3fa8746808b0404022807e978f05442934bc5a01a3cfa5dec48308112a962c18aa497671f4c7d44ba9842e3cf25d2c14f1e992e6629981fc972f332c20f8cd893f300944fc421f8796087c04146d1804a1b425c8ccd30ce633525c7ccdf0ce6336a44fcc7d047e1a8434e889f171b113c3094b8b87620e025c4c6fd170b3d0c0bd4b798f1e155a5bbc32d214e0cea5b9c2790c692dbe26184ae96db06945b1c38f00fa)) (q (ReplayFast.packedGroup 6 0x226c1eb834100fa09bc3078b4913aa17ac22b84e1027a0b9462b86250fb21f8c3ff874b0cfe06a435b455b854a034434f85210a2e156c1d28b208ab715242a782a50dea161448680d10d3e148428b850f074a2d0c5448a2907ae01dc00d89248a9f0a9448680c301a214ac04786a30d421a7c34e8b710a9e183c1a08571149632fc1cb843316a5153e29080d10d3e1a8c15286f50a92145c1d28b5315de19cc2ad8397141510ce06883478a42145c1d242a5921a030c0ed854901a214ac35186a10a42145c1d282a5086614f42b883470096153c1cb8b51144a2cfc1a08b470bd6315c0c08c848a9f023c35186a10d3a183c1a08397167d0d1e1ad852101a2145c1d2852b011e1a8434f869d0a3a15cc0ff85850a9e183c3ed8341085a2a0c52a8b41167a06742de8653068e33b22a7c5750ae614840688517074a07fc35d854f19da170c62d454f8a561a7c34e865108f20e0435981610eaa3d32219c2a50a42034428b83a50a9214dc21985950ae607fc2a78743171d153e2a484330b2a14dc2b9852101a2145c1d281ff0b76030c295808f0d421a7c34e860f0fb6276c2178cf10ca2337c31d8bd8886710cc34e869f0a56194423c82a50a42034428b83a5121a0e5c3518897144d10ce0258537054a14840688517074a243406181db0a921a8c3508433171e153c35dc0d10ce618ec62b8aef029a289a219c04b0a6e14840688517074a1a8c28787db095210cc66f83970c762d2a219c51701a2143c3ed84a90a56023c34e86a10c1e012c29083a50d4610cc31d854f8ab62d445128a650a9e0cb2219c6a314062d9a152c0c303b603442a48c49029a1aec3ed82a5197a332432e8cc30a6e10cc65f4a03868228f235dc54901a2331c5018537197e165402586bb14171a7434f852b0ca603445058c6e940703440ed8c49029a1a8c3508a02854b1a7434f852b0ca60a1c328847901a2023c350860f0c221f6c217823f197a0a947e18c90868f19cc31d8ceb0fb60d1c6684a5f805e0e22513cf6f070124362a480d10d461a7c2908517074a24340ff8a270b062d4a486c3971219289e2a4852101a2145c1d28a2715b20ec4061808f0d462a1c60b835506b6297a532c897212d297e29080d10a2e0e943518897213128de1cb90988f0b41643c2490d8a922b641d880c301a214b4351869f0a42145c48686f51526160c60b83a516a60e7c3ee8bc2945b03440ed8c49029a10645e9490d8a9203442908517074a2434513c5832159243606881db1892053435186a1121a280e661853d0ae20d6c84c85790b8705343cd86610e0a3d9c0ae85c3065d243606881db1892148428b83a5029a1a8c3508537197e24342bc8a2516a2153c84c490d81a2076c62480d10a6e328465f43db87b62e7a448c35b065d1e0620f832e8be72ecc2f9467b9f5213967c88f3a856f112420941db81a214e429d854903b632fc2ca82b7197e330c35186a10d3e148428e8517173a292c30e836d198e1f6c65e842d083e2dfa15bc0d10a42145c1d2853b198614e465f8595056e0e7c5e1852b0d461a8434f869d0af21974664865109ca034429c8cbf0a76330c295808f0d461a8434e861d0b7e16f4663860f17d62aec0b48a5e856f1a8c3508a0316a2289444b85bd0a9e0ada0edc52101a2145c1d285390a76152429586a30d421a7c34e81db19b20e5c0ff80c30cf6336c3398cdf0ca21d0c5a98b51144e17ac5f58b468e871a7434f852b0ca211e42c183810d663d340b08a8c8cf714ac047869d0d42183c217852101a2145c1d285390a7614743ed842d19962e5c44887ea83b70e5c0ed44e5836a29920edc595009614840688517074a14e429d852b011e1a8c350869d0d26280c5a88a25112e09bc2a78b1d0e862eac3c08b4508ba12e40ed8ceb0c46183c3f08f37167e13941d9878a83b709bc339867b16c20aec0ed8b288f03106415b47438d46225c3508aad16a11526068852b0d3e1a74290851719821d0c66b878119ca152429d83a519c20e5c501865d121a33a2513c6a30d422d442de8b4494071a8c350869f16a628a42a58b56921b276c32847818e86335c0688cc10d461a8434f85210a2e0e941cb85490a76338430e889916ae289c5a886610aea15347b38a59065205a42e18ab48a93034466083970a42145c1d2874319ae1a8c350869f18a214f40a686611f4a3d9c54c832d083215242f082150f3e056c2ba854f16a11d0e35186a10ae20d6c29c8c5101a23304302c397065a070684e814d0a4d0346068860518a2053450181c10d461a843a185370ae233841ad8cb08e8718140688c51029a1d0c0d38c3d19ad181650180d10f0233a40e086050a3a145c29d8539085a2432501c74302c61e42486c6a30d421a7c6708cd7083e19745bf8b830a9628da3a1c0d10c0a145c28780c303461e044868395073e0e3c1c88bcd079612b43a180fd00b9243650180d10186148428b831b0016003c5e683af18a2027c0d5838f121a0f2c0458bfa9407030c0d08c17115b14b4004478181a214ac34f869d0ca2280c63e455180160cde29689c283c33e940ae41c18c0a333c068c605011e154445681a703c2034432e857919e2334429d8781189903460f088ad034e154431c86050a56023c350869d0dea2e44308823f145a33440e085950aee332c29c80c3034603441438ba88383) (q (ReplayFast.packedGroup 6 0x40b41c78c31095a3d7c0968c2300920202188c0c300960c8c18d83110612073c0d081a505521d547b6852113851d5618d83090186073c0d2828718e6333c5f981c51f7a08fc12280a119a51c6e0e28fbc8ddf0c8c7db46db8d461a7c2ca88c70a0d1b0643d89e68d2703ac4cb4605804a4042290c5210a2e014c1d7459994f229ec31d8a768ab742743e5454f801a017a23ec5cb080e3f7c3e54433865e427c0ad434782fe05c21a2c6a10d3e10145ad8f3a809f013c0a78c88854b1874302404f8186012c19180d1011e1a8c3508ac7009e0e54152838f19be0f2c2b38c07068a00943ee8bd4854b030c025804f072a0e3c1e58c07076233a47a690bb20c60714644404f81a2023c35186a1009e337c0b0c4330acd013e0618547011e0054027844921060d5a027c04b018633a40478cd51e9a149c5b090bb1fbe069c0d081bd18d6418a025c5990096013c18d831706220c240b0800f207d0586025804f00162f54349815303560a940b08a74854b012c02780d1011e1a8c350835b06ce159c66f41618096013c068808f0d461a840bf85690a9d012e1a380c3064211f42cc800b0b320c6c1888f8f0d2607fc061832101a2023c29a81a30c9e156c02586a30d420a92025c16103460a9c849804b0d82121460746c181860c84068808f02c214d40d18c950b5a0a1c66985ed20111a4e1cb804a8cef13a4172906c8c0b1654462454f99be062c62d41c183820cc2283cfcd0f1e290223ec0d11eb1115e15381a282cb1fec094c6c50219043e08787410d821bba028c0c301a23d2a027c04b072e05942908517018601441d281ff0ce60344351808f0d42159c1ad856902fe012c31c850f0252153c25487db190a013c3a787511e861acc0bc8ad9070104a60b285210a2e030c02883a503fe19dc33a80d10d46023c350856700961a7c349831b061211f4244863b16a62d5c2c285970b062a245a181cf00fa0d0403089d5169204f409484570a0d07fe5bd81fe8ab71a8c34f860514ae298c2b98a608a9f1a8c0ff854f0ab62d2c0ce8585150918160d386a30d3e3d1c2a7416580a2012c35086a3011e03442b3816506b6181462846b7829e28ca0b2c0c306423da47db4051818601443ed80d10642023c35b81650e3633aa0b2c16515961b6c35b805102ca03441b3804b0d421a7c290851719c216a42ee83a508320e5c19481ff0ea2427431d86b30a4e00041c346db80a2012c1cb86da8e8706f437cc18902f11b6e37a80c30d421a7c2908517074a2d5c2f5844916911ade32e86f5018601443ed81650d461a7c35b85950ce6231c7a6879915de15ea35bc0c300a205941b383ff0c721a8434f85170a1e3d9430e88cd1f9a3ea43c7879d0aae2b6c2e2817f042a10641f18c9b0b6e1adc10843e3842a034410b8c51001e05c20b2c0c300a21f6c66d816519b2197437a867319ad0596061805106420344047871a80a3014406183211ed21f72028c5170c72143c25480510a42145c1d5804b02ca2f2c014839b070e22547b741658a42145c1d5804b072e05920fecfdf080d0596351889516963de42ca80291799014629085170756012c351869f06360c5c18883090906332c579839b03fe18ec5a98595199d013e3e2804b809606f463780d1011e1a8c3508aa102fe15a45ac404b818631bc0a780d1011e1a8c350804b0ad205fc3cd900d159e013c35086a3011e0344025856902fe159c1ad80130d9a008c01080dd0112020c1a080d8809731bc660814f197e012c66380a1047e095c6488a0d0349012e2ca804b0ce62e64664404f98de034404786a10d3e1a7418b830901860c840278c9100a2332429a81fd13ba169c2d982a70a66331c12d8cc3197a19540de824508f23cfc090870f0e1a3f7c7c88409080e3cec2f58fc080a3013c64880c318de0c5c18481650fb6331c12d824500a105960618bef009e00546488c6f011e14842878317061233041eb81c520ea05940edc44f04b5059628b86390a1e12a40508cc7048a1b6a050c6a10d3a2e32028c12101861f6c66386731981013e061832118de0344047893102c2332406183210d461a8434f86930a2e143c2548cbd002a1d540b2810700120284028804f08f62c8c2408af916f618ec58b8b1912aa0f8c36e404f80a21a7c37c855b16f615dc576804f03b50146290851700a20eaa0b2c7550186005428b81610a1e12a466483210d3e0c2409c8c1f201605943c8887b0cba1d0c661487b962203a44d2479181860c8428b83110fba04723aac16119920a1c150900b0e86330c32e8647203e2e923a1c0c30642034404786d682cb1a8c34f85210a2e278c4f385730aea274c4d9816507551b5e2d585348d7711241a746b7854212bc20a45c38dae01c22ccc7d101850a961528b508ab71a7c0ff8b4d0c7a2be22a7c6a30d3e2ae20edc39f178503460ed85390f2203422a4cfa502b50a96350869f16ae15d452c41db90f603420d4c485080d034606886a30d4215242a785950352076c2b88397197d076e0d4839706b6153c0d485770a920a942ca890d0186076c068852b0d421a7c6248cbf029a14dc6618a2d0a4e1e6c84e8705065e057420f85c1197a2dd41a0841288670d6c84c41a98a920a9437a854f0b0a16542cc890d0186076c068852b011e1a8434f869d0d261484287855b08662d0c5448a2916ae) (ReplayFast.packedGroup 6 0x3a7c1cb836714752a364ee800d036a1a8c25e8a5902e6068c0d0830914f30afc53c4a3b800228ea544c5951d412a1e1538106950b0a9c32b4a3382a2053c1dd83b714663632541c1a3034229ee1748a7983ce013a535c9dd001e29960b9827b02dd298e00080410afe1b543d64a6186ce0cb252cc1b5001a12f413d817294af022c6c64a3380263a6242cc9dd036628cc42c89fc902b20544108575103d295604580209497276c0104a418cba28f6430883d00722082519c9dd036614e4185830d03460afc0cc8a2d801e05aa515c19902d528a622780d8944b06cc0d14a019402015a453c2c50345216600789dc875b21644528575114d0ea61d685150751283642f889710ae15d444d4a019402017a505c151029e3a8475386731d49217e42f85770ae6218242fca0b10bd20960a8814f1d423a9c4128e9e941715e4463431b86362772235c6110c3211ac31b4a0389f21a3a4eec14d02a2053c71f49db8d9a1d5a4eac35f0659274e27c86909367128452e4469834a0b040d04115852a045408040d188d203423bbc777081125f614b81a292ab09d4485490d921a0692498c1b7034524360d0890b83da0b04027490984ea013a41dc83b0072217a412c5950ce62322408c1af03411a8e0a6814f0d4630da3c8c145028e0a8408046a38d46051c0a4800f016d1a8e20c851f062a052c0a3830f0a46146418c8307029205343c888110d46410c0058059016a015c1ca8231034e0cc42168c530f660e943a885b70f32160432e8c5909420a8c32b48118296051c0a8889f0fda2eea3c8c14b0a461464018879110220ebc1cf88251031227e0078147029240ca43ac711066120960a48825001e051c05a815f002e214a415c2a3095920460a6814f186d1e4601887db0f210c7e2a1831e8fb7146429183ae8f23052c0a3879110ae205401d882a8f23052c3c8803f0f8b00e440c47918296051c418803d10211dc600580568df7002c05b46f5834e1bd45f28025177606d437d47119fae101a37dcc3b00021bec62f46f5829605144ae8c5f033a06f40a281470e222eec01386f48e23069c0da8c3b030205e453387068deb040460846a382a2053461d46a1828e052405b469f8b6e104a34ec3ed0c9f07ac2d1462188ce13ce279808c8b2316d41084531845e0832292c09f03d20682290c46b0c69141628085030a0a18f416c8b288a3b112c2d784128a2f0a0c3b8426b84d616fc311450f859e19b224bc497007600fc485449792fa00f447143e383ee027a1dac1890aae32ac0bd4345801602d218fc015089e41d218dc5391f150c5e298852d0ad10c4625083908613068417481a2843f131426584148407017c02c81ef0139012e0258af483ff012c54a41bf8096125a068c04b1455030e0259068811b012c292404f863e012e025804f15c20ed40468c72811f00ac563408d809e023c068804b064614d42d683b5190a080c027808f01a2012c19185350b4e18e47a2804b009e0ed40ff8c63083e1a7c027869d011a0a1c32a8479080e3f540a88fa8811b013c04780d100960c8c29a80c3037e193c1c8801500960c8c04641bf809e030c34f869d034a195460b8479037e087c20f8cb4843f012c19182171f6e31420dfc69f009e1a7432a84790186069460b8151011e087c0df9074843f1a7c027869d0caa11e40d281bd076205447e6852720122e047ef85910be21022101c04f00961a7c34e84a710e907fe025804f06460344047903082c311e459740a1872a01461d8838e809f012c028831b0612030c05081cf0342145c02785b70a1e15bc25683910a42048619189c28143014402785b70096030c19185170a1e0f2c009902d071e12b400482a10a42068a027c31101420484101831b01a21a8c04786a1062e15a40c9817f02c2054402783091f9a149c7a18fdf043e073c7ae81a117ce2424642867303fd087e061804b011e0f2c0098c408407048418883ff00a202842dc816102a2013c02586a10d3e080c5c786730b2a32145d2879b0a4e1e6480f872d1fbe1b6c31e863b04022d6c203412186220ffc02880a10b720c5c184825b02c2054402786a10d3e33943888c7d02423e343cd85270c7a1cb47ef8aeb0bd60d12050c161018601442d280a119c2227c63e815120123f343cd82871e861cb40d28f3b037a0f8c0bf8176814301442d2816102a2013c061851d0cba087c310863d201208fc050421f9902030c02580d1011e1a8c350831b062e15a40bf8193154206f40e281a117fe06d4009821e8a3b034404786a30d421e442b4817f0a3a1bd4027804b19022e943cc901f1542161436d4791809e012c28e8cd90b2a19847a687a5203e1b6a28ec04f0186012c18d83090cc21e9428e81a70b020e541c8838f08f20f2c05381cf0eab0a1c0d2451d8186012c027831b0612068c0d08287039e029c1e5847920590586188804f00a2012c068808f0d461a8464d8c6302c2169464e865d174a1e6480f851d0ace325c2ca86db8afa15ec0d38a968a3b0d6c64d814f1f9a3d0c28e8c9703121b6a28ec6f5193a326c1ff80d1011e1a8c350869f0a3a145c2b4817f085a05e420f858516fd058664d8c63029e013c068808f0d461a8464f867316f60584101431180a2013c1888c9b192a16a42d78c9d17ee327a188c04b01860144191808f0a2e143c18883cb0026)))) (q (q (ReplayFast.packedGroup 6 0x3a6c14b8a95046a0c8c4ee83f3077e40b426284ef06370d240d1831b0d1d0efe20b84f90d1e167429c903c852f08d40a8814f00823a6c14b838b07d2116c1df8151029e0fa420b8ea713ba18bc36985390d3b1a7440885a28da705440a780411d360c8c4ee86a30a6a193c2658349075e18b60d081a30612214a20bc53f0b390efe0a7815100823a6c1c583e908b63a9c191862f082e132c1df864f0a6a14fc3168e9e8c9f05440a785a50b5e3a8c74e865d083e22c21dfc151029e0efc7504417829e05440208e9b07160fa422d84168c5f1344453462d829e05440208e9b07160fa422d862d09a218bc544892c8c5f053c0a88a89119118b60a7815107d2105e4ee8349082e068a22dc9dd0d4616b4328865909a20b1414f834903420ebc337853b10a50a5e11a814f02a2010474d832313ba40b426282970346069c1a483f507e20fcc22d85ad0ca6196c4eb85810de21f7c3d58e9f0a86427474c862b86ba0cb222dc14f02a2010474d8ea113ba068c0da8d2b035e06cc0d2902d098a0c8c3518ea70a1e116c2ca8e9f0de217b4751804f0cba073452b88208bdb0644315857088b7220c464863d118d0efe4ee8151029e0efa14bc14f02a2010474d902d098a2774351829706920684174831b075e214c29c864f082f3a840a781511d4e27741a481a105d21a8c1d788a710a60efe29d85391d46105c74f431b82a2053c0208e9b13ba13141a481a105d211e435184a1075e3a74429853b1d460b0e20f8874852f053c0a880411d3640b426283f507420fcc6958869033a3a841618297054e192c08e83ad06362052161c14f02a2010474d83f31d4221a4174819d074234ac1fa902d098a229c1d6881505860aa407e831b947a20ec2ba858310c50b0e0a8814f057e0b0c18d883b0b2a3a7a11ac151029e010474d89dd11fa08d41df82e9053e0bac14e81a11bde1e5c22d838b098a21a41f9834888b7282c42888c101d620fa1dfc23511fa05440a780411d3627740d181a505ea116c81683bf07d2221c42888c1069203cc26981051bdd116e0a8814f046a010474d81a5039a36344ee81a3036a34ac17a81a711fa0e2c262834907ea0fcc22d8a8d029e05440208e9b07163a840d18a0b094e37bc3cb858310fa20cc074884688b7298c427806711490efe0a7815100823a6c0d189dd205a0fa41a484d10caa3a9c15288850c7621fa152c63d0c8222fa11ac151029e27740208e9b046a068c0d986a3035e013c0d288fd1d42073c03082a50b26165474f83bf09a61344262902d0caa01f4505810504ca37ba1dfc9dd032214e40a8814f034623f41a483f10ad615c429785410c5a3a644eb865306be282c44642a5829e054475089dd00823a6c0d181b51a5606940de81a71d4a317463080010afe298c3d387ab17021b4c84e8fdf0b1a163c021832d066219e450583b107be116c25d902d0e8a11e4250876f1d3a0efc19a8408846b23f40a8814f1d4a010474d89dd046a17b428d83f507420fcc6958869033a209429d85391d463a7c31782a51d4121a60a8814f1d422166549885910d2162445248598b0a160c432482582a2053c35181a114d621640278ea103963634045881f1046160c40d45ed829e05440208e9b205a13144ee86a30692068443b8151029e010474d89dd205a13141a481a11d4a14ec29c8ea3075e3a7c006861d0bda193c54488c48bdb18c413f828302d508d647e8151029e3a940208e9b13ba0fa42f68ea71156144c1d184d30996134469582350a7614e47518e9f0c5e197430e88cc846b05440a78ea71d4a277435188af034211a40d7804f046a3a8c32e8a0b119d08d64ee82350bc218b42ce8824915f1a8c0ce8a6b10b2013c5058b6503d2218c41f8039102922ae0a8814f13ba0fa41a481a10bda23f475288ab0a721a7441248ab93ba0fa41a481a10d4621de42983ae906b0d7c19d45ed87d223f44ee82a70bda06d441a88498a120eba2f6c151029e0a5c1f480411d360e2c47e89dd0d4606842f683af10a614ac29d87b30ca117b60a8814f1d4a144c26584d10ca214ac2d985a714d63a74751863304b6107c45788770bda22ca41ac14f02a237bc1f480411d360e2c19189dd036a1e5c1d784cb09a219442d985a71d3a3a8c20f8835115603ac424800f16d52a5e277864d0d1923f60a8814f00823a6c54a89d311fa40b254ac2f705da0692549c8a91192161c4364a8d91522144033882294f70bbc8204a798caa28ee32c85a70cdd229e28788a70cd924b633888b902a2053c463863b125a3a9a519c323001103461c7902d06aa41d427580d0911f0e64196404182a2053c0208ea114660edc74c83211f6e2772421c06900ce210a020c00100822a643a883971655214e00681b5097a296453c81728e8f1d1c333480b8906101a2e3c005034606840b7817314ca0afc53d404186f22a340a781511a560e6451d8a9300020e143b287891ece1b3c1d4888f008229f474c404182a2053c1ad8d2b13ba2a54020800f13ba15040b78173031e291410a885702a2053c44b8a0d0ace15d430d85d10b8e3a8a020c151029e202c4ee8001034e0104045801b1b1a214c0098a9a952b05440a783671d3d2a4e0a7815108322774295853b0a723a8c1d48e9f083e0d7474e8e99082610dc2238ea50c5e187444c4a8d829e05444ee8a8d0a72) (ReplayFast.packedGroup 6 0x15045ee878300d91f6e45987db071d22ce035851f062a18cc1c783950296051c3f688e30296051c3f6851f062a148c18c894906de064c2d0857080d70e3c1ca8323006e0ffc28f81470a320524378853f00d614d43ed842d0a72238c4598053016d238e01b83ff0a3e14642168315028e0c3c0a4890517fa00ac4718c2c920b00dc23c82c291c71e442e9406b88f200dc2d885190a220ffc2d684ad00d60ffc28f85190296051c216830f062a05243f685d3847a02e2035c31f00d501b65df802517d101ae0a5814500d62efc01288a717d101ae0a5814500d62edc01288a717b901ae0a2814700fe24142d888cd0002174c0318a9d11c5018e0a5814500d601b403188f291c716b40a28149180a035c2178f6317f2162453f45d38b6223340a281490ba63ef411f80d6919b2eec0128be48ba714ac29f842f0bf610243ba8f511e860cf40bc835b02fe15b203fc14b028a229a01bc14b028a238c453807f11c625242e98001076200dc5df835f156100de03f838b004e01fc47189490a3e148c1b788cd006d238e03f88e3004e00944a348e38ba601fc5d6802b11c500de0a58147006e247c019899a9293052c0a28013079602024a3cbf109462f5a496c1791819241614381009193051c0a488c88ba724140a581470fda174c5f88c4b199a31c4480c1811e9d174e496890500fe11e425084a3120200ac28883070d1e2fe46028323061e0c6400081cf034a0a1c1548617014e16dc6008bfd0a86111c29a84130ba6183a480c07f094624140a5814712020e2c4554901862a052c0a387ed0632064c604838f072a30340c08bd702960c641838149039e30a40d081c5034e251c480801911f924b6482892d0a3e052c0a3852306de1fb4018894918960d7c058805900ae0e540d388fd18e12526482892d0a3e01fc0a581470a460dbc3f68031129200ac5ed835f0162016402b8395034e23f45ee49498946147c0a581470a460dbc0188c09119a02c402c8057072a069c47e8c0c925b01fc5f48ca50056128c60a490580fe052c0a288c70716229a47ec18114e9238e18a830f06320c1c57984a3175d233646284a306be3292462c35f182922ce0a58145028e015c02e80050716020203fc07f029605140a388b317da00940158bc118361fb462281010f220a1c647800b0296051c0a48057034e2314464c2150169231e0a58147115523164d88200916701fc0a58147005200b45d688ab115f148c28c83a49157002c02c407f8a22052c0a2852300fe0f44453c011010101fe4578315029605141878319060e004c03f88a7005200bc4558315029605140a3831902921fb402e81a7033a04040c98c0d181206041cb89051292006453a48b186be02c2457c14b028a004404083b10a22148c1e888a7005e22bc371814b028e1fb41ca85110a3211e461084a918e2312c22b81a70702299c3b248af80520c541878319060e22ae3718af2914f32ec371c14502921b8a374c6290bbd05de32e8f48821b043409386f30dd102c600581768123037c0588090911b0af433348858b56083a383c419017105de0028315029605141878319060e05245db8885001e410c0c08903135a22343838177114b08fc0694707828e05243878707213a3e94197815b112f106410a80b8911b00140a58145037a019403f8bac910b0c5418c800f032500de0a58147006a00dc47147a186ce187419787a10aad220e11684be90fb06cc4fe4877890e102243ac3b915cd0c5e0f381eb062d21a60f183e70b35219603282e10255218e19184d10749217e13a81e70331214e1388622819f16dc067821310870bac09c84451085033e2db82f1019e04e4421c4f1069d20ce2438406904b0c8c3ee481b88de119c1ab481987220f0c1e48203099212b240bc4051fae0cba3d0d09d0f41204e1e5838e8f7307940274797883202da3b7c11302011b4e0da81a28d870ddc1ab4235846a1b0c1dd83bd1db51b0e77683b91dc10be617c84fd02711a7620c80ba8c9f131c336462f87de027a316c3f120960eba27cc4f9108e210c40944f989f2205c037881a89f3019442188648637047405c42359b4e367c1db8da0808327743518151029e010474d8235072a0e3c27c831b0a720e7c695859d836a18b227cc14f02a227740208e9b046a0e541c8839f1a5606d400681a310be017c263864b11f50c6e1f6869c846b05440a780411d3608d41c7831b09f20fb42ce44f9829e054418d8e9f1d4208d42ca8896863705440a780411d3608d41c7839109da0c8c4ee86a30a720c6c1e583c30a8214d427c862f06d6023424884c3098e3a9c32786891416227227cc151029e363411a89dd06e613e2317c151029e010474d8235071e0c6c1e58d8d0a820f0c4ee85390ad6063c04e84f99032022c69581b5001a016a18dc151029e010474d8235071e0ec474c829786be2dda11ac14f02a227740208e9b064608d414b831b09f22a54347845b1d3e3a841d886710b2a162c3dc85eda13a298222dc539077f14fc81e431b877e05440a780411d360a5c54a8671046a2774351902d06360fc422d864d0346069475081a7036606bc0de804f0bda3a7c2ca857f0b1a2e043d3445b82a2053c0208e9b052e40b42778417952a1a3a1f9c53b0d850c6e14b814f02a2010474d902d09de131454a831b13b90efe0a8814f0082)) (q (ReplayFast.packedGroup 6 0xc642d189a103c60bfc37286628cfb16b432b466388ca09c406f426b8d2e051c0a588e9028a25bc12385110276148c18c830704d61a3413284e90cc6151c2d189a103c616543404663828a051c4b784e90d2e052c474813b08ba26840f183e70e961d243f186630c4d117629183190b4109ae34b8147029623a409d85230bd209ac2a386250fc61d2c0eec1dd03c625fc56b89a084d717a41238697028e052c474851f028a04ec29185190632168c66e89a10b2a078c2a585750e9625ec4bf88090fc619f4311845d04d609942dd899f130e1ec421685b10426182c47644b985621a5c32d8145028e25bc16b814b11d20f94123851f062a04ec29183190d82195413287c30b4618d431b8cdd134217a42dd859503c619f440188090fea1d2c33382690972261c2ea899e8f87051c0a588e90032005c4ce856512f51f0600b897a8d83196c28f8511062a0c1c360868d0c66169c32b46c1828a05242ff85fd01ad1a4e28883070d1d166e0a28147139203ac4ca4599828a051c349455f828a051c0a4893b01d6250a123c6390a220c1c347824688a703a426089e687cb05140a38149128a03a449f42478a320c3c31c866d029605140a385230632052413286c1153624744a9824707ca078c0ef8b0d141e168c2b1801915e10f960a389910a320c3c31c866d1622130415e8145138a13a4172814912a6052c48e86950276148c18c84530e9620243f190270bd2166458685a30a8e166c587855f15e20f9423187488b37146418786390cda2c440a4895308ca1974313459982761d2c3e1814912a6052c48e851f062a0f9c43487490a8e119431a8b0e88a705144e284e905ca05244a9814b123a1a5428f8315027609b4131827104d2283c5618b0f1566158458683e70b3218d453185e90c022c148138b0708a6262a2ccc5470aca166c57887c108c61e2a2b0c523063215842d142478a320c3c31c866d028a051c13286c11536264458884c1138a13a4172814912a6052c48e86950a2204ec29183190b422c342c283e70b06166457f824707a20f5c0308a9d11a12a96379812a953b11642318b0706822bc2123c519061e18e433686c11536148c18c85a1161a160c2c28673028a271458884e905ca1a541838a9d039e052c48e85230632168458681e3028e264415e88810292254c0a289c50d4604ec03082470b2a1e6c8068f3f18ea1bc46414a9d8a320c3c31c866d0d822a6c57f814b123a148c18c85a1161a078c0a289c5028e264458882bd09d20b940a489530d2a1a8c288813b153a0f6403082470cba1e6c5e28c7e848f098c123812a953b0c6418383cb039d1b060a281470c8218f43604a9b828a051c31d86938d26272a549c9dd0ec60cea544c81b011905863a787531ea23f5419d8161080d29d617b81ce94d707940dd46c38526068a2dec9d70d85117622e85bd0c45299e264811c94c709fc2ea863694af07bc04f4a0b88e610b24fec02b000527760a7800293b300bc4ec49d786ae0fac83a4339a1520ce24d8c39107d30fa481646fd8f1e1bf24c1c3bb1efd2426150800f045a082c108852b0ade068c0b881e505de06cc48449558542068a32fc3230cbd23360e681cb009d231e108827304251afe285850d20ea1afc1a948ab82ba0d0c10048a7850e068a310c2e702e625543bc421f87d216cc10f85b314ba188420a4769884610ec2084393880e4084323406d86020a7c54a8a78806f3d3485d9062806700cc28c8511006e0ffc25584a9028e05141538100806700dc0a58145028e052423c8033071601b4453841911561da40128393118e01ac3c88be5016a0854080828719690e4e0198479006e051c0a5838b1156001446383928ed310641d88769028a0524217843101ae2f4411f8257176e2eec20387750efa3d0c39688e2872705140a3814900d61e4408088cd050e0e4a4a3c1ab02b1229e45388c780da00cc1d88037028a052423c8905000a231a453c0330716052c0a388ab114d24560a28149000a03523b4c33f0ed2100a482c3231ebd231e37a8f62914f00cc03683b1006e11e40a28149114e08fc06b842f1ec5229e0358147028a04041438791119a05240008fc3085e035437dc005016d01b603680330716204c463806b0f22076a036c0330716231c6338033029605140a3806d177e009c60a879119160404143895d028a05240de807b114a3ef20edc315028a0c1c0a4801501a6076c06a406b80d600940158bae80d72eb40138bd6806701fc1c78395006601ac5fa80251792229c37d833091c73cfc57288b3837a1d52453c7531faa00dc23c84070df710640a381490df51f6e1b3818b14e901ae1c78395000219847b38a60806701ac01b83ff0a3e14440a2814900c600dc03580330fb60c8c1ff851f0a220c540a2851906320c1c0a488a7095a28fc2a0825b08a2035400881cf2051229e0a38145029204043c1820506891e0e18a830704b51bd621780d480c7034c06b801508a100ce0a58145114e018c019802500562f445d78791177605140a38101050e3ecc5db439381a6035411f842f072500ce0318511060e2eb4600802717ae129c3468c0500660c6418381ce8067052c0a38bf90ce6260c019891480c700dc23c81bd00c62eb4600802717ae129c0d281a10f22301414386f50f062fe43398a7f085e10c483c8be88f07) (q (ReplayFast.packedGroup 6 0x20a418785190cda19bc1358a7881bf01a45eb4091828a0524288830703ba024434886070c12035a048c1df0b76077409181470122037c079814b028a03c446e80ed12e20f9c0f1869b029224dc12386a302760c3c28c826514f20b643368ce712ea165425a82b10cce33743fd87fd0a821e2c3a58c87196e1164231826d04c625da0efc1dd0a5e048c0a3809101be03cc0a5814501e22374076897107ce078c34d8149126e091c28f8315061e146433781df12ea195c13284b50562339c16c859504d23374232853f0c6625ca0eec123028e024406f80f30296051407888dd01da25c41f381e30d3620a40a48937048e147c18a830f0a3207743378975096a0ac40ef82650caa0b64673859519ba09a422c846308ca25b44b489730c6615742fd853484d305140a48147126e147c09d87450e921ffc13182710cfe25944b985e91501077e28c830f0cde1a320eec123028e024406f80f30296051407888dd01da25c41f381e30d36052449b8247027616ec0ee8975096a0ac433387fb0f16117c22c846512d625b44b985d508a6258c13282690a0907760a3809101be03cc0a280f110520c3c28c866d0b4e07742ec853483bb024406f80f301e2051c0a288290292173405c41238122037c0798147028a03c441481490a220c3c28c830709b2136c4b682650d221a3c30186070a6a195c33785d70bb202e2076c09101be03cc0788145028e052c46e8149126e03b400c896881db05140a3814b11ba052449b8563002e258206fc091028a051c06f896701de1a8c56340df81da146418786630296051c04880eb11c211744c983e703c6051407682650d2a037c26e855f048e04ec2cc8655096a339c2ca8cdd0246166c13884650e921e2c33287e10c4d048e0a5814711c2006400b898f0aca25e2088c30f0a3229e2076c147012203ac291831901da16844c940ed812203ac0a381231302052c47084dd0abe14441878519060e1a4434780ed0bd216b42cd8465022212d44cb866f0b76214c3ec86f310c9048e06f809109ba03ac2af8511028e0c3c28c8319060e1a4434785e90b5a03b42cd8465022212d44cb866f0b76214c53a87d900c22a92088c0910abe1194138814b028e03ac47083e70d36137409d830f0a321e2c3f086230b7619bc32b40ed828a05242ff845301ad037e0a58147012203ac470882d0abe051417282dd04ca262400b869912f102460768523063204440a480ed12a6037c587846504e2077c0a38991029624740a289c502760c3c28c812310f619bc0ee8091056a0ae45598a51002e200450741dd910205244a9814b123a05144e2814705ca0b8416e826514ee2b0c135801710be283a048c1e30121048e0f1846504e20af40ee81230121077626083e70db9037e0ef80ed0292254c0a38991029624740a289c5048e147c18a813b061e14640ee80df04da098c1348a0f15862acc2b085ff161a09941f384e905fa19bc319851710f617a457884c108c619da17ec14912a6051c4c88145138a04ec2dd85d50ba22c1443d84bb08be1d1a0efc0ed0a460c6434d81118b422c3206fc0ed0292254c0a5891d01be005c50740df81da077c0ee8111048e037a0efc145138a051c17282dd04ca17fc56141dd828e03b44c88145138a0c3c28c82b5057a2acc360887a81bf05244a981471322052c48e8145138a147c09d82ff20ca1b943fa801915e2145c0ee8b0508be037a0eec5bb0b9e21ec26086668223052c48e81df03c6283c2b08b0c81db091c0a581450276051c1f281dd01d20abc47b80ed09fe140c280845f08b2118c23289df13c227444f282fd08a6099408884e10e96077c0f189af0ac6278a270c51f028a09b413489af137a175428b41118a3e0c540a288090ffa19fc2f486330b76173c08844538a220c1c2fe869085fb05140a382d305b226fc2ff826481db05140ee80e9029623dc1f280ed002e26ba076c14503ba03a40a588f707ca091c09d8147061e146434080ed05fa098c1388269137e27944de856113c60f9c2ff82650cf217a430089e109c219fc403878b08a61b062e8866e8cf305140a380e90bfe09940a588f707ce0abc28f83150276288c31a8a8108a6279c32a85470b7633bc33387f90ff61ef43c5867910d117fe28883070bfe1a42076c1dd01d20514426814701da0b4c16c89bf04ca1a6634c868d8a220c1c34646998a220c54187851906320c1c336866f04d6065434886090fbd1a36348867d0d1d03b60ee80e90296051447b8523063203b40f185a113c5044633389e681db0774074814507ca052c47b813b0d020abc17f80190d8a03b4351811114b5158e29183190ac6168a340c1450d361a644f1856113c912e60a381490e0d07760a3830f0a3205240ee89a50cde12e42e885cf017112e628c830f028e07744d2866f028a25bc16b814b11d20f942918319134612e42d189a10d1a1a0415682ab12fe261c3e0831506324182340c147029623a40f1846504e21a642dd851102760c1c3a587e30d02214a346c14703ba269428c830f0cc728ec33644b9828e1464187866d0cde169c41c865904d7144418386f10d2107760a2814712de0b5c0a588e907ca148c15884b9134609c4232826b0cc6151c0ee865b0caa119413886970a2204ec183874b0fc61894340c5e90d21198e1388697028e052c474813b0a46) (ReplayFast.packedGroup 6 0x14962f387770aa2149221fc01506d610fc1ab4525829e19dc2924789885a11cc05a45258a4a36c23bbc5e7029e36043a5c527213a3f6423c8391072a0cc23a4c5271fb2427423c8391072a27522f3cd791b32364c3a48d91029a14ac2f38a990eae1d4c3968fd50f3a1c942038d6908f21fdc6c682171432244a3a4c6671b251cee26184cb07210e061cb83808e4b00bc00147078c063642372c6031b751b8e3018dae8cc71064296852b1b6a107c3318db08dbb085c56f46db88761b1621184128d83002c05d469989421052349c3a1071d1a36005835f030202ec06e80228d030cfc1d88a1e8cc7002c33184128cff0a8c22c467d8c06370a33bc6770cf71c0c3878679830228d40bc8359834e0d6233bd09d0cd70d7c1974667829a1492332cb010016198e7d180ba843f1284188821f20591956261808c8c83180c6e0463f9f4a18f60c0815a8c77069c4538f3c86ff0dfc2034627854208422a4cf3b030215243924621889e187e00a83568c13056c2e085568c0f165c301459b842e166a301c397038117fe0a68fa90f3607043ce87050b9615e40ae45fd93ba1e6a2fdcd791afe053c1cb8527213a0cc22f3cd911b3a176624185d7872e0b0a2eac3950302059a2c6cdb90cba16322e7d00d201217364598f3e8b3705740d381a3050e14022ccc23f0c3618522cbc4190a3916362e587cb0f8e1f3484e8799203e1c1419886db0aee05722c5c1a30af70c24154456581c202ea2b1c35f030210ca2b0c35f02c30584197455f836e25f22aec3a3011914c6256805c8a4b3f640e0851788f20e541c8450582a219ea281c02d10e914060a68f9e89ff0c8c5b54045800a01120ffc54103fd0a46169829089c305444fe44dd8a76188226dc14d2021136652b852484cb14fc13242478a7e091a25dc4c1111912de2db834e896b002c49944b38b5614c2258c5b7206909ae176826a88cb11c45314463802a1b8a1f1c3fb07c5117e1768a9688bb16dc10944598b6e0842229c4d511f50f9e20f8acd086228221f2c479085e0d3a1d5c367065d026e1f7809a871b0b3c1bdc4cd0cd90bfe1de81c516b90bf614988cc85b312cc28484b085af16c412b820e855b131c33542918556097c35c426d9b6637341db8dbc84d71934134c4ef0d1d078e28883070a7e1a420efc0e9130d0776330817d8f12172a091c6570caa16b44e9410f87623dfa086c5af088e0d3a076c6730bf1037e2d5823104210246291851906460e9202ec17d03ba043c0a28147020a02440768c1b027601740a581df18121fb45d78029021a078c61986570cb616043d387ab1e861dac1c3838501be239448d84b705ae048a06fc0df1259078e0a28147020a0244076813b0d463d2431c81dd028a051c082809101da04ec28883070d1e09aa086c091028a051c08280ed0296077409d805d03c6005c472891b124612dc15782d709ba04320f1c1dd028a051c082809101da04ec02e814912a2256449e82d7096e078c091c2af0245078e1878519029218e431f866d12b5077e0ee810f028a051c082809101da04ec0a5830f0a3205240ef866f185a195c619865d0b0224944ad87ad0e0a005c0ac41df812205140a38105021e077c32b8c3303ba03b460d813b03c609a42c0826b8bce18ec31e8af684d3043c0ef86570d25099629b86290acd091e29b86290ad1078e3d587ad213a1c1454c832d02ba106410a85e50a6e0d9c61241df828a051c082809101da306c09d81490cb616043d587ad213a1c1454c889702b9077628c80ed0a460e92094c777070d048e14881290e7504460be8176821f05140a38105012203b460d813b0d46144418a814b061e148c28c8319060e16846148111185e1a4453c866d186619cc0918c2d0b522ba424189a716262d3c5ca8b9b125e0abc1d584c100623de4016810e824705140a38105012230bc33980ed027601745d386a30a3e0c540a585bb0cba05dc31989ab17422e6c49a8b1b055a00e45d185970c3e1e32088cc290a460c642d086a30a220c541878519060e16b42d285af0cda30cc3478c2d15d219742418b931736160c51340ed828a051c0828091072230342918319072a06940d18519060e073c4a48349034e302446288fc80bb02440a28147020a017408880ed02460c8c28c830f0cde30a42ca826b1849048e0a28147020a024409d817d024504ee1cb8c1a824703b432d86a31e9103b608880ed0a220c1c0914111822203b60488145028e04142888307186603b4347813b0c7e18f44f4413b939a2712076c145028e04140488c330a320c3c3368511060e279c4e586410d1e27ba06fc1bd029605141d880de80bb02440a28147020a0c3c2918519063201743368c330b42271c4f1863f13d50176088813b01da02440a28147020a144418386910b5a1e5461481450296148c18c85a111f219c40a3858b0f5e1e942bd857d072a00ec0d3805d175d04ee0768091028a051c082830f0a3204ec53c8523063216841d8814b028a23e40ee89b901bf021406f41dd828a052c47c89e30ce206f461483b10296051c2c687af0f4a15ec2be839500760dec0d3838d00ba342a09dc511060e196c09d40ed828a051c291831901da16844b840ed828a051c4b78967020a0244288830701da25d431f8c3302771954091c67d0d2103b60a28147020a02446148595184a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c1538391036617ea053c151090e0a3405347fb8e1e1cac47147f982a23fdc00183950efa2abc1c8462b873e18aa3fbc02720211fd67d88f3a8fe71cac10047e38b2a062465785548fc3173c3cd47d9850e40222a4c2170a911f36253902c8f97425c31547c783022e240ad47c38cb61602028c39500a20cea3e0c1830e061c3c1acc15906b229223dec72d02fe27ec10047b19e820cc23d6c7630efa1a023d5c2450d551dce382872d11551d4e20f82170bfd1d2e72b81891c7d18260c5860888fb107c23e454d8a4e3d34330909d0f323e94196857f0a9a0562230c4610afd140614685008e0f1cb43f9455193da154419646c58546068a33bc5090a2a0f422fdc7b30cad175660583aa8aef2b043a8455d86ba3e947b3878702b218ac2a8c5770aa907760d881a2823713b45b741118222077408d420788920d5a0eec2070aa207721a6c113016d09fe21b808d07860e3a0eec21504fe081c10a81dd0ea6085431f4207842a081c1a6863f0e0d081e103821504ff15742ff85fa840f081c38382190e95081e3a5853d042a1754181831304f609fc33b87570e0a05740d382068bab002c164874b042a14ac11e87730f1a1eb4362804f036225542ea87aa8f5b14643d6474b9af236041a6814f0e951ebe20f8dba8f5b147c21686a08f5720641c747958a2a132c101467786620cbc1ca835b0cee0e3a3c6c52b0536084c17781a4858f0a4c16381a28eef40b41c784eb098a12b2383cd99083e364a37fc3c9086d19de52285708c830d9c0c584328b1b051c0a580568abb19046c342c985920b1c2ae830d05920b1c04e80568223046c33b858d0832044437f8d7d1b6a36bc0a6852b082a11e41cb870716be1d6c6b64707829a08546dc865d0b02069c0d18287014d1bfe088852b0832104c21786ff029e1c1c6e08527202a28bc6e947078dfe04443838777029e08543308fa502ba069c0d181a10612157c151823d0626073a3bbc14f0a56106420a8479082610bc10a86611f52149c7d287ef202a05740d387768f170fd41d2477783460a1c3718dc5145e375a383c52b0832104c2178d7f029e149c80a8a2f1b091bfe08884191af236440a6852b082610bc2939015145e365a2c0c15d0b0211863cc86fe822314ac20c8413082a11e42178215094204442308db51b72053432e86611f523e943f7815d0686191a230c52b0832104c217841508f21284088841908c118fe0a6863e8dc7197432341119af2361c6be8d8b029e19747d485270fde4054323833d050e0c9c088458d823619dc3838d7d1b6a16343718d7c8b1b2fa410a821f0b191c1e08d87770bf6085438347778eee19da3c2c225009d1dde08d821503ba1d4c08d82150ac507766bc814f17b6361c10f8d8b0cba077233bc677069a1ddc10c8d928c7f18fc3304777869a107c10c8d988cef046c33b85fb042a1b8c383c5630e0d1d2612b90908cef1d243338d930cee36c23b9c2150ea717fc6cc47499b0235f46bc814f0e911b967df84048d8b089415190290346084c34ac2ef00951a4e1af84328d1b30d4198467d8ec60cf208cc00b023206dc02b467586be296a28dc51b0ccb0e94101455d80be0fd402b4437874215720efc3c908861afa079c52b0a5210da078c66501e6258c07889bc81e703cc0ef4665930a2acc07589ba886f10dc40d84128cc7062c3d044f3a05a26c427946258eae0cba2ccc149028e02d22bcc7570ea61cb43ce8f3b0b32172228bc1e9013913960ad84e50e0112e617b868e88fb1c44197439d8a2e101a0f0c21703c20cc43ab83118e0a1cb40ae8343122507861ca839108f2101c23e87730af207820e0c73b0859046e0e0811b073a12e418845e783d2073a25cc4b90aa3106429582b68a4b05341f044b9829a10643cd8c7708c236bc3928d6c88c3053429390150a56104c21dc42f13e90e7608d8419069a05341ce8dc118ee35d41f0c02f158d0e760a68419083e1e6c63b8d711b760534392434d9b0e107c6c0411b89721064188839d07c214b4295800b082602f40048443086e046c1a6869301190f8620c852b0826053420c84b90a4e405429584150916125421d808d07420e3c21783b1067e198a1cec311029a0e742a8814d0832149c36583e10d1a36d21f0c419083e1a346d8439d897210642958d99083e364c00584130d8202f420a842f08da046c24a808d07420e3c1d883c31eaa363a188c4190a5a14ac6c3841f0cca36020e0c1c10bf61c1c10cc14d0f361c140c08a3506b22a820e0c5250bce1ddc29581c1072a0e441c7848b092a0f0c10c8bfd0d89086633e87770dca2e9480f81c1072a0e3c1e18391092a122c23c83110a7a151c0e0814d0a4e427419783e11f521e7429585ff073a085c10c878b014e197414386430b8a116434a86730cea11843128be30f091e2e60286c48dcb14ac5fc86e48eef0534293909d065e1ddc1af8db48eef07041ca839108f20534293909d065e0c442ff821706be36e46cf80a7050e116233ec67d1b311b960e0839507220e3c245849507861b1604684370d8919f60a681c1072a0e4418884791b3a17fc0538217050e11646c645e78a4a35e46c3814f0a4e4274198839507223db418884791ace362c0538287051a11646bd45258bce14942fd86e50aa2053c3018dc10c0617fc6d782171b420b5c33e84310fd5) (ReplayFast.packedGroup 6 0x20da065c03d103a07dc45c812710ce0c1402085850b0e230445090291405024e45c869b10ba053438e87090e2e024c41b82b90e7e06b4133826f007e15d443888bd112a22fc2e887b28127047426984d5141900f60938867061a0744020814f019621540f681f510ba276445c80931096019417081c70e461b7c3a08031007200f441b889509a60472065c12710ce0744020814d029e04ac6bc81af10ba2764049884b17be032a095c12710ce0104032884b0ade024a065c12b002e1cf44134093824e219c1828041019e0be409c88c109ae13ec27b80cb114222d404988368257050c0a7806505c2071c00b87230e12209c37b873f025609842718879019222d2093c305008207941e0812711821b1434742e59c9a393c3398e48824f0c141e081e503d2079c42a81eb11721a6c1ef8139109613a4172881d028621740e8814d002e209c39e812710e2099c39f86b90de61c64095808b0359049e42e81d1103a005c413873d0b1213a417281430082053401c81ad0e2a1c5c3799065024e09840748879040a21fa39ec2b3057221c42c4c0a3106d0f7e4aa8040878301041ef8f7709f60f021efc1e9103a079c42a81e5101a01041ef87710196212c3ee800b00b61624341c22d02d516261ca814d029e35e40338015114e006c5bb43df8a1221741868041029a053c08e88370072345c1168a2c8197142418680cb02390f06816897d1141024e1ef81d1029a053c03482e30b12072439187210dbe1cf4402809307821a0c01c843110ba06bc6c0497d80821a8c484814d029e390c6bc83bb1c91032e27b88b5008212dc27e88c109f62284816880d029a053c4be89e10be221e40658009001a1afc4e98e4492fb00c402086a3029a053c2d8831f04ae1864294859d12fa35e41de8e4893c3053c6cd8ed307763afa4efc30503d207bc09c89d98542067a4e9c431114d27460da816a89bb137410842038b52105203ac05907de01d410149cd8a5e272e1c88415069e132c4e4c46709e5271e26184290959159e0148399070d0da61b48ac90acd271621786188dff079437f46d78a6e1b5a4dfc23118ed26f620f839c9377150c1f9477984761de2446c41f111926e64d884d3075d26be0898a009357150c74449a786be060435549458a7e251241cc14d1071065e016819683ff00540ff49a5864640f24d1c32320611ba629b86e892e314dc4b8487d801e21f24d0c3251ead10fe2a0843e8c43150c310418786463dd20c2c187030a413237fc10905ea073a13fc27f093a1bfa13fc6ff092609fa4cfc41918ed267606e869c932f0c847ba419b82e6066c0b7499594e242bc1d54917801a245a4c9c0a106592646015898f9eb628d24c5c5390a69078620f81e0931314dc19083be873b1df43ab839c930f0c8437847078e0e191a3b0c3cb0ec1256e00987dc9103004c44046e98b4a1ba22c7c58f12b5261680a80509307403452646e588621b924adcf511e860cec4ad8178930319c430940f581ea10222e7c431048a173c3d6497f8a4e0dfc563497d9c82319c2ce8d2c92f71c3c53846e58dca10143ba877d1e861cb456f8347842a07ec1a346e588621b947d7497988ce1852388c4830e2125de1cf8d328e231c4454c497588623dca4b9c6f11d9525c62d286290bb90d66806835892df0edc4ec434b876e0d2a4b6c4871e1125ae339864292d3053c0a68dda92cf0a540d14965890a297a4b1cad301d91dfe2d286290efd25860d38897912e068a4adc17f16a9066e10a817f033521d62a08f268b9b17347d7458f8b26163a3eac2451f2d1efe24180ed0faa1022087c5271fbe1efc242802f021d213620f88748eff150c42644358efe10d2087c42f021e41d2298c3070a320c3c154853092b300b44c14953890a3b024a8cb8902b11186230815886b3060c1ac485389ea1a3a307c8530c1d1f0e10a87c2928b18a4132856d03ea291249fccc5127d250e7d487d301d924fe2ce8d5a927b3ee4330493b805a00a467b49378b4a18a42f14935836a1cba499c6290c1d1f860a787e0925f12241c3492d8c5205cc492c5e3071b0e342ef4923809e233414e819e868f0d1c0bd491d98da1674697484d8c2a183c42690748d230bb4348491b89a20eba48bc59d036a1632047c14f011d21a6434853b0a723c5247ec485005e0e5c2bb46b5829a060c35a48fb9bd614e471a45d3829214641878147062a147c21685d28a9b0e7c0d5854c91f306d444b86d291ef0d9c52d48ed872e238a474c44720e91ad635a8be691cb0f3c1e3808c91c742743b5891706590dfe84e8fdf06fe0cc22bbc577066123860a68ac691bb129c1c848d1804e33f2459c70f02f522ae1cf80251fed229e0a7814d1c81124637f849b092209fa3adc4850eb5225e0d0828716691f567ef87d48dff40b437f8390911b42747ef839d873a0cc2440c3cb1292034243dd09d1fbe21d6554832e8ff300ac3fc48699cca14dc73448658c3619c430748538c2a21361798a02907306ac36847e7805e12147bd47b7872e1f9a0cbc3b9032e1eda416c29f034920a64168539105120b64168de49033206429c853b1e4920b629b8de8905314ec71947e7805e12143f381a9883e06a240cce750a6e39c2404c02b1a19201e1d88b3690070e7c0d58042900300946b347ff873e3fe23fec027000517ee29d852b094e)) (q (ReplayFast.packedGroup 6 0x5c27684ef09e213ac01e8495009a142c02082a305361a8c0d080cb85fa0952042c14d029e2164724404d808208b4020829b05261a8c0a781ad009a28b413a804f03ce07cc0fa808509f2049a026c50d00820a6c14986a3029e06740d781b5009e26a4127827915ae21647698d351d760e6c44e88990bd6224a01ec01709e213bc276850d008201e415182a1029e0b641c7804d04c20c4c11180cb032209bc0ce81b514ae13e401e85a3024d09be0268261002e13b4020807905460a8416c838f044604f4107804d0d46010403c82a30542005c16c83230a56171c7db426180f2010415182a1002e0b64276838f009a04f414d82930d46013c0d78a83045a0a9209ec04105360a4c3518205019609d44858a82819714342848349075e00340b5404d808201e415182a1002e0b6427584f109de13b4351814d029e3924026813d05fa004406580da827b0e3c042813d10b101360208079002e13b41c784eb09e213bc285850d05460a6c0a6814f1af2095427c81a1009a23ba12ac14d029e35e47248041039e0c4c0f581e903a2095445481510b620b5c12b86130c3208c429f863684ab05340a78e49077a019c7208823063e05420e8c851108e160c427413d834201341f14079802e069403c813d029a053c12a8639008207440e7830105de0bdc10985ab0b62392c15681510cba233a0e8c1d1034909560d2813d029a053c02086a31c9e41242c882ef04e6092e02586c483af0b3c361413d808204f410582ef034606bc0eb413d845a010203cc1a500f204f40eac0410d46075446680110281075616380408283093413e80d2827b072c0e680410d46082c108859120ba04f40d181d7049a05444668851110e0b340808141107d05460a6814f05c901e60d2801700f207520a1c349071d01e603e807900821a8c12588cd025a13c40a8824d04fa11740a190490eee0362125c07d008213c409682c702a311642c88151045312b4262838e843b0934112820a83af01043518a25009e088c126820a83ab069417a81cf03a307940d1418d8cba08c4725415188b2164416c414388ba084c2da82d8824f21646cb403d8a1a13b452b8084802f00f400b880d09cd024e0ce8a2c807b010401e82570082024c151829b029a053c0938e4c812700f4020814d029e392404982ef05e6095404e8142812701040a88211012600f435182730096068a049c14d029e00f40209029024e095c726403d80820634814803d029a053c04985b1034a393414d812681270104049820e835b16dc10741278bd2053c0a68e4f1c921a2c093418d812600f400b8041039a083c0a8c14d029e392402085b10b6a04f40a1ce4d1c9e049e33988c08127049c049801700821a8c16388cc828303a44b4412b85360692049c03d002e024c13d80410d46069414d890c812721e443382db00c201040a68151029e21540ea8261038e1c7c3898735031a092c1128041046217a42a3814d029e18c4725861d117900f6020822d10f2005c03080410d4608740e4829b007a04ac41381410e3e024c43388cd033a0a0415240938d46053c0e3809303a2013a0a0c879039200f439a814310f207240a8887104be1cc4020829b043a1a8c0a6804f035e06b2095c879039200f4020829b10e2097c10e801700c21a8c0a7814102562334027886703a206bc0e3885d054a1c2415981f50e7e1a6c45c412b90f2072401e887104be005c030814d02a204ac39b87330e42413c0498867033a06b60d6885c81270c4c0a781c703aa07640eb8855117220740c883fb0b4500f602082a305360b7c16e88c1109613f434740178082024c13780170452087200bc093008208b413781c9007a1a8c020829b009e024c1378017033a088c7c5829100810a960b682918a56083a137c03d002e0bbc35180410126098c133c24d009d098e1498a24843b0a4c10541c9841601020d6c2b3043904f62d885b50d15049e11280408127024c00b803d039d032e12680408127005c020814d029e0a6c17a82ef05ee21fc7bb884b12d2230407488372092114c1528e4e802f219c00b81d903ae22e41b9881c802f219c093803d00821a8c0a78093103a04f44258065038e1c7c39a80cb05260a6c027814310f209d413b8855002e209a0a1c25d025705440a782488197219c0a781270126207409e884b00ca071c38e87390e12050c01e809d0d46054443f80cb106e06b422988bf0d2e0ac439f825d0256013a0d6c2cd033d04ae0a88867024e04f4425814f0126207403281c70e3a1ce443f80cb106e1c843848143013a04ac43c887f08a622fc34b82b105221cfc43882630146209a095c87f10ce024c40e813d109601940208f77013a053c17988c11ad23674074812b054904f64338093103a0694093803d00821a8c0a8814f05420a4c14d804f0272097412684fb10f2228412480690e6e1c840e3412780820b8c16a82e1118221fc42582a105f10276814804081270104814803d0342024c04e40cb81d20abc14740938a2a0fd41fd8895117215cc28788be807b2034020814d029e0744186812710ce00f440e81f703de07cc4ec8855019604f442589df05f213ec460902d11420b8c75d8d971c9231e40e483b901263abc00689c2827b01044ec885d10ce05340a7813d05c2072438e80930e2e00c40d686c505760ae445f812b88a6) (q (ReplayFast.packedGroup 6 0xfc03c804d05e2026c0258954813715bc02040798082089401fc0410542000423c81071eee1a8c10582f10ade068c0f282cd04cd00f602086a3121200f4020822300f200fc13a8a2c807f00f401f80410446000423c86a3029e06b402f839113620ebc148859c80f300f4185803f036a04740208223000211e40a780790722017c0d68277001e02d203cc1b506920fa41d44065873e34ba01fc041007a088c000847900f20e4439d84d31f6900f6020803d00ca00fc149866d000211e4020814f09a213341c880c2807f00f401f809a8187011c02f409b944a19a2032c0410d46242201ec0410d46242401e404d8082000423c8f7705421a8c105856f03460bd4025403d807a010435181a3034a28940d7804d009d00f6032803d008208b4020829b0d460a4c02781af013614ac541816c813701040008479029e083c04b805f027a0e4204bc445069d019602086a3007e0a4c14d8064807f0694020822f0b560844020803f0d460a4c0ce804f03ce050201fc29b05de12ca01ec0410d4600f40d781b3009e0a6c01f804d85de08b40e4403f8256010201ec04104c6000423c80410d46053c01e804d00be16dc1a7804700f2119c046803f07ea025c3f683a8812f0104351811d024e08b425881ad0536030c0f3890c807f013403c814f0002017c020803f023a003411684b100b606b404b80c2807f00040a7854f007e3b0469d8a0d07360fec08f40798082000423c814f00be16dc537403f829e01e4244803f1a0901e60a78d2f007f197401f405f80be3b246fa84891d6d017e02f8487090637ca02fc9531bfd0136000847900821a8c0a783911362068c54181a10536013c0f481eb024e0ebc269873b008e013402f8d3b102a28f420f883b0aea216a02fc14f090e2904682404d829e3b245208d30808f16dc20a403d800211e402086a3029e3b646fd848709123b1c75e803b8b6e272a00bc73b1391000602086a3029e005c03c82a105260a6c151803d008e0134049805f14ce000401d804f035e026c07c8d37073e28340fb811e81f3011c020807905360a4c351803b00cb013c0d780648137011c020807905360a4c351803b009e06bc1518017055a0196541814080770104023801700f20a84151803d0526017c5338041044607c425684c31f690006020807905460a4c00b85bb055a0a8402f8a67007a01340498001007628341cf83e3023d00fe41e889b007e218201dc041008e01e414d82930d4606bc0278001002e0a84151803d009a024c2dd82ad00be299c032803b07de295a032c04104460e7c43785bf1132003c14280b4807720f444d803b104100060238017008201e415082a3009a0a4c2dd82ad00be299c14d82870d4600040a78bb51772341469d86e30cba1fc43f2883d0dce1e9407c818d034e06740d7857d10d6013c17081d904ba088c43982b50d721c840e3806100ca026c410418d802e010403c82a1054600f40268093141a06841f68b6480bf005c020807905420a8c01e804d0126011c35181b5001a017c26484ad0b6e08b42ce8151834205ac107853910bd047e42b87c51061024e262838b095d0136023803d008201e4151829b05260a8400b86a3019601340278223035a09d4049804100f20a6c14986a3009a013c00b82a1054600f40658047044606b413b81a1036a299c05a800f008d01360e8804100f20a6c150803d031a04e402381af002e054422f82a305260a1c0a781e703d607a40a0804d055a049c533811f1daa3b445208d34824f0034341411f855a299c0ea811f024e0eb20eac14f1b3a36645208cf683a32044023418d808e06bc0e581a082a3005c020807905420a8c01e80cb008e0a6c14986a3031a013c0d7815105fa06820c6c223049e06b20a8c07900820a84151829b007a04e400b808501950506117853b02d9049e0338583103d0136000814f03a221044278ed51bf203e437387f10aea191a023c03d008201e4151829b0542005c0a6814f009a35e409c8047019609ac08f808502a1047e42888a9151a01bc2f3886c808f047c026803d00f2005c020826b008e0f642d8844f0a86095c30c411f802e01e402082a1054600f4026829b027214542568047010b1474225825715ba0b5a023c14f029a393400b807908be0ec4020829b054200f402681391af20a8c72782871c920544428880f0c921fa45c08b9f037a019441183ef03420f644778015008e0022026c14f029a010403c82a31c9e0a1c04281bd1c92047c1d8804d1c9a05445cf86490fde1ed2026c085023e01ec020807905261a8c466804d0b62093c0a0820e823f005c03c8041054200f415180cb0082021403c82930d46233402681d503e1032e11482d8810b013401e804100f20a8c15080170022257404383ef010a28cc0d0804714ad02165b782d907a216dc15b404d80f20a1c0a7814d00820a8c72782a112d2000408f80f90dce1fc4324804d05ae0542026c14f029a010403c82a31c9e0a1c15089690002047c07c86e70fe20634323403d810a01e400b84ed09de13c4275803d092a0134285804105460a6c35181a1019600f4020812703e309340d64085807a01e400b84ed09de13c42758495009a14340ce8ad70109049e03c801709da13bc27884eb007a1254026804105360a4c093819d00821a8c04281f10f09049e020822500f2) (ReplayFast.packedGroup 6 0x92c12e8496832b01bc0fc8315028a0c1c0a4819501a9092e0f1806f028a052411f82450b0a035a033c14b028a240c03389ac83c70c54037846304de092c0f1803303f20514183814906da10bc06b825b0a3a10640018624892f232479d436d80de118c137824b03c600cc2c440398296051c24b899b123e00e4529426f80de078c1378145029200140698915081608fc019814701720854138c263140d09be0f1806f028a051c0a4826f00de07e418a830704b6147429f85af064a07e418a830f085216644c5823c84df143c06b41e380de0c940fc830f060e017429382a90b6609c412e826f03c61944187851906d909be18a830f0a6a28fc137427180de118c1258307061e07e402e8527055216cc20a841914ba10bc19e87591ece09c21b6c8cb0cdd09c6125832e84df14e4137425d80de07e418a8145060e05240028915032b034c225825a828301c438581788277107c349406f80de1672059c2710d4e188a037c1f90a3e14440a28149027601bc0a2814702020a9c0a2814700de050408180110166144428c81950951050603785a501660ccc0a2814901a6035430686010282049428341418b76147c18a8523063214b429d853706da05020b3cb85058d01be0fc851f0a2205140a4806f02771e0c031406f81660ccc28f8511062a148c18c830702ce0db409d8011049606642d183d9039e01bc5ee8bf917ea062450e89f10b0e285a0cac3330a22148c18c830707b2073c1c78053034104ee291851f01660ccc0b3836d0b760c540a283190292034c06a8601027614b429d8141832a168c1258009029605240a3830f0a46146418c80b100620ebc0dd8497163e255c58e8a150a961b8209dc145029207e429880d301aa18344d28145029207e429880d301aa182c30685230a3e02cc199816706da169c28881470a3212ac81d8651000e218c1258141111220bc44580eb0275059e314853f0a6e02cc199851f062a148c18c836f0ada09740c940b383f2076c2ce825d028a051c0a48c3f016602dc05c8005042a034c11f84e50302319a059c59d04ba30fc2c88419016616640058915177e10bc1cf87b0816710640a58147042a02cc2e8801118ce2fa40c0816702b60e54381805900022efa2e9c7271e863e5c65645d1828a052406980d5047e10bc4db45bf80061df22c8c591194916760fc851f0a3210b40a38149016e003c2e945318a2214c22c8c1f903b51626001867c8b0b118c2258cb28b0714440a281470a32017408084aa8ae705140a485728afb0e6c14845758d660ae22b9c25701a50ed630e83b48a9f1f4c159454d837a32e2293c145028e040a290c33b00061d8a28ac3b90675143e20580b68a0f14440a281470a32040c08082a70951000600086048a0700047c444fd800228da27cc001146113de0008c1289e300044bf44ef80021ff2274c0011285138e00087f689bb00042fe410f8002043a1f0c00107c1135e00088f689ab00043ad44d1800224f2259c0010ffd12be0008fc488bf0004455445380021532212c0010f950fee0008a6887db00045f043e9800227f21f1c0010ba90f7e000872487b700047e94177800205da1e0c0011e910eb60008ac68717000428143738002256217ec0011fb100de000803685f300047bf42f18002141a172c0010fd50b8e00083da85c300042f942df80022d8216ec0010c2d0b6e0008a9085b300044a742d580022882163c0010d510aee00086a48573000435642b780021ac215ac0010f350ace0008fa88563000433042af80023d32156c0010a4d0a960008fcc80070004001429180023de2029c5230a320d24187831900a606ea131c0012021014e45782630646148c28c8349072a014c00480150522000401981a7054a00044c742a58cea30fa148c03318ce099e1af825484c7148c28c8349034e098c0298395028a051c08183230012004481680150762099c1d8829718cd09be11e859884cf000414b8c3f182a26445f442638a4614641a4830f063206ea130c0010da10976007823b0b3101be0a5814500dd09560008a5a849f00047fb424b86ce0d7c654406f936a092c487806f11e1092e0a58145124108a6071842b016d088e00a8a28841b16c410741f7850607d60f6819883e316ac55f41eb88e227fa0eac00f0a7207520ecc7390e65075e23980d683ab12fc485817283a318d429084710825049e334864f024e19b20e4c46d08e6104a0e3c1f3013d058e6c88d97076e363a0afc15f02c617920c6c2f101b105b600880d8829f0534707896d1dfd05360a68f11091238420a6c4850906386a0a0c845001104f626a866e825716ac11784dc824f1094101411f84e61b1434a9028823b1f3c7a18f51086209142fb8acc81f3093c112820e81871b2c84e8023133a0cba04ec0b50176133c08e407988621eaa026c5ab042101062a08534807706b422c817102e60934129890a8003013401d800108f2010415185b50cb21a8c03c809d041a0bcc0d187b90349027601d809d00f200ec000847900820a8c2da86590d460bdc125409b85462da203cc03b00820a8c2da88c6809b010401d85b5000211e415181d70cad00fe01f8ded1bc6120c6f0403f9d0612242438e6e807b2a241ec403b807e00f4000847900821a8c0a6814f12d2393c24484871c8600ec722403f800211e402086a31eee)))) (q (q (ReplayFast.packedGroup 6 0x1024610401d807205140a4803308c60054069823f003a01ac04880530032018c4a040918296051c0a488df003224e2035c145029201bc00a80d308c60c843c88511062a146418c81930332150429c9031095a0174104853480a700cc231801d028a0524037801501a608fc18a814b0632018c02988ea80c7039c0b3401d807201bc3c88511029605140a385190292006c00e88d311aa03ac07488db1056235a019c06f0066018c44f8c3e80c70d7c01c4053913e064a019c039062a051c18c814902a606040c980530066018c00c893901de252a031c0330296051c46f80ef120d014e0c0826300a501660a281490655014e037851f0a2205140a487030e1e05ec0bc823f037a06840d38157042a0b5c0d68062807301bc3c8814b028e014c44f80390016166402c858d042a069c04887dd002a004460a8c3f17d200ac1fd403980de227c0298791007201840358175177e319c61f808b0302076a0bac06f0f2200e4030806b113e05140a4801501a608fc0ba8bb7176206040b341db80421b1c15d41758072022c0a2814900de0054069823f01aa10bc23181750f220184035889f040a076c63882b703c63f5403fc47900fe09ba0edc18103b508160a4814500de005406a842f08c6312c0f18479090e01741518c5883b742040bd4175807201bc44f80530f2205140a48c0d182a2ebc6048015011606040698021047e1b2c459403980a601bc3c88175182a00e45eb417580a6052c0a2814902ea00444ae80d3037a08fc01c8bbf204a319a01cc011064200e20bac06f113e014c3c8814502922fa40358bdd17b600540c080d30163098c11f88b280ff0a8c02e4039801205140a4801501aa118c0a585230a3201fc4ae8341016225242c1819d074e00e2029c17503b605140a48053047e035c217833d07d21d8a0edc1450292014c11f80d3002200145ee82050d41014e187806f03b60ccc0a5814500a631c4641825d17ba01fc4ae83d1076206f463d837505c6106464384a1008d09760ba802b04ba10bc2c4425d80a601bc1878c71113e30dc48a869f0b32106421482150bfe31fa029c30f00de05140a4825d085e245406a801100a62fc434f8205883201bc2cc82150a61014e12e842f05fe1d8c19d83b90292051406b89150666147c291836f00a5019e20c869e80a70ec403783150632227c2cc8193040a019c0d18181188a014c1c742ff8292051403780d7122a403417f425d84ba01bc2a5833d0ec60fa40ba432b80221bd412e42ff9e7e06f42b181a482eb01bc1878791184205140a48175085e035c06a869f047e004420c8bd705fe1c3c80a909d06760ec41dc8c1b071e0e5419542ff80de1e446068f97185105d60ba806f0f22303412e8bd705fe30a20bac06f0f22303412e8bd7067a0ce43ae86d90eb23e94363830f184205140a4823f035a034c10a800507122ebc045802102ea01c41de8c2884bb05140a4825c867301bc3c88c0d028a052419c8bd704bb0044452825c86731d8c80687591f4a01bc3c88c0d0296051c030806b0fda19e4604430f83b60ccc03787910a3e14440a58145028e05241ff845100c6035411f8011061e30345eb8c2f08622b343558763030240346048f3f0fda23d40358a92861f05240a2851f066614440ed83ff08a20354008830f0862143c641802b15260ef4671430f82920514037851f066614440ed83ff08a203540088063047e0cf43af87631faa1f4c80683390b6a0a8c81487a9037a3cfc64141db828a01bc04281db0ec615cc0088791062a0c3c18c830707a62ba41f48bf087a7051403780850292095c06b842f0b62084c15181db0ebe3f5413787591f4a3d443b185730022001416b82150f220ce41c4806b058d0e2603787910296051c3f6858d1812069c24b433990ee0fa4602426f80de1e446068c7110ee321a0edc06f028a095c0a48a7301ad06561d88f6080df01bc0ed8c8b032a09bc816839107620e5414b426f806611e4037826f1926076c645814702920d7c001877d0eae1024217832f122a1e5a137c06f032a0c3c18383390066128c250826f058e0aa411f8f43034a06f479f8c5e867301bc0ed8c8b06be0654187830700ba149c81682a9076226cc2d9842f082a106419c426f828a051c0a480d701a6102c37d41978a9a05e20cac06f032e2eec0a581470712322c0ca8059072a323c1378be50772163484687651f4a1fb461d81a7146a317a1c4c06f191e09bc5f2802d028a0524231801519260354283842f0b0a30420cbc06f032e2f94137c1db07a1065e2c3847900de323c014851102960514291814900c212ac608850708c6322c1e983b9032e0e2406b8767047e3d447a18c5f02f6022c137833a8957161c23c806f191e00a428881450a32052407284ab08c6322c1dc8c99032e0e2406b8767047e3d0c7cb8c5e8b0f01bc2938c11191e144429181db19160f445f283d30772022c0a58145028e239c47980eb12510f46288852307a201fa2c2c48503c5158e10285988a9b3d0c163454b913e269c5ed4531913e158c5ed450f980210c45f444978302055a1b6cfd5056509be00e88d884bb00440a5814512ba1534040424b9ea20a920cbc42f00de118c0cb8c8a832b147c29183330329078e2df8408832b0dbc458406f80de118c0f18c67049606540088be90ba601bc23181e318ce) (ReplayFast.packedGroup 6 0x1a0a1e7c50d079d131e263866e897712ec0d6469986be1b0a2f5c02f0bd5160e01685828c1f06cc30741578626055a075c50d01d5059615e81648d2300bc49740578016015a311c5a50c4518c629b86308ceb16cc34c409389da024a325c537126d052e13a814a8bbb0b1432545078b5e19d226fc46f0a0d06160c08184859718a42d285370bba0b2c49b44bb80221a7c0678adc85a70e6c147c02900fd09260f48309039d076616982ab03f609240ec828e849307ec124436d86da102205bc467016d10f621e808c87bb137c1ee4165897613040b24455814a040221ac263178d0f7622a833507ba10d43a244f589ea1a42309c2e9009509964b8895f04c9119652182ac84d709ac0d685b7096e1a7c30986190a7e119200ec01d0def047c33f46f5802a275a115c48506e5089e113822b009d1bce009854311d11b8e84e8fdf10991b86158859520311b7e2d7834e8da30d74212898505591b1e01483ac8d8b08ec7da46c394962752360c2a104151afe3ab87050e9e3d0c34ac17b02b608fc34a46b980520e6416c40578226015a19fc33f173d12b63638fa51ece008c06e84ac8d631b3c7b380430662042c801428588ee0a1431a46ad9c8e0d74720464b8c96193a355c0290521184e22e826b0c2500de0e28036807b113c2a185af007a14720fbc23b0e5e17540fb85e281e714ac07942ed8c2a18441768852868b044c1a24387872e28e41c346a9855a0ef452746a788f20bf2352c52b0d470d742cc8fca83bf0f141c7403d802a206c2de89d711860c3c35d876103be122c01e45738ae60e3a350c35b1556187a34ec0151f6d01de1f780768d3708c416b4695842a2212349c4cf08591a3e11888848d1708b482e42c9859208f2244c4890a051a0e15f82f502010e9e1ae83a68b070e5c2c1467d86ba2b3233ccb87100e3d4a19fc9f7067d182e2da860a862b089418a4675800a19a62a184470cc30d3c32ac4130c8741d44eb84ed0986206c046460f835e2a54027416783ce0c4c1828166868318a429b85a50a7e183c1a089448c6318a42d28937099a177a020c3210081189623889788c4714fc4994617933e37e2306c2b30fde1b8a305c2a30673084419c8212887316bc20a8413091610e4046460589f6197a2fec39f13a901de03b85168bf318745bc82a48bef0eec1cc908c867309cc19c81a48be709cc12d8301047917ae24482908bcf094c14d820a83db003c43e817102e607b4027406980d205e22eac00f0ef1174e00a861f01aa038c1bb41c792ba071c04345d186be0d9c7094581873e06ac2c045c786ce168a2e2c3670316056c37e85568b4709141da459d8a5614a422586148aef11e42bb4599885e2c04197406f882611e403740cd819a04222c8cb5f094a0a9c05781068b1b0e5c2124589873e06ac61c45878306056a19dd015213a264c19d4585894e2a1a2b9c0050ae511b629584a308da0d3a2b1c4490ac5160e1dc82d8891f123c53740f381e60d3a236c52b0946005c20a40b788da02da034c069004115ce08980748ac714ac1a7801501e50c6e360831a8a9712dc00b8046810b23fc06780848a6316d4848811f0c4d149e27683d682970b9c0a54007864a001c3c480bc825704ac0f8452394d614ca28fc2c1053e013a28cc5a916c5144601682f8879f0dbc1e786be8a1f00443ee450789960fc404644f388ee0a1431942bf857e0ba402744ad800a056c19782150d39055e0d7815702d512ae3e684a7054e048a24bc24b1599071e1f781c68923009c400407d826a04b403e81a508d20aa2231c25d1362112400a83cb0792104439d803c88a3300c1594437877a07140a0440b9da2085c75043d3825a034a1e8c74b0302062c74f43a784960cea1bec2a51ea213741be833a831b063409c43899616189c150856f044a0ce60d182ef00950cae27686be8633004409680d4840f00541034315854206940258954861f150400a88c30d7611240a3843f09da046c4eb848f0119046e209811b069d0c1e185827b01390bfe24182f8856f0d74194427f800e14d201dc1890f41006600c803a8257006409540178032005a137c01909e5097600c89cc823f006408f41d58032075201ec0190079087e00c827e841300644914205803223920ffc019092106fe00c821e832f006421b4193803224220bac0191199059e00c890c82af0064541414b8032242a0a4c0190b8d034600c80d0809700640254147803207fa0a2c019037d023600c808c809f00640274133805a000a079c0190a5241d427689d7082603cc32a41298a521974159879d0fde1714432864281df120c09440eb82662ce2074c33101cf3d9c15840918b6e10a411885e480ff120c148406f883215da035c189032d018e118867e80bb1c1415a405986ce014e012839f04a900e60148262806716d41518212803b0a8c22e4019803201bc00e8c7100721e44606814502920d7c6338321002a03543ee842f176e009c27781e30efa01fa00ec03908c60d7c633401980de1e4400e80190066060444f8c08803300e403787910a22052c2918319060e05242318c1500b22f5c61483d9039e0ef40e2894d00322442019c01d007201bc3c888c500de1e4401c835b028a052400a862101aa034c617842f047e05ec387870d1fbe1f4c2fc803308f201741518c330ce630a2019c06f0f22)) (q (ReplayFast.packedGroup 6 0xa2c2018e1f132a0aae20c81f6851716ec60c8c1d0b4e389c122850520120a94155828b1e86061458a440388061fd4707440383a63784055835f0f0a01e21b2c6a105590d8e05583631c46107c01d821b9c3e086c7078541002a1c94055436383a620046f04241873e03a20e9c18103a609144b0895083a7380c0c080ab08b2388c10d8e0f03a61ada10dc35f07cd074e2a485b51c4e14bc0558c19183a107c0c082ad05622a846518fdf1f4a0d6c1b28363146a18f430f81d3043610bc201847b090209022a4c1810156107c2ff8215041e11c611f86b688b3380c0c082a505623d0c7d2869483e316bc0f840ab9c3a02ac28e84190b46383c135c35f06dd07c629c86ea815738940f886431c3a37cc122826b1c3e02ac4ca8e23083216a4209426b8b46383c1af826b08320dbe073832e84d715244038e1d1be6168c0f88e250c860c9420984110a5e09ac1b7817f076b2c547a182a486df14e425f82330c660dba135c5130a16273a0f8ce1d0c86380c34f841903e209ac11f8df30ad220320f8c6431c3a380c25b85491c4a15a470f81f11c4637cc055c5a31c1e0d8405583b483e316dc29d822f03e211642ee84708ad3387470185490a72006600780188a9338742a485af0c86104c20c85791c3e15a46f086431c3a146471182170c8115e62a48e1d0b5e190c20984190a9214fc2b48e1d0b5e378432185a31c1e146471182170af219aa2b4c5491c0615a471186bf042a4174143880f0e66389a407c6431c3a12dc23c860c8e6719fc70e46bf9c3a190c7018de10d3e15a471184190bfd09ae25b826b08b915a670e85491c06190c34f8df3083237842d18e0f0e661afa1b7c36f0ad115267128de10a9237ca35fce1f03060d7435f832e900f387432185188a930604055817b0e1e42742a488071c0520364ca8e1e8a93190c70e85190a92388a403c6430b46383c70e869f0977106433540ab8c86387411f82451c0612ec34f81ad0156036237ecae30dfa056a321c5a31c1e10bc3214805848a1522357c9f50d5e18f2384c23b0c95190e12589f48b471c2470f8e1d1be620142d185431c4a146471186430b8e380a321ce230d3e106401d4019845a00622d1ce1f0a32388c40380150c3e0d6c2d18e250a3a190c08645a38b46380a32ac5a9002a19542ed48078d3e12dc20c8643002635bc3fe81c51c4120162248e1c9003003c09547ff85e238823fec3ab215e1be2330c449002a1982384ce1d0e12380c3fdc5b7061d1c2670e87091bc21fde00a83251f6d1c2670e84491c3a1c2401e8e248e131fdc10b87091be51fde70e85191c451fd629b80408fe3106423c87c28fc70d9c3f147eb86760ab23f4c35d00a515562dd88291bce0ac42ca878706ce15546ed47e587760b523e5d09d158904a61b384fc81e703cc0098d670252378401687c7872e01ba094c8290a56111c2098419021a11e44d981291bd91f161c889b112351f0e224841084db09b43e18f2307723c4a3e1c3bd07763c023dcc2150d61005e2d78415002e1b7a037c5af00dd1ed612287f51e7d01de03b838e8f670c340e7447588ea06360c680d4887316bc21c849508290dee162837a879b0a3410043c5878a0f323d8c5630a691eb62b189a086a314341a8477b80221dea262c4c5099610423d5c01306a51e6e2db83388a2f0fd428b4797811637223c8c1a713f113d65228a47071d113654784f514d910f6226843c8f13002c4cb478582fe17523c1c541147d0f0e1c783910786188a3bec44709e9051640984c50d79025e2d9808d028a025a3bcc6bb089214bc83c45778a3a112c20c85770dbd01be223806f02190dae15683bd18550d5e2a089d706d60d5a3bbc4a304b91dc61cf832c8ecf08b410643778a72245a1a8c50b09d60ddc1a84623892a188a3a3c0e7065915560c485548983107c692436b86d6023221bc025011610da233c64b0f8625c209fc13f09821d1a0ebc46703ad0afe1cb8a390701012e0e581cd00960afc0d1475d805633da3adc02f005a33ca0e8c42903a11d6620c83aa8d4342747ef86a1065d1d2e217861e8e8b1cfc6aa46098f0e3e941b3818b0c121e823a0c2b1056a3e94806815b02f6085411f81ac8b3314ac80a909d0b320cf2033c42f00cd1cfe01682628e7b00b41dc85208e733f8c209473786b618820e8c52b082a14dc10885dd03a11cd654c839713311cce19286f08e6310c43d647258dc60ab2079c44701e518061af878087070d7c290432988020e0a0cac39508320e3c0ca841284f3068402b81e9001626ba0e8c5b7082606b42f082790c020742028d015213a01441944723872e0ab484e83288e4314ac38fc2b900061acc3ab8b268e3b0044043427b84f60afa167c2cf14d51c6613e804a8e2f14ac13b827d041d1c561b38a548e270a6c07c804e8a9f18742a785f48e1b0ec41a8470b848a1fea1e6c3cd0119173612285cc85a335a40178d90826704cc15a413d85a204f2361c6c309b61c0a1acc70506b11c2612287c686db120c1b6468b83122f9a311c48b0119177e1cb8a99065a1064179c35b04c909a631486230c2a0bcc13444df842e1b0a238c5df0bca11c45b943cf89be22ec00983ce8297003c29c822d0d16220c106814b02e50dbe2b683f706dd1bee1cc84d6856f0d7415b8b0906791b0e0c5815a838f00440e34683860a) (q (ReplayFast.packedGroup 6 0xd94019436d8f3242742ef43658a6e0c941df411f9702163a023c245008d017e15a870503021164653815a808f062435b403380660104023805f023e386471e8335855a1dac1598fd505623d9c241839707020cb419a8bbc823f38f424182ad0ed6159c68a800b0e7e265c6bb405f8066011c1ff8041023e37fc02f81551be20ab43b585671a0a002c4cb8d69005a140a08fc219023d0d5e1cc802911c5047e019804707fe01046f6803f023e377c0aac43106d9047e1cb85030d5600b468187891acd011e02080471bd638bc08f85bd1c3104e61ae837d0849047e6fe81391c6a060c08f82b50e0a161c10b84490a3238ea09ccdfd008204e41cb82b1055a180c7b3876b08322c9c20a802d08f205546bb41398b5216dc15a8e3b1c1a1c141d5411f8e823832023c041023e157408f8df50066011c6ed823f1bfe01041ab86031bde10642db8138808f047c6fa8041072e011c2d18df0808f00cc023435780820e5c15a86030e5a106409c85a91bf6085c31d81768273104c21784e91bf1011e6ed8041072e37fc0238def061e230c8028449002a16a427d807d027237ec1ab83010606197410b84c5024e08f455b404788ba0a1c02086030832011c23c82dd1bf105565c5815484ff0aac703411f8432047a110c4490c3e0d6c27e411f8082378c1588f67023e010415682210e7e359a110c32500261f742ee415580260884551411f94fa377a01dcca308321f0a019c155006600ec6f58dfd1c6a060c238403b823e05540198041007609fc23d8219007509fe11f85b504fe37dc2c684531be23414151c321215509fe2d38481076a15a4709403b9bb637942cc83210aaa37a420f803a823f0554019823f023e37ac6fe8e2f1c6a16cc0c189a102f61c3c80a909d0d4a198470c411f82aa00cc23b811f04fe37d46fd8df70c3a1bdc6f782170b8909fe019815508ee047c29e89a11c5a16d41bf8364823f010408f8df51bee26842b1858d1be1047e13f811f0a92101208fc5a7023d09fe4d0903b1c520c840c1827f1c21055601982a3047e01041ba8deb02aa38ec20f8a990eae1cb42da8a1b1c1905561cb8dfd047e169c29b85b51c1a141435b8603042a055420c86330bc90dd611f804106ea18f410c8dfb083e2a643ab872d0b6a286c6f7463d847e169c29b85b50fea18f46f8843109f237e231ec5a7072e04ec3018e0108323e342828287042a068c2f281a70c67196c1e045b58b6a047a2ffc41f09e10dd602082b11ece0dd46f4841f15310dd61528f510b4e1fd40558dde854701041ba85c900660dd411f804108b2179a08fc2a3023e08422f3c5bd1bbd17763638d02806700cc6fe82191bd50d1e29b89a080670d1c02080330b9337c42dec3970b470ac47b389d48ad310c415282b307b61f3c7ea85691c0d16666f28ddf08620f6a2b4c2450fb21ea2202c4050ad21634714457986ba16643e04569855a17442cc44059c26139470043659c2238a47168e0503060d7410b86fc8067010401982a505623d0c7b38405048a0d92202ca7d1c010d9679f81bd0eaa3e321a3c041068e0d9420281291c691016020855d008215a401983b509ca0c8422980150fba341a1dace07048a10142d38397054a0acc1588f8d0f9e3f547b38287065a0ed43d444059c6615e420f84048af3381c36e8e328ad30c846f280331bba171c6f485558aaa40ea1b2c3650f5a38ba1b2c347008211dc1b2855d825237da1b2c03306420dfc1b2903b0a93158c7148e0509cb0914240c1830d6d11de6f1844f9342155429e437f900a1eb47024365864238b42d987b0868f01041a3837506ca37ac2278e3a86cb01041a3837506ca11dc1bf447b889e37ea23bce39089f107c30144058d421caa1bfcde9083e0acc15687231faa0dfc1ad840505aa10bc38644338732093a1b2c03306ca107c6fd82a51e860ab41908e0b0faa35d400988ed0fba00a468943b586b61d2a1bac3750432051c6fa43ab842e18f21bac1471bc50d1e1908a3e855706041da427f8aba0ac20e9c36705e104ee1569015015710c44fa4069845a179c0f640419be602ac09d80411c46107c0e98e1f132a08fc034814b1c1d074e05581d31c1e08361af80e70f01074e29c80ab083e245c685816d0026117c6b7416d86423eda0a5c3210d39010609d814b03a637cc2d280411c3e0834707816d132a08fc034416d8a760aaa034c18906ce02ac1d58a1106ea1d3c21786c91e86008c03480dd02da35ba106c3211375010629d85a5015614fc314820d0082383c1af8a11085e185411f832f0e9e1d5c7a1872d1e762b9413f8346808314ec2d28040841b1064384413b8156052c0e98df31bc206041068e23083e085c09d84330e6e383a106cde11be6052c0e9820d1c3e0d9c0c087fe8807150c2278015044616f423b8614841b060410684e5042a192c20c89871c1e05ec857866a841b18a429f85a5015608fc30a842f089e383c1af86af102e085420c864a8297074c6f980ab1c06100c711841f041a378423d823f132a052c70f447b841a1d9c6f0420d841a08fc22cc1810d6d08360c080ab083e16c410682150c7a04ec38187011c1e3f7c3ce85430b92186c4c686148807074c34d8e0286c7192c1bd86e88517106410dc2310c95074e6f980ab1c4a0d8c70181d31c46171c10d41d39be609140e98de10a76) (ReplayFast.packedGroup 6 0x129c153853300da07740e7405591ba161402a84568037008c262801a81eb0624178401b8036086407a8ddf06be359c1b58de681eb151c01140e594f6094402740238282006c0118d0301ca0c8c3058ddd0b9e37ac1cf84250482379420f86f11bd103960a0801b004603d43058ddf1bba03942388dea81eb050400d80231ace340c059c0250759008e0a080f50036008c05985491a1102ce2ad88131a1e0e5423b40238a9203d400d827f028a17a407281ff1c260d643e081e103061e8c1ce86cb0ba2106c01180b30aad0516305801b01ea09fc16780f50d7a11e44098013079606ac21f818302b21c0c7ef8409085e0d4c1f88144887f006c70382ab1c690b3e0ff8e1309ca386213fc3230ab607fc0f08e170de20aac70c40f58a9203d20ffc60b1c0103d607a8141003607fc67989011a2107fe0ff832304fe06040f08d750cf61e0c365909d04c635cc5308367006a008213fc323004a078413f844d1c621e0c71c41ff9a1235b4012844d1c2903d600d80f50283129c153853308ae0424167812f095503d607a860b1c02341c00a8181011600947048be7038a1c3c0a086cb0762124406885411c0d03d63058d6a803703d41ff84c5003503d60ff83ff0a0603d410c843f098215543688d208aab009c4ee87570bf913060ff821906461bc41d680270982158221fcd27004e02820ffc3ff0036140c10c81ff01ca137c68d41ff843207fc44088130ab60e5421f8d270aba15e221fc813072a156c10c8443004e34842f6870a83ff346c2408e6a81cb150c440401b83fe140c0728219003610fc3688d82887f00ac050401b843203d4191801b0aaa362200dc21901ea138421f802b04c61c3c00d443f86463a3c37889bd1d19006e15c86d917ce0ef40e28521003601c20ffc21901ca140c23883ad005635f46c481ff0b5a10fc201823f0fc112460c4871481cb086407284a119e9039610c80e509220eb22bcc9ab1cc9140e281856d86be1faa2b4c2ad1fbe4054218868086770d7c19d45038a0608643058e511026156c1ca8e57030e002c68c855d804e135a2adc5411101140e10c855b0aba140c10c860b1cae00dc72c455d8432156c28182190c16395401582190646277439889bd1cba1bc472d45038432140c2adc60b1af5140e10c802b0c16395472885030ab63962281c3230f06140c72d455b87a21012050c35f04ce02845494555877e1bc408840f588861cc421882450e161cb45728fdf01e9153612282708687098c39582170686244a01bc3bd006d15261af833b0cf512ce20f84b287f71ee41fd4547864642aa29ec249034105160a283af1025101601584048a07000c4de44df804e0eb2266c53f1e2d1316191850e894300ac1d64481804e110a23dc02b0d6911de530909d0f8111c612287e08887098c385437f887e07fa086c675136616cc250810d08860dfa226c181080b15345f3437f889a133432b877d0ca10b166ef85431bd509fe13187c080bf0104094804788ce379401980411c62011c2a1837e808f37dc71a852f00be09fa00ec0330082119c10c8de5003a377420285431bd6376c0238de48123024446580df058a193a233c0330a8201042e48041006608642a085e68497092c41a44618ec628ba1a1c34307f5078e21881e288bb0edc01682fe88b310c427c444f89060dca1b2c1ab0d190d1e01688e0863b0edc18e41d1847e402208dc23103a100ee22488c3040e1bd4293835b007503ce016871e80df00b416a4033808204a40798041068e00cc0378ddb023637c419a8dfe823737fc2418df70642113c6fd82c302360e640168364889f0c846ff84831bf20dd41b981ab06cb35a44ad8d048237107c1b2406f81e60d1c0198df500de046c6f843f79532156c2e5411b8b7a0102037c041072e16bc223811b00de1bcc0168d68868f0d1c094804086a321ec156434781e637dc0198ddb0c1637bc020834706a201041588f670f4a177a1a3cdf5068e0c446fd43518bfe37ea02ec05d09bd0c5e13187f281e700cc18b80f306a201041fb844f02520cd4709444f855a1dac241831f07620e021fbc041025238da1a8c317006608641a843658b7e202a1a8c041055e0ab43cc909d06c90c5e020831706a204a47144351862e01040798033089e0d442de83f71c25113e0208de506a210166ef83a7076e379a18bc041006610146f1844f1c0a116418b8e2c88b32e941b682ac889f16c402f440581e600cc20286070081101602085e70b5e01043e38447005a046c3798d6686a3111c2d7810d0236104c1a88b6e876b000c3ab43ab823e0a92079c0f3043201041d585e686cb17fc1b243ab864215542ff8de886cb177c6f440f381e60d946f18e29008238ac1cb818307690d9602080f3089e0d941d589a087ef1f2c3e043ab875615e41cb81831c2a0ed62ca8461034e06840de87e2875738c41bfce1306fb0e5c1be4365806616b4330424787320c72079c24701e6378c716860b06223812079c24700660104079814706ca0074020839706fe0c441be8e0886ff010471c837d876e0a5a1b2ce17003a380418bc2170c7d0c4610b8311056903ce2a389a101e6179a123c033008218a429b83651bc640f41ba81a7034206f418b837d1e8605e40bf82470ada0fdc2d0437d8e9e1e9c2ef4375872e119c20c87350d1a196c10a86e886cb))))) (q (q (q (ReplayFast.packedGroup 6 0x51e3fb8019002613341bc844905a200bc02f810d86323d4c13b8a7b04b5020e00c8013099a0c840a3810d0c160b1416d821901063edc04bce771ce239d42e38e5281070b6c00c8013099a051c08684490b66104c162860b083229742468421012e08141a9835b07f2020c0de832f0e9e3d0c3fe8f3f1e4e091477542db864200640098fb7058a043422485b302223af400c8013099a3afc0a38eb9082610643318e42858b0c8400c80131f6e04342248afd00be00bc168425d80520b6a0c1c00d1fe9033e1cc8a390acd02c60d081a305d21ecc2bd403d807a3cba00cc14b003102a60c4840481271e6c049854a8077128c2a54019807616dc00c83890151024e143847905b9006601d8019012639cc00c84491c8616dc1878e710d3e10646bf81c50ff9024e01d80190b6e0c3c0498dbf1d763c8c0c18389019e017c802802b0161024e00c8563007616dc1c4803b0b6e0c3c042801900be024c75f847b1e4d024e00c803b0b6e0c3c224869f0832086475c82190892006428c86631d7900ee00c87d1007609740498da084bb00ec3e8801904ba024c776425d84ba1f44162877707910b1612e80a98fa20f2429780a884bb00ec3e880050032394c1e185411dd63a6c0c18f4e8153097424a8005015100ee3e880050a0e00ec16283d70a5e1ddc12e84950153112405443d78fa200ec002850707920b1600c8f2b08920f0c297854108263c8c1eb8eba807700ec3e88507000a024c00c8dc308920f0c2978541082636f41eb8d90831b085c32e858080771f4401d83f1031a0ccc23183c9056a1ddc27082c488c709147be418d831a141c726418d88c60f243bb825d031a376a231c1bf1c9d0fc62838005003239dc22483c30a5e15042098e711c860f5e20c8245132900ee3e88507000a00ec04983d6815302a420943d7838a00647be8aa1048a060c43a83c388920c8437a88c307ae149c2e4403b8fa2024c01d418d88f20a3416e4093837e001422483c90a5e1ddc12e8413092a063423983c30c46024c1f883528793001422486f5040e230c1e48463094611d4311403b80321124156909d007614bc2a084130eb23ae2054c0a9031917263e184fb1381163e3b982b4895b062c1b384ac821b19d4214810c8ac7364410c8d7e812308b433f406380c602422a7c2450a0b1adc56a8504833709140cd4047836a14f43f6401d851a3e3200cc019007a011c09982d100520074190801500120034680847119f107d60b881f502e5006600e856300310b4600a844905a214bc2c7415b846612fa00ec04702b60de406683e10039056e0ad85b706f20e242db8449002a1aec34f822186562dba0adc111008e088429785430a82056c0998dab1b4a36b46bd8da91b4e18740c182e1085e104c20c87a082b708842a18541008e04cc2e482b502b636246c28d871b1609142a7415ba01a1c14023818302b6085c58a8dd88b9337446c188051b9d161e5388d82857b0e5c07440478892005402385c90d3e16dc35d82bd0b0d17262df8046857b0de415e45bf8b6e0e222a7c6730a9d16d630482b0808f011c2da83ac888f16cc07942d1855a427410388c306b60ec419787f105f1011e0238133075a0de406682d08223112428c4047808e111c09987c70a3216bc2a18321005233dc0888534808f011c2df8e4d1b363a9401685c90bb611e41b98ed28b933b5c10b86c28b7f011c22482b1026635e430485be8257003409545b5805200b448c8cf6857b00b4168413f857a04fa134c53f04d1076e37a85d281e31694078411b804a076a048c11b01211686149871283b3097c0ec446f86061a0a183c281060d118e231877886d315041b443cf88de0f3a0abc30d02ad0cae275832a80eb001403a44cd8b5e19a213dc541099907de014875a820b079c13d40f98b6203e2078c5391259035629d81f6808f011c0998d94808f16842a083790892005433090790c3e1bd432a85af07620d6c082852707ae011c3e184fb0832401406a80e10be6029412d82e701e216d40998d8c8b6b16d472782171db1171632e83f68b7f14646cc45b5a0ae32343b245a18b42365401685b70e3d16861bc87fa820b0c3c2d784490a821bd446180150a4e0f5c3e18131200a035413b80a504b60b9c08245998a1a19922c8c02f090a0be22c7c6bb0826161e23c841905760be47b383b111220d4a2c2c02f00bd158626a805e8aab0edc7fd43ab876e0eaa057cf5f015e42122a4c12d0edd151e20f868c8a070c947af4407883207f2132c35b0f4a0992167c1ab073e0b3a1c5c0251a910ca600587930ede0ca423c82f5080e1c6420c834c865331dc55e879280070ee401684f100061cf41c5876d064e0ca2252c2a70a661bfc22b40cd864a129457e8591054e033400444e5876e0be2263c3b712c90eee1dd908c8983403439685cc895720b40274477898e194a226c23f04a2096444b81b1009d10fe1de81c5023d0fee1908782873b3dc42fb435993b62982167c3fb0575008e017802b11a1006e0df82190036008c2b68e6284ff39ec73e80f586c203d2011c01b0432008c0ffc55b1cfa39ec0a2c36701e9008e00d8219004639ec6c08e7d014307143f140238036086401181451bc63604015837f0142398a0edc08b06c206240ed40238432006c0a08de309be347a00dc02300aa006a0a2c8dd0746) (ReplayFast.packedGroup 6 0x1bc401d40558c16362c21884f71b0e16ac19c8389050e359c24389748093000c156901500920ec441a4049a05a182c1fc8049026e032a001c0d900060b146c0400381b2060402a83c3000635ec0378e528007036c0e883c3074e000c738853f1c8607942af844d05e6023c02f42f38b5a0a9c29981dd039e1aa417b89c483cb000c68e80250869074606d80030841036e06d85ad1afe0f0c1f083a700be360c2998457094a14fc0f283ce81b735fc22c8d8880ab015406d8d7b1bba0ef4015838281b7074406d42c9877a20d206dc05501b612841ab418181b206046bd8e5f0ada1174729418181b206041e1824a852f10c473b418181b207440c04277911a0ab212fc41f04810746125832307620ef41c7902d072a11e421284af1b061bc46c3418181b20b1406d40f7872240b44d8884907b1036e6bc85cf1b11036606c80818ada39bc1db8e6f072e0a5a024c3231ebe00441c7808107ea012426c40d98ada036407b818101b6394a0c0ce53076e0ccc72e84312162017c1538533160606f471f849f067e2d7207bce531cbe120c076c3b7055a1dac1c040d98ada03b407b80d901b70edc1f083c900bd03660e8805f055a138c68e855f1c860ab42718d1d089a004412f842f01b6036409a80e102ea060212fc2b10f4a0ab480a84f705ca0cf41ed8e7508320c9c17940f781da15b407b83e100be04b408a84f9085e3d4c11f82510822402207bc0110ada39e415682b30dce3f7c7c881d100be00fc14684e310ee20cc1e684af201210bc20e825f0dda08fc7ff80f683a30ab480a812d022a09dc0ba81a50cf20a1c0e8427784a210ec7a940ed8ada03b421083b707c2017c199812d054e14cc08a8b0302ea11e424f8f63059210bc13b8318884339dc2388e4288270f8473b43db92de0f6c73840ed8ada104c0768e77076e120c7b1842f021a164402f40ed8696390c12284c10fae03b2209ce791c9e3a5c21884c108c110460ba8754880b144c18d43f9854204b42b78115043a05d21f8c5ab07110f5e74b85551cf10f3e0e7847905ee09644e28f6287930a9c299812d1606045423c81751ec60944394430188ae14cc0f281cf0602148a1e3c1c504ff009413f43c3876e0ef46bf405580aa0502155cd89055635fa1abc5691bd50d4e6bc80251a2d0cfe11f82c8865f0d7c1528f51067a2c241b7430f864a143a173c3bd07050b8e25181130ed2040c30281971ed9080e20c8479040502be19284a3015e42143b48411022e09ba16dc22711090b4611f80ec859300440968ad11ea50b161af836a856f112c36f42ab8696362a038d02f00e109f663b834d04fa0b2213fc08b0b860b1a076c43101d9096e21886a8840f18dc235850b097105b6126804e82cb188c211843881270ab480a909d056d00ee0b2803b02da398472980931ce20ffc1ae84971cee182c01f84af03c71a6c73a4093812639c20b6c03b02ca05b41038e571cca006c7458de50646121c2578e871d0a0d7c12d8d830a1e3484013868f03c6095c744425b877a00ac2904207840e1b44733420782da059401d82071bbe062400d8e6d090e165415682b1174a2a8435b8fdf0f0e407c0de823f10ee154c0d2842f0c3617bc1438e6b13021922103c165055a40547fe83b1071e0e5415a900d05be069c3a181a082db059401d816d0126399400d8e8b1d0a24ac4aa8e890ade0e240d38431037a16ac19f8e8707620e3c1ca817681f32ccc3bd40938ade06f445b403b82ca024c07c803b0b7e394a01dc09302ca03e401d816d9ca2395c07a8e5881f3398c72a8e7b06c206244958e81071217e42d58e7e812705940498e73028a39c2049c165040e39447338e6301f2024c0428e6a81f316dc73380931cd6096c3cd829301f216840ba816c84b7088468d40938036024c736422189be377a103c16504fe08143688e56840b0d7c033c46500ce0dba0c0c04f02db06c40d041659c86390435687ea821f04a4699407d843200540b281810a8204441bc81f906420ab40878fdf08ce1cfc3ee807d06ae05b469d407d9276367403e8cf6830305941fd854102220c8415686e30fba1b1c69b416d81062ef20b2c015064204a43ee86c71a65051e01782628223044400c81331b02004c19083ad00521f7468f41118432006419083ad005a00a454f87dd1a6103be01488e0813f04b40804097805a00a467c408982ca010a041c42f0219017602e80ba80fb120c1cc80cf154e03ba02ec693016901161cf82de807b0ab41cc88e2803b1cb44c140198032004c224801d0d3e00f41e58813079e0d4a01ec449003a1a7c00c80130642081400e84490d3e12dc04180190026088200ec4490032004c00e83cb0ec2204c1a9852f079e104a00ec045028e010400c801302da051c04180190026133404f805d0a82230c10383b106b600747798ef11ca63bb415682e303021b2c0de802100fa02244ae401d8032004c26681470222020c00e8e771e5a140401e401d8556007473c405d8032004c2668147022201747788e531dde16d4775405d8032004c2668147013e044404b82ab1e4e0174796409f828e3a6c088814701063b0472180878a023af2022c019002613342248321025a3d7c18c8f5304ee096c18282ef05ce021c4ae8045078e027a0a3c3790106112400c80130642051c25b869f06562dbc102c12d1381)) (q (ReplayFast.packedGroup 6 0x184c0b743d79e520f1c79543cf894e23743e689b107b213ec2848f6a879336ec6e18dc10f5e1b921e3c41f0dc90f0e6e183ad004a356a1cdc87d010a063c0ba84aa871304bc3b743838b5a142424d8685151d0d36119834c86a73c9c08d8d5a84db355c13683c71e450d36198816f02ce0662198c1af0c1e147c54542fb885e035a0bdc17b02f208fc0de82fa86571a443e483cc844733ec6b682231b710c7e0208edb09c236ba0c7c1af031e2cea14bc29706550c5602581a086033d7c6de427f8c361782134c17f1541029e6da8d9f014e35b2115c19119f5088e1cd85ea83ab3b6c77680371dd507460d281af03530a740274191805215f2065c019019504fe34b813e82b716941344139810a075203ec15300f90376005834c8117006454f40858322056a00fc01f010a360400c808a81a313bc1c14085803e022c00f808501a20fec6c18d79003604a42b140d1803e361c20f8d79010a006c2b182ad1fbe06a46b386a709490216024801f1af235f404282b5201a03446bd84710fc2362411f85a5130e100a068c01f1af21a3c2d5823f0fea161a042c01f010a35fc13b8d86815b0ac47b38331072a1a9c1c84085803e362c2418084811701246be4085803e12bc6c3401f810a022c0998e6f0092391400f84a11bc5007e7318e7d055a1b2c7be823f015a39541228e810546088c3108d1f01ba0d6c00f40ad9cc61b042b7831508de02b409040a98a121662045c0490116390415183530759022e0458389009202a400d8e61005a1f9473340a99cda399c0548e51038a113c730832301a21bc42388e6a81a31f8c73240a983a21a3a045c08b00360e241fd80d10272017c11580a91ce104e6151830081a304cc73940a18aea0eea045c389079204cc1e7808b038a0c7c05082a301a215041e183d681a304e413f83b1002a034213fc1c504fe13043dd8b9e84ff09fc69343c3855a11c41e14139838a346400a813881430e24099808b06421bc4050431f9cbe0a8c694802504fe110c1d8831f1d2d0f5e1e88f4e879f39641518d23004a0b1c22186c91d1e12444c38e84879316ac06f868f054208fc3fa8f7d1bce3a14015826312f50e260998388827304e406840a181420ab21c4c04907123984045c321055a42ac04543898092047415680a10a82005441280010dc63492050c015104a000469180a11a41047613b8e68817b091408e867d0e4e1dd43af80bd1f5d03ce20f845e8117000468e4071804a20d40458070810b00640248e4101e6006c73683891cd616bc02a8ddf010a0a3473381c50e3608fc00b84950896147420b84190c321ff429f8578810b006402480f3071239ac0428e508713006472084710032390400d8e6d1ca2152c3cd8479050e0b7473340f38032012473084470092006473083890b5e03ca1c4c04900323904735838908e239421c4c019009239b473085b7072e17ac1c48dde8787000469343b589c20e0a1d2c48314fd0e2e15583ac87071d5c3b186a286db0e7c35840bd8fa60a1c05e4361873e05da1a1c02b06850be604b82f886af13e41f284e4869716a419742ff805a0ee417f4141877a0ee4794406d828223741d187cd094e157c153806d0cde048a0b2c165002d0d0e0128d06867f0ed43c0433d864a1f720c5c36103160bc2195cd71004e33fa193c2630e7e0e2a18cc707122500d610a834518ee11cc0e0402186ce1b2c84e8021006a2982181c18b06ce0ab415a82b1213a1c143c3855085ef132c1d242f3872a298216dc4cb08590b4625388dd1372041a162c3e913790aae012802b1a110a5e012880884a700ac1a1424d80562382113c1ab073e098210dc35f111d084e0248e6681cf039c53041e98a6e164c2b540bd88621ea2001c0031cc5001e05e84c3000d03ae27680ea83cb062c0e941e392c63cfa0e8c23f1ef9060615083390a5e2202065c01307961af419580ca82730ec413f40f98a820d4206cc0f9170d00fe181803e8093036402485bd1ce5012606c80491b0a060409c804981b207446f380030a060eb4013804883a302bc00141818942379a00fc08b003d04e60018333007504de2d9832e81b3036412583b107860e3c1ca85a281b701cc02b40d986fa000c192850f0ada3474040c2ad213a17f2037c3ef09b1015625180168077128c32f8f6d13620f6428486051ed5000e037860b000601547478e7d007639cc748848300de0e5c388858d05861064742821b1d1901be0018e4900de3a3c73e803b1ce604e474285ff055a0abc1b68e8c80df000c72c84711c9101560018e7d007639cc0aa8e908077000c73e833306460de402a81f90c163a440378e8f0b6224ac19c8de7050e121c01d86f10c1a3a32037c0030ad239f202ac0031cfa015474783230da23a14378820d1d1901560018e591cfa173c72440498016348a001c003010100fe189824d05b5000e02480030c1601542d882571616017c01f84af07c2078a02ac60b00aa0aac15686a90e7e0a5a02ac60b00de015402f803f07ae284c20940558c160a840968b03020211e426484af095213b402a8e751d260d2c74a406f8c160ec41db8e791cee10c427b8e750b56015402f803f10ee3dcc3ba82870f9e0b4410940558b562c2c313877b170e094c0f4822680930b1400180490c16362c1bc832303f20ccc02a8d891256359c24384af1b0e) (q (ReplayFast.packedGroup 6 0x1c406880f5012e0d5c11a89171df2091c6a240d1800e046c03889170736025c00c824880e3033448b85b3008234fc03880d11dd501c648b8d3f00320e6c77682351b420714038411b800e033448b811b01ea07dc26e411b800e033448b85b30082016407a811b19fa03446de411f88521b1208dc00701ea033402089170b6600641da826c80b3001c0668041122e0c941cd845b0046023c6e1824500b103d619284e68137003c0cd854d034e0854035401d80320c947af8dae800f026c003801d0236047c29c8ef51dee14a41528f4301ea3b74440868b1b45047e08d8007003a003c08f8edd122e00dc6a08da3073e0ac451986cf0f22052208fc56d0237001c00e8ee9023614e40948ef48237001c00e8ee9122e1b1c6a040078136001a01bc32109cd001e0a5800f000e241401b40459dbe05147704037800e0074022853b0a7217ec01b8d9f1dc63b7c08d8e0080a700ac1f140378bf614e429d80371b4a05846d4403780a600dc7048efd023700ac20f83e280a712847034045801e001c48b811f00a600740078007122e28cc0a481a7023e046c69e8edf008a3b8208dc11b19f2350c01b8d4482370e7c1e7811b1b4a0b7c6d3411b8686046c01b825f1df5047e0078007146605240d7887d122e0c8c00e808508b6147c30783cf034a06f408f85a70baa08ec3ef865902fe156423c81790bc6101c387411f85d214bc08f8d3d1dc612cc700411f823e33e46a2825b1a8d047e08f825f1b51047e152825f087e3bf2003c01d001e001c08f853b0a72074c2af81b5034206f40ba823304d205aa08fc00f122e0e6c08f81d30e5e08ec0d381d51a7a00a41cc806a83ab0e5c2c682b11a8600a435841d3823e074c2ff8ee283a7163477d825f1a85047e76d8eeb1a7e0e7c2124007803a001c29c81d3023e0aec0da84570b06135470041d38a720752003c01d000e074c2ea41d583aa36820e9c17f122e073e11a81cf1db6368469f84371dd9001e48b800703a60aee04b83ac823f047c6cf4271812e092611a82d483a7245c76d8da11dd61fa469f400790fa245c042818f009e001c11a82a51ea2059e0b381cf812e0b520b3cedb165a3bc209ecda90bfe368208fc58d1b49046e77c8efd06ba0cfa061c4f1083e13f41d68367005a373a05ec18906ce030a02cc539001e09c413182bb042a1c3c25f817302fe069c58a836d1ab500760a5801c808f0054377401d808e007408f8f0b0312074c7864047803a047c023815300b2245c0da81a108ae06f445b88690f6e384a02cc129001e35341cc80290bfe3c54397823b034e01aa023c01d023e003c02385a7126a175406a80bd083209046a44047801e016448b81b50a5a068422b8f5f037a046c47c823f048a04f402383831e3104f61c18f0482373c547808e131b66107c3fc4059801e046c198890500b205146a7405980b2097c6da411b9e2a3c046a6841f120a117c6d94053817a175200ec5bd001e04f400e81b50da605ac143821504023e44159401d80a600740c4800f023504f6029801d001e04f448b81b5061214b40b381a11ebe073a09ec17f02370d74178811a817b059c0cc80bd060d046e78f8d5d120a0e7c3cb869880a7007408f800f1e3a24146e3835f06d63cc200ec11f00a6007205ec2a705a1014e2ea872f126a06bc029407980220922029c17f001e2a840de853300a501ae35882ba80a70c1c0cc401d8236047c00e858d00a501862968f5e80a7160c2388f3509aa097c71a82a70179007608f811b001e018400e805300d624140b08dd880d73cb46e18011115a097c49f4053801e018400e806b00a606d40d081bd027a1be2029c35d00a605846b2406b80f206d422b81a1008206f4035407986ba0d4c0c4807880c3003c03082c5077a14b418042c5920a173c6e840f39e4e0d7c1f38f2480c3054c0308917036a23e422b824511f63cd41628f2680c301841eb85cf1e6a03cc6b0411b823e046c2c683c882370f24007834d0a5a3d7c08d855f036a113422b81a1037a011c1ed8dc10707107c3fe4047836a068422b8309001e0e0c02343db808201ae015806a8237003c1e4834d0a5a3d7c08d434d8b5a003c48b834d122e046e08d856d07a733f412f8dc0823700dc08d8d6302c235621e4c5bd07910d36008834d02e207d4124c28104a209221e4c00f07a614b47af83c9036a115c1af856d1e4a36f4020802b067d0f5e7928d5701e636f21e4c00f0a5a3d7c1e443d3801e245c1b883c9120a3d7c6ab83a906be0e7c44443c986be15b46ab80531b7909261e98306808f13fc1248047039e016c0ab81970146110406b43c781c207d20b0c41f06ba05821decf25078e3c9a069c12d0022034a05ecd611ba2152471a401d8cfa02f43b1852b00390eae434825f1a990cc6782825f1a910ba623b8658823f021408f872f035e147c2ea817f053f1d34550411f8a7221f4042800f031e013c003811f0a72245c2a781419e32354412f8f0e823f15b408f413d86761c3a08fc0850a7221f40c7804f000e0a7c1cd800f023d04e620f8140823f14e42a78539122e0abc359811f1e66372c79085f71abd047e1528539086a06940d181bd154205fc0b883310a5e047c01683ab1ba9047e29c83d707920ef408f4007853e003c2d6845b0d0e19645458653027a001a082c0850a72003c1748139020a) (ReplayFast.packedGroup 6 0x3440c9805d0a5614b4108820f008b0a4c062809c808701140da8043000e01a448b8045801e0114030887d008a001c02180c300dd01160228043052e0eb2021c00f008606d449a80bd022612d405380911f6a02d423982da8087003c3e8800f008614b47af8078812305a4119831480f3011403c82ad213a03cc07e4079808a0ab4064800101d5010e003800f0086241403c404380860244007817102fe011404d81ed010a038405d841906de0d9c78e85bd1e150246021887d001e01140038233056a0ab4806909d01f603f45f38f9702fe08fc0b780f1012103f667f8db1043636ea07dcf0d0bfa3572079c0010e89010e0078a330292069c02280f30466038402180b481e7003c5198149035e069c43e8045011e013c0ce812f0202010e08582b50daa03240758025073e010a075c56d1a9503262b68db08183003c11680d103260174294852b0a7208441078293013a032406081da80bb003c11680d100b901a629c80ea808b052c0078045045a01a4068c183036a14ac0a84069808a08b40c9800f00d214ac108829b0526027438b8157009d01a6022805d8326030c0344045801e0114030891700ba030c43e8045000e01be2c581af00dd030e0078233060e05c2037c175009e04d4037405d808a003c02e81b500ae029c2968fa10341029e0da800f0226025443e8a5904110176007804500c20114003805d00f321f40078059025a01bc053819d14c9017643e800f008a01740038323014e08cc04281710a8a05fc1408535017602d42dc84190856133c1e2902d08f203f40d281bd01a1011600380790a72011406181b501d7025c2c540c3808a046c0228079000e15b407580fa808b011405ec1b504f1011603c800f0a72054c02280c3055a02f41d540c38252011403c805d001e14e429d80c305760ab405e80f281870ad426080c3078504a6022856d01f701e429c853b00ba003c07d8edf017a0ab207dc471028103d60d98966808b01e402e8215046608e40b4808f034606f41438045054a0ad47a8872d040203d2022c079042a14e429d805d0ada05043da804481eb08d40b3407990fa001c00780f501f6060c0b980790237008c1d64079801e0274071807914ce046c0e08fb48237299c7da873b138e1434276814281f703d402e8007042a08ec07d811b029e0ad4257872d1e322b7c771411b8476046a07dc05d047603d448b856d028211c470084a11b3d03d600780f502e205fc1568aa10d6e026c7ef81bd047e07b414080bb016a10640d280fb1556035a07ac87d00ba085411d823301ea245c0478141037a1ed4771825f1a7903d611d81290ada03d2094c00f10fa08cc10a80070ada04a207ac0f5027904a615a85050e5a08fc09480f1009d03ae11c81690b15008e01181f7008103460bc81fd0e1d01e6816839113620d2428483d880bb003c02e80d100c2003c0c1817110fa01e418381ed02ea069417581c680f321f40078171030601e405340d180ba08cc11c817501a205a40d040d18466017411c8175000e034448b81a501ab0aa4175806f8e3a01bc4ae40d1846608e4053c175011d02460d7804e811f07440d0405d811e0244294852b0a7614e4007805d02ae029a02ec25101c202ec312805c814f06640b581b30c1e013c12c846a8123001c04780910306029c06a80d1055a0cc439f822281ab001c0488183000e0352053c007011e0244007817102fe029c1408275017602d402e8aa103ae06f407d81a4814f003c0b8817f03da026e14e829e811f001c11d823301d6023c0538239046608ec003800f027205841828199097a034404d833082c30aa40278145835e417c0b74139814e08e41198215000e0ad43968129009e09640784129801e06bc0b7817f03e6079c02b819f050e08040e7408f846608e411d818f009e029c003825901e2046c0a784af1b6a023c70b411b922e0346156909d01ea03441e981f7086903d61af824b02720dba078c12f053a042408084c9014612a427580d6814f08cc11d8007014e03ae294852b0a7205a40d181a1037a03ac11f8f9881d7081c17640a7846608e40078a33029206bc0278a7b122e08ec00382ad1fbe15b407582630556029a075c12f053a0424080847901460bec20440d581aa15b4053c0a71b7103562b6838a812308ec2ea872f0a76003c2d280f1012103466d486011b3d025e007830d061608e40dc8a2a812307d406a8283071900f6014803c80b32c0c008809f022e03ac2544007800e06fc02c4071848233ea02cc0070122001c00c80590a72025c06680711db63b7c7008397005e135a038c00f00e2034400380cd064a003c156909d0ed63d7c1cb85b303ee2c92068c059000e033404b853900323c046a48041073e157204bc137000d01c60da86d303420a1c0de82b50f7a2a8202cc0070032245c03880591db634f41cc809701ea3b7c6cf83590921025e00c8edb019a3804017839b046a0b6202cc071000e033448b801900b203d404b8daf19f636cc0fb86fa812f001c06689171342034400c82ab0a8a046c04b8d4e8237165c21940d180320aac7808d49058e1b24248405980e2001c066891700320e6c02c8daf013707dc1d64059800e0c9422d8071019a245c4d08019001e0aac02c809b0a9e354204dc399073a026c13d409786e611e415b4071800e245c2d980190236)))) (q (q (ReplayFast.packedGroup 6 0x3a640008ea106fa3a6a03cc00100f201f41518d2f05621e94156909d056a1c1400c8eb700ca1d4c18181ab128e1dc475e809f1d7101e603c8eb31da600041be8ebe80f30ab400080ad00f23aec762832501de34d4287873f1b2d01e615680971d523aac19280791a5a143c39f8d8e80f300a41cc807906223ac204bc0c30b1e085410b837d1d6e3af404b833c81870df469782ad202a0b244fa806101063642056c2ad202a02b40558eae815b054c156876b213a0ad436a800102763aa454c839709aa1d4c20d841900be163c10a8c771a5a00a42b386b903560a3c401847f076604fc1e04001800200ae2b68e99055a42740158d8d09b600941518d2a8057156c40982f31d3d0006000802b00323b1415a858f06060854765855b1b2e089c2708d350c2e02b2000c02b0002030c1518d388187114c1138ecd0ab6366a05ccd9b004a34e2000c019056a0ab438280010b36163c763821506063b0c2ad8d9309c2136c6fa80251a62087c2158c768003163c10b82ad1fbe00041518d3701860e7c0d582611b31000610a82ad1fbe0a8c06180010171027e2bf817f06b615040f44001855a0c0c04f8d95000234ca04fc42f002a0ab484e82b50a820fec30f835106b610043b88cf71a76138404f40b9855a3f7c15180c305ca102420c8479072226c43e283af0bc2134c30d80b905c20a141fd8d3b044e3672061c55b0796204c35e862d08f202d67f587aa805700ac053c56d1d5d00ae015856d1d6500ae01582b50e0a166c2c7856d1d563ac40df851911963ad4217847909d207ec16e402b864615a43a98eb10b1e085405380ad0832238463b8df10056143c6c740a785621e94156909d056a1c14696824108a60e7c0d589470ee2106475683c10afe05fc1ad85370cb6164c2b5852f0bc9028e69680251b1d027e10a82b30fde1f4c339845105fa25ac0ec84190cb609fc2fa4099813235a40128d048133009c3ae40978852146400580c70175024638b804e810b0e3c1c8848b078901e6148820301d101c648b8539012d01be15387cd094e14cc3e280f7039a048a034c52b122d018615a83ad09de00a402040458cba05f4158404385320b3404f4023802a03e200ec44b003900860c48020803b16a40ad834e801303641fa877a800f010c00384b1045a06b4192800f03260344022400780860c940078f5f003a002429c8043064a001c0118069003201c2011c007001214e4021832500d214ac00c806f08da0ab41978326803b00242958043004600740308023000e002429c8043064a01a400c80791dbe34f415686cb092101e61928069003215b403c40618046001c004853900860c94034846d00320182011c0230012001c29c8043064a01a429d852b003201bc156811b08e21f8411f86db0c6e167419d8db680df0024003853900860c94034801907160024021852b065d008e00480070a72010c19280690a7614ac07a846d011e06f436d863700460ad41d68471201a3cfc11f859d00de370a011c52b00320ad4197900d09823cfc06d823f0b39007600c832f1b3d0026021801d003200246cf82ad122e42742fe8cf88013008c00e8009000e010c48b801900f30d0c15a8079063e38042448ee680f30ab484e824b077217f469f4061846a09c403040238086007400c891700460ad4366856d1dbe124469e4023800e007448b80430032026c04880f7055a0abc23c901f06763b8c7708ee71dca19744b54009803a010c00c800f017a008c00c80bd10fa00ec0048235009e0a74097810908f20be4030c24b1db5008e189808504660384030809906e2028a00ec079003a02d403c8023003a245c08d40238046003c0fa821500f2001c021801d00320ad4156872d067635b41e68db8803b010c00c80bd003a01c6030841904d601c200ec04310fa0074004804e80f301e405380b594b2030a053c0790086008c00c80a7056a1b3448b84e11c26124468440a7804601e42b680a7033212f408d40a780f221f4003800f060a0aa40a24079808600640078023017a0dc403c8313046603840308099014705c4211842704ea00ec05183a9016a023203cc079008621f4004804f014e03aa03cc07900c2106413540b58b3e0f541fe40a3888a04c406b4079808621f40048079009d0026192800f001206bc0a4403b803200ea011c87d010a063c02780b5003a001c0218019004635b46dc828d1f1a02446db4023855a0cec1bb802309b900760218019001e02f414e812f021211e425180a304560072051c00f10fa001c02180a7053a04bc08484990d12040415a900d02f605fc0b880a3053a04bc084832f011e103c17780d6816b021443e80070086026c0c7804f016a0324075800710fa010c00c82b5122e162c0d384e11c2e386c1b08d0881d7010c00c80bd053a0ad4097900d021211e425180db0faa353c0c88f0281b73c1c78b839d1aa1032603c82b5054a0ab47a8833b06be138428a804080f3010c05e829d025e042423c84a300f20ab484e82a51ea20d7c164832d073e356205ac0430a7e16bc092808510fa063c02780a7056a13840998040814f0a74225851d04b204bc22a80d6813710a439785d51196047c2d4815f059a193a048c32503e101e61dc851080df00b40148d0080d306d436987dd012e06842bd80db0179018600782330ac9010e0078043045a) (ReplayFast.packedGroup 6 0xcb2018c2b50e0a0ab484e85bb0062390c196839500ce010463b8b7d0969019e31c80191d52021c0338e9a806314e4018891c80ff0acc3ce82ad213a0a947a8865d00323aa475c835d0c5634bc022841900fe2b6c75f85af0e7101fe00782a50f1e08542e0855702fe2742022c4d11d7100d61cb8eb6803b01247204015803a36340618d93002a364401a80c90f6e35a42eb84830a62367201ac01d1b1a030c6c980151b220af426a8035083235a44df893a806b00746c680151b220e5c0618d9300fe13546ce89f31ad1007601a801d126a033201ac0150156364200eccf7002a1b1c6c840158186364c0678d9d002a036406d8cf7003a032420f80350089036e0618d9304be036a06cc0c31b26033c6ce82ad1ad2121c25780c9003a026413140cf8c160052066c02b003d02ae06480c30bfe364a00ec015003a363c156901501561a6c6cd40ab818602ac6c9401d81b2007c0668d9b019e36741fd801c819b03ac00f8015019a0072075c323137503660958014819f00540618d93055e407c06784871ad2036406dc3f1019103660618d930562107c30480231b29033e6cb82dd12d60a1c06f865d019103362d580c31b2614fc31480cf019a364416b892704ae08bc14386150c2210bc33883a51b3a1d2432683d502c6017c36b84851145033e14580cf019a3642067c0c31b2626243888d9c802b0ab42b68d8f002a150c6cb80c31b260c8c44680c90de20fcc6ca81e5003d00566cd80150186364c09d8d8e802b0c8c00a8fb70002007a066c53f0a6e037c11889a306c503260568d98818700646c782051b1a033400c8d8f01860d2c6cc40c38192366c00c8d8f0186367415a872d1ad20a3457282af203e0ab480a865d0c8a17c44fa40cd807600646c785bd1b21032600c8d8f0b5e0cba061c019037e04dc6d782b5057a10645af83df1ad902b60038219003d027e75582c31d61025e04b81ef1409025e5c3862f14090226018806480f30604065406d800e006a001c0030087001c10c80488007001c1bc80030222158410c8007003e14cc0e5845700260c843ee80430375000e10c80070c720e5c1bc800300be0334153853308ae398c0d383c1056a0ab436a8fdf0652346c014825f0111000e10c800709aa0ab400185b3005e42743b587e7164e000a015c1f9000100761818d9480030074000806d00563a6c03c8d2b0732006474e81ab0fb63a7c1ba85ff1d4501e600e802b00da3a8474d83970f1201f46c6402b803a00aa036c01d1d4201b474d8e99000201e474e83b7066a17fc1cb8ea71d460c7474f8375034e115c6f78485098e23f415f809f0ec901e6000801d1d423a6403680791d3501b600e80558ada3a6200ec005002e007475d80191d8a000419080550b5a01b476586f108163b442eb87b7083e0fdc23c80ad1bf101b61cb8ac50fb61d440d386b308ae1f9c6fc405580323b1475d8ed509060c841cb82c31da201541b3897280ab00647628ebb1daa120c06782a31a69001600b8001003a01542a180050b5a0fec064815300da025c06183471b31025e0a9806d0546025a064c0130f12054c0368097072e030c12e8d368187054c10b85d70f6e107c1fb847900be02b632d8a84812f3af46978065042e107c1b24005815a054c03680c30546025c49d8005059e34ec2278cf68187364411382a31a5d02b60098789012f054c0368543012e0e5c05683410efe0dd41aa842f03560d6c69d832d1fae2ef2056c03d1a76176469b40978a863b04697818d1d7a0d0431485370efe0d541b4843d06b618c410a858880ab005c00e80010a86025c0f28054812f004c3c4809708a60e7c12e8eb8812f043c697406d8032044475b401d8002005c2a1888100320c840a9801d0de2025c03680ad03c23664113837f1a6d02b66c98ec704a637d204bc001002e150c04b888103c2366411380a7854634da04bc0191d923b1c10b865d0b020a8c69840559b2a089c1518d32803b005c00085431102007422988e1004a365200ec2a3060634ca00bc017003a029c75d40178002005c00e80551d5216b404b83111d7a18a429b82ad0b1e427410a84bb0bc5025e0618ea880ab0c8c00080170ada02b43788eb103c206fc7554017803a000404b8ea91d6a0c8c1818ead0de23ac40f0865d1d5601546f8828d002e11e418c40c383163ae204bc01d012e15b4050c3031d71025e00e8001012e163c10b856d1d79025e2d286290a6e163c10a89250dd2192c1bd81a2810f021c760401d812e3abc00e8001072e0284762858d1d960f846fc8457034e0dd420585471da102861cb8325019a37e4017872104aa0efc1ae8eca812f000400e837d02a60e5c04b8eab014202b61818eac81430e5c1bc81530142017c22b81a706ea3ac410b854681430e5c01787e70f6e121447e87651d620e1c04fc41904c9025e1bc80cd0b0a15da03ec02d014101e630180ed083211e42d78414803b01e476a8eaf06f200041cb858d1d96007476284830e22175c17f84191da2365c32589710596085411b866d065605d433b8b871bf1007676a851d003a106420585c51da101e600080790bd20ab47ef876b00fa31a46328eb509062ef43888397083a1d1c1ee838080fb180c076840109f101e62de86030b2e3aaa000c07900023a6c03e8015054634ac1cc803d01ce150474f407d80f2)) (q (ReplayFast.packedGroup 6 0xfa023c01100a200fe0008e4480470e7c008803f1c8a011c74e860b009e3aac03c8022808f004401f802b1c8900fe0088153001e01940c3808100a5009675282dd1d410046191801100d6015401282a105620ab401f804700ba199c26d841f013200143ee85ab0fea12b46fb405d87da005201fc0250c16013415987ef00aa0a4c1508287002201ac3338419083e001402e84870c8e196c2d5803f04621a6c2f285e10a6e18d4142840480bb15b46f84055802201ac00083390b5601fa012c011000201aa008c011004a15b43058193004d00460088055004b054c01e401180fa054c01e807d010e14e448b805d004a34b400884df1be1021e02e802500fa054c01e8ead002201446f889170aba34b202ec07d02a60e541c783b1007a0224043805d122d021e4bb83a7010d022603e8539122e0e540a9803d072211e41c783b1010e3fec191839f1a720d7c378847d0009021e1cf8d2c80bb017403e404182ee0132012c087002a022404686d100820c8c3788d331d960094173408d811a01f2044c07d0112023602e8916811315a405c8266810f01f419184e680fb00ac035c03d003901760358030809b013400b807d009a005c151805d1d6901f63638d3a809b15b475a80191d9200f4026800080cf00241c7404d9d6a019c0028231009a01f41508dfe80cf3ad400c82a300cd01f615184df1a75016601b8058806300dc0184071800e017a035c5fb00a1019e764825f1a7501761be8ed480830104002404787961af44098479072a1d1c159835b1faa02d201ec047132e003c0238067002e265c0058d1700260e6402e85410079019e02388130ab60e5402ec0e71c8d011e00f805d036a00540d38047002e0e5c03e82611a69017600f801500ba005c016872f000a107c1cb824e80bb1cbc03f40539cc6001c7554051800e017402880530ada3aac003853b00ce0012029c051000e14ec00285391d8637dc03580531d9d01ae24384ae80a3017400385390a5601441978eac80a306fc02e8007004e14ac1ae82ad012640540ca805080bb0174294888100a601aa02ec0070a52220402e406b836a0034058405d81320eb2029c00f066e001c00783230a7214ec00281bf00a61b4413b8ec280a737c47568eab083e3d7c0298d8e804f003c6f88eb5006201c469681a7035e06cc013805d1d32021c1cf806a810f0a340138215062d0176007822d013a01743c6809080e318e40188d2d0e5e068c0d08005020a19741cf8ead0dc23aba018c00f00e206d4018858a80df0eb401780371be1010620f80e8803702b410c800700360fec2a080130e4a39d2008c0371a5a0e7c19183ff00de3ad47db800f0082069c04380110721021e01b806f1d6a01040d980891362021c1a4819d022e1cec04782331f69022601b806f1d6a01040d383231f6e003c696839f07fe004623c809f047601ac00880a2810f26c408381170691010619181a303420a1c044853b000a107c32e839308f240b40438fb71a5a01ec0204089864605247db40578d8e005a027c60b1d9215b400b804f1a6202246fa80350bd5013e156876b073200a45988ec4806f015c0468087006e044c00580dd068a02540d881b7009e09cc11b80d30f2a146c216409581ba021c25a809b05ed015e0468113001603840508295009e06c402b80950a790286070808d12620774027408d853a0e22043c113001613140438103205a26c427d812107b1021e2628825010e03fc0d186d3034e0282043c49d0926131441280370112044c00581150ae6065c11480b701c6021c06b8273017a08f201bc2e3061e00dc21184270016044c054808d013606d401b8423084e002c08980a9011a026c0d38afb014302841a282150f3e007a050c0e1017e1dbc16081b10351026e02b83f5096900de0058afb0112026c187803701ba031c28c409b822606d43f68069096a123c3c5408985421dbc4aa81a5036206dc17a821d009d021e63b8a0b068901fe13b8004806f002c13e4005806e00540028133002d00de01b8eb1000a01162de8016806f011400080371c950116002801700fe3ac400c8ec7008a37ec2988ed909060644053407f808a37ec2988ed9000a005c03f8ec702aa24ac76b407f808a16fc6fd4045808a3ac40028017005e0e5c133404580323b1c00284d5002d010622f8014800b01040028d36801b00340184041854615b47584031845a0342002c39f01023ac476880311d460014725800f030e0192018c60b018201e472580239072005200bc01701663ada00bc0ab0062005c011804080633a6c01880c2802f010420f8ebd0b56005c3fa8ea88083011420f8ebd1d7213440508e430a761064007823b078e02ea018c07f1d6e00c40208ebc80ff00c475e809b0032021c754403180fe3adc00c80311d5101fe0a9807f01123aa2061c02b1c8501fe20f802300fd02ce00c80ab9d52005e1af833301563adc0448ca3083e005c75e40ab80620d2c75e40899c8601041068ebc810f169c1974031826e00c4760407f9d72019e20f84d080cb02cc00a4041802e003c49a872f1a5e069c0208997002901060448260802f3aa40208ea9002e3a6c1af84970d363afa00bc1f9002e390a020c935010234ba018c0311d7201fc1818e4280630104018836e808300641af8ea880630064754841906be0ab484e803100ca) (q (ReplayFast.packedGroup 5 0x2a8c1d88f710709006600780170022000400381ff003d005e0218000802b0f2c03340118002004400a8005055a001c7308037028e377a00ac3230022143c0568000802300440008007000a346a008c011002a00140008007003e0fe472840158002001c002822080230044007800500a500460028001000e0044736800300da3982008c001000e346c00f801103f218e41698e61064600540de88b71cca1bc408e40118002004400182af055a1acc39f801d002e36e400c8cfa803b3c6c6a880198906159a00bc00f00020abc3598011000600647c68287002e354c2b380590299005e00082ad1fbe004400c81f9177a0a34217810d002d0046008801983f20004003806d000a007c68d8e6b1cda091400a8213037a078c240842f021a377a00bc0070066119c2a2401583420694234809701a9003e0028001000e01240008007003e0c9428780190002001c68d82ad00720004003800f000a0122007c019001e0046000800704323982007c001000e00641928005003e0ab4057850f1bbe138c68d400d803e001610c8001800200340224001800a0034007800100be149400b4005802200f400e40018022007401e8001001a005c1508531009a0e5c00680170022120c16180df000900460068017001e044400e400f803a00440068153007a00d400b800f132e005401682b90d660eec762401d801a007400b4011801a005c00c8011003b008c0378d2c80230064008801d040a0002011c00d00ad00460068017065e01a415680391a6a00341be8016801b003400880af0075004600681bf009a00442a5879b00c611e4143860d000900461568011001a0064011800d037e0064015801d0676009a011cd2b01023a62008c037001a0cf400881b1036e008c1c78075004a00c42d7844b0a3a029401f80e501ad00fe1c8849510862db2018c00d037e002c0188025003e0cf400c802307221254245838f002206dc0d881a7006e0c8c27a83d907d60ad4382815d02b2085401f8005042e010418d840d008e1e6c14d816d0359011e00c832f1d3101060bf821509e603142b881ad07a100fe4e38519018e0c6a012c00d00460e442458479071e06fc00881b7024e069c018833d009a006404281df00f600740b281a5050e0ad4211800b006e1c14396815d042a0c6c0f581c90bc216dc00289130049008e006801107460e841ca81a7037e008c2d480410009008e36d862304de0d3a008c00b006e0cf40df81a10022046402d858b0742152c2db86db0c450046039851700ed00360088323004634c401f8e9d001a391401b87dd009e37d4755824d011500fe0fc8011004634c401b8047122e) (ReplayFast.packedGroup 4 0x12001400b80110002001c00f878900060e5c36380e71a41000e0078001001617fc0018007002a005c0088001000e0c843788013001a348a00acd2505a63a52006c0010006003c003801f06f200340098d291a4e091422187bf01061612009c0010006003c00380290322110c2418e968017005c0088001000e007c00687890d8e3462004c017002200040038005003e265c005801300da204c1e580090195004e0078013002e00440008007000a007c4cb800b083e00341908e531ce639d468e82ad056a0eb4806872d0042006c40c8e710032150481d8e7905123ebc00a401b8386090c79f4019801a00040038e53002e004400f89970016347473a8c4718860ab415a83ad0e5a00847388019030a2b7c00a4019856a40340038b15002b261c73b4013800a003c00b80110002001c009806d003613447384013802e00440008007003e004c00c80cb104a005200cc001000e003c26880170022007c00980f91ce100360008007000a007c00682a10ade06f415a900d1e7e08fc1058225009500360068001002e00440388007003e01841d6802f0f123472006c0010c16005c008800700f20032007c005001e005c0088001000e007c00987891a3e0064737802907321d1c1ad83671cf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36238 : (runProg 6 (evenMask 217) (s36238,get4 s36238 0) p36238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h53 h54 h57 h69 h74 h75 h83 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36238 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5353,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2084,Z6162,Z2084,Z2084⟩,⟨Z3035,Z7435,Z3035,Z3035⟩⟩,⟨⟨(R Z348 u69 69),Z4536,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1456 96),Z5548,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2307,(R Z6440 u83 83),Z2307,Z2307⟩,⟨Z3235,Z7550,Z3235,Z3235⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4785,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z5730,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z6899,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3493,Z7770,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z992 4),Z5104,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5849,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7088,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3724⟩⟩,⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z4041,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R Z1333 u10 10),Z5380,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2165,Z6322,Z2165,Z2165⟩,⟨Z3056,(R Z7464 u119 119),Z3056,Z3056⟩⟩,⟨⟨(R u74 Z496 74),Z4629,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 Z1509 85),Z5580,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2338,Z6532,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7584 u83 83) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z739,Z4860,Z739,Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2484 112),Z6953,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3540,Z7801,Z3540,Z3540⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5183,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1954,Z5871,Z1954,Z1954⟩,⟨(R (R Z2890 u118 118) u119 119),Z7120,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3799⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4193,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1369,Z5410,Z1369,Z1369⟩,⟨(R u75 Z2225 75),Z6368,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3121,(R Z7492 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z544 75),Z4705,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1547 96),Z5649,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),(R Z6616 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,(R Z7611 u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4921,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5793,Z1796,Z1796⟩,⟨(R u113 Z2604 113),Z6985,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩,⟨⟨Z1165,Z5255,Z1165,Z1165⟩,⟨Z2002,Z6070,Z2002,Z2002⟩,⟨Z2962,Z7149,Z2962,Z2962⟩,Z3831⟩⟩,⟨⟨⟨Z300,Z4361,Z300,Z300⟩,⟨(R u32 Z1418 32),Z5499,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2259 48),(R Z6407 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u54 Z3167 54),Z7531,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4757,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1580 32),Z5698,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),(R Z6692 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R Z7701 u119 119),Z3433,Z3433⟩⟩,⟨⟨Z921,Z5057,Z921,Z921⟩,⟨(R u4 Z1828 4),Z5825,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,Z7025,Z2672,Z2672⟩,Z3649⟩,⟨⟨(R u32 Z1219 32),Z5298,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),(R Z6120 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2995,Z7403,Z2995,Z2995⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3886,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1293,Z5360,Z1293,Z1293⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6294,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3043,(R Z7440 u119 119),Z3043,Z3043⟩⟩,⟨⟨Z353,Z4556,Z353,Z353⟩,⟨Z1473,Z5557,Z1473,Z1473⟩,⟨Z2315,(R Z6448 u83 83),Z2315,Z2315⟩,⟨(R Z3258 u119 119),Z7555,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4796,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),Z5741,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),Z6937,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3500,Z7775,Z3500,Z3500⟩⟩,⟨⟨(R u4 Z999 4),Z5127,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5856,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2807,Z7093,Z2807,Z2807⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4124,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1338,Z5388,Z1338,Z1338⟩,⟨(R u74 Z2172 74),(R Z6334 u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3080,Z7468,Z3080,Z3080⟩⟩,⟨⟨(R u74 Z500 74),Z4645,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1515,Z5585,Z1515,Z1515⟩,⟨Z2342,Z6578,Z2342,Z2342⟩,⟨Z3319,(R Z7597 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z748,Z4878,Z748,Z748⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5767,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u113 Z2506 113),Z6958,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3559,(R Z7812 u119 119),Z3559,Z3559⟩⟩,⟨⟨(R u54 Z1113 54),Z5189,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5938 u119 119),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 Z2927 113),Z7125,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3813⟩⟩,⟨⟨⟨Z286,Z4225,Z286,Z286⟩,⟨(R Z1381 u11 11),Z5415,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u75 Z2230 75),Z6372,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7497 u83 83) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z548 75),Z4717,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1557 96),Z5669,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),Z6628,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,(R Z7617 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4943,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1801,Z5805,Z1801,Z1801⟩,⟨Z2645,Z7001,Z2645,Z2645⟩,Z3619⟩,⟨⟨(R Z1170 u21 21),Z5265,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2014,Z6078,Z2014,Z2014⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7154 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3847⟩⟩,⟨⟨⟨Z310,Z4405,Z310,Z310⟩,⟨(R u32 Z1425 32),Z5506,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),(R Z6415 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3206 u118 118),Z7536,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z621,Z4763,Z621,Z621⟩,⟨(R u96 Z1600 96),Z5704,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),(R Z6700 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3451,Z7705,Z3451,Z3451⟩⟩,⟨⟨Z927,Z5063,Z927,Z927⟩,⟨Z1850,Z5829,Z1850,Z1850⟩,⟨Z2676,(R Z7069 u83 83),Z2676,Z2676⟩,Z3665⟩,⟨⟨(R u96 Z1235 96),Z5306,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),Z6134,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,Z7408,Z2999,Z2999⟩,Z3867⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3977,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5369,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2131 u73 73),Z6306,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3047,Z7454,Z3047,Z3047⟩⟩,⟨⟨(R u4 Z372 4),Z4593,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R Z1490 u21 21),Z5563,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2329,Z6504,Z2329,Z2329⟩,⟨(R Z3262 u119 119),(R Z7563 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z697 u10 10),Z4818,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1651 96),Z5745,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R Z6942 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3506,Z7781,Z3506,Z3506⟩⟩,⟨⟨Z1030,Z5143,Z1030,Z1030⟩,⟨(R (R Z1922 u69 69) u117 117),Z5863,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7099 u83 83),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3765⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,⟨(R u74 Z1343 74),Z5393,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2203,Z6344,Z2203,Z2203⟩,⟨Z3100,(R Z7475 u119 119),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z504 74),Z4665,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1523 32),Z5597,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2346,Z6592,Z2346,Z2346⟩,⟨Z3323,(R Z7602 u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u75 Z763 75),Z4900,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5780,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2513 113),(R Z6964 u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,(R Z7819 u119 119),Z3566,Z3566⟩⟩,⟨⟨(R u85 Z1124 85),Z5205,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨(R u113 Z2934 113),Z7138,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3820⟩⟩,⟨⟨⟨Z291,Z4249,Z291,Z291⟩,⟨(R u75 Z1396 75),Z5459,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2236,(R Z6388 u119 119),Z2236,Z2236⟩,⟨(R Z3152 u117 117),Z7513,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u75 Z558 75),Z4732,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1561 96),Z5681,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),Z6644,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3375,(R (R Z7627 u83 83) u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5003,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1812,Z5811,Z1812,Z1812⟩,⟨(R (R Z2649 u50 50) u51 51),Z7007,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3635⟩,⟨⟨Z1201,Z5272,Z1201,Z1201⟩,⟨(R Z2024 u119 119),Z6094,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2985,Z7161,Z2985,Z2985⟩,Z3854⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4449,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1432 32),Z5526,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),(R Z6422 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,Z7540,Z3211,Z3211⟩⟩,⟨⟨Z628,Z4774,Z628,Z628⟩,⟨(R u96 Z1604 96),Z5712,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),Z6712,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,Z7710,Z3456,Z3456⟩⟩,⟨⟨(R Z933 u81 81),Z5069,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5833,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2680,Z7075,Z2680,Z2680⟩,Z3686⟩,⟨⟨(R u96 Z1242 96),Z5330,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),Z6142,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,(R Z7414 u83 83),Z3018,Z3018⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z4013,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1322,Z5376,Z1322,Z1322⟩,⟨Z2136,Z6317,Z2136,Z2136⟩,⟨Z3051,Z7459,Z3051,Z3051⟩⟩,⟨⟨(R Z400 u68 68),Z4609,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1502,Z5571,Z1502,Z1502⟩,⟨Z2334,(R Z6518 u119 119),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7579 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u74 Z714 74),Z4848,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1655 96),Z5750,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),Z6948,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3531,Z7794,Z3531,Z3531⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5147,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u34 Z1931 34),Z5867,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u54 Z2844 54),(R Z7104 u83 83),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z3773⟩⟩,⟨⟨⟨Z261,Z4172,Z261,Z261⟩,⟨(R u74 Z1350 74),Z5404,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2218,(R Z6352 u83 83),Z2218,Z2218⟩,⟨Z3105,(R Z7483 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4693,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1533 32),Z5624,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z6600,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3327,(R Z7606 u83 83),Z3327,Z3327⟩⟩,⟨⟨Z774,Z4905,Z774,Z774⟩,⟨(R (R Z1787 u3 3) u33 33),Z5787,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2552 113),(R Z6969 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨Z1138,Z5231,Z1138,Z1138⟩,⟨Z1990,(R Z6051 u83 83),Z1990,Z1990⟩,⟨Z2942,Z7144,Z2942,Z2942⟩,Z3824⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4337,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u75 Z1405 75),Z5478,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2249 48),Z6398,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3157 u117 117),(R Z7518 u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4743,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5692,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),Z6664,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,(R Z7631 u83 83),Z3385,Z3385⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5024,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1817,Z5815,Z1817,Z1817⟩,⟨Z2663,(R Z7012 u119 119),Z2663,Z2663⟩,Z3642⟩,⟨⟨(R u32 Z1210 32),Z5288,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u119 119),Z6112,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2990,Z7170,Z2990,Z2990⟩,Z3858⟩⟩,⟨⟨⟨Z343,Z4493,Z343,Z343⟩,⟨(R u96 Z1446 96),Z5540,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R (R Z6433 u83 83) u119 119),Z2295,Z2295⟩,⟨Z3228,Z7545,Z3228,Z3228⟩⟩,⟨⟨(R Z644 u9 9),Z4780,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1608 96),Z5723,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),Z6890,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,(R Z7719 u119 119),Z3467,Z3467⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5077,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u54 Z2754 54),(R Z7082 u83 83),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3703⟩,⟨⟨Z1254,Z5336,Z1254,Z1254⟩,⟨(R u112 Z2074 112),(R Z6154 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7419 u83 83) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3882,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5357,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6164,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3037,Z7436,Z3037,Z3037⟩⟩,⟨⟨(R Z349 u69 69),Z4537,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1457 96),Z5551,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2312,(R Z6442 u83 83),Z2312,Z2312⟩,⟨Z3236,Z7551,Z3236,Z3236⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4789,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z5731,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),Z6932,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3495,(R Z7772 u119 119),Z3495,Z3495⟩⟩,⟨⟨Z993,Z5114,Z993,Z993⟩,⟨(R Z1893 u33 33),Z5850,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2795,Z7089,Z2795,Z2795⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z4045,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨Z1335,Z5381,Z1335,Z1335⟩,⟨(R u74 Z2166 74),Z6324,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3075,Z7465,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z497 74),Z4632,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1510 85),Z5581,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2339,Z6572,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7585 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z740,Z4871,Z740,Z740⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5760,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2485 112),(R Z6955 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3542,(R Z7804 u119 119),Z3542,Z3542⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5184,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1959,Z5872,Z1959,Z1959⟩,⟨(R Z2892 u118 118),Z7121,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3800⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4197,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1371,Z5411,Z1371,Z1371⟩,⟨Z2226,Z6369,Z2226,Z2226⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7493 u83 83),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z545 75),Z4708,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1548 96),Z5658,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),Z6620,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,(R Z7612 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4926,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,Z5794,Z1797,Z1797⟩,⟨(R u113 Z2615 113),Z6986,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3616⟩,⟨⟨Z1166,Z5257,Z1166,Z1166⟩,⟨Z2004,Z6072,Z2004,Z2004⟩,⟨Z2965,Z7150,Z2965,Z2965⟩,Z3832⟩⟩,⟨⟨⟨Z303,Z4365,Z303,Z303⟩,⟨(R u32 Z1419 32),Z5501,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),(R Z6408 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u54 Z3175 54),Z7532,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4758,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1581 32),Z5699,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),(R Z6694 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,Z7702,Z3434,Z3434⟩⟩,⟨⟨Z922,Z5060,Z922,Z922⟩,⟨(R u34 (R u4 Z1831 4) 34),Z5826,(R u34 (R u4 Z1831 4) 34),(R u34 (R u4 Z1831 4) 34)⟩,⟨Z2673,(R Z7031 u119 119),Z2673,Z2673⟩,Z3651⟩,⟨⟨(R u32 Z1221 32),Z5303,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z6125,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2996,Z7404,Z2996,Z2996⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3938,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5362,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2110,Z6296,Z2110,Z2110⟩,⟨Z3044,Z7441,Z3044,Z3044⟩⟩,⟨⟨(R u4 Z354 4),Z4572,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1479,Z5560,Z1479,Z1479⟩,⟨Z2326,Z6498,Z2326,Z2326⟩,⟨(R Z3259 u119 119),Z7556,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z671,Z4803,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5742,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),Z6938,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3501,Z7776,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z1005 4),Z5132,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1899,Z5857,Z1899,Z1899⟩,⟨(R (R Z2808 u51 51) u53 53),Z7094,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1340,Z5389,Z1340,Z1340⟩,⟨(R u74 Z2178 74),(R Z6336 u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3087,(R Z7470 u119 119),Z3087,Z3087⟩⟩,⟨⟨(R u74 Z501 74),Z4653,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),Z5586,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2343,Z6580,Z2343,Z2343⟩,⟨Z3320,(R Z7598 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R Z749 u11 11),Z4880,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5775,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u113 Z2508 113),(R Z6960 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3560,(R Z7813 u119 119),Z3560,Z3560⟩⟩,⟨⟨(R u54 Z1114 54),Z5192,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1974 u118 118),Z5942,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2928 113),Z7126,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3816⟩⟩,⟨⟨⟨Z288,Z4233,Z288,Z288⟩,⟨Z1382,Z5416,Z1382,Z1382⟩,⟨(R u75 Z2231 75),Z6374,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3141,(R Z7498 u83 83),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z555 75),Z4720,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1558 96),Z5671,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z6632,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3357,(R (R Z7619 u83 83) u119 119),Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4947,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z5807,Z1808,Z1808⟩,⟨Z2646,Z7002,Z2646,Z2646⟩,Z3620⟩,⟨⟨(R u85 Z1177 85),Z5266,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2016,Z6080,Z2016,Z2016⟩,⟨(R (R Z2971 u50 50) u57 57),Z7156,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3848⟩⟩,⟨⟨⟨Z314,Z4413,Z314,Z314⟩,⟨(R u32 Z1426 32),Z5508,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),(R Z6416 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,Z7537,Z3207,Z3207⟩⟩,⟨⟨Z622,Z4768,Z622,Z622⟩,⟨(R u96 Z1601 96),Z5705,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),Z6704,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,Z7706,Z3452,Z3452⟩⟩,⟨⟨(R Z930 u81 81),Z5066,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1852,Z5830,Z1852,Z1852⟩,⟨Z2677,Z7071,Z2677,Z2677⟩,Z3668⟩,⟨⟨(R u96 Z1236 96),Z5308,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),Z6136,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,Z7409,Z3005,Z3005⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3981,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5370,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2133 u73 73),Z6308,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3048,Z7455,Z3048,Z3048⟩⟩,⟨⟨Z377,Z4597,Z377,Z377⟩,⟨(R u85 Z1497 85),Z5564,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2330,Z6506,Z2330,Z2330⟩,⟨Z3264,Z7564,Z3264,Z3264⟩⟩,⟨⟨(R u74 Z702 74),Z4822,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1652 96),Z5746,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),Z6943,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3510,(R Z7783 u119 119),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5144,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5864,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2840,(R Z7100 u83 83),Z2840,Z2840⟩,Z3767⟩⟩,⟨⟨⟨Z249,Z4157,Z249,Z249⟩,⟨(R u74 Z1347 74),Z5394,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2212 u11 11),Z6346,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3101,Z7476,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z505 74),Z4669,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1530 32),Z5603,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2347,Z6594,Z2347,Z2347⟩,⟨Z3324,(R Z7603 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z765,Z4902,Z765,Z765⟩,⟨Z1765,Z5782,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6965 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3574,(R Z7828 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R u85 Z1126 85),Z5217,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1980,Z6048,Z1980,Z1980⟩,⟨(R u113 Z2936 113),Z7139,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3821⟩⟩,⟨⟨⟨Z292,Z4277,Z292,Z292⟩,⟨(R u75 Z1398 75),Z5464,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u48 Z2243 48),Z6390,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3153 u117 117),Z7514,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4733,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1573 32),Z5683,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),Z6648,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3378,(R (R Z7628 u83 83) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z883,Z5007,Z883,Z883⟩,⟨Z1813,Z5812,Z1813,Z1813⟩,⟨(R (R Z2650 u50 50) u51 51),Z7008,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3637⟩,⟨⟨(R u32 Z1203 32),Z5280,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z6096,Z2025,Z2025⟩,⟨Z2986,(R Z7167 u119 119),Z2986,Z2986⟩,Z3855⟩⟩,⟨⟨⟨Z332,Z4461,Z332,Z332⟩,⟨(R u96 Z1440 96),Z5529,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),(R Z6424 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,(R Z7542 u119 119),Z3222,Z3222⟩⟩,⟨⟨Z634,Z4776,Z634,Z634⟩,⟨(R u96 Z1605 96),Z5713,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),Z6886,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,Z7711,Z3460,Z3460⟩⟩,⟨⟨(R Z934 u81 81),Z5070,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5834,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u54 Z2748 54),Z7076,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3697⟩,⟨⟨(R u96 Z1244 96),Z5332,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),Z6144,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7415 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z4017,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1325,Z5377,Z1325,Z1325⟩,⟨(R u34 Z2138 34),Z6318,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3052,Z7460,Z3052,Z3052⟩⟩,⟨⟨Z403,Z4613,Z403,Z403⟩,⟨(R u85 Z1503 85),Z5573,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2335,(R Z6520 u119 119),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7580 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 Z715 74),Z4850,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1656 96),Z5752,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),Z6950,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3536,Z7796,Z3536,Z3536⟩⟩,⟨⟨(R Z1041 u68 68),Z5148,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u54 Z1934 54),Z5868,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2865,(R Z7105 u83 83),Z2865,Z2865⟩,Z3774⟩⟩,⟨⟨⟨Z262,Z4173,Z262,Z262⟩,⟨(R u74 Z1353 74),Z5405,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u75 Z2219 75),Z6358,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3108,Z7486,Z3108,Z3108⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4696,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1534 32),Z5634,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z6602,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R (R Z7608 u83 83) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z777,Z4910,Z777,Z777⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5788,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2557 113),(R Z6970 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3595⟩,⟨⟨(R Z1147 u118 118),Z5236,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1993,Z6058,Z1993,Z1993⟩,⟨Z2946,Z7145,Z2946,Z2946⟩,Z3825⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4341,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1408 u83 83),Z5480,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u48 Z2253 48),Z6400,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3158,Z7519,Z3158,Z3158⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4746,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1577 32),Z5694,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),Z6668,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,Z7697,Z3394,Z3394⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5027,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨Z2664,Z7014,Z2664,Z2664⟩,Z3644⟩,⟨⟨(R u32 Z1212 32),Z5289,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2029 u119 119),Z6114,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2992,(R Z7398 u83 83),Z2992,Z2992⟩,Z3859⟩⟩,⟨⟨⟨Z345,Z4512,Z345,Z345⟩,⟨(R u96 Z1450 96),Z5541,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2301,(R (R Z6434 u83 83) u119 119),Z2301,Z2301⟩,⟨Z3229,Z7546,Z3229,Z3229⟩⟩,⟨⟨Z647,Z4781,Z647,Z647⟩,⟨Z1624,Z5724,Z1624,Z1624⟩,⟨(R u112 Z2436 112),Z6892,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,Z7720,Z3488,Z3488⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5083,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1873,Z5844,Z1873,Z1873⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7084,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3704⟩,⟨⟨Z1255,Z5337,Z1255,Z1255⟩,⟨(R u112 Z2076 112),(R Z6156 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3028,(R Z7420 u83 83),Z3028,Z3028⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1281,Z5358,Z1281,Z1281⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6166,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3041,Z7437,Z3041,Z3041⟩⟩,⟨⟨(R Z350 u69 69),Z4545,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1458 96),Z5554,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2313,(R Z6444 u83 83),Z2313,Z2313⟩,⟨Z3249,(R Z7553 u119 119),Z3249,Z3249⟩⟩,⟨⟨(R Z668 u69 69),Z4790,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1645 96),Z5733,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),(R Z6933 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3496,Z7773,Z3496,Z3496⟩⟩,⟨⟨(R u4 Z995 4),Z5116,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5854,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2796,(R Z7091 u119 119),Z2796,Z2796⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4085,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u74 Z1336 74),Z5386,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2168,Z6326,Z2168,Z2168⟩,⟨Z3077,Z7466,Z3077,Z3077⟩⟩,⟨⟨(R u74 Z498 74),Z4633,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1511,Z5582,Z1511,Z1511⟩,⟨Z2340,Z6574,Z2340,Z2340⟩,⟨Z3317,(R Z7586 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R Z746 u11 11),Z4874,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5764,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2487 112),Z6956,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3553,Z7805,Z3553,Z3553⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5185,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5882,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 Z2921 113),Z7122,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3810⟩⟩,⟨⟨⟨Z284,Z4216,Z284,Z284⟩,⟨Z1375,Z5413,Z1375,Z1375⟩,⟨(R u75 Z2228 75),Z6370,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7494 u83 83),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z546 75),Z4709,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1549 96),Z5661,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),Z6622,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,(R (R Z7614 u83 83) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4932,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1798,Z5798,Z1798,Z1798⟩,⟨(R (R Z2626 u83 83) u119 119),(R Z6988 u119 119),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,Z3617⟩,⟨⟨Z1167,Z5263,Z1167,Z1167⟩,⟨Z2007,Z6074,Z2007,Z2007⟩,⟨(R (R Z2967 u50 50) u57 57),Z7151,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3842⟩⟩,⟨⟨⟨Z308,Z4389,Z308,Z308⟩,⟨(R u32 Z1420 32),Z5503,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),(R Z6413 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u54 Z3176 54),Z7533,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z618,Z4759,Z618,Z618⟩,⟨(R u32 Z1582 32),Z5700,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),(R Z6696 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3437,Z7703,Z3437,Z3437⟩⟩,⟨⟨Z924,Z5061,Z924,Z924⟩,⟨(R u34 (R u4 Z1833 4) 34),Z5827,(R u34 (R u4 Z1833 4) 34),(R u34 (R u4 Z1833 4) 34)⟩,⟨Z2674,Z7034,Z2674,Z2674⟩,Z3661⟩,⟨⟨(R u96 Z1229 96),Z5304,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6126,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2997,Z7405,Z2997,Z2997⟩,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3954,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1302 u81 81),Z5363,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2115,(R Z6298 u83 83),Z2115,Z2115⟩,⟨Z3045,Z7442,Z3045,Z3045⟩⟩,⟨⟨(R u4 Z359 4),Z4585,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1485,Z5561,Z1485,Z1485⟩,⟨Z2327,Z6500,Z2327,Z2327⟩,⟨Z3260,(R Z7561 u119 119),Z3260,Z3260⟩⟩,⟨⟨(R Z694 u10 10),Z4804,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1649 96),Z5743,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),Z6939,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3503,(R Z7778 u119 119),Z3503,Z3503⟩⟩,⟨⟨Z1011,Z5137,Z1011,Z1011⟩,⟨(R Z1919 u69 69),Z5859,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7096 u83 83),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4148,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u74 Z1341 74),Z5391,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2183 u98 98),Z6338,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3093,Z7471,Z3093,Z3093⟩⟩,⟨⟨(R u74 Z502 74),Z4657,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1521 32),Z5590,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2344,(R Z6586 u119 119),Z2344,Z2344⟩,⟨Z3321,(R Z7599 u83 83),Z3321,Z3321⟩⟩,⟨⟨(R u75 Z761 75),Z4882,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5776,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2509 113),(R Z6962 u83 83),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3561,Z7815,Z3561,Z3561⟩⟩,⟨⟨(R Z1116 u21 21),Z5198,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6030,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2930 113),Z7127,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3817⟩⟩,⟨⟨⟨Z289,Z4236,Z289,Z289⟩,⟨(R u75 Z1389 75),Z5417,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2232,Z6376,Z2232,Z2232⟩,⟨Z3147,(R Z7499 u83 83),Z3147,Z3147⟩⟩,⟨⟨(R u75 Z556 75),Z4721,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1559 96),Z5679,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),(R Z6638 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3359,(R Z7621 u83 83),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4971,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1809,Z5809,Z1809,Z1809⟩,⟨Z2647,Z7003,Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u85 Z1188 85),Z5267,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2018,(R Z6088 u119 119),Z2018,Z2018⟩,⟨Z2978,(R Z7159 u119 119),Z2978,Z2978⟩,Z3849⟩⟩,⟨⟨⟨Z316,Z4417,Z316,Z316⟩,⟨(R u32 Z1430 32),Z5513,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),(R Z6418 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3208 u118 118),Z7538,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z626,Z4771,Z626,Z626⟩,⟨(R u96 Z1602 96),Z5706,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),Z6708,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,(R Z7708 u119 119),Z3454,Z3454⟩⟩,⟨⟨(R Z931 u81 81),Z5067,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1865 u98 98),Z5831,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2678,Z7073,Z2678,Z2678⟩,Z3670⟩,⟨⟨(R u96 Z1238 96),Z5309,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),Z6138,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,Z7410,Z3006,Z3006⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3989,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1307,Z5373,Z1307,Z1307⟩,⟨(R Z2134 u73 73),Z6314,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3049,(R Z7457 u119 119),Z3049,Z3049⟩⟩,⟨⟨Z382,Z4601,Z382,Z382⟩,⟨(R u85 Z1500 85),Z5565,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2332,Z6508,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7565,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z703 74),Z4825,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1653 96),Z5747,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),Z6944,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3527,Z7784,Z3527,Z3527⟩⟩,⟨⟨(R Z1037 u83 83),Z5145,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1924,Z5865,Z1924,Z1924⟩,⟨(R u54 Z2841 54),(R Z7101 u83 83),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3769⟩⟩,⟨⟨⟨Z251,Z4161,Z251,Z251⟩,⟨Z1348,Z5396,Z1348,Z1348⟩,⟨(R Z2214 u11 11),Z6348,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3103,Z7477,Z3103,Z3103⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4673,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5622,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),Z6596,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,(R Z7604 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u75 Z767 75),Z4903,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1770,Z5784,Z1770,Z1770⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6967 u83 83) u119 119),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3575,Z7840,Z3575,Z3575⟩⟩,⟨⟨(R u85 Z1127 85),Z5225,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1984,(R Z6049 u83 83),Z1984,Z1984⟩,⟨(R u113 Z2937 113),Z7142,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3822⟩⟩,⟨⟨⟨Z293,Z4293,Z293,Z293⟩,⟨Z1399,Z5473,Z1399,Z1399⟩,⟨(R u48 Z2247 48),Z6392,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3155 u117 117),Z7515,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4734,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1574 32),Z5684,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),Z6652,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3380,(R (R Z7629 u83 83) u119 119),Z3380,Z3380⟩⟩,⟨⟨Z894,Z5010,Z894,Z894⟩,⟨Z1814,Z5813,Z1814,Z1814⟩,⟨(R (R Z2651 u50 50) u51 51),Z7009,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3639⟩,⟨⟨(R u32 Z1206 32),Z5283,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2026 u119 119),Z6100,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2988,(R Z7168 u119 119),Z2988,Z2988⟩,Z3856⟩⟩,⟨⟨⟨Z333,Z4481,Z333,Z333⟩,⟨(R u96 Z1444 96),Z5534,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),(R Z6426 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3225,Z7543,Z3225,Z3225⟩⟩,⟨⟨Z638,Z4778,Z638,Z638⟩,⟨(R u96 Z1606 96),Z5714,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),Z6887,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3462,Z7712,Z3462,Z3462⟩⟩,⟨⟨Z941,Z5071,Z941,Z941⟩,⟨(R Z1869 u68 68),Z5835,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u54 Z2749 54),Z7079,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3699⟩,⟨⟨(R u96 Z1245 96),Z5334,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),Z6146,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7416 u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z4029,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1328 u10 10),Z5378,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u34 Z2141 34),Z6319,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3054,Z7461,Z3054,Z3054⟩⟩,⟨⟨(R Z404 u68 68),Z4617,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u85 Z1506 85),Z5574,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2336,Z6524,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7581 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z721,Z4854,Z721,Z721⟩,⟨(R u96 Z1657 96),Z5757,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),Z6951,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3538,Z7797,Z3538,Z3538⟩⟩,⟨⟨(R u85 Z1070 85),Z5152,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u54 (R u34 Z1941 34) 54),Z5869,(R u54 (R u34 Z1941 34) 54),(R u54 (R u34 Z1941 34) 54)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7106 u83 83),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3793⟩⟩,⟨⟨⟨Z263,Z4181,Z263,Z263⟩,⟨Z1355,Z5408,Z1355,Z1355⟩,⟨Z2223,Z6360,Z2223,Z2223⟩,⟨Z3109,Z7488,Z3109,Z3109⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4697,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1535 32),Z5644,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z6604,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3331,(R Z7609 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4912,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5789,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2574 u98 98) u118 118),Z6983,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3613⟩,⟨⟨Z1148,Z5242,Z1148,Z1148⟩,⟨Z1996,Z6060,Z1996,Z1996⟩,⟨Z2958,Z7146,Z2958,Z2958⟩,Z3829⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4349,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1413,Z5483,Z1413,Z1413⟩,⟨(R u48 Z2254 48),(R Z6405 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u54 Z3163 54),Z7520,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z565,Z4751,Z565,Z565⟩,⟨(R u32 Z1578 32),Z5695,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),Z6670,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,Z7698,Z3395,Z3395⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5053,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u34 Z1821 34),Z5823,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2668,(R Z7018 u119 119),Z2668,Z2668⟩,Z3645⟩,⟨⟨(R u32 Z1215 32),Z5291,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R Z6118 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2993,Z7400,Z2993,Z2993⟩,Z3860⟩⟩,⟨⟨⟨Z346,Z4521,Z346,Z346⟩,⟨(R u96 Z1451 96),Z5543,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2303,(R (R Z6436 u83 83) u119 119),Z2303,Z2303⟩,⟨Z3233,(R Z7548 u119 119),Z3233,Z3233⟩⟩,⟨⟨Z654,Z4782,Z654,Z654⟩,⟨(R u32 Z1628 32),Z5726,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),Z6893,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3489,(R Z7727 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5092,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1875,Z5847,Z1875,Z1875⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7086,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3706⟩,⟨⟨(R Z1275 u9 9),Z5338,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2079,Z6158,Z2079,Z2079⟩,⟨Z3031,(R Z7421 u83 83),Z3031,Z3031⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1287,Z5359,Z1287,Z1287⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6168,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3042,Z7438,Z3042,Z3042⟩⟩,⟨⟨(R Z352 u69 69),Z4549,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1466,Z5555,Z1466,Z1466⟩,⟨Z2314,(R Z6446 u83 83),Z2314,Z2314⟩,⟨Z3250,Z7554,Z3250,Z3250⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4794,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z5738,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),Z6935,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3498,Z7774,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z997 4),Z5122,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5855,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2797,Z7092,Z2797,Z2797⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4101,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1337,Z5387,Z1337,Z1337⟩,⟨(R u74 Z2169 74),Z6328,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3078,Z7467,Z3078,Z3078⟩⟩,⟨⟨(R u74 Z499 74),Z4641,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1512 85),Z5584,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2341,Z6576,Z2341,Z2341⟩,⟨Z3318,(R Z7587 u83 83),Z3318,Z3318⟩⟩,⟨⟨(R Z747 u11 11),Z4877,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u34 Z1723 34),Z5765,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6957,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3555,Z7806,Z3555,Z3555⟩⟩,⟨⟨Z1095,Z5186,Z1095,Z1095⟩,⟨(R Z1972 u98 98),Z5895,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2924 113),(R Z7124 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3811⟩⟩,⟨⟨⟨Z285,Z4221,Z285,Z285⟩,⟨Z1378,Z5414,Z1378,Z1378⟩,⟨Z2229,Z6371,Z2229,Z2229⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7495 u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z547 75),Z4713,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1556 96),Z5668,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z6624,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,(R Z7615 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4938,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,Z5803,Z1799,Z1799⟩,⟨Z2628,Z6990,Z2628,Z2628⟩,Z3618⟩,⟨⟨(R Z1169 u21 21),Z5264,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2010,Z6076,Z2010,Z2010⟩,⟨(R (R Z2968 u50 50) u57 57),Z7152,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3845⟩⟩,⟨⟨⟨Z309,Z4401,Z309,Z309⟩,⟨(R u32 Z1424 32),Z5505,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2269 112),(R Z6414 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,(R Z7535 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z620,Z4760,Z620,Z620⟩,⟨(R u96 Z1599 96),Z5702,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),(R Z6698 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3447,Z7704,Z3447,Z3447⟩⟩,⟨⟨Z926,Z5062,Z926,Z926⟩,⟨(R u34 (R u4 Z1834 4) 34),Z5828,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨Z2675,Z7068,Z2675,Z2675⟩,Z3663⟩,⟨⟨(R u96 Z1232 96),Z5305,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z6128,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2998,(R Z7407 u119 119),Z2998,Z2998⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3970,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5368,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2121,(R Z6300 u83 83),Z2121,Z2121⟩,⟨Z3046,Z7453,Z3046,Z3046⟩⟩,⟨⟨(R u4 Z360 4),Z4589,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R Z1487 u21 21),Z5562,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2328,Z6502,Z2328,Z2328⟩,⟨(R Z3261 u119 119),(R Z7562 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z695,Z4816,Z695,Z695⟩,⟨(R u96 Z1650 96),Z5744,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),Z6940,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,Z7780,Z3505,Z3505⟩⟩,⟨⟨Z1028,Z5138,Z1028,Z1028⟩,⟨(R (R Z1920 u69 69) u117 117),Z5860,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7098 u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4152,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1342,Z5392,Z1342,Z1342⟩,⟨Z2189,Z6342,Z2189,Z2189⟩,⟨Z3099,Z7472,Z3099,Z3099⟩⟩,⟨⟨(R u74 Z503 74),Z4661,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1522 32),Z5594,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2345,(R Z6588 u119 119),Z2345,Z2345⟩,⟨Z3322,(R (R Z7601 u83 83) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u75 Z762 75),Z4897,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5779,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2512 113),(R Z6963 u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,Z7817,Z3564,Z3564⟩⟩,⟨⟨(R u85 Z1122 85),Z5203,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6042,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2933 113),Z7137,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3818⟩⟩,⟨⟨⟨Z290,Z4237,Z290,Z290⟩,⟨Z1390,Z5453,Z1390,Z1390⟩,⟨(R u75 Z2235 75),Z6380,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3150,(R Z7500 u83 83),Z3150,Z3150⟩⟩,⟨⟨(R u75 Z557 75),Z4729,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1560 96),Z5680,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),(R Z6640 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3372,(R Z7622 u83 83),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5001,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1810,Z5810,Z1810,Z1810⟩,⟨Z2648,(R Z7005 u119 119),Z2648,Z2648⟩,Z3633⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5269,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2021,Z6092,Z2021,Z2021⟩,⟨Z2984,Z7160,Z2984,Z2984⟩,Z3852⟩⟩,⟨⟨⟨Z320,Z4433,Z320,Z320⟩,⟨(R u32 Z1431 32),Z5524,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),(R Z6420 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3210 u118 118),Z7539,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z627,Z4772,Z627,Z627⟩,⟨(R u96 Z1603 96),Z5707,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),Z6710,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,Z7709,Z3455,Z3455⟩⟩,⟨⟨(R Z932 u81 81),Z5068,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5832,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2679,Z7074,Z2679,Z2679⟩,Z3680⟩,⟨⟨(R u96 Z1241 96),Z5312,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),Z6140,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,(R Z7412 u83 83),Z3009,Z3009⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3993,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1316,Z5374,Z1316,Z1316⟩,⟨(R Z2135 u73 73),Z6316,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3050,Z7458,Z3050,Z3050⟩⟩,⟨⟨Z395,Z4605,Z395,Z395⟩,⟨(R u85 Z1501 85),Z5570,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2333,Z6512,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7566,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z704 74),Z4846,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1654 96),Z5748,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),(R Z6946 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3528,(R Z7792 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5146,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R u54 (R u34 Z1930 34) 54),Z5866,(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,⟨(R u54 Z2843 54),(R (R Z7103 u83 83) u119 119),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z3771⟩⟩,⟨⟨⟨Z256,Z4169,Z256,Z256⟩,⟨(R u74 Z1349 74),Z5401,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2217,(R Z6350 u83 83),Z2217,Z2217⟩,⟨Z3104,Z7478,Z3104,Z3104⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4676,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5623,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),Z6598,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,(R Z7605 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u75 Z768 75),Z4904,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5785,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2550 113),(R Z6968 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3577⟩,⟨⟨(R u85 Z1129 85),Z5227,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1989,(R Z6050 u83 83),Z1989,Z1989⟩,⟨(R u113 Z2939 113),Z7143,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3823⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4333,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u75 Z1402 75),Z5476,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2248 48),Z6396,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3156 u117 117),Z7516,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4740,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1575 32),Z5685,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,(R Z6660 u119 119),Z2401,Z2401⟩,⟨Z3384,(R Z7630 u83 83),Z3384,Z3384⟩⟩,⟨⟨(R Z904 u2 2),Z5012,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1815,Z5814,Z1815,Z1815⟩,⟨(R (R Z2652 u50 50) u51 51),Z7010,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3641⟩,⟨⟨(R u32 Z1209 32),Z5286,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2027 u119 119),Z6110,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2989,(R Z7169 u119 119),Z2989,Z2989⟩,Z3857⟩⟩,⟨⟨⟨Z336,Z4485,Z336,Z336⟩,⟨(R u96 Z1445 96),Z5537,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),(R Z6428 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3226,Z7544,Z3226,Z3226⟩⟩,⟨⟨(R Z641 u9 9),Z4779,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1607 96),Z5720,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),(R Z6888 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,(R Z7714 u119 119),Z3465,Z3465⟩⟩,⟨⟨(R Z958 u51 51),Z5072,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5836,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u54 Z2750 54),Z7080,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3701⟩,⟨⟨(R u96 Z1247 96),Z5335,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),Z6148,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7417 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z4033,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨Z1329,Z5379,Z1329,Z1329⟩,⟨(R u34 Z2144 34),Z6320,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3055,Z7462,Z3055,Z3055⟩⟩,⟨⟨(R Z405 u68 68),Z4625,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u85 Z1507 85),Z5576,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2337,Z6528,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7582 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z724,Z4859,Z724,Z724⟩,⟨(R u96 Z1658 96),Z5758,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z6952,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3539,(R Z7799 u119 119),Z3539,Z3539⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5173,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u54 (R u34 Z1943 34) 54),Z5870,(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7119,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3794⟩⟩,⟨⟨⟨Z267,Z4185,Z267,Z267⟩,⟨Z1360,Z5409,Z1360,Z1360⟩,⟨(R u75 Z2224 75),Z6366,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3115,(R Z7490 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u75 Z543 75),Z4701,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1546 96),Z5646,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),Z6608,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3333,(R Z7610 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4916,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5792,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2603 113),Z6984,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩,⟨⟨Z1154,Z5253,Z1154,Z1154⟩,⟨Z1999,Z6066,Z1999,Z1999⟩,⟨Z2959,(R Z7148 u119 119),Z2959,Z2959⟩,Z3830⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4353,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1414 32),Z5490,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2255 48),(R Z6406 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3165,Z7521,Z3165,Z3165⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4752,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1579 32),Z5696,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2406 48),Z6672,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,Z7699,Z3397,Z3397⟩⟩,⟨⟨Z920,Z5056,Z920,Z920⟩,⟨(R u34 (R u4 Z1822 4) 34),Z5824,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨Z2671,Z7020,Z2671,Z2671⟩,Z3647⟩,⟨⟨(R u32 Z1218 32),Z5293,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R Z6119 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2994,Z7402,Z2994,Z2994⟩,Z3861⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4533,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1452 96),Z5547,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2306,(R Z6438 u83 83),Z2306,Z2306⟩,⟨Z3234,Z7549,Z3234,Z3234⟩⟩,⟨⟨Z660,Z4783,Z660,Z660⟩,⟨(R u32 Z1642 32),Z5727,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),Z6894,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,Z7769,Z3491,Z3491⟩⟩,⟨⟨Z989,Z5097,Z989,Z989⟩,⟨Z1880,Z5848,Z1880,Z1880⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7087,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3716⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5339,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2083,Z6160,Z2083,Z2083⟩,⟨Z3032,(R Z7422 u83 83),Z3032,Z3032⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36238 ok36238)
