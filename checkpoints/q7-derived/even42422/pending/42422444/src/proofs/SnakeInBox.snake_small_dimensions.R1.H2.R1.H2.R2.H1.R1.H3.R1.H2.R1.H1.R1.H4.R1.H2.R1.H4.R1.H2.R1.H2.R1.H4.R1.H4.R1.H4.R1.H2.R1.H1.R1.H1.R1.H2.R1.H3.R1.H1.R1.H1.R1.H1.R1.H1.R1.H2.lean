import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28686 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3506545) (lf 8560199067492894195748) (lf 286731)) (node (lf 12819226767) (lf 7526983236581629083676) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 17247158280) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2007157) (lf 115454224400392) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908614) (lf 878304192388087836) (lf 7748542346939895201862) (lf 783713206245908614)) (node (lf 3825655833) (lf 7822257243650597011486) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716114) (lf 17248141326) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13946306041455445885018) (lf 9396125708) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 10478020867438799962124) (lf 1135006070465789987) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8523341871) (lf 9298275998224501112872) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 909818394999078950) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 1044913186124136462) (lf 3211529) (lf 3211529))) (node (node (lf 127005338443943) (lf 6346391609265000529936) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 9298140900131284402234) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 137449758998636) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 7748380193164053757978) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 909818389160558630) (lf 40134926016521)) (node (lf 16174686383) (lf 8043600157037493141532) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 17247862792) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513108) (lf 1098989367538040840) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674638256168252850316) (lf 927828389891956766) (lf 115462277578826) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 8043744273325080887326) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101266) (lf 141301337702422) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329366109) (lf 7748326143371455447054) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882882575) (lf 1135017065582231587) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 8855337970971087274030) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 10805411908) (lf 16980353181) (lf 16980353181)) (node (lf 3293463) (lf 891797393312530454) (lf 3293463) (lf 3293463))) (node (node (lf 57727112241189) (lf 7527046280379342618640) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 9372062992111659581512) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 1098955282677071880) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 7748524308352129875994) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42333143965709) (lf 3408255) (lf 9076707902657212792870) (lf 42333143965709)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 747674512614801420) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 7453124193896525578252) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830836387863) (lf 963862685005709347) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056379) (lf 8855247895680004816936) (lf 2056379) (lf 2056379)) (node (lf 16711885015) (lf 1157536165243994138) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118619870) (lf 747675608032788494) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1319069) (lf 1117005965339246659) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 9371864822732938641460) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 13288874054) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 11140382742) (lf 3359007) (lf 3359007))) (node (node (lf 1044931881915957412) (lf 5829873772398985314328) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 58829979607051) (lf 9371909873022863589454) (lf 58829979607051) (lf 58829979607051)) (node (lf 9150666052578913616040) (lf 1125977980355592200) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277139) (lf 9224416956638909235226) (lf 3277139) (lf 3277139)))) (node (node (node (lf 918828892453707908) (lf 900799095143424016) (lf 13288128580) (lf 918828892453707908)) (node (lf 12416622757) (lf 7895990176750040891422) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 747675606019481614) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 9076536751577721241612) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738724379) (lf 1080958476085649452) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 9371864816135868874792) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 747687706754334756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 7453376396575170412558) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 1135039055815114819) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 9150548930943806783542) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 141301337915474) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 16375513110) (lf 3457325) (lf 3457325))) (node (node (lf 11879686309) (lf 7896026202248525037592) (lf 11879686309) (lf 11879686309)) (node (lf 51132458639373) (lf 9372081014206750490710) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132188794928) (lf 10334978056) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3195235) (lf 9002758795676143108132) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 9224281854147646013476) (lf 1597573)) (node (lf 3288719401) (lf 8855148809891132719132) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 10805084168) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727329169461) (lf 137447141310472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927837191354310790) (lf 981891931620196380) (lf 9076707920249398837318) (lf 927837191354310790)) (node (lf 3825541145) (lf 9150422816960100646942) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 1157560353694859278) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578660539) (lf 747675606019391502) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10537361549) (lf 1135007169977434147) (lf 10537361549) (lf 10537361549)) (node (lf 12819325087) (lf 8043618180232095678508) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 141298385125414) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 9530343438) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360903) (lf 6862900443329807499280) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 9298077857433082495048) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 17249026170) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 9002758790178584969242) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1098969576328691750) (lf 1006739467)) (node (lf 11879653521) (lf 8043618171436002656284) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 135250735710216) (lf 7583965261) (lf 7583965261)) (node (lf 9298262528114529304756) (lf 115455969345544) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295474329) (lf 981871586225709086) (lf 1107996566927278154) (lf 14295474329)) (node (lf 1414197357364871227) (lf 9150566932148176764958) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 5973401685) (lf 1318934) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672121417788) (lf 9002704740385986658318) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614550765582) (lf 981896874993221667) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 9150512897748741242926) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 141303619682372) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 747687700647411734) (lf 3473689) (lf 3473689))) (node (node (lf 89464347826477860678582308) (lf 9371729694952907980816) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127557845983430) (lf 8855419052257054507084) (lf 127557845983430) (lf 127557845983430)) (node (lf 1621361843598065704) (lf 693632409685573640) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457353) (lf 9002902905366661087258) (lf 3457353) (lf 3457353)))) (node (node (node (lf 95117487743109) (lf 107212047671312) (lf 9002956955159259398182) (lf 95117487743109)) (node (lf 1387172460931514421) (lf 9372026939125384740892) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 12470404365078758056002) (lf 909804099200434188) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140204310323383) (lf 9224011624975863758860) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1252047979033067543) (lf 1116985074618228776) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124085) (lf 8855256902879259574312) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 1157552657918656538) (lf 14564368537) (lf 14564368537)) (node (lf 1153061708849987774) (lf 747675610717143054) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 319523) (lf 1144030862041055299) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8855337975369133785142) (lf 614467) (lf 614467)) (node (lf 14966972575) (lf 1157560357452955718) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 557078) (lf 3260709) (lf 3260709))) (node (node (lf 12550791341) (lf 8043483061248158040088) (lf 12550791341) (lf 12550791341)) (node (lf 99740291233317385788735498) (lf 9372026966613175435342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930667) (lf 111055640641544) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473749) (lf 134150754304026) (lf 3473749) (lf 3473749)))) (node (node (node (lf 43433863553039) (lf 963849490866135056) (lf 13556596804) (lf 43433863553039)) (node (lf 65424767508519) (lf 9297942726354516951070) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045651) (lf 141296774184974) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456441) (lf 91268860657676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404369013426501148682) (lf 918829986595848227) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091061) (lf 8043735271623384268840) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 945846092506480676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 9002902898769591320590) (lf 3260675) (lf 3260675))) (node (node (lf 1026915284316102788) (lf 1135043453861691427) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1468220762355195970) (lf 9372026953419035902006) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810593) (lf 1126015366369067090) (lf 1810593) (lf 1810593)) (node (lf 3457327) (lf 738675005847797786) (lf 3457327) (lf 3457327))) (node (node (lf 12684992653) (lf 9371846792941266337816) (lf 12684992653) (lf 12684992653)) (node (lf 120960239378634) (lf 9298276025712291807322) (lf 120960239378634) (lf 120960239378634)) (node (lf 140753663295664) (lf 747687700647411720) (lf 140753663295664) (lf 140753663295664)) (node (lf 3342691) (lf 909817289648930852) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 11074117765) (lf 3252619) (lf 127554355527716) (lf 11074117765)) (node (lf 3288702993) (lf 6862945485923151052828) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728646) (lf 111055640731656) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1675407238955171892) (lf 108858899480584) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 44531361882121) (lf 783713199668355102) (lf 127556637229126) (lf 44531361882121)) (node (lf 12416639145) (lf 8043681222930297585694) (lf 12416639145) (lf 12416639145)) (node (lf 103366625961301253300994070) (lf 90170758299670) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135045111048782010) (lf 78072573509646) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1302559) (lf 981886979388424227) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 9371864818334892130348) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 108862456250436) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 134149948997646) (lf 3293455) (lf 3293455))) (node (node (lf 1035927981531660455) (lf 8043492064049366286352) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 40136939708425) (lf 8855401035659521736776) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 76967290437640) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 909811792090791962) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033287691) (lf 3375485) (lf 8560181054193896308774) (lf 5033287691)) (node (lf 16308953269) (lf 9371783744745506291740) (lf 16308953269) (lf 16308953269)) (node (lf 7583965201) (lf 1157503178955145228) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 1126015363751493640) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295670941) (lf 1116979577059827742) (lf 14093746258) (lf 14295670941)) (node (lf 12685107355) (lf 9372026940224896368670) (lf 12685107355) (lf 12685107355)) (node (lf 5973385289) (lf 141303753916438) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606779068) (lf 7305649321597894688782) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140627843104910) (lf 1135019264605519907) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 9371909855430677545006) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 909835987185123398) (lf 6376054815) (lf 6376054815)) (node (lf 3195163) (lf 11006148630) (lf 3195163) (lf 3195163))) (node (node (lf 101716168335525) (lf 9371765723749927010320) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 9372026965513663807564) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803273) (lf 891790796242665480) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293515) (lf 8560235090792355086362) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112711552868493) (lf 702640709056036880) (lf 11140956198) (lf 112711552868493)) (node (lf 1515701) (lf 7895963155152276619294) (lf 1515701) (lf 1515701)) (node (lf 120410953392339) (lf 17248124940) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363702) (lf 693631315676971020) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84628054252200188107210760) (lf 900814488306475052) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 7600959370658021179432) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905947) (lf 1098966830100152346) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056889) (lf 891790796243107854) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681179164706) (lf 1144031961552699427) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1728707) (lf 9371864823832450269238) (lf 1728707) (lf 1728707)) (node (lf 761937) (lf 1157540566511796298) (lf 761937) (lf 761937)) (node (lf 3211559) (lf 13288128534) (lf 3211559) (lf 3211559))) (node (node (lf 1523884) (lf 8043492068447412797464) (lf 1523884) (lf 1523884)) (node (lf 119860459299010) (lf 9372026969911710318676) (lf 119860459299010) (lf 119860459299010)) (node (lf 68727060930637) (lf 738675003700232200) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375457) (lf 9224470999834437779482) (lf 3375457) (lf 3375457)))) (node (node (node (lf 87420906365063) (lf 1134986279256350736) (lf 14093533252) (lf 87420906365063)) (node (lf 12416639143) (lf 6863008537417445982238) (lf 12416639143) (lf 12416639143)) (node (lf 102762974726248130400632900) (lf 945844441963970574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445854497302006923448) (lf 945832893065232396) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102265185861787) (lf 963865983540813870) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341815) (lf 9298122875837170237480) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 141298250907684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 8560199055398266290190) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 7526956208386795044880) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986823) (lf 8855355991966666555450) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105553) (lf 1157559260223012968) (lf 2105553) (lf 2105553)) (node (lf 3506485) (lf 738675008532152346) (lf 3506485) (lf 3506485))) (node (node (lf 34637770711055) (lf 9372026936926361485336) (lf 34637770711055) (lf 34637770711055)) (node (lf 120960038027404) (lf 9372081032898448162936) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662547) (lf 1044925280483049480) (lf 16443662547) (lf 16443662547)) (node (lf 3178861) (lf 7453376408669798318116) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 13356032135) (lf 3408249) (lf 137449960325156) (lf 13356032135)) (node (lf 7583703057) (lf 6862972507520915324956) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 115459526115336) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905641205941) (lf 1126008766681628680) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 82209907429036952849055752) (lf 878304192522305566) (lf 137452242026566) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 7896134291938117009438) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068499) (lf 108862456250390) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732084829) (lf 6051225688587089690638) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 34636696870927) (lf 927851479636181059) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 7600878309163263246382) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 111059332055108) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 9224470993237368012814) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 9371657637358869921808) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 8855419050058031251528) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 891789696731021320) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 10335322138) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740152582155) (lf 3506557) (lf 7748542329347709157414) (lf 24740152582155)) (node (lf 133053390700724) (lf 8855355975473992138780) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027448465) (lf 738678858970333196) (lf 14027448465) (lf 14027448465)) (node (lf 1684412239320891446) (lf 639588114377064460) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 116560313417880) (lf 1144001175226703902) (lf 16778215532) (lf 116560313417880)) (node (lf 16845889723) (lf 7895990182247599030312) (lf 16845889723) (lf 16845889723)) (node (lf 5973286937) (lf 747686059164614682) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893577470014) (lf 90169483231246) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 270365) (lf 963883575726948387) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 9371765743541136310324) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 1044943976006484038) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 891803990382395414) (lf 3326235) (lf 3326235))) (node (node (lf 128104984289445) (lf 9371864802941729341456) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829040082955) (lf 8043744299713359953998) (lf 58829040082955) (lf 58829040082955)) (node (lf 9150666052579048063176) (lf 78072573444104) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490127) (lf 9224317877447106904090) (lf 3490127) (lf 3490127)))) (node (node (node (lf 774704907479523460) (lf 783705503086960656) (lf 135251071254566) (lf 774704907479523460)) (node (lf 16443220149) (lf 6862963501421172195358) (lf 16443220149) (lf 16443220149)) (node (lf 981902380739748034) (lf 725164211931660302) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9372058511608756486326) (lf 6125057699778824273932) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 17044376608779) (lf 954857684640038947) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107757) (lf 7822338313941447966760) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 1125988427864424474) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105593) (lf 78072573886478) (lf 2105593) (lf 2105593))) (node (node (lf 125905692598437) (lf 1144034160575987747) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459208065542299714) (lf 9371873831031705026614) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1827037) (lf 1157559258209747018) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 884758) (lf 3424553) (lf 3424553))) (node (node (lf 59927477723173) (lf 7895963151853741735960) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551710789) (lf 9298239994716249522262) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314408012) (lf 909811792090447880) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490145) (lf 7453232293481722200100) (lf 3490145) (lf 3490145)))) (node (node (node (lf 96217938911367) (lf 963853888912646168) (lf 884804) (lf 96217938911367)) (node (lf 1107989974287311014) (lf 9150404802561591132190) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368595) (lf 141296774512654) (lf 14564368595) (lf 14564368595)) (node (lf 69827377979483) (lf 9076689873965052117004) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119859250970779) (lf 1135002771930857507) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228309039) (lf 9371927866530652176424) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 1107975679092113444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 9076707889463073259534) (lf 3514795) (lf 3514795))) (node (node (lf 1324087979945549858) (lf 6862891436130552741904) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118211393151111) (lf 8043744288718243676218) (lf 118211393151111) (lf 118211393151111)) (node (lf 194620672196642) (lf 2105452) (lf 194620672196642) (lf 194620672196642)) (node (lf 3473719) (lf 9224110711864247484442) (lf 3473719) (lf 3473719))) (node (node (lf 11879702695) (lf 6420178592157042720796) (lf 11879702695) (lf 11879702695)) (node (lf 52232104534087) (lf 141296639508488) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023667) (lf 1098969576328445960) (lf 2023667) (lf 2023667)) (node (lf 3408241) (lf 9002902910864219226148) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548875) (lf 3539313) (lf 909817291930681380) (lf 548875)) (node (lf 855780697969049742) (lf 7822131141761518780444) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 88521021014024) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 127550328700936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927828394321764486) (lf 918820090991108124) (lf 8560199086184591867974) (lf 927828394321764486)) (node (lf 3825639465) (lf 7896044219945569435678) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 1098966829294845966) (lf 1761367) (lf 1761367)) (node (lf 13946297033705294348346) (lf 1125976880844734476) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10478164998020239958042) (lf 963870381587218467) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341855) (lf 9372062974519473537064) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 945847192018108454) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 127552879132686) (lf 3293449) (lf 3293449))) (node (node (lf 100616656707719) (lf 6420178585559972954128) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 9371927876426256826426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 17248977012) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 8560036932408750424090) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 1044926379994939430) (lf 40134926082057)) (node (lf 11879686313) (lf 9371765730346996776988) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 1318920) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618513076) (lf 1107996566926999560) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 936845490254913678) (lf 963857187447529502) (lf 127556905664586) (lf 936845490254913678)) (node (lf 1531963) (lf 8855401012569777553438) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068102) (lf 127554154201110) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727329235005) (lf 8559982882616152113166) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 52231030431767) (lf 1135017065582231619) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564861) (lf 9150485876150976970798) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 17247862852) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 945840589646282774) (lf 3326231) (lf 3326231))) (node (node (lf 57727112241161) (lf 7895990169053459496976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766045382) (lf 9372081006510169096264) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129453998121) (lf 1107962482066030600) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342663) (lf 8560181047596826542106) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 9224281855247157641254) (lf 42334217707533)) (node (lf 64325255864357) (lf 9298140883638609985564) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027399313) (lf 88520081833996) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421719) (lf 8559928838321111941132) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832447000599) (lf 981877083783626787) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856923) (lf 7379517376979811090472) (lf 16845856923) (lf 16845856923)) (node (lf 14564384921) (lf 945844442769276954) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619838) (lf 7453232281387094294542) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1319065) (lf 1135020364117164067) (lf 1319065) (lf 1319065)) (node (lf 1597507) (lf 9372026952319524274228) (lf 1597507) (lf 1597507)) (node (lf 17114587351) (lf 17248600134) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 1107976775717404694) (lf 3178789) (lf 3178789))) (node (node (lf 1044936279962468516) (lf 6862891440528599253016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99740291233317385855918146) (lf 9150566958536455831630) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255283307) (lf 84664140349448) (lf 8255283307) (lf 8255283307)) (node (lf 3293523) (lf 10335649818) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1171471) (lf 918813493921341456) (lf 1098987168514752580) (lf 1171471)) (node (lf 12685058213) (lf 8043564129339985739806) (lf 12685058213) (lf 12685058213)) (node (lf 48933972369477) (lf 747686058359308302) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955257345633878072) (lf 7453232280287582666764) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859659787) (lf 1135001672419213347) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091067) (lf 7896134297435675148328) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 90170758561828) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 8560181040999756775438) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 1135039060579942512) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512367419458) (lf 9298122883533751631926) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810649) (lf 14094180434) (lf 1810649) (lf 1810649)) (node (lf 3359023) (lf 16509747222) (lf 3359023) (lf 3359023))) (node (node (lf 11879686285) (lf 9371765728147973521432) (lf 11879686285) (lf 11879686285)) (node (lf 59928551661581) (lf 9150666044325327929434) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161131920359472) (lf 1098962979258581000) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3228003) (lf 9076545771971115532324) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 115459727441956) (lf 1597575)) (node (lf 3288719377) (lf 9150296715071022415900) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 17247535112) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407239156768852) (lf 909835981346619400) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1187857) (lf 1080949679992365084) (lf 9224281872839343685702) (lf 1187857)) (node (lf 8120639529) (lf 9297996769550045495326) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 1125988427059118094) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663513306) (lf 78069889155086) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12684861595) (lf 1144014369366392867) (lf 12684861595) (lf 12684861595)) (node (lf 17114325179) (lf 7527172396562072010796) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 11141390374) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 1098956382189486094) (lf 3162383) (lf 3162383))) (node (node (lf 127005875364007) (lf 7379409277394614468624) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 9371864833728054919240) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1157560360539963508) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 9076545766473557393434) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1812045835) (lf 3244411) (lf 1107976775717650470) (lf 1812045835)) (node (lf 16174686377) (lf 8855274910680699322396) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 141303753916424) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040562678857908) (lf 14093533192) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295441541) (lf 981891931754414110) (lf 135253487173706) (lf 14295441541)) (node (lf 1548475) (lf 9298140884738121613342) (lf 1548475) (lf 1548475)) (node (lf 5973401673) (lf 2105366) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792886373586534460) (lf 9076491716680959082510) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 855771900802187406) (lf 1080976068271767587) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105535) (lf 9371873826633658515502) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 135247849619489) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 891802890870751254) (lf 3490073) (lf 3490073))) (node (node (lf 89464347826477860678582280) (lf 7379517363785671557136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874766045382) (lf 9298140910026889052236) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108608430249) (lf 738668406630367240) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490121) (lf 9076689881661633511450) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112709673787525) (lf 107212852977692) (lf 9076743931454231822374) (lf 112709673787525)) (node (lf 1387172460663054372) (lf 6715371534432717832222) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1522263958689046594) (lf 1044923633632083980) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204310192311) (lf 6051225687487578062860) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252047979033116695) (lf 1134999473395925027) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124077) (lf 9150404808059149271080) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 88521021685786) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 91268994875406) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 981902372551442467) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 9150485880549023481910) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 1126008769299300422) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 134148203773974) (lf 3309861) (lf 3309861))) (node (node (lf 12483674284) (lf 6198817661073102192664) (lf 12483674284) (lf 12483674284)) (node (lf 120410416455883) (lf 9372062995410194464846) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792478797) (lf 7247937544) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473751) (lf 135250265948186) (lf 3473751) (lf 3473751)))) (node (node (node (lf 25840603750411) (lf 981863889644052496) (lf 1098989367538040900) (lf 25840603750411)) (node (lf 65424633159703) (lf 9371729702649489375262) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 891801246435426318) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238713) (lf 9002758782482003574796) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102815008792731) (lf 927837185984806947) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 9298113868637915480104) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 1044925284308811812) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 9076689875064563744782) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682362613892) (lf 1144050653250650147) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762757849154) (lf 9372062982216054931510) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777873) (lf 1157562557281550418) (lf 1777873) (lf 1777873)) (node (lf 3506479) (lf 7305649328194964455450) (lf 3506479) (lf 3506479))) (node (node (lf 846773498580074636) (lf 8043699234030272217112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 9298276037806919712880) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153054011328954544) (lf 90164517175304) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3178857) (lf 1044925280483311652) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1351813) (lf 3277175) (lf 11006738468) (lf 1351813)) (node (lf 7583703085) (lf 7379454319987958022172) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 111061479538696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576213) (lf 13288128520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398537) (lf 783713201077731358) (lf 13288439878) (lf 44533509398537)) (node (lf 12416639129) (lf 8043699237328807100446) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 90168610816022) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052310303523002) (lf 9529638926) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 17044242358287) (lf 981886979388497978) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 9298140892434703007788) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 141300532297796) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 135249460641806) (lf 3375377) (lf 3375377))) (node (node (lf 1035923583082487942) (lf 8855148803294062952464) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259986953) (lf 9150548940839411433544) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 693631310173929480) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 945840589646626842) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033385995) (lf 3391869) (lf 891803992932794406) (lf 5033385995)) (node (lf 16308986037) (lf 7527172387765978988572) (lf 16308986037) (lf 16308986037)) (node (lf 14027448525) (lf 88520081457164) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 884744) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295670917) (lf 1116979577060089886) (lf 135254024044626) (lf 14295670917)) (node (lf 16845873339) (lf 9372080983420424912926) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 137449758998550) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 7453223274187839537166) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 999903581619609742) (lf 1144026463994478627) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105533) (lf 9150666020136072118318) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 1157536168196784198) (lf 8523604047) (lf 8523604047)) (node (lf 3244315) (lf 1107975676205760534) (lf 3244315) (lf 3244315))) (node (node (lf 128104447402149) (lf 8043618164838932889616) (lf 128104447402149) (lf 128104447402149)) (node (lf 43435877294091) (lf 9298276018015710412876) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905372803241) (lf 909805195020582920) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342667) (lf 945840591391571994) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112710479093893) (lf 711647908310794256) (lf 1098969576329019430) (lf 112710479093893)) (node (lf 16443187381) (lf 8043537107742221467678) (lf 16443187381) (lf 16443187381)) (node (lf 133605361361107) (lf 1157559254048997388) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372063017957968232630) (lf 84671790792716) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10330573028833030774792) (lf 918828887084204067) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 7896107275837910876200) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 1157559254988521498) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056881) (lf 909805195021025294) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681447600162) (lf 1080983764853276707) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 46734412161093) (lf 7896134305132256542774) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 111061479817290) (lf 1056857) (lf 1056857)) (node (lf 3309863) (lf 13556596758) (lf 3309863) (lf 3309863))) (node (node (lf 1523886) (lf 6715371531134182948888) (lf 1523886) (lf 1523886)) (node (lf 119860593516738) (lf 9298276022413756923988) (lf 119860593516738) (lf 119860593516738)) (node (lf 68727060930605) (lf 747682203089190920) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408225) (lf 9224480007033692536858) (lf 3408225) (lf 3408225)))) (node (node (node (lf 96216999387271) (lf 1143993478645571600) (lf 1126015363751493700) (lf 96216999387271)) (node (lf 16577405111) (lf 7379517371482252951582) (lf 16577405111) (lf 16577405111)) (node (lf 12544200349672429731908) (lf 1044923633766301710) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9445854496202495295672) (lf 9395798028) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119857371906203) (lf 981880382318559267) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341807) (lf 9371909852132142661672) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 11007172644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 909805197302775822) (lf 3416479) (lf 3416479))) (node (node (lf 10846928735012546469922) (lf 7895891089861657165840) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127008023060679) (lf 7896134307331279798330) (lf 127008023060679) (lf 127008023060679)) (node (lf 1712289) (lf 1157560359734657128) (lf 1712289) (lf 1712289)) (node (lf 3359031) (lf 90170288537626) (lf 3359031) (lf 3359031))) (node (node (lf 11142112670088899641358) (lf 9372062965723380514840) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 120960239378572) (lf 17247862817) (lf 120960239378572) (lf 120960239378572)) (node (lf 2007283) (lf 11006148616) (lf 2007283) (lf 2007283)) (node (lf 3244397) (lf 7748524313849688014884) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 108862792384647) (lf 3424633) (lf 9224471005331995918372) (lf 108862792384647)) (node (lf 11879702701) (lf 8043591149838238384156) (lf 11879702701) (lf 11879702701)) (node (lf 999912930287337614) (lf 141301337702408) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641074869) (lf 945866977925742600) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114910844559503) (lf 900806791725080606) (lf 9076897071433748742214) (lf 114910844559503)) (node (lf 16711622837) (lf 9150512888952648220702) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164807) (lf 141300532297750) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 6125012664882062114830) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52228882915343) (lf 981894675969933347) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 7896026214343152943150) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 115459526115396) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 9224480000436622770190) (lf 3490065) (lf 3490065))) (node (node (lf 26940786663461) (lf 7527028265980833103888) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754491495030974873608) (lf 9150566955237920948296) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1108013067185733798) (lf 909804095508938760) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3162439) (lf 1107970178647883802) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42332338626571) (lf 3539325) (lf 909818391442309158) (lf 42332338626571)) (node (lf 16241836212) (lf 9371864809538799108124) (lf 16241836212) (lf 16241836212)) (node (lf 14027432137) (lf 1157515273583230988) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 5682236762817187397644) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 116560313385092) (lf 774711499381112872) (lf 1126035154961088620) (lf 116560313385092)) (node (lf 12819325083) (lf 8855220874082240544808) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 88521021358106) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 9002749776382260445198) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270361) (lf 963883575726948419) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 8043618184630142189620) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 1157552660871446598) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 945847186716147734) (lf 3391773) (lf 3391773))) (node (node (lf 128105521160357) (lf 7896134284241535614992) (lf 128105521160357) (lf 128105521160357)) (node (lf 58829979639883) (lf 8855401038958056620110) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063144) (lf 9529573384) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162451) (lf 1044919783193903130) (lf 3162451) (lf 3162451)))) (node (node (node (lf 918820095555379332) (lf 783705504496336912) (lf 137450094542886) (lf 918820095555379332)) (node (lf 1482917) (lf 7527046288075924013086) (lf 1482917) (lf 1482917)) (node (lf 1089988771796639938) (lf 738668406630522894) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2039929) (lf 7305649320498383061004) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 963864884028997667) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 8043699242826365239336) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 1125984577896005658) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 9530015758) (lf 2105585) (lf 2105585))) (node (node (lf 99517145063557) (lf 1144034160575987779) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463588810818) (lf 9371900852629469298742) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1827033) (lf 1157560357721391178) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 134148204101654) (lf 3457321) (lf 3457321))) (node (node (lf 59926403915789) (lf 9371702677753190219800) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 9372026971011221946454) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314407980) (lf 945840589646282760) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3514795) (lf 7748380198661611896868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 113810124955783) (lf 981868287690563608) (lf 16375513156) (lf 113810124955783)) (node (lf 1515577) (lf 9371765731446508404766) (lf 1515577) (lf 1515577)) (node (lf 134705007206611) (lf 9529729038) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979451) (lf 111060070252556) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 918833285130780707) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 9150666016837537234984) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 1125990077601628196) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 9224281842053018107918) (lf 3547567) (lf 3547567))) (node (node (lf 1324087980348203042) (lf 7379400270195359711248) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007486173319) (lf 9150548933142830039098) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892581) (lf 141303619682412) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 747682205102555162) (lf 3359035) (lf 3359035))) (node (node (lf 11879702671) (lf 6641539521041959993372) (lf 11879702671) (lf 11879702671)) (node (lf 43435743043599) (lf 88520215609352) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 1107976775717404680) (lf 16846315731) (lf 16846315731)) (node (lf 3441009) (lf 9076689887159191650340) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 141841429446666) (lf 3178869) (lf 111061680865316) (lf 141841429446666)) (node (lf 1450033) (lf 7895918118056491204636) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 90170758299656) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 7248314376) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837190414786694) (lf 927827290380328988) (lf 111063962566726) (lf 927837190414786694)) (node (lf 3825639449) (lf 8043618172535514284062) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 1157559254183215118) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306040904549089338) (lf 137448349712396) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 85837127663781805736280076) (lf 981884780365135907) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9372080988917983051816) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1044926383820439590) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 9076842997451894620174) (lf 3326217) (lf 3326217))) (node (node (lf 127005875314855) (lf 6641539514444890226704) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 9298239979323086733370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 133056343867586) (lf 17248993398) (lf 133056343867586) (lf 133056343867586)) (node (lf 3440961) (lf 747682207786909722) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989886728896521) (lf 3162491) (lf 91266713419814) (lf 1188989886728896521)) (node (lf 11879686289) (lf 7822257242551085383708) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 2105352) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618382004) (lf 1126010965704917000) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 936845490254913676) (lf 963857187447791646) (lf 9076843030437243453514) (lf 936845490254913676)) (node (lf 67624193450011) (lf 9371909846634584522782) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108007568621101254) (lf 141302814277654) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792889672658419772) (lf 693632415188598798) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550798358) (lf 1144024264971190339) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564857) (lf 9371864819434403758126) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 1318980) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 10334978070) (lf 3408153) (lf 3408153))) (node (node (lf 57727112224777) (lf 9150368766067990708240) (lf 57727112224777) (lf 57727112224777)) (node (lf 118761216090310) (lf 9371900864724097204300) (lf 118761216090310) (lf 118761216090310)) (node (lf 66527500509225) (lf 1125976880843948040) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408201) (lf 891797395863027738) (lf 3408201) (lf 3408201)))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 945847188461338662) (lf 42334217805837)) (node (lf 1387141674337476644) (lf 9371927859933582409756) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 16174948497) (lf 891801246301208588) (lf 16174948497) (lf 16174948497)) (node (lf 135805995245751) (lf 78074720927756) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 1080956277062393896) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845856923) (lf 7600878305864728363048) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 1157540563290570778) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 7748380186566983991310) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319057) (lf 1135020364117164099) (lf 1319057) (lf 1319057)) (node (lf 565315) (lf 8043618185729653817398) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1098987171535028294) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 111055641018390) (lf 3195173) (lf 3195173))) (node (node (lf 1044936280432255142) (lf 7526974227183351070744) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 99740291179273090748661770) (lf 9371927887421373104206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 91262015422472) (lf 7315742795) (lf 7315742795)) (node (lf 3342675) (lf 1107970178648211482) (lf 3342675) (lf 3342675)))) (node (node (node (lf 25840603766799) (lf 927820693310300176) (lf 1126008766681628740) (lf 25840603766799)) (node (lf 16443154597) (lf 8855220868584682405918) (lf 16443154597) (lf 16443154597)) (node (lf 64327403610195) (lf 747675612126429198) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554793) (lf 7748380185467472363532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738740763) (lf 1144008871808360492) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 8855364989270316662824) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 891802896977936420) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 891790798793261070) (lf 3227907) (lf 3227907))) (node (node (lf 810742502202318980) (lf 1144046255204073539) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027664488512367419458) (lf 9371909859828724056118) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810641) (lf 17248698450) (lf 1810641) (lf 1810641)) (node (lf 3408175) (lf 16778215446) (lf 3408175) (lf 3408175))) (node (node (lf 12684992677) (lf 8043618169236979400728) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 9298239996915272777818) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279994892218925104) (lf 1107970178647539720) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3260771) (lf 9224119724561060380708) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 13020217476) (lf 3342709) (lf 9076743930354720194596) (lf 13020217476)) (node (lf 7583703087) (lf 9297870667660967264284) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 108862456250376) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407239156768820) (lf 945864778902454280) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 9346855575561) (lf 1134992876326117404) (lf 115462009143366) (lf 9346855575561)) (node (lf 8120639513) (lf 9371783745845017919518) (lf 8120639513) (lf 8120639513)) (node (lf 52232641372183) (lf 88521021014038) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144052860663513274) (lf 891790796242731022) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14832345229) (lf 1144014369366499382) (lf 14832345229) (lf 14832345229)) (node (lf 12819292335) (lf 8043699245025388494892) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 17248337958) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 1107963581578444814) (lf 3211535) (lf 3211535))) (node (node (lf 127005875298439) (lf 7526983229984559317008) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933166964805) (lf 8855365006862502707272) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155989721252) (lf 1157562559697469558) (lf 134155989721252) (lf 134155989721252)) (node (lf 3547567) (lf 9224119719063502241818) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3277179) (lf 1125991174495567910) (lf 5033271307)) (node (lf 16174686353) (lf 9150422815860589019164) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 137449758998536) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 1098993765584617480) (lf 2023543) (lf 2023543))) (node (node (lf 14295670937) (lf 1080950779503992862) (lf 137452510462026) (lf 14295670937)) (node (lf 12685107355) (lf 9371927861033094037534) (lf 12685107355) (lf 12685107355)) (node (lf 8120901719) (lf 141303619682326) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 9224065669270903930894) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 999887088878043278) (lf 1080976068271767619) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1548473) (lf 8855401021365870575662) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 135250735710276) (lf 6376054863) (lf 6376054863)) (node (lf 3522841) (lf 945846087204503574) (lf 3522841) (lf 3522841))) (node (node (lf 89464347826477860678565896) (lf 7896026197850478526480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127557846040777) (lf 9150666036628746534988) (lf 127557846040777) (lf 127557846040777)) (node (lf 136904835899561) (lf 747675606019325960) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162443) (lf 9224263834251578359834) (lf 3162443) (lf 3162443)))) (node (node (node (lf 95118293082253) (lf 112163272884259) (lf 9224317884044176670758) (lf 95118293082253)) (node (lf 11363716799950966136868) (lf 6862945487022662680606) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157712302146) (lf 141296640294924) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 135805189939383) (lf 6125012663782550487052) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1253401) (lf 1134999473396146216) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9371765736944066543656) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 10805788698) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 9002758783581515202574) (lf 1056895) (lf 1056895))) (node (node (lf 29140078370853) (lf 1117010363385823267) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 9371846809433940754486) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 1157562556476244038) (lf 778329) (lf 778329)) (node (lf 3326245) (lf 135247849619478) (lf 3326245) (lf 3326245))) (node (node (lf 12483674284) (lf 6862900447727854010392) (lf 12483674284) (lf 12483674284)) (node (lf 981897982156300482) (lf 9372081009808703979598) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68726792478765) (lf 135247849242632) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539287) (lf 137449289236506) (lf 3539287) (lf 3539287)))) (node (node (node (lf 43433863667727) (lf 1080943082922598416) (lf 1126010965704917060) (lf 43433863667727)) (node (lf 11437260579666835849238) (lf 6862999530218191224862) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 64327403610181) (lf 909815644944941070) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854497302812360888) (lf 9076545758776975998988) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073885339) (lf 927837185984978990) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091053) (lf 8855401018067335692328) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 1157552658589745188) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 9224263827654508593166) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682631049348) (lf 1144052852273938499) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393167559) (lf 9372080996614564446262) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 141302814310504) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 7453223280784909303834) (lf 3391797) (lf 3391797))) (node (node (lf 1433647) (lf 9371864807339775852568) (lf 1433647) (lf 1433647)) (node (lf 114362968260748) (lf 9372063014101892137072) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577896691) (lf 909817289648668680) (lf 16577896691) (lf 16577896691)) (node (lf 3211625) (lf 11006410788) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 11208351879) (lf 3309943) (lf 134151425392676) (lf 11208351879)) (node (lf 3288670225) (lf 8043537106642709839900) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 111059332055048) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104933028053) (lf 1098987168514752520) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072140) (lf 819741997224189982) (lf 134153707094086) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 8855355976573503766558) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 91270269943830) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 1098956382188781582) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870935) (lf 981891933633462330) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 111055641018401) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 137448483930126) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981128999046) (lf 9150296708473952649232) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57730333745221) (lf 9298122893429356281928) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 747674506507681800) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 1044919782925172762) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155085) (lf 3416479) (lf 108862791794726) (lf 1155085)) (node (lf 16308986039) (lf 7896107269240841109532) (lf 16308986039) (lf 16308986039)) (node (lf 14027448521) (lf 725164211797442572) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 16509747208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 98966516727940) (lf 1134993975837745182) (lf 137453047332946) (lf 98966516727940)) (node (lf 1564859) (lf 6641611585233067819048) (lf 1564859) (lf 1564859)) (node (lf 5973385241) (lf 738678859909857306) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 7748371179367729233934) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 1144026463994478659) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 9372062977818008420398) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 945864784204152902) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 1125990074983677974) (lf 3277083) (lf 3277083))) (node (node (lf 128104984289447) (lf 7527172381168909221904) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829979623499) (lf 9372062994310682837068) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789159081) (lf 945833992576417800) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359055) (lf 115459056353306) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112711552835717) (lf 711647910458277904) (lf 1125991174495895590) (lf 112711552835717)) (node (lf 12685058213) (lf 8855193846986918133790) (lf 12685058213) (lf 12685058213)) (node (lf 133605361377491) (lf 1107974028415385612) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 9002704739286475030540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118759605141657) (lf 927836086473162787) (lf 118759605141657) (lf 118759605141657)) (node (lf 8389107765) (lf 8043681228427855724584) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 1107974029354909722) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105599) (lf 945833992576860174) (lf 2105599) (lf 2105599))) (node (node (lf 99517413531813) (lf 1117012562409111587) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953868503918762827842) (lf 8855364996966898057270) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 729121) (lf 141300801044554) (lf 729121) (lf 729121)) (node (lf 3326247) (lf 14093533206) (lf 3326247) (lf 3326247))) (node (node (lf 1417261) (lf 7379454317788934766616) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9150566962934502342742) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 84666958954504) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440993) (lf 747687702660694052) (lf 3440993) (lf 3440993)))) (node (node (node (lf 113809185431687) (lf 783709902542848024) (lf 15570108484) (lf 113809185431687)) (node (lf 12819292327) (lf 7896026205547059920926) (lf 12819292327) (lf 12819292327)) (node (lf 12544308438262711230546) (lf 1157552657113350158) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056315) (lf 7453376395475658784780) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952629915) (lf 1080959575597277230) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341791) (lf 8855419032465845207080) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 17248321572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 111060204470286) (lf 3449251) (lf 3449251))) (node (node (lf 10846928735012546469922) (lf 9371630615761105649680) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 118210990497927) (lf 8043708259921224646714) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445732885817342951584) (lf 1157562558757945448) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408183) (lf 9002749782979330211866) (lf 3408183) (lf 3408183))) (node (node (lf 1360121175547961382) (lf 9372080980121890029592) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1695823) (lf 2105377) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 91264028819464) (lf 16846348531) (lf 16846348531)) (node (lf 3285391) (lf 891802893421166628) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 22541666230281) (lf 3449251) (lf 9224480012531250675748) (lf 22541666230281)) (node (lf 11879702697) (lf 6863008536317934354460) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 127554154201096) (lf 1712209) (lf 1712209)) (node (lf 139104664461525) (lf 1044946171204288520) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114910844559501) (lf 918821190502735902) (lf 9224471024023693590598) (lf 114910844559501)) (node (lf 12416524441) (lf 9371873817837565493278) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 141300800765974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732019293) (lf 693632412504244238) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52231030431771) (lf 1080973869248479299) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 9150404811357684154414) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 127554154201156) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 747682203089190934) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174565) (lf 7895963147455695224848) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 9298239987019668127816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 945832893064773640) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1125984577425801242) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42333143932939) (lf 3359103) (lf 111061815083046) (lf 42333143932939)) (node (lf 16241868980) (lf 8043735265026314502172) (lf 16241868980) (lf 16241868980)) (node (lf 16174948557) (lf 747674506507853836) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672215) (lf 6124958620587021942796) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 116560313417860) (lf 900812289283219496) (lf 137455463252086) (lf 116560313417860)) (node (lf 16845889723) (lf 9150368779262130241576) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 891801247240732698) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893577273406) (lf 9076536752677232869390) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270353) (lf 981897974504865827) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 8855355988668131672116) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 108862456561734) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 1044926379994693654) (lf 3473693) (lf 3473693))) (node (node (lf 828759099802173604) (lf 9372026932528314974224) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 50033081278475) (lf 9150548944137946316878) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150634525732254580904) (lf 1098956382188716040) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195219) (lf 127553684439066) (lf 3195219) (lf 3195219)))) (node (node (node (lf 918828891648401540) (lf 810727101253836816) (lf 9224471006431507546150) (lf 918828891648401540)) (node (lf 16443154597) (lf 8043555122140730982430) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970819895490) (lf 738678859104550926) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 66528440393833) (lf 7453223273088327909388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029859676187) (lf 981879282806915107) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 9150503887250951602216) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 747687700647411745) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 1107963581578117134) (lf 3162371) (lf 3162371))) (node (node (lf 125906229469349) (lf 1117024657037197379) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463857246274) (lf 8043744286519220420662) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1827025) (lf 1126010968322555978) (lf 1827025) (lf 1827025)) (node (lf 3375405) (lf 135247849947158) (lf 3375405) (lf 3375405))) (node (node (lf 11068316686594672459788) (lf 7527046284777389129752) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928551710733) (lf 9298276023513268551766) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845393964) (lf 1044919782924828680) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3539297) (lf 8560036937906308562980) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113811198697607) (lf 878288799225069596) (lf 16509747268) (lf 113811198697607)) (node (lf 3825655861) (lf 7379535385880762466334) (lf 3825655861) (lf 3825655861)) (node (lf 14832804051) (lf 10805690382) (lf 14832804051) (lf 14832804051)) (node (lf 68727731871803) (lf 9076842996352382992396) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537051025421) (lf 963869282075574307) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341879) (lf 9298239969427482083368) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 91270270189606) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 945833994321805326) (lf 3383707) (lf 3383707))) (node (node (lf 100617059377319) (lf 8043483056850111528976) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 8855419042361449857082) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990885) (lf 135250735710316) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 7305658335394219212826) (lf 3391803) (lf 3391803))) (node (node (lf 12819226791) (lf 6715326497336932417564) (lf 12819226791) (lf 12819226791)) (node (lf 52232104501263) (lf 141296773742600) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056435) (lf 108856349327368) (lf 2056435) (lf 2056435)) (node (lf 3457393) (lf 9224263839749136498724) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 1106053) (lf 3228021) (lf 9002920925262728740900) (lf 1106053)) (node (lf 3288719405) (lf 8043492070646436053020) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 91270269943816) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305913909) (lf 557064) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354318991) (lf 981870486713819164) (lf 9002920943954426413126) (lf 927837191354318991)) (node (lf 8120639541) (lf 8855274911780210950174) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 1107974028549603342) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 738668406630432782) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10478164998020239958028) (lf 1116992771199516707) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325103) (lf 9371765739143089799212) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 1157552658723962918) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 9224416950041839468558) (lf 3178765) (lf 3178765))) (node (node (lf 127004935774343) (lf 6715326490739862650896) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 8855355999663247949896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 16778535034) (lf 16443580645) (lf 16443580645)) (node (lf 3473729) (lf 91269800181786) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1188989886728962057) (lf 3187075) (lf 11140628518) (lf 1188989886728962057)) (node (lf 16174686381) (lf 7896044218846057807900) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 141303619682312) (lf 5436448841) (lf 5436448841)) (node (lf 9150688575524852891828) (lf 1044950569250865160) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12147990681) (lf 981871586225446942) (lf 13556875338) (lf 12147990681)) (node (lf 1414164371881811994) (lf 8855419026968287068190) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1108007568553951430) (lf 17247862806) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658288700) (lf 84671925010446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550798350) (lf 963882476215304227) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564849) (lf 7896134300734210031662) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 2105412) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 1098962979258581014) (lf 3424537) (lf 3424537))) (node (node (lf 89462576903014139050622984) (lf 9297942718657935556624) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127557309112518) (lf 8855401037858544992332) (lf 127557309112518) (lf 127557309112518)) (node (lf 1621357445551554600) (lf 78066802081800) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424585) (lf 108861986488346) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9887797121270329483274) (lf 3539327) (lf 115459861659686) (lf 9887797121270329483274)) (node (lf 11363716799950966136868) (lf 9298239962830412316700) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 909815644810723340) (lf 1728595) (lf 1728595)) (node (lf 140204310323415) (lf 9076437672385918910476) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1252047977422454807) (lf 1116985074618007587) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548349) (lf 7896026211044618059816) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 1044923634571608090) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118423230) (lf 8560036925811680657422) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 303139) (lf 1144027563506122819) (lf 303139) (lf 303139)) (node (lf 581699) (lf 7896107283534492270646) (lf 581699) (lf 581699)) (node (lf 17114587343) (lf 1107994370789785670) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 7248314390) (lf 3227941) (lf 3227941))) (node (node (lf 1044936280432255140) (lf 7895909108658213191704) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 99740291233316286277107722) (lf 9150666037728258162766) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266891) (lf 4563582984) (lf 8255266891) (lf 8255266891)) (node (lf 3391829) (lf 1125984577426128922) (lf 3391829) (lf 3391829)))) (node (node (node (lf 43432789811215) (lf 927820693310562320) (lf 945866977925742660) (lf 43432789811215)) (node (lf 1499191) (lf 9150368773764572102686) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 88520216051726) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456473) (lf 747674511205515276) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404224882845128286218) (lf 900815587818102830) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058205) (lf 9150512894450206359592) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 909817295487451172) (lf 138003407855819) (lf 138003407855819)) (node (lf 3252619) (lf 108861181181966) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682631073957) (lf 1144046259834699888) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1468216364308684866) (lf 9150666024534118629430) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105565) (lf 1157560358258262098) (lf 2105565) (lf 2105565)) (node (lf 3440943) (lf 6125057707475405668378) (lf 3440943) (lf 3440943))) (node (node (lf 11611185293) (lf 7896107267041817853976) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849485) (lf 9372026973210245202010) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789224625) (lf 1125984577425457160) (lf 132506789224625) (lf 132506789224625)) (node (lf 3309923) (lf 891802890871013412) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1155205) (lf 3211639) (lf 9224317882944665042980) (lf 1155205)) (node (lf 3288703017) (lf 9371657643955939688476) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 141300532297736) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675405039931916340) (lf 1044943972181000200) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 26939175854093) (lf 774706000279396382) (lf 9224317901636362715206) (lf 26939175854093)) (node (lf 12416639157) (lf 7896107270340352737310) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 141297579147286) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663316666) (lf 909805195020648462) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8117414157133615939724) (lf 1144021519950659638) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 9150503889449974857772) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 1107976778603741222) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 1125977980356362254) (lf 3244303) (lf 3244303))) (node (node (lf 819750800968704134) (lf 7895918111459421437968) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259987013) (lf 9150512912042392404040) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 639588113840177160) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 891797393312874522) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1812062219) (lf 3309947) (lf 7748524314949199642662) (lf 1812062219)) (node (lf 12550856885) (lf 9297996768450533867548) (lf 12550856885) (lf 12550856885)) (node (lf 5436416017) (lf 725157614727577612) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 1108000964973576200) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147990661) (lf 1080950779504255006) (lf 9224480033421971603530) (lf 12147990661)) (node (lf 16845873339) (lf 9298239963929923944478) (lf 16845873339) (lf 16845873339)) (node (lf 5973401625) (lf 135250735710230) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 6125057700878335901710) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581619609754) (lf 1117004865827602467) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548465) (lf 9150548926545760272430) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 141303753916484) (lf 8523604055) (lf 8523604055)) (node (lf 3162395) (lf 90167201529878) (lf 3162395) (lf 3162395))) (node (node (lf 97318121824421) (lf 9150404794865009737744) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 9298239989218691383372) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 78069889089544) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244363) (lf 111061009776666) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112710479126669) (lf 684626310546522128) (lf 127554489745446) (lf 112710479126669)) (node (lf 12416622757) (lf 7379454321087469649950) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157846519874) (lf 10805673996) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9372063017957968363734) (lf 693631312992616460) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10330573028833030774806) (lf 1144006672785104936) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107771) (lf 8043618178033072422952) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 17248239642) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 9224119712466432475150) (lf 1056893) (lf 1056893))) (node (node (lf 1315075283132653602) (lf 1135024762163740707) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1663171) (lf 7896125297933001785398) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 945866983227408458) (lf 761945) (lf 761945)) (node (lf 3162407) (lf 137447141310486) (lf 3162407) (lf 3162407))) (node (node (lf 1425580) (lf 7379409281792660979736) (lf 1425580) (lf 1425580)) (node (lf 113263389532354) (lf 9298239993616737894484) (lf 113263389532354) (lf 113263389532354)) (node (lf 59930564993069) (lf 137447140933640) (lf 59930564993069) (lf 59930564993069)) (node (lf 3318163) (lf 9076897047244492931098) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9961593105864873598986) (lf 1080943082922860560) (lf 1044950569250865220) (lf 9961593105864873598986)) (node (lf 11437512784544570728486) (lf 8043591150937750011934) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327672045637) (lf 1157536164438687758) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445854497302812229816) (lf 9224119711366920847372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073901723) (lf 963865983540641827) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 9150548923247225389096) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 90170758889508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 7748542316153569624078) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 8043681238323460374586) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777825) (lf 17248878696) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 7748371185964799000602) (lf 3424565) (lf 3424565))) (node (node (lf 26941189316623) (lf 8855401009271242670104) (lf 26941189316623) (lf 26941189316623)) (node (lf 990906280989769868) (lf 9372081028500401651824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846332147) (lf 945846087204503560) (lf 16846332147) (lf 16846332147)) (node (lf 3309929) (lf 1125990074983940132) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 13355835527) (lf 3375481) (lf 135250937036836) (lf 13355835527)) (node (lf 7583703081) (lf 8043555121041219354652) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 141300800765960) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104933028021) (lf 1107994367903711240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849072136) (lf 837756396606275614) (lf 135253218738246) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 9371864810638310735902) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 10805084182) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732084845) (lf 1125977980355657742) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52228882915351) (lf 1135009369000722467) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 111061479538756) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 9076897040647423164430) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981531652230) (lf 9297870661063897497616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 9371909869724328706120) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 76970377445384) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 84669643653146) (lf 3293509) (lf 3293509)))) (node (node (node (lf 15944059559947) (lf 3473789) (lf 9076689888258703278118) (lf 15944059559947)) (node (lf 12483739828) (lf 8043681221830785957916) (lf 12483739828) (lf 12483739828)) (node (lf 16174948559) (lf 1157509776025010188) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537923154006) (lf 16778215432) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 116558702772356) (lf 1134993975838007326) (lf 137454523727976) (lf 116558702772356)) (node (lf 12819325083) (lf 7379481348182792060968) (lf 12819325083) (lf 12819325083)) (node (lf 8120901705) (lf 738675009941438490) (lf 8120901705) (lf 8120901705)) (node (lf 69827243728991) (lf 738668411462385678) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 270367) (lf 1144026468625399884) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 9372080992216517935150) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 1157540566243360838) (lf 8523603999) (lf 8523603999)) (node (lf 3293467) (lf 91264028819478) (lf 3293467) (lf 3293467))) (node (node (lf 128105521160359) (lf 7896107262643771342864) (lf 128105521160359) (lf 128105521160359)) (node (lf 50032947060747) (lf 9372081008709192351820) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835670185) (lf 1044913185854963720) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440975) (lf 9076743924857162055706) (lf 3440975) (lf 3440975)))) (node (node (node (lf 112711552966797) (lf 774698303698001936) (lf 134151559610406) (lf 112711552966797)) (node (lf 1548469) (lf 9150341752166807830558) (lf 1548469) (lf 1548469)) (node (lf 8929206034056162730178) (lf 141296773808142) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9372063017957162926262) (lf 9076491715581447454732) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269787) (lf 927836086473351212) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 9371846801737359360040) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 1125984577425514522) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105597) (lf 1044913185855406094) (lf 2105597) (lf 2105597))) (node (node (lf 95119098552453) (lf 1135026961187029027) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953868503918762827842) (lf 9150512902146787754038) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 106390194915959185433296928) (lf 17248632906) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375401) (lf 15570108438) (lf 3375401) (lf 3375401))) (node (node (lf 59926672416805) (lf 7527028270378879615000) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132458688581) (lf 9150666042126304673878) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 891797393312530440) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473761) (lf 7305658340891777351716) (lf 3473761) (lf 3473761)))) (node (node (node (lf 113811198713999) (lf 927825091357073432) (lf 1126027458379579460) (lf 113811198713999)) (node (lf 16577388711) (lf 8043600158137004769310) (lf 16577388711) (lf 16577388711)) (node (lf 12544308438262711230532) (lf 78072573599758) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827377979499) (lf 108861046964236) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 119859250954395) (lf 1116988373153112110) (lf 119859250954395) (lf 119859250954395)) (node (lf 8523341883) (lf 9150566937645734903848) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 1098968479837356068) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 9002920913168100835342) (lf 3482023) (lf 3482023))) (node (node (lf 1324083581899038754) (lf 5829873768000938803216) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 127008023109831) (lf 8043735281518988918842) (lf 127008023109831) (lf 127008023109831)) (node (lf 876579) (lf 1319020) (lf 876579) (lf 876579)) (node (lf 3424567) (lf 9076536759274302636058) (lf 3424567) (lf 3424567))) (node (node (lf 1360121175547961358) (lf 6346391615862070296604) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 44535523106831) (lf 88520081375240) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 891803990382395400) (lf 16577880275) (lf 16577880275)) (node (lf 3375473) (lf 108862657576996) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 40133852274697) (lf 3473785) (lf 891803990382641190) (lf 40133852274697)) (node (lf 11879702673) (lf 7896026204447548293148) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 141302814277640) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461493) (lf 13556596744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 792721505079378060) (lf 927828389891694622) (lf 9224480031222948347974) (lf 792721505079378060)) (node (lf 16711622825) (lf 8043735266125826129950) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176198) (lf 115457378631702) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727732019261) (lf 7305604285601620901902) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34636696838159) (lf 1117002666804314179) (lf 34636696838159) (lf 34636696838159)) (node (lf 499761) (lf 8043618181331607306286) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 141302814277700) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 84666958954518) (lf 3277079) (lf 3277079))) (node (node (lf 22542605918217) (lf 9150341744470226436112) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 9372026963314640552008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 76973061799944) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260743) (lf 7453376403172240179226) (lf 3260743) (lf 3260743)))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 9002920926362240368678) (lf 24740957921293)) (node (lf 16241868982) (lf 8855419025868775440412) (lf 16241868982) (lf 16241868982)) (node (lf 14027432081) (lf 747686058225090572) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 639588117464072204) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650343447) (lf 918826688060915747) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532059) (lf 9297942731852075089960) (lf 1532059) (lf 1532059)) (node (lf 14564384969) (lf 909815645750247450) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893308837950) (lf 9224110705267177717774) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319071) (lf 1080977167783411747) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 9150503893848021368884) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 141300532609094) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 91266713174038) (lf 3490077) (lf 3490077))) (node (node (lf 8560118009301034123428) (lf 9372080975723843518480) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829174300683) (lf 9298122896727891165262) (lf 58829174300683) (lf 58829174300683)) (node (lf 9150666052579047833768) (lf 1107963581577674760) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227987) (lf 9076843004048964386842) (lf 3227987) (lf 3227987)))) (node (node (node (lf 918828892453732493) (lf 837748699420712976) (lf 945864778902454340) (lf 918828892453732493)) (node (lf 2007221) (lf 7379481342685233922078) (lf 2007221) (lf 2007221)) (node (lf 1089990970954113218) (lf 738668412871671822) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950812216) (lf 90169349013516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029725442059) (lf 1080958476085461027) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107373) (lf 9298077839840896450600) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139083) (lf 747687708901818404) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 1125977980356034574) (lf 3187075) (lf 3187075))) (node (node (lf 125905424130181) (lf 1135039055815114787) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 1157552661676752978) (lf 2105567) (lf 2105567)) (node (lf 3391789) (lf 137447141638166) (lf 3391789) (lf 3391789))) (node (node (lf 11068532865974057410596) (lf 7379517368183718068248) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59929625468997) (lf 9372062999808240975958) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 84669643309064) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 91270471270436) (lf 3162467) (lf 3162467)))) (node (node (node (lf 113811198828687) (lf 774704900767768604) (lf 16778215492) (lf 113811198828687)) (node (lf 3825655849) (lf 7527109338470707314718) (lf 3825655849) (lf 3825655849)) (node (lf 16443416787) (lf 9530515470) (lf 16443416787) (lf 16443416787)) (node (lf 69827243499579) (lf 9224416948942327840780) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237069837) (lf 981883680853491747) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 9372026945722454507560) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 891803996489564198) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 115458251046926) (lf 3178761) (lf 3178761))) (node (node (lf 96218610196615) (lf 6198817656675055681552) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 9150566947541339553850) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876163) (lf 141303753916524) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935))) (node (node (lf 11745419407) (lf 6862900449926877265948) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720623686) (lf 10804707336) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1990867) (lf 111055641018376) (lf 1990867) (lf 1990867)) (node (lf 3482023) (lf 7748542328248197529636) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p28686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47ee36a86d916d61b5c5b6890f0ae215b42b3833f067a0ce4301860516b62ce48e280b107e6003c00680170032028c8e3805896cb1b5436c8b6b0db62da436b8b6d121e15c42b685670672174c8fd8b0723ca26c41f983ad074a00d402a80570b3a288c5b28a7b0c0a2ce48b891c696cb1b5436c8b6b121e12b45b28375001929ee36b86d516da0b6c28686db16d210c410c813d0db22dac365833f14f5480636b86d516da0b6c28686db16d210c410c813d0db22dac365833f0c0612cc53dc6631032206c37986f50e761c5c3ea8105012a155c06b811b00c646fc53d51ff8b3a0eb288cc0990e2e1bd439380d282471b5c36a8b6d0d96157c19f832b0a1a0b6c2ab81050642048c06b9118a3fb1b5436d8b690dae2db42b885671842174c2e88b0716a20fcc01a805100ae26c4511813d0432143416d91f30e2a1bcc39d8106a3f71b5436c8b6b0ada0ce48fcc28d22ca278a8f9c03500a226c409e91f2a3ef43643cd51f58ba230828f9c4310131354626c8d50a3e3086421885e4a3df0b5435551ed85b6143433186ab23d720648f4c835106547962b8833f067a47928f3d0f50b75479602880a4a3c7180c25985050cc611d623a87c7103147861aa87990e9a054a8efc74b0e5b1f3c3cb46fb8df61cb28eec6d90dae0cf419c85850c4616640aa81bea3b70d648ecc5790f1e475e41387dea3ab43cc0f551c98bf647228e9c5fd058608fa8e8c58b21cb17cc87251cf889e1f0600287c10fea1ba28e6c5710ada0eb237fc8270dfd472e87f817aa3931b5c36a868b09d643aa4f0cd3f1a120cf419c8333065601cc6538c2122f615b42af8339065618b4247826b094a09e44f0817b135a007c899c75522660da28e3c22302aa06f21c3c34d070d471621d83a4a387469c08351c18abe10628dfc32b0abe04c28cdc2eb03a11f462ab86bb23361f422f5c1410a2a17aa8dec76d04990b860a082e1060a0d028d7c30d02fa46ba8ddc1b1040517ae29d857488831b6c22085eaa373157c2b08340a36f1b6c2f551b58f060c828ced19d064146ce0bf8202a36305540e34657869a0dc400646538ca6160432b51af84f246b62fc823ca35714fc07b51a98df61f728d3c5570e7620d43e951a5906a1d7a8c9c2f12325468e2a38418a343050428f8057021d1f1e41a87c68fb31be43ec85568dfb155c3e886fd107a45528cfc371003546763c0919b907e20f28ccc731232f20a438e5195a01e13548045193859209f48c5c321231609128c8c8350ed9463e0e2801907554636190918b8eda20d43c15189860a0c1c8b6c01922d91efe07487bf230f2044399518580320e928c1c563075946060fe81d285730ae413a85fd047d45fe0aa81ea987716dc3394c39987630e41a0517d860a074a8bdc14322ca15b41a0476f903a1dba8bcc5f50b0945de2c98584a2eb0b941118340825704fc09551738a3a1aca8b8c019001945be13081b102d545b62cc8196a2d7096c11e5169899245928b3c25b016913360a184cd01a945960a180d4a2c70fec82f5161827e0c240955125a24a1d428afc7af0f7d45761a783d2a2b70f5402d477b907e1dea8acc2c103a50dfe1a6837ea2af1b3429986bea2ab1b3435f51538d9e143419081070f06454641a873aa29f1b4c2f1914d86421ff43ff8786a29720d43fc482b902220aa8a4c1e700b1451e2c58584a28b17e42c247b58fee20fc3da47f1904e1fc28a1d0ff02ed45063f085788e3f1fd438f513f89ae44aa89ec571067e0cf402880a0a2771f3c3d046f18eaa113c37887c4a27343bc3a75137a1d21cca5ebc6db0db22f5a376c0050dd71bb437551358de21d52899c6f10f4544a61a59128a263044c074806f0e621c36414870ca2470d1c1fd9122a25f1224658512d868e052436d86d90b7216ec1c4819906ce05dc3d087cf0ea5326e2458c9a96cf1b6c36c85a30b4a2d9a895c34b22552f5e2d185a517ad44ae243912986d6113c893c79d224b20a43de51238b8a1b9a3d7c8110f5d43ae36b86d521d617f434551218056447e1ae911d8f1e1b7c36ec6dd0009446e0f3816ca23304bc53d5117891632aa3a6c6f10e9943ae2b3855f21d613c4889d113069e444488ac5fd0b09444e36b86d50afa443a888c6d70daa1604887c2c10d1944361a5844ca21743643dd50d3800a434c0a947c38f9e1f0a884c04318991f963f28578a20f15e422687e58fca44163fa87c0a207004c0b651018af21f8437181d30ea207b40bd50ff8af21d4441487e0a1fb06840bc50fb8b8a35e2875c4e721d543e601990eca1ef004c05e50f58af61b6c36c85710ada16441d285c0a1e7004c00650f18fca15e2877c8270e8543ae8758d568e0f209c38350ed8692171486f50eb9af2133c87546e58dca0012875c5c5199e00cc1a481491a4e0f6486f50e990221b92873c58f1b092cd631a8b34979718cc5e550e58db21b5c871c25d0c451b9e37383c88f631f3c3d850e186920f641e350df8dce0f1a86ec01700191b9e37387aea1b71eb486cc8270f1d435e36c86d50936193a86ac25f0c45434e3a188270db943463f090cf90521e72866cccf1aae13546b246e78dce432e3f18578a193127c32750c790521d42699c347069234ca862c14902f5430e36c86d70daa194c327822f0af6188a860c5970ca111261a58448a17f10b410b85a30bc5) (q (ReplayFast.packedGroup 6 0xa348b289ec8d470d748ef8150824304840a686d5160d0486351801502411a8e610824d19e21b5419e833916a10486566859d0db61b545d88571067a0cfc05189b904321b2c21885e50ffa1bdc3eb87870ff61bd440d8c7917e61b645da86d7176e157c19c83330656329c8bd813313da2a5c25d828d0242047c33185570d460c825adc5f321a92d660a6824d0db61b545d886d7176e0ccc19e81eb1622174c4d889b9126e00346268cf1067230840468c79002a2d460de8d09033e2b825a6c1ff0325053612686d50dae2edc36d8bb1067a0ccc0a6800f03d62c442e98c20829b003c19c833d049a1b540a68ae1037a001c36b8bb70db62ec42b88567067e0ccc0f580a5162226e42e98c4d007e023451d8c79021e07fc0e580eb0101053612686d50dae2edc36d8bb10ae20cfc19e8333001e07ac0528b111372174c6788c4d029a00fc5a080af14752b3612686d90daa2ed436d8bb1169a2b842d08ced159a0ccc19e81eb126e003c0068b5901ae2d44683819f183d2d661268acd0daa24dc199833d03d6003c00686d9176a1b6c5d88b4d15c216842af833f0656332408482bf00b603c4038813296a31b6436a8bb50db62ec45a68ae10b4233242af833f06560054652812f18ea044c54b4b4d849a2ce619e8339038d2c1e49b800c959b093436a86d9176a1b5c5db86db17620cf419c8b110ba635b42d081c715c10d8e1b18a7ba1a215e2511c5810c451d7e8a5875e849b093436c86d5176a1b6c5d8859f171616748e649e38ae215b419e8339231d26c62b8833f067a029249ac2c521d5093636a824d04b62d023efc5890db61b642c981b30b75093636c86d5176a1b5c5db8605049a47446bd424da3a21b5436d8bb10dae2edc2e486d9176a0a1c16a8605048209342c4814b126624d436582470eda1bcc40c8663096e2e2c009857902d616ac3ef86df0f1e1b6436a8bb50dae2edc302824d0b1224d436d85b907120d64694424d8db21b545da86d7176e1b6c5d88d6d0ba62c44126858b02c635c43028b40849b1b5436b8bb71ada09346b886971aea243e2fe86d70daa443a126c6d70db2093487144ad8fbe15e2126c6010daa1b5c5db8d6d029624d436c8bb50bde17c46ba82650d3e2d043158461050e357c3658d1f06ba09343c7876d0dbe1bcc3dd8819089612b433147f98dee1ff23d4c015014517062e0857b0b7d1c566078c0b071e307a371c7ff0f5118ae315857d0c491aae19e817386720712091c6db0db21b5c36a86cb16da2da45b58173169a10b425b859f14f6278c09d828d0e2a2c1c10985d30bca1fec37a872701a6048c01a86d514f6278c0b98b4d0ae20cfc19e801f014a26c2091c6d50db62da40b98b4d085a1b645b5859f0dae2db438a8b070ba61b2c10985e50ffa1bdc3eb87870ff61bd439387f90de61cec3558d7b0c0a2ce453d89e3051a04ec37184b70162033c0918a228e2b1b5453d89e30dc61b6c5b486d916d605cc5a6859f0dae2db44878571067e0cf419c833316b6181459c871516a217446b691bd03d602cc0588b59001a016c01180a3159a00548e351bd8db61b640b181550b812d6636a86db16d21b5c8fa8b6c8e2b1b5436c8b6b14f6278c146813b02e62d3425b86db16d210b45ac8b65006a015c0288a23136208648f987150e2e1c6437986f50dee1cec39387870fae048c0684b658ae2159c1f94b5b8daa29ec4f186ab0db62da436b8b6d0ae2159c6bd85d116a22d645b283f296b31b5453d89e302e62d3400f91e5136129ee37186d50db62da436c8b6b02e62d342cf84b70dae2db4365833d06662d6c5ac80ad01522ce451182d5050e198c53d881903d61bcc0a591bc96b31b8c36a86d916d61b5c5ac8b6c96b71aac37186d50db62da436c8b6b0dae2db458385d31af62d663028b588d571b8c36a86db16d21b645b58173169a167c21686d716da1b2c3008b5b0b0e16e42c0862323da2c1c10985d305b217943fc86f310661aac28680b1144547b65ad85870db21b5c36d81730b72160431185930b820ce48e34b65806a1b5436d8b690db22dac0b98b4d0b3e12dc21686cb051a198c40d86f514f604ec38b8a23009a26c410c809894f700d436a86db16d21b645b58173169a167c25b86d716da1b2c8f68a7b0ba226c40288b5096b7180437186d50db62da436c8b6b02e62d342cf84b70dae2db42b885671ada174c2e88b0716a20fcc01a805100ae26c45118a7b051a0a1c4f18b59815a2ce2371c6d70daa2db436c8b6b16b6180c36d8b6902e62d342cf85710ada159c19c86e316a20fcc01a8b59121a35ec2e98b0700a2015c4d88a2323f248025acc5670ae21b5436b8b6d0db62da40b98b4d0dc62d441f980350db22dac2cf833d067235b42e98b0700a2015c4d88a2324020a2c1438acd23622ce2486c6db0db21b5c2c386210b0216e2371c5d106a6348a0b9c6d50db62da436b8b6d02e62d442e88d7882e747f436a890f0ae215b42b3833f067a0ce4199832b02e62b348e283f3001e003400b80a322f626c400e89e282e715c42b691ff16ca47ec6bd85710ace35b42d786e302e60fca371c6d90dae17cc310417396ca06641ea83890daa24342b68461238a348c1ab878f0f221b7c371874f0e0205cc36a890f1217003c0064173a3fa0e2436a890b002e00641b8802518f234245ac806902e5) (ReplayFast.packedGroup 6 0xd436585710ada159c2af833f065604cc558811b015220cc0608bdb1762104c24f8bc916da2e5c2288be707d204841d88b071aaa31bc8e1814d00ce292402689bc972f001c4f686d70daa1b6c5f786d917da2f4405b86030212334c0898c8496db15c42b383e9049920ce36a86d90db62fb44f689f1051a12ec09d80350dae2fbc36585670abe32740678ba50e4a1804379873b10662c943538a490cea042427a8c8f09b22f9a054c6d50db6157c195833f02662ac436c8bed13da27c414684bb02761b5c5f786cb01522e5c5ed80c118ae033c39287270de61bd45b687851492042402b804f191e2c544de811904220c825cbc6d50db6157c195833f02662ac436c8bed13da27c414684bb0d9615b45d8849f094a111c3168b970c0211fc32f847517a12e5e2af86d50db627b44f8832b067e04cc5588bb10ae22e5c8e0915c97631b6c36a8571067e0cf41bc83751792028c5cf89bd003e019c5fe40a98daa1b6c2af832b067e04cc55889ed13e2259c0548ba501822f6c1e786d50db6259c1bc8b9707a12e9636a86d90db62fb44f689f1051a12ec09d80350dae2fbc65680cf0c0618143928bd116861bcc058873b164a29225cbc6d50db6157c195833f02662ac436b8bef0db22fb42b6849f08a213a45e8860319a632140898cac82371b5436d855f06560cfc0998ab10dae2fbc36c8bed0ae215b429585350a622f9c5e48bdb06f2127c209845109d20f2c5e880a90c06334c08d8c849717259c00640ad8dae1b5436d8bef0db22fb4301860517a202b45a14773907e1dca082d1a702092db62b885670e762c945b5c03507e52da62448bda96b71f6c3954b518a1a155a5a0c01500192c9616d8106960f1b6c36a8429083e2f2249bc60523dd1c5649b87151a260e4c68f49f38df204ec39580d293b71b6c36a89db0b3e27ca4edc6db0daa276c5cf4acd8aae025437b87d6954b15c419f833d00ea02823eac727103a1f5237bc6f70e31243641f8740901f20a440746e98dd20012132c58b0c450936090824d159a2c1c49b856d0ae20e945528acd0db21b5c19e8339121a071c132858b0c56188c23f85ed164924de38a8397126d2c962af856d093a1b545528b971a7e35842438d7e960f0934566856d0ae20e940908c0b1a26347c1c98aa51a452b362b68571074a1b6c36c86d70b0e17042dc87a90b02438a552c6db0dae1b545d185d1173d093612685871549053636d86d70daa05345668bee95c302cc0064ad7867a0ccc0f5814d152d2a9636c86d716b528ee05289bc849b02a4090833d06720ccc195917b049924362b8856d075a1b6c36c86d5121a35b45f68b9f13e7169457f49e98b1605aa4bad0f3038d09362b8856d075a0d3436c86d70abe0cf419c824d038e0714132858b0b3218ac311838508fe17b4250424d8ae215b41d686d90dae1b543b6890d0ba22fc45d189f5160a167c126490d8ae215b41d686d90daa35b46918c21072e276c5d040a982421b542b8856d067a0ce451d8b0715c20eb4054890d003207143b685d11ada348c6108d0903460e5c56b490d947602a45708b0702420cf419c8975121a09940e3497580162b8451d80a912ea2c1c09086d90dae15c42b6855f067e0cf419c832b0c5611fc48681c7038a061c0c1858b002a16148e08123093e04cc2f683cf154a35fc4dccd2f07b2356a486c5710ada0eb436a876d121a17444dc8d6d13b7168456b49758ae215b41d6897513b502a636c86d70152029c31549db8ae215b41d686db0db21b544f889f3137227a24bac6d90daa15c42b6833f067a0ce400b8019014607148b289750eda276c4f989e90b42008460f4ae19476161c2f98ae0954b1b6c36a8b41154a2f6c05f8b2496831b6c36c86d50c66030c5f68b258ba2329a583c6d70daa15c42b6855f067e0cf419c832b160e005c00c80a3026645944df8ab313ea2c443fe919f06ea2f345f080670182315a588c6d70daa1b645f886db17de15c42b683ad1746167c00f8c1e960f1b5c36a86d917e21b6c5f785710ada0e943fe89b917452b8636c86d70c4602c43104acd8baa2c5a54bc6d70daa1b6c5f78571067e0cf419980a503d626fc58b80430baa313251dc00704be27b405a4a2384f208ea0a6c6db0daa05324f6c33d06720ccc195917a9373167c38a8d1f126f0e4469d490d8db61b642b68571074a170436a8ba113e62c0c01187148edb1b6c36c85c10daa2fb44f88aff173e1694126c023183d05362e885d71629048636d86d90daa24dc1268acd029a2d640908587001a479c2b8856d067a0ce43b6805b0ffa46140de47fd8b0e1b6c36c86d7121a16e40588a228f531b6c36c85710ada0cf419c81bd074a164c2dc41218ffa1b6c36a8bb10dae2edc09085d316222d6451d804d137210c410c813d021200d4566859d0db22ed4365855f067e0cac3d48ba50966180c124866319a62d0440d8821014e1bd437c89ed0e2e1cac0678095022604bc54b4a3b829a093436a86db17621b5c5db8937001a2d6401a86d9176a1b2c2b8833f067a28ec02d81390a1a0b6c083873b0eda1bcc5708783042e028c0398071164a2a5c17f828b06411ea6566859d0db21b545da86d7176e1b2c05480b113da2d0425d82488edb15c419f833d06721ea40de42498c0a0b5412486630eda20d440c47fd8db21b545da856d0672))) (q (q (ReplayFast.packedGroup 6 0x28a126c21908620252124c6d70daa08c64b7800c829b17b42c3858f0b09049e2d58584820304f40338535012a1c4c38c883f0ffe1d0439e812706320402049c0930241047e3ed873e823717b42c240fb8b220eb2059c0b30b0902460488a4514620394507409181222a3406e8b8281670cf4199858b03d502b62cc820281570d3420583d281531684145914d0bc9024607080db155901ee054856700f615c41f9407b8daa1b6c2b8833d067e02a405289bd00f615b419c824d184e024457f801d171501ee36a86db00f6292436b8bef0db22fb43018605160d024636a86db0ae20cf419f80a9014a26f405586d717de1b645f6809116861814054824d18a604846bd83e31a5102ae09080a90db61b5458a814d221101ee05486d70daa1b6c5f786d917da15c419f833d06720ccc19580a522f626f44f8807b024201045fc801d15fe0934629860516860244049c14d1899024619e833322fd01ee2b880a900f6159c1f7407b8db61b5404880ab17a20cf41958333067220cc8bd807b17ce13a44b386d9012615f42c080b30eda02b42dc897481671b6c36a809101ae02ac5e880930db22fb419e832b06660ce4419917b13e20a3425d807b17ce13a436b8bef05b6143409c86cb0ada157c081873b0de620648e6859d0cc61984302862d16861284118811a81571b5436c86db17da0cf41958333067245ec4f8828d097615c419f80a9014a26f436b8bef02721b2c2b68603164a1bcc392881901a6198c00f859d075a2e7a049c6d50db60cf41958333067220cc8bd89f10ae20cfc05480a5137a024403d8be709d2259c2b6855f0156003405680b3003a2bfc4f182490b56127c0498bdb01822ac2059c6d50db615c419e833f015202944de856d17f2047c02091c516b102b636a86db067a0cac199833922f627c42b8833f015202944de856d0abe2e7c3b6801f0492306c24f8b69181d02ae23086d50db60cf41958333067245ec4f88571067e02a405289bd012201ec5f384e912ca02ac5cf801f17f2306c020844d0f761b7c605878f06b902ae36c86d70ae215b42b383ad090202cc2c3862280f7133c03d40938abe0cac19f81330db61b6436a856d13da005c00a89f1093e193c209407b812203ec05486db0daa259c2af833f067a0ccc195915d01e604cc03f807b23aa073a048c0a90db61b542af833f065604bc558809317ce03742958c37015627c436a86d90db62fb414684bb0dae2fbc16d850d027202a43658571067e0cf4081873b0de61c943e980d30aae024451d40ab8daa1b6c195855f067e04bc55880dd015215c42b380ac81271b5436d80a90ae2159c04980ab13e202b60568b6519a502ae36a86db0db22fb404986d717de02ac5e8860319a6097c31540938daa1b6c4b38093154a0032055c6d50db60cac2af8833067e04bc55886d717de1b645f686cb0ada159c25d828d01822f6c22884a109e618b433a80ab0c021202055c2db0a1a1a9c8f5865e81271b5436d832b0abe20cc19f812f1562045c08a80ab17a21b5436c86db17da12cc36b8bef05b6143409c80a90d9615c419f833d06720ccc19580a522f62c944de89f10de60a3439287830fa6034c19080930aad02ae36a86db0656157c19f812f156202a42b8856d0ace02ac4f880c117b611442408b6587e60932552c6d50db60cac2af8833067e04bc55881130152259c19e833906662e5c5b28121079e2a944de8041186200548bd8bf9037a2db44f84b978ada0ce48b2800701f6459a5b2c0a916c92e2e8b289f096db007457f4b258daa1b6c2b8833d067e02a40528b25137920ce36a86db0ae20cf419f80a9014a26f441986f3164b1cec36b8bef05b614342b38b2500820fcc5ac4b258272041a419c6d50db604e436c8bed0e4a27b44f884bb051a033a40dc63302451ff609d850d16491ea636c86d50b2e09dc3adc5f90ca11cae3ff875a8caf003c0f381688aa317c43104509903a1c9a215c785064102a600780a90daa1b6c5c5431f867a0cac8d94249800e1b6c36a86d90abe0cfc19e83390656005c00c8133038a06f455885910b122ec42dc8bdb0cae03045e4806718ad047e00386db0daa157c19f832b0cae005c5e48bfd0266019c55840a98daa1b6436d8bed13da27c414684bb006a1b5c5f78339066602a418f82db05aa0b645248b43162a04248d0804d024226f421586f9003e00745cf8aff13c6471c0aa85af00321ea2054c6d50db21b6c5f689ed13e20a3425d80350dae2fbc365833f0152154428685050a1229245e88121021202c402b804f16862c544de8605042209248df8ab1023e198c2ce86f9003e00745cf89e315fd1be609d91188deb1c9c40e8716823f04ec40d88210dea1be438b87850e560254190811f019d092636b86d50db62fbc36c8bed01622d0c30289f10ada005c00a91c510662e7c3fe801f184d02a636a86d90db62fb44f689f1051a12ec36580a9002e0054419859d04921984331862d0c02104c5d242498daa1b6436d8bed13da27c414684bb027600d436b8bef0d9615b42af833f0656206441086f30df21cec3958b25019e2924084812f156203045ed849f088e478c1248b0797a202c45a148338ae215b419e8339038a0eac3b644138db61b542b6855f06720cac252827902372f6c061812281531b5436c86db17da27b44f884bb0276) (ReplayFast.packedGroup 6 0xafc5b949f18db227c455a4ac1935a019453a4ab9890e35aa507c55f0ae2018c20c8d891a86355c50783fb13c1283e55c8d4293e31b645078bd713e12afe1fd8d5686cf0d1c1b3407d990201f42c189ed867e157c19e8333065607fc00a81cf03a6003415f812f0102004c4f64ab5941e2e4c2d08ad293eb054c3a1c57923ae1d0a351c1470d4524de0e9818b047d01f603e8591239a01f42ca8339065609e42c88d0d1b0a35bc65586ab04d6292241ec40b190120c64188d51198920c626b84d319811afe2d18b9a815335946c28d0d0ada157c19c832b04f212840548caa80fb01f436a85810dae1a3416290eb1a1901f66a18d89190201f42c78d0d02921afc241834715661c5638a83688d7f320403e858f12de1aac6b789db1a1a05241a386d90daa194c13389f50a5e1afc0f6817b0eaa1dfc3f48ab08d7f1b5436c86530b1e35bc31685810dae074c11790c31b061a645528aad157e2ad43028abc8d33276c36d86d90d960c0435f883d108620fc3ff88310ed207dc106820912ea2b0457d86970d3224da4fac9db02920d1c4fa86770af21f84414879d0ea20da45eb817895671e7441487e1156335e42e1857893db01240f549e18dae1b545df8bc10cf22ee23c7cd65091232aa054c26b09162d7203ec07d057e27b203ecd430abe159c55984f30152166c2c185710f1e45741e8807d15de0fca3c7cab301520d1c2cd81ed1b0a34340a489ed03921e3c577800700e6278402e83d5199e433487c8d568f1f15c42b383ef0f1d02a66a18ab303a60afc2af856709e6073c6c480a922ba0fd46c289b19aca44fc66740a98ada157c24e8581067e15c419c832b0822361413c812f156208ec04391c7136201348f280a91a1a2b5e1358caa9567160c2c085670abe2b5c22d845f15e227b415f84f50db6166c2c185810db215b419e833906562acc03e8279079e08ec8e285c104b606f2559c5830b020ce4195827915652bc62c081cf0b360ce419582790476471c87a478f8ace157c27a86db0dae35e46ab87fb10661e3a577c583001a0cf419c8011037a43d2576c1990b812b9e36d86d917322f8c2d28af4954b1b6c36c8aa495cb0d1c0a491ca95af157c2b684a48dd715e400286eb0fcd2b466c2848f195502a609186db0db21b5c3658b6316a62c6c5b08b5f14ea287c5a78ac708460c04106813705b617440544abb95622aec6a44ab195722ac2565cb53159318c45de4abb993634da55cc487091e3282507c6db141d2ace570823a92eb1b6c36c86d712e92ac68978d66941f2bb45eb8b9093b71b6436a807b13b6283c2d18ba0952f1b646a18d6f1b0a35945248487152e18c45778bd717252a3636d86d915192ab62d085a316452a965998abb0b4a2c8254bc6d90daa01ec5ef85a115e51e5e3cb8358951b2cbc55c85a116591b861a3836b000a1e7441486e08fcb1f942274a498db61b645248b67169216845a54a498db61b645648acb0b3e2b0a522d0ff02f128ee5af8ac70b422d82518cae515ce167c5684a0f8db21b544ed8b028e7f1b6436a873e93eb1b5c5788bd717291cfe39f89f50c6218bc58d49f58daa1b6439f81230c662cc24f8c59f15dd27b62c083390656259a4dfc7e90af126f605780f092eb2fac57e85a5173925be2b8856d075519f633f867d0125259e13c823e906731441ee8d7890332c2433d8b128ff7333c26c8d888fab05248a1478f97562ea42e98b0c8e1f044c037800521d21c3a3c1c1390512034a309c6130c3a16123b6c22501411d0629e86c88e7f2c7459a8b2e8753111411680a2874f0e9c2b583a88e7b0bbc358473b887614442ba47278da6178a392c6d70536185c337471b8bf2117a354c2db0d511c5e2ac855d07dd02b619a83250159142e25780c1019d041e09e80410a16041a124c1390d9e2d42073c005226e039a118c5f106a211fc22e40d5851a12ec2ab87d5019d024e36a86d70ae20cf419f871b014a26fc09e86d917e215b419c80d513ea0a3425d8093103a1c9c1188ba3003e034a118c6d50dae0cfc19c856d01aa27d4049881d0e4e15c419e871b014a26fc36c8bf109760a3409e8231160a007406942318daa1b5c2b8871b0ada0e94118801712de43cc00b8571067a0cfc052855f06720ccc19581bd03fe020409782bf03d6072a049c6d50dae15c419e833f0e3602944df8b110b3a01ec2188219027a08c403186cb0ada159c38b87fb012e47c400f801d17462c141f983a5176e024c00b8ad702ae092238dc6d70daa25bc007800d001e08c436b86d50db61b642b8856d067a0ce400b8015074a2e8c38a85c1037a16240f3825b02d91c662fa868c81271b5436b8bb7162e010c0494713a26605e2379c1ff03a5104e2ca84128dbf003c05d45e58bfe161229ac28b0359104e2fb90d6846308c420980130ae21b5c36a856707e62a5c5db441388261b5c36a896f121508c636b86d50462104e36b86d508262e8c19f85710ada157c19e83390656028c4df85350032035409989f51566007c5fe806504062cda29ac5350daa1b5c2b8833d067e028c4df84130db61b642af832b0b8210648d985e48a6b1b5436b84130e2a2e8a209c4130a69179636b86d5179a2cdc0348c808a6b1b5c36a8bcd063226fc19f855f065604cc5598067190111363ed871a882715c42af837108310c6619f8571067a)) (q (ReplayFast.packedGroup 6 0x1ccc2be816f06720cac13c823b12de05cc6b7855f0ada129456889f08d571ccc2be86d90daa01f4388865104ce1afc69981490d560afc88046ab8cea05bc4b786ab1add1c46399857d02de1c443f446bf8b8e355a355c5670abe13d436c8d570ff61aac5308ae70b421afa3f4c16f0e6615f42bf85670cea157c27a856d094a117c2af85670cea13d441880a88f3743ac38cc2c50dae1b5438c47338e6601f436c86d50ada157c2fc864f093e1e3e1a885848eab05243ce875106d2168c0bc47338b7e0d4403e85e48e230ce419587328b7f05bc19c832b04f216fa2f1c5c31af116fe0b786ab0ada157c24e857107562a5a0b8c07d0db21b542b6855f02e116ae19c832b0afa259a1b7c0b101ed0a1e3e78710849301f436d86d90ae215b419e8339037a07c61d285be83df0e3c3cd90d906a9061e247836a82e70cf419c815d037d05c62fc90c882b729d403389ac80fb05c42c18581067a0ce403e8593030e0614006823b02b6071a03ec171067a0ce403e8591038901f62af857100fa018c20c832b067a080c2c1833f066644440e781d3057e46fc0f78173156e0f3c89e91a103e2439c03e806306560cf410181cf0b06157c2b8841902e62adc1e7817106720dec0df41f180fa018c195833d040634340a48171033205dc3aa877f0fd21b5c36a862d0b3616742d581f100ce26a442d89a71b1219dc2bc41f18db207c436d86d70daa1b2c4c18a6b14ca29a452f89f90862086429984b70492178c3fc87d683e3299c03389a482e707c4873833d02e605c20f8c1ef00fa018c195833d04060dba0f7c33f00fa018c195833d0406074c15f91bf039e157c2b8841902e2160c2bd86db0db21b5c36a833906661e3c55b8d0d00d201b41e781f103de2fd46a1913d23420fdc4cb8977132626644ca82db050e439c0df90e502aa360c3028984850f18b4318859b130e1674117914f050e26123c7c33d02e20ce43c78d850b1e07123c7c32b067218b413c807d00c60cac19e8203039e160c2af8571083244442b381d3057e18b43c784f5079e44f419f91bf0ada129440d86d90daa2b045648bc08f1f1e3c2c185810ada157c49ac4a508bd206e36c86d510362f2c091481b8c5e18d45ab436f8abe15c403e806308320ce4195862d04f224d20b8c1710b2e36140b885931ade05c440d85990abe165c2b689db06de062c5248635094a27c21b7c33f00fa018c2c1878f02e216642af857108320dbc55b899f237e0f3c36d81cf154a44f4034806d1326262c2d1897e903716642c9896e82e301f4031833d0656080c0b847e394f2019c4d74733857e259a1b9c65d0c710dbe36d8a3106de16942d08b8c86df1b6c36c8bc70b462e3a0b8c36f02e216546c2417182e20dbc873896f134505c6686836f21ce1e3c0e982bf00fa47240a482a30b0605c42cd8d431b12333c3268347005e32ac38d8113099e03a439988110fc62ac20b8c33f00fa018c0e982bf237e1b6c36c86d50b36333c6b78653090632ac0898373149205c452b8a550b3e293a1b9cd43068e1e3c8e48d8902920e24559836886df0dbc40d83730c5a0ce4195827886e7164439f837313472a946b7499f89d20f4a49acb190db21b5459586311651206e1b7862d06720cac13c862d0ada157c252873e86df34340e982bf0db21b6c1b785c10b22157c31681cf0ada05242528d43068e01f4031878f22220e242af8571083207542c185810ace0ce4195845f08b613d423083cf07aa349c1bd8cf523c20904511437b8ae2159c1bbc1e707e50dbe6868a8d0c5a0ce41958279039e1e3c19f807d00c6074c15f91bf1ade0dbc88885830b021b642b3855f06f6117c1bb84f5079e44f44dd862f10350dee1b98ad714910dde19f807d00c6074c15f91bf0f1e44442c185810ace157c22f89a3079e13d21b7c07d00c6160c36c836f06f60ddc4ed800d0c5e24d44cf81a318492a36316859a93c31b5c36a84e70d15204e3fa881282a7051c0a9482d8fea20b24ddc99f02e229e403289ae933f295c032899e926b0cfc2b8833d009202823c7c78f126a16546c291171ac924d63c78599067a164419c81c50f1e16542b6855f094224d403e80630f1e1664195833d040616446b78a8d00da1e3c6b2807d00c61664195833d0406074c19f85670abe444415f8d8909e646fc66784d7154124d603e80630f1e1664195833d0406074c0e785950b22160c2c0857b0ada157c4dd91dd09421b6436b8d851a1a35bc6c18d790cba2f7434b89351b1126ee3c785950b2215b42af837709421b6c36c8ae317762ef42d08d6e86ef16441b7837713c1268e03e8063039e268c89e8937153201944dd4aad95962f024f0c9f11add24de034806d131d1e3e3c78581126e44442af878f0b2e15c403e80630832159c15f84f322ba2adc2af856709e615b424e86d90daa2784556883117862f1455cc62f1b0927864f08d88954b1b645524a318db61b645184a3b8db61b6451d4aad9a9a2ae46c64a618db22bba4d1c063067e15c419e8b2714c2019c05189a28f1f157c2b6849f00fa157c2b880630832159c888832b067a080c0e982bf09e64574556878f1a852ade55f8d42955b0cfc03191bf199e4334655811315412a965528aad157a167c55b4aef95ce2bdc2cf8ad4956b0afc11f49e18dae1b542b3855f17822efc4f0867b09e6) (ReplayFast.packedGroup 6 0x264e8ec8834931713043374987899e113a4c2c38f06d118de31c86370d9a0bf440286bc93070e4c1b4497f872e375a4b7c57f12151fd63fa857892cf449c2254937887e028a131c26302d924d61a6890a907f0c3c099483587b20d62414c48709163caa3fdc7fb0705209e0d2814e903b099c0cb481b87120d62408c08d0dca1c240234809901e18e2402c7d910891ffe08480608ff70fd41e242c38bfa0b0c11e47f58f86112a3f9c44b0fdb442c1ae47eb8bde451a3f4c4d5089d1f9e1fd836a8de30d2c37847e1828e27d2080c425020102ce03e80b281ab04ec06a47dd852246ba3edc13922a51e0e25a87828a1704ec28546a98d9e1aa23e7c29722e91ee636c8c3a86bb0d141ae46638da2198a330c6d10cc1040e09c81028d771b3435d46bd8d9a1af235cc6cd0d710d5e1a2835686b70d141ad4359868a0d6232fc6d10cbd1a9636786a4829f051c0a74365868e0d921b4c34706d105460a38150813304f404c4095827a0252069c13b01a5033e09d80ce81a304ec06846a78d9e1a9a1e2c34907890f1e1a483c687870d241e143c986920f222f0c6d30bc11eae3ed87b88eff1f6c3d540058efe001239cc77f0e711c8e3bf87228e0b1dfc38247378f9e1cda390c7cf0e411c0e3e787028ed31ffc3b447618ffe1d823d3c81d0f4d1dde40e87768efb20d43be47d78fea202239ac7f50e691f4e40887f28e13204438447a990521fb2380c8290e011e8641388048f3b209c3f545798fce15e22abc7dd0aad1e263eb85568f0f1f4c2ab43218f120c82377c78706410016377800488970d2c225444f8696113a092c1370249025e09e809682f305240bc4175829205d20bbc14902ed0dae1a3836a825304dc09447418daa1d0239ec6d70e791db60a2876c8e370d4438d424d827a09323cbc297238d1e3600891488f171b5c8b94785802645ba052c1450149027e0a2809e8147051405140a1828a0282087c141021d0f3e1a783ce826704fc099412f827e04ba2f4c6db0bd1116e1a8845a88b30d4422c445786a2115a3c0c6d3217d0e161a6838487030d341c04383869a0e0a22ec35108b9117e1a8845e879b0d3c1e643d1869e0f42359c6d70d6519ce36c86728d931b5436446718db219c2337c6d90cdd19b636c866c825b04fc0964131827e04c2363c6d50d8d1b1636a86c48d871b5436146c18daa1b02358c6d70d611abe36b86ae8d5b1b5c35643a9828a0ea23b1c2eb234106ae0d5875986421e143aac81d0eb11c4e190855723521e2a387c10901ed1afe3c0832088370c843c6878a882b052487e433f8836157420a4249805e1c3a054c0a90f5209220f8c03303070f6487640a9921e02a20b9c031224502a66a180a90abe15c43aa841904920d440b9807d0db61b642b685670d7e0f3c1f9833f001e00340c181f0867f05cc05483510ace15c435f855f0eaa10641e783f306560cfc4cf813104921b6c36c856d001e003418c83a5094a17040bf87128d7f02a42ff875506a20cfc2b685670abe0cac35f823d094a04cc22d80b108be03c427a4755849202a41a889ec8e3b16240f547139b0a320456883a3126e1cfa0b8c34702e118962f885848b5720fc3b1424981520d440b9807d0bfe16142c482488153243c0548d4282e3052438940a982e202a21e9c00f07e502a60b980a90fbe157c2b885ab08320cfc2b3833d06660cac312834f079e0f4c27982bf03a207ac02b813301e118962b3855f09de15b424e8d85141e3202054c5ab06560cf4101855f0ae210642b380a9069e0f4c31281d28b570cfc2b8833d0eaa0d3c2d581ff002a1bcc0e7871d001a020402480a48b571d541a7855f02e601f436d86d90ace0ce4195879707a613cc15f81d10b5609e42dd91c7046d1e5e1fa817300fa34346c48d8513620afc0e985ab03da44b23aac5710abe104405486f306aa1c7619f855f06561c72054c5670abe13bc6c48d651aae134c054417382e6350a3a8c2a30e6707540e8471d857e04ba38ac35100fa0cfc2b8833d067207fc00a8193010a00340e3801101490d560ff8015011105ce1aa81730f523432388c2bf03a50d561aa81ee8747206c36c86d515590d561d187110ada157c252807d06a217fc2c2845b15a225bc2308d6f02e634341a385710abe27c438a8419079e0f54693838f06aa47dc1b44715867a0ce40ff81cf02b2071a388c3a30bfe19d42b6855f0d7e08fc2528ad11ade05cc68681d312de05f44f846bf8bfe0d442b685670abe0afc27a89348d3307ac02a800c8bc707fc00a8196874715b42af849d068e1b6c36b85711ade361455d86990cba360c8e88cf5028e178c6bc83a31a4e15e41c787e7172a2e443e785d10f2d1aae1a785848d3319d436c86d70daa159c2af8bdd17be19ec33c8b7b17aa189615f84f28b7f07fc00a8585046a065a0b9c5bf02e61e6c6c445bf82e616fc8e48d8883df243c6c4417382e6350a0bdc203039d05ce1a387330afa01f436c86d502e619443278267090605ec0e981ed218a1d4c3e787a10e2905ee6b786d90e6615f403e86d502e6194411782bf0ada193c2af849f0906099c31683470d56052436b8cab199e25bc2f181ef08a218946c185790fc220a43ce871d0ea21d541b580cb02f605e403d85330226066434c41ef868e15fc2be915d07a211741fa83d508c20dac0f78d2682e7)))) (q (q (ReplayFast.packedGroup 6 0x17a40ac815015235e42b88567067a003c0098c5107e633d461280a503b60f3c4d0840b011a320240ac0a9039e2cd42bf800c8fcb014c6b2475b87aa07441e882a3099e1a0a397c1ed039d1c36007810901791b2e089802f01d246640654699857e03e21e9c48b0fc902ce877815280a70f4c365870d01660f4c34c84cf00a60dec1fa89e11af232ac6c48ccf0b8600bc385811303da03a40e7872f0e6e07540f390ef105e33d434186971b06161c6b787319642053a386c0b300a60dec1e983f50afa0a8c0e881d303aa079c6558ccf19ea00bc089823d0482054c0f6806f050e1d2a385c02f226102ce38583d30d32133c029837b07ea27842bf857d1af232ac6c48ccf0b8600bc089875b054603a439887370e1a20bc037868303da1a5c0e780b31b051d6e2be833d066607440f5816304791c2e1e986cb907a02a234cc05307a10dee27483d080a70f4c2be807d0db21b542b6855f07aa0f2c1bd845f08ba120c2308053081632ac2528d270ca2099c34c811106ba265c3c846998ae2159c1f9810901e5014e2b885670afa0f4c1e583f308be15fc2af832b026603cc029800d06f202a21bdc0a907a60f2c1ea83f50afa102c6558ccf1902044c017837b039e07b422e806f08c21c2c69390d906b90dee1e983cb0afe15f419e833306f607ac22f805506f200321e9c4470afe157c19e833906660cac4cf812f0d3202a420983cf07a607241bd81eb00a201546558ccf0aa2021c0068c810032044c13c81bd163634341358a4a87a702a42bf85710ace073c59a83d300191a7e0f581d08d3302a40e881d3079e0dec59a857f067a0ccc0e88699079d19f623f845a8c730fcc1e845519b0a104c6b244b78db61b5c5c385d317110d8e3178362820b0414524445380320e121ebc07d0db21b543ad407b80f607ba1e2c5fb0b0903ae03e80ea823717d425041058c8a1612075c34d0b0901ee36d86d90dae1b2c2b885670abe19d408d807b1af2170c075867b0cf21a7434f8697078a0f5c25b83e9125a2ea44958b7109de13d42bc80ed01de035c3d88a39152a14dc22981050aa23562082c13916920f0c01684210209114e36d85710ace0fa4496892b095a43642af8ba909de01ec03e86d90daa11842298b510c9e2e9c317835d1a5d0f5e36d86d90ae2159c1f48bac878b349c6bc839707b2305a075cd790b86046c03d86750db61b6436b86cb0ace157c4b08beb12be12dc1e284ef17ca19f42948831095a2e1406b87f10bb2176c21384fd07ae18b440a8a4701d618e4557481582720b5c02281048c731b2c09b83030df90f5e36d86d70abe01ec36c8beb0ada26e431784a117b10f1636b86d90db6046c5f5896312be25846bc85c300fa2d8c2c285f1095a1fc42ec89b90cba35641ec8d28872b120c227411b9aae0e242d1859f072a35e434b85d10152171c1a4807d023636141eb83c51a1a05244df913515ae05e21e2c3490032065c1c2838304ce120c1fa8639102a204c3d890f100020f121ebc0a900fa15c42af81ed166a0e0c20b8abd03fe343208dc0a9069a01f408d8d82872b355c2cf86d90dae15c42b38b5d072a17541eb442d89a635921cac59f1aae2d841ca8b631afd0e562cf8d5716ba084c36c86d70daa2fc421685710ace1adc2f08801072a0f5e1f48bb2872b2fcc3658d23072a0f5c3ec4b5d96ba35e25b1c41301512d8633a86d90dae159c2af8d6109de134c5f44b5d8db21b5c4b485c706922d744fcc9f90bb92d761ec8d2696b3003c8b84b01834205da4bac3890db21b5c4ba85a30b3e2c023a1c743029d1c6605484130ace157c277871909e12d462b3855f08a213ba5a7c46b165d2d2e89c817696930d2486f4b4384ce090411d4b37828e2cba4c3c98722b927862fd89e0966b0cf419580170032080a599c82d0d092cc601786ec889311ac2244b2fa3b20d6a0b0c16104792cb68f48786964f134c22746458c8a2c9a408c02910212cae00c81bc96530fd41e14b278ada157c2ff84a0964b1d1486381788f5345043d485a88e0b1c143d149f393e60c82591c68b1b112c860d28c24963b47dc1b34b1b99ea30940cf8d0c96330a543384b1780fe04ca58ac50f09e92c4e11085e89623131425e837e961b319c6348574960f17ec275845c960b087c052481d83da2072581cca519460d0257fc6a723d246d257ec3d906ba0f1c57dc461099e117257bc26b02f12bd62418af388c2116a578c26721892bbe1a8800c95cf0b9410d834094d30d245344ad18d261a342898a60959733146618340959311ac3084abf8cba183255ec3490fa9089e11385e89563164c5584abb872237724d3c48b134d2ade2438368956710dc1c14ab18366064a35ed19d0d792ab61cb8834954b1ebc1e34a9784ba08ea546c43f0ed929ee2258a798712120c1c24a758b220e0a535c3d906b929a637289ed0f5e1e22533c6910d1a0c443a04a658d261a2c17186b294c30ba43594a5f852a19ba52bc35923be053a52ac1ed218928c61358f309447068c0bc47fb88fa11723c4c3890ff50e7e1cf86e30f11283e34886b306461b224fcc7f1095927d687789a293e317ec22f49eda23a0d624edc3fb22760daa4ddc43d0bd126c621b85e8935f44ec1b449a98bde161c2c249a784d6032a4d2d0db06b1268e0cf814e933309ac8624997a32e032a4caca7b06d1) (q (ReplayFast.packedGroup 6 0xe0a398c54502591c5625e86e78a820ce236dc5fd047903be184853f01de04ba36cc5c709b20f2236bc3490dcd1b5612e82388c8b029410f81ce8c67190452f45e58ba61792312c4c10ce115562a785530aaa19ec17b8afe8bd70a7c3dc45e5842617822ecc2ed0d6116be11680a4824f16bc093457589ce0f422b8c1cf060e07422b6c5110a2e11722b3c06100b6157e11280a28aa3158c086847d017a02dc14c916480a7014c57343d780a61cea1a0c0530bd50cf602987ce85c3014c170433980a615d2195c053068101ee243836480a701ec889805281530f5403ec3f5079d014e03d8053067a0cac03e80a90406073c2b385ff0abe1c4427983d107ae074c2b6876304660ce48b280b48153014c2ff807b01520d3c2b3855f0816005c8ae83cf09e6003415f83d703a110b615181d28667176c2ec81d50eb501f6054801900f6014c1a7807d0ae215b419e8333001a003c21681d103d61f7c0ab83ad032a19141c2442d8152006403d8053069e00342ff800f0ae2159c2af82bf09e618e2209c71915550fbe06e8a2e87af15c42b383a380aa0fca1bac01100c10dc6308910d0f86202a0f7c53706061f4203dc07b03dd0c7e23587f2824304841ae4319940a02fc4e3415d89d603ca0adc9f714ba038452c4105876e1baa075c2c503a1014e054805301d501ee693807b1aae35e436c86db00fa014c2dc81050712171c1a48cf5106a04860a391d8820b35e403d80530db601f436c85b90712355c3ef85c70692349c68681491325024e0a48a4480f735e405481050826014c1a6807d02b601ec3128d8a80f7024c0ad81051ade014c03d8d570b8e0d2436c86d70ae2159c6c185f10c420fa4693846107b20d5c09087930e5a19e43d7857900020f1a049c15b015204142098d6f00a601ec6ab85c70db61b6436b855f06720cac049815d12be24844b4862f0c6216844a7890911960db413c8715128605f4640813311f201b445a415d81520d346ab805300fa05741ec86251a5105766ab83490af21cb4029807b06b2349a0adc697015204146b784471aae171c33a83490db21b5c2b3855f0aa219744b490f10fae2afc305824108c217fc0ae823c8247004c0b54105820a048c49a80a88247159c33a855f09de048c2b8856707de355c41985c712522d240168c50824710b46ab41058152041400c8d0c820b014c03e86db0db204142dd85b90152005c1b8837506320c7c36a8d8506720cac0b786d504f2157c09983a30e7e32ac640826b02462b02082c0a902de355c2b8856d0abe0cf419c832b002e459409980a3038a04141c4837106ea1b5413c815b07ae315c5fe8c89034609ac5258ac70182274a1ebc339065605bc36a827907ae28ec2f281a3185609ac60045e594a22b8c033899c87af0ce4195816f04f215b48b283490db20f5c2f28ca7180232c42e281a30c661cc22f2c26b018a030c61581a313950f5e36d86d902462d5456285a116ad048e09186d915721f8a0adc339065605bc36a82790abe04cc36c833d066631d45818d73074609ac091815b0c5e1f8a082c0170292355c1a485e508261b54241810518ea357c3cd80311aea134c8e7410582de179436a833d06720714005805300fa041413383d68bcb002c029807d0ada157c3a185e509411d0e00b855f00fa15c420b837e8dab01f436c86d50bf2193a38ccb8101b6290a0afc5f30b09057615f84f508b9014e2bf871900a616bc4f1815d02be00320aec71900a616bc59c405380a6355c0ae858900a61c6403e85710abe02a44968383082e1d0c0e781ed03fe1c6487d8199157a34323a1c15d0b121c64054892d00fa0e0c1fa87430b0e43ec0cc857d0dae1b540ea8d8319ea349c0a783d90e961d1c3d887d307861774267869716451d0e0ae858921f60d2438c819919e2051c3f081d50e851f8638c815d0b1215c402990fb033201f42af80a9125a0e0c20b81cf03da07fc55e8d08896f43bc0a8415d8e320cf419c815d0b16071a0aecd6f0e321f840ae857100a6159c1f481591b0635e469383d90fca20542cf84b6902b1b6436b8bb30ba62c3a3f2c6db0db21b5c5d78bad0c0a2cf23f0cb390e311ea600c81948e63231c3d4471980a615f436b86d50ae2159c6ab8d790e6235bc3f28d850fc2162c1f48d271b060f6440a86970e32362240ac6db0db21b5c5d78adf0b422eca38cc7190d151f963988d6f1af2014c6ab85c506921b6c36c86d70ae2159c69383e907b21f842c58d830cba24bc5d98add175a12b42e985a321b22c3c1ab81630c122cfa3f0c0531aae35e469383d90ae2159c1f487311ade17141a486db0db21b5c67a858d028e12b487790d914d60d6423089750c5609043f081510ba616945d644b7896e2c2a398cd270db61b642e083890b1233d40298d571af20f641ac872d028e17141a4857880a7014c67a8147107a1f944878d891af2170c1a586db0db21cc42c385c11a4e360c1c48b4e8e63014c67a8147102a1f944878d891af2170c0ea834b1ade12b4877873080a720f44878d891af21f94029856d0ace162c2c48481106120f6054881502b220f4496c33d06722caa41ec81502b20ccc19e896f03d520c636d86d90dae349c6c18d6f08d61a5c5e78bd30b422baa40ac0530ace157c6bc80a903a2349c487881507aa0f8c1e783d118a2102c279831901da) (ReplayFast.packedGroup 6 0x5140a0803d136a00dc5194b69805630fc6228c4b0ade0cdc09f81410ae60cec5fb81c50756068c1c98a1301b2293a5b3c02b189d2d960a2813f16c7005c205808296bb26b401b8a1e8eb7358c3ad8b5d005e31f25aec74f165b13a4666475b8e9e05140a0878d027e2cb402f81ed03fe07545ae84e716aa0f541e58083002e2d845b18cff181a1d6c6724b6383aa308c68583910002000c59e8cef19f6170c8ed4b619812338c3ad8cfc96bb05140a0803516ba2cac02d4b5d828a050468d878d19d22cb40ff8d0300be075409f83d50796020c00b8c191a6a2d5e1c88b3d833e295a59accbd0722300a02fc145027e050402c805f000e0f2c041474f8e9e2cf4636802f16692d560a2814113352cf63a7803118f9266e007805a8e9f2d3c2b08145027e05042b9874f0822020c003805b167a00b40198b508e9f2d3c0a2813f002e0204285874f005a00cc4cd8b518ee230d24cdc337028a04fc0a0833b02861e3402f81d5039203c460181bd197632e465a8ccb033e0f644cd89d7003e295a5a7c5730ad20fa259fcbff033e32423a7c74f167b311c0158b358ee232fa3a7c14502821e346738d0103da304c0cf81770e9e43bc59a81c90f9d2cd60a281410f1a07440ea8b348c4719943114b398d2e27e259acd011826268c6734b2d828a04fc0a08081010e001c1e5805a9657003c6274509819e14242154b2385b61a9a590c1d502a52c6e2f9823a958700745fb49ab88c202e24bdc14502862b0c4ef801d135500f60a28141007600f44bd4b0f872e0e3c60642af8bfa0abc3464b0b852e0a3c0ca47ef872e19741ad87ef0b51098e0f28262931f135c22746f5931e02fc4b944a787f61b82068c21908621c9a04bc28d0976034437a80968947129c2ad84a29607019417f812895ff0a4410e817d03892bae146865e95cf152c0994ae38bfe2b8c8b0823e95c717fc187884f026214fc22f4ae189ae443212cc197032a08ec11f8307043a0a5c12c832a95bf0d3c4854add898a12f41c24ad78b32006427b84f50a76125c1c34ac78ab2159420b4ac587a2100c20485670a2a13ca560c44b157f442c1ad47ef8e5a1fba125d18d04952af620583ce8883110455991b69573086c1954aaf8b2e45e254ac4890895297629d841894b304240784a51887a2c4a525c195061a0a3c0294a4983ce0742523c6ad0d66156428986c90d2529161d6838494770c5c2a5813091d7118405d48918a261ac2432c3110d8d216621d918307e5214e42c889f1122214a42cc8eb10b201b443248eb80ca22444754a39821e02e24fac1d103a607940f089e383fa0caa436c1e710d927862c4858f22f126864d086c690db073c0e8857110d9235628e88d493a70e3c1ac49cb88d60f824e3c67b0cfe255a4dcc53d0d121b124d0c3150616074a4cbc30d22f9264e34985ef0d6523562ec88d50d6125d61e7915d07060e1c431c53910c522460348067112125862b8820290db00440f3865710da25840b6496b965a1a9a4b1c00703a2073c0b4816d12be0b744b1496185ba25824b4c1d1039e258e1838961843a0caa4afc16d052e05a24a7c39706b121b60f380110cae0a5c0b6485790ae21c42e9886c8e77006439d494d8d2e250e471888d007e21c249fc01302c924d600c8386925707940e848d585c607421f8c8d5127e174c4a143ed87e215941f648df91be24ac46985d31261237e46f85d50ba2238a46fc8df0bae257a496c6510cb21304339492187220d62483c907129a18d44b547e3898645920c2c185039e0b7c3f182250655243e2c989a89213139c4f842df83a60b7c0e748cb8a8e1b1a463c2b10217042c078488b828e052400e82890eb31d640d3487f888a08b42f44863897e0f5a430d15f089d0ace15981d090a3166400c885090bf073c182885d85222052428c1930522074c18288319062074a427c30f109b1514099484b8312074a424c53f026520f61848132906707f40e54831839e205611182df06551fce148832a8fcb222c01f88de8fc745f40c747d183c2073a384c0150fc5040e19b8145027e0cc419d8329028e0524081870919be1d1c003800f0a1630e462e87e510a61dc465a811319211dc609f8141057e03c2384c1030bbb05040a18013016d142e0a2813f0fc5040e230856f066e05140a083310ae615a419d83290286051c2bb810307d6338c61c800f00b602d402c83d504be07541ae848119ee1e2c67783e90f2617fc3e985dd0d2e33ec273811f85821a42081c11f02060fae00981410286459a1f0c7b906b9047e01a8145028215cc2b4834f1092212c1f580411099040e3f987d1028e338c0ea84610e121f942b08145027e05042b48143028e218c4298851109e0f6c1f08ce707a22b8442e82d3050a09143b88b5b023e142c081886901ae036c228885f058213ca3f9c14719c6052466f856f028a15cc00a801918ba33941d28c05072202344304709828e338c0a48cdf00020f541ae87930e12011c3f2801518ba023460247e5828e052466f8145027e30140468c5d0fc707fc04047d1806a1f443f0c5690ae60fca3e8c14502821f444698857008221fa3e8c1450fa201143efc03f10c51f460a281411106010c42847cf801e01623dcd10b22191e6e24491288eb7067c0bb89f50e9d1d1e0a08143016d1d0e2ff845a8e7f44ec3f7473b8b32))) (q (q (ReplayFast.packedGroup 6 0x12ce31683630d9e05040a2897d0ade04fc09a85730ad20cec8db8a3f0432106c42388230d72197c25980910c0228f424085f9047e192c38d4505859e1b3c34a813f0282281c17a814512fa104c1b1856f066e04d42b9833b0c761a3c0488819236e19c43398a3f0c5a180410c86b91082211c8f4841b0d4e0a142828a1b0c3628f240cc363028205144be8c2d003e007451b85b7142918ee34a856f0ac20cdc194863b0d8a19bc2f786908c771a5409f8141140e104c1b1863b0c7e288405f869119650d8e2b083290cea1b1c1b14805828a04fc4c48219150d200e09f81411512037451643ef827e05041f7467f827e05040a189c301ba273233bc0db0a1a2aaa209c13f0282050c4e880db13910d8e2b483310cea1ac40a2813f028215cc0488413157e26cc1b18211043220641138b7c86c705045148569066219d43588b810a1a0b6c09f8a850a6e0c0c0a189e5028a26cc36681350ae60cec33f83210836211c41191550c5a200c5be91b70b3a0d8c5bf85b116de10bc25c871286c705045148569066219d43588b810a1a19dc09f8a850a6e050c4f281451366244c3668103026a18bc25d8b790fb2198c21784250d2e2dbc1b18b7506da34f2401c1350836200c0a189e5028a26cc2b7833708620344389859d097619c45bf467f827e2a1429b8303028627940a289b30d9a15bc19b813505120a041468285159e2d145bf8b3b0b662df4218867f0ce22754316864116ee45545bc84a9100919fe2ce85b70e4e2dbc40084b90fb116ce2b9833b0b6646da209c13f028219fc33d8412957f04fc0a0867907df0fbc5454aa38d1a17f411f86db06222916147827890bb21743d18366946b0c5410185970d9128ce10d81ea855b0ab411e4a1f855607424cac7f31489180e1a3838f132912ce25986030cbd27be28a810e93d3151409749d58536186c33949ad844a02924cfc02f000921760a480048fe70e1421a83868b9b173430847bf931e135c3df47e187a21f3e219915c87931ecc1e44791857e004c12d8237047a15f438881d102d6086c18681e50fe51d6e15f81d08e9f152c3624715869e267a24ec20103f60caa1d5c23d051e08fa07dc55b0aba0e1c07d838086330c140b6885d13d1048621985fb0ada17ec4f8871508b900f61a28120806f0d2c88340038e9e133c3ad8003079600dc18c83ab07ea00f218cc3f5028a050489484890632016c619431986be15bc2b98c97074a2ffc1c88318807b44a4244835f0ade15cc1d28bff072200f21d5c003006e0fd43ad84cf0f36325a06cc145027e1c2202fc27714cd00de01b800307962af45aa87e0806f000c1e58b55188a00ac4d640038006051409f8083002a021c0f68b65079e0f543ad8141093a1f3c01b878d00be07545b08b0f06b21e4486783690912325459f89d4806f1f3c24e856f0eb6111c0018b650ac2051409f8083093e0cec06c8337002a07142b983ab16d21dc46018c8d0726122401b47cf893a000c0a2813f010600545b283cf07aa036467f87cf16d226b63b88cbc8f9f2d94606814502821e3402f8d1119ca07545878b3c806f05140a08143136e279c51a8ad3006e2b0a378c25d13d112760018145027e020c06c80151a0a30745b28d39079e0f540a08771198e2da43c6805f1a3a33ac0ea8b5680070f3c1ea80d9000631cc0148c4b1a3a1bc424e835c885b07b421646f18f2a44143ad84cf221a127623081410286112600780b680071f841e783d50ade15840a281410ae615a43c68003161a3174224849d14ae06945fd449d8ad215cc2b0856f161a0e5c5fd4449828a05040ea87ce800735dc01783cf07aa00040018449095a43646928359072e308a224c5c3199a13b46c34319807a2caa080c46b157e112206cc34f0eb6111c2b785610006133c59686f1063200d424e84a114662d442c985911952122c22787bd219e465c86380d9030e2d4c1358cfe81b315cc19d85e9091627bc0a281411a16266413589a7041a26b450f80d9020127be09f814316be2a8c05f89ee96a30d3c378815f8b0e057a519c587066e0ca413c85f322ed25ce1019158893b1274643802f0ee2335224ecd2d088e15bc2b08337028a04fc2b9832902862d94041849d074a351c614801516ce0e4413c8caf168e2a3c05f89e686331d6c0a2813f099e0c643f0c7e1005200bc5a847e1985e00ac3b88c588de328cc3f083ce86331c245b2808703da2d745b38329066e09e4223856f0ac21274378844f0f7a433c86389731a1e31546578319218925ce0a2814306d22db45ff8021004625ca5b6c145133230fc6038319004226b25aec329066e09e4223856f0ac212740a28141188a351c64c8cff091609ac5ae46f1888e15bc2b0849d16da351c64c8cff09161bc40bb4b6d86520cdc13c814516ce113c3de90cf232e431c0bb8c3f192a301c18c8369135a007c0644b67890e12246574a33965a15bc19b866f079e0f54519814502821e342b78337027e15cc19d8b650e120e940de85e90b812cb61e783d5069e1d6c223856f028215a40a1814d0fc21204519805f00aa02da519ca33190600bc3b88cd0946715a43ad856f0ac215cc26789cb161a00bc3b88cba93ab325c52b8c908633051409f814102860c6237ac389033216f218cc319006e1bd23adc75b16ce1d3c5968d62936b27540608a4e807b) (ReplayFast.packedGroup 6 0x26240a089ff112e040c198856916462a2c35986150c2e2a04536828505a61bdc0834097812e15a419886a1012e0d8c068c68f1b0d025e0a080cf01ba15cc19d80970bd228aa04bc0cf01ba050404b8a19028a25e4295867f0ac20cc42b483290d921b1c06a862d0bea200c25d80fd09fe28bc359860101a22bac3238649102e289c50e890d018a2c0a04bc097019e14ac06e867f0ac20504198856906760ca436486c70c5a17d406a8803097603f427f8a2f0d6618040688aeb0c8e28d43248817144e018c50e890d018a04a207ec0cf0cfe12ec1468145028203744bc84310da614ac09a83310ad21f64410865f0c021acc34840d58282037433f863f143a02fc65440d182822204198856909fe13ec5178a250c261aca04bc1450282033c06e8979110219fc09f831d0606046408a82ff05f6024450c8a1d0d7218fc51588030862025c00e87eb1421033e0688573067606040a180d113ca056c5bf84bb051a06b448a8141145205144d9813f150a0cdc09a83310ad20cec10c843101aa1c6435886b30bde03fc06782d305ae03f459d8b090df2187c00e8acf02aa1e5c8bb81c681ff24540a189e5028a26cc09f8a8502820c0c08c811505fe0bec0488097163e2d14282801d15fe2b3a067c11708620864389832101fe11345ad824d0226033a08bc219022d035610c84bb051a0b6c06a8117823a045c28440d585b61434218821909760a34389811501a9056e0d680d1028627940a08a29028a26cc09f8a8506c615bc19b8135066215a423b815b05120a041428acf168a2cec2d9863f16fa0244218853706361acc33785eb0e3218b45b7850d097207ba18dc14313ca0504514813f150a04d4300861b0c2e2ddc38c8507096a25aa0d6c0d10ae60cec36981818bd22df20adc0d10a6a11dc0ad814313ca05045148145136604fc54283630ade0cdc09a83310ad20cec19091b5085611345ad831b23d21d545b78413159e00743c18b7703021acc33987190b3a16c428686a9035a2df40a584310ba60264584803503d5104e068853508ee056c0a289b306c616cc209843116f914d609f8a8502820c0c17d80910c7e2d1223bc14101a228a409f8a85066215a416982db16761c9438c4413828627940a08a29028a26cc09f8a850ade04d419091b516b647a418d8b6f0bd606045bb8507096a2104389431b96b612e437b41818c02185438c850d0d4d056e0a289b3042a086456785b316f903461b18145027e04d40a084130302036c166899101a215342a9854f096a12bc25c84bb153e2a845488aa902b60bdc048831b08ee106c10a821914a616d455344778ade04fc144828514a629bc30d85ea863715bc19b813f108e20ec35d862d0cde180430a877a85ef1584194863d0d91056e09f814105e20bdc53b863f0121034609f818101b605144c882cd082604d40a080d114a6007410a82890636024435c8aa70da610c423b82f114ee18fc55485a10df20a2410a801d027e0504198833b006a00fc0ad80d303d61ca40a5872b0a6911de144863a8637104c1448145027e036c4c882cd026a1b3417b863a81a304fc0c080db028a26442098363026a050419885690d7a11dc18d8281051a0a1453b8aa914de16cc55384310c7e0244068862d0c822a8429786bb108a1f6433b87258c2e1aca068c13f01b605144c882cd0ade0cdc392867114be19dc555859d0c021a9c41b87f901a118fe2b083290c7e1b2223bc18101b604fc455814108ee0bcc17882f714c629dc04887eb8fd620662b0832910311fae0be8561066e0cc42b4833b06521ac43598505037e1b2432487ea90331b2448986c688ef060406d8145027e26442b9833b08ee08642f48aa68ef71a9c55544778302036c09a86bd059a1afc3bd8818820f041c4f68476903306041668363055116d62b9833b0b6a46da37bc01f01a51af609f86d30da22a9c2d98aa88d4b05040a189aa89671224227418182820cc42b481430966290c35981810c2e185405c463b803a08544f941818ad20cc40a084b314861ac435985ef0c0204fc50382f5028a25f444484130ae60cec520828d097618ec8db8a3f043210c435286bd05960b2450b8a1b0c3e16140c08a15003a1684331881f04ba1bdc0f580350131060619b833b02aa06fc0c081d28d7b05040a2897d043212ec14686d10c02158409a83290836208c40c46a5828212cc521856906621a864c986b08c7705042b483310d621acc2f788890d2614162b08329029a1b22259c13f0282281c17a814512fa104c2b982cf0a0a290414684bb09661a842ce863b0d2a1a3c25d828d0d9e158409a83290836208c35246a18d2a0a3425d84b30d1e1b3c0a0814512fa158409a857306760ca48db8a3f0432106c190882316b61a84352c6bd0cc11a8641d86950d1e0d8c35086a50cba35f4489c5f50d211a860a0833b0ae646dc51f8823028a25f421884bb051a1b3c09f8a07026a1a842ab8841822e033a350c4bb0ac20ca4350881995d61af631686c889671b3c0a0814512fa04fc50383630ac204d42b9833b0652360425986c5012214dc40c859d236e28fc10c86bc903304fc0a08a070a6e1b3c0a2897d026a1ae451f82190862106c38988230d42198a35cc573067617a2259c6cf028205144be81350ae618b4259859d0cc2208c20d863b8422086450b8227147d)) (q (ReplayFast.packedGroup 6 0xce41fa86b88aa3051c4df874d0aa1198677e846b1e1516de788846b1dfd15460cf89a30d1e1f52064c0c91d723bd42e78f08848729ac75b40c981923ae4121811f9e12170c78a84e7023d090e121857d18fa1c92121c24307be123678a84278b863c221efc57d0b6e139c8ae87e12345090e0a3834518fe31ec7888ee721e215e401e87d722761cb42a883d506b612ac1b08575084e0e3c78a8e931e12061c246864707be1a5c3ec82430c1620843304725807a0f541e883cf09b613842018339092607da333c8650ca903260648eb90d7a3bd408283418b8a3c22159c1050a6a122477040c99d263b2c75c87251dfe0d7c78880c91e2605242d8858d1e120d042e18f15023f0acc08f40c98916032208fc57d07a21e2c08f43418afe15f42bd84cf221a1eec86c835d07aa0f3c8d68403001e03d400683790ace193c33383408e4b3a4c77385551dfd1c66287851707a11be60e78571040608844b485c087870f641e146f78db21f143f446d98066001236acec30b9e3b2235eceef0b9e3bf225cce8f0b9e3a421cecee10b9e3b920fbc47908b50326135844b0f7a1eec8cb90c7101e43644d380c9133205e41b9835d06b60bfc25c819f0336109c0fb839d0f4e1d9a35dc4cf07a11ae61f283ce8d5f0dac354c3f5130d1a9e160831c8d47051c1a2844b07721fb2350c19f134605dc347c1d50e5d1a260a385b08243139c2ba812122b9154689d872d0aa104160a38345007a041401b467fa24a112a33bcef70b9e3c2a32fc4d50066437a1dbc3b72219190e15f823c8c0f054430385a88b9f17141ec803c8b97191c2e585cd86ba1e643ca874d0fae17340a945cb8b9e172c0a986430c21191e0a3834521e226fc01e87d70e9a18442eb81528a9f0f64230845d017a133c08490ed00663a621dcc3b50772153a322c5cf0b96054c56486438fae1d2231eceaf1d66052475b83450b8a0f642bc872d06b918ee1c78b2e8c6718cc2e385c31de518ce77d85c51e1d187626985c7006d185677685c31dc9184e7768ee50d2e18444058807101a1cb43e9882b0e9a0d7419985d502a517be2448e90856707a415945eb87ce0ce22e4c21f00b116de273857507ce29922dac0b522d202f22d9c7c515c116c601b803d0b5f133c1ea83d08aab12242a9c44b0f7a1eec86790d90aa30d74054836a8a9f1f04886454d8bfa2a8a0c2c145030914d61a587f48a570d144f644a78062129a178c13d111503f617880fc8633162c18c4529801e1542292c1470dd914361a286a28a1326b4322450790a245b2282c1f90fa1061e1a381868a0300545a641c38bfe117a0e0c1c3066a070227cc00f0ffd13de01986d889a317cc36a44bb8bfe45aa07ac30b01e912d618789e8895f131c4ea44778b3224d218bc3170e9d11d618b8ae688a71664229442f898218ca209c4450b5d0fbe18589b886c714742ec43218bfe08fa18ec5ff04790c6e290873c85b711ac55b848712cd0a16267848308bd07be1cb835a835b06540cb81b1035e278a0c0c4390141056e28c86b0826b0d342cc8584823b0aac24e411989f2156427b4117891e0da2083c5130d5d03fe09d8285236903f6164827d0ddd03d6344853d0d8d03963d0861081c30fd436b40df8bee126c22f40d58bf209dc11f40d18be6097c11e40cf90c20f1a04cc733012f170c59c4091827e050407a8ccd027e0504067809701ca03840a189c10ac20ca404880d50d92191c3248a0513fa030c654409186c60cc42b480910d6603442b483310d662062048c0990282033c04b80e5028a04fc07089770d72282421882190da6050c4e08363026a180406f8a0d09fe0b3c35388390fb212d425784bb14062814505861b05ee27ec04882850aa9037e0a080cf012e039409f80e110fa0cc42b486b10bde037c30f858481bf033c04b80e501c2050409f887d0286184c05c4099819e025c0728141027e038443e81430ac20cc42b483290a4a14a450280910d921b1c32186470b0a1a44359861d0c3e02e204bc145027e15cc19d80971312026421885e9150d026604c80d586c60cc42b486a101a10266067867f0132200c25d828d01fa04fc0a0809713fe037c280889706c6040c2b08135066215cc2b4833b065203543ec8821107217a43648a870c5a197c30086b307de1aa42e486ea81ab033c04c8803027e050404b89ff0a0219fc29284d1150612ec09f88990ac20cc42b483290d921b1c31686470c861a442c286b30c02187457584751501026607e813f012e033c0a080ff01320354292852915060bdc04840fd827e025c44c8141066215cc2b4833b0da61b343678a8701222a2c8db85050d65026609f8097028227fc067867f0ade0cdc25a84af09722a045418a7d05ee024407e8805020e0264338867313aa190430a8a6d14e20fbc16a828505fa1f6a04cc0fd100a04fc54380ff028a26242ce85b7149a007404c844d10021c9a083c13f028a26240a089ff0ae615a401a804107e629fa07ec573067603f207fc13f028a26242b9833b086210bc5438a7d01fb16c48db40d5819e04fc0a0809713fe14040a289890cfe04d42b9833b0fb21e1c2ab883922a21f1c37d80d5150e46dc2d985b1149a29f414486f681ab033c09f8141012e27fc06f85010cfe0d8c19885730ad2035430086b307de1aa42e88a7f16d61ff206ac13f028a) (ReplayFast.packedGroup 6 0x3c29480b714c2042423684f4873b042405b42438afa116c249849708ba136c152811f0282112208fc5eb0672100c1e740a38482047c31e86d50486172c6dc819f02a21d148638179014609ac74840a382f615f4120811f0c7a0e741da849b08b6163400780b10146078c2e481ce8147090408281d50f2e054c3a585d70e5a196c1ae80a322b50ed677c8dbf1e1a0f640cf850c873b047c31e814704820d147668ec91d8629ac3cc87950e9a1f5c0a9861103aa1a5c76780eb0db23a6a08fc17b04820e741da8241028e16341a2854d023e12b22a6d0ef21b2154c0a9815106b6196c0ea8199071217040e782210a990ed676685cb1d910e761a28eaf1d76317475b8149024216c475f85c3095905ee120834502f60ed43528661073a177c0a385c5095a43bc0a8819f0aa90ed60bd8241068a090c31e81470daa172c77e8ef31b72067c1da417b8b6e05ea2aacdb508d636f22a9d0ef0f420544307819f1b7905ee75c858d0482154c1928335052e0a6c2a687990e9a054c0ea817a8aa7003c1728eb9048215f42a9846f0b9a1a8c19581e30eb615541ea850d033e36ea2e6c5690b99177e77b846b1ddd175e3a587490e5a1f5c307872881470ea405183a10b8117362b784810e8d155656283ce8a9b0d741ad83d507121ccc1e7446f8afa0ad411f830d03a511b62be82c115a21534325823e873b3b342358ec486e310242f5410580b224dc03040998192041404c4353853619ca152c2990fc504160828461001e1d1c15243418282051402c42438cee3aea082c243020a15fc007800d0a520d0412886b910960c821a0c57302821faa199c2dd06410b9617382e50fb60cca121c1050482090c1a08ee918d617ba1a0c243028e04141a2834119063c2c6de812107223c641ad85c323b10d060828243028e09041a285cb1b720e441ad872d023e15e2199c32f05ce0b9405180588487163408282411d76317475b81211d7e1a5c2e186111016201c39687d310560d6c1218389066606dc14d85df0b8104162db8104854b0944121c57d0d72074411f81d304ea014a0ecc3cf0a7613ca082c371073a0dc412081d91dfe041477b8f0b1d2a175c53541d99d6a090c75941d784ee06420cdc2e505ba074204cc0c90aaa17347738f111d9602641a08eb9033605241208345095a43bc0a981d5033b0b040e8419b88de11b40a4857d08c21174267845b090609041a28633095a43c44df857921de20b489a913b02a605441b481d5033606741c5836b0c6607440e782a303da43140ec8f1483571a5c34140998afa118422d845d099e120c120834509ce02640d58ee91dda051c77286150d2e12b487890ef105a054c3a88682835715f4230845b0906117426784e70132051c2be846108ba139c22d8539090609041a2858d03563b346418f0b1e32170c25689bf0af243bc89a913b02a60dac0ea83f5079e073c2f581ed1d2a12544cc8f1683571184236846f0356109c2be845d09ce3c520d5c2410afa116c22e84cf0a7213a4273859d0356051c2418345095a43c44df857921de20b489a913b02a605441b5836903aa083c0ce838907160fd41e781d1039e0a8c0f690c503ae076634286830d2e1b3429982fd0d3631dc38941d783a20b7464585eb04a2130437c41ab828e120c1a28c6118ca3b2474d8ecf0b861a5c25690f10af243bc3d0882d2276054c0a8860d0d060da40ec81d705160a941c881aa81333abc75d8eb11d7e3adc0a483450b861a5c8788579105a44ec341836905460d4c04c439d873a3ac22f7c1210c2a184a2e6c55501923ae412087828b6343643d0835d0c220f5434b85751d7d15562db8554876b14340a8874b21de1f0c25683b52219155606485b10c7a1af433b8241020b155408245b181920dc675c83711dfd155632386450b99154e120857d18c63b3476486470b861a8c7674371828e09042d885531dd20dc47724553828e16c42aa85530bde3a541b8c3710b991a8e12882c122b2074411f82b3861a014a082cef3020a17bc35140c981921f04159410d821a01823f6c7a306d11f06230857f0afa16dc22d845d0dbe2d6426185390afa1f023f5c3e90acd1f6e030843f00b117ae1f285ea85670acc3ed80c88d730ad435c47db801e1d3c2be831d047609c413a86b88dcf45743f086e68f83153c25247878a7e04b23c1cf091e22173c323811f1de91dee18981328e9f050c0a080b48e7b087c051473393621702394cf0b14d63bda35cc2ab0d7207e419546b98556073c0f1832a8567032415984b9803225ba159ceff1d721ae41ce86b90972051c24482b30d463bd235cc6b91dcd1c9e3dc835a8d73155474945af8b5e44322ebc795220a2a521b8c3d507a2133c88683710f76175c05945ef8bde3b922a7c2770475090e743848908961eec86c824287bf16bc1ae40c981920f7c2db854f0d7211842be845b092e003c386845d017a043435384f48e4b0d140a386d9137d1ae635c834186823bd235cc14708c20d142be8ef51dce116c386857908ba120c753913b0f62133c1b4803306a60f1a2a7c5b707be15f47578eb30292003c2a78eb68d4b3aec2358eb487bf1a942308eb90b6e0f7c2bf857d001e116c05e800d092e124c08683790d720ce21efc3df091a0d140a384610d4a15f4773845b0af2117436f84832276136c27084c306d6))))) (q (q (q (ReplayFast.packedGroup 6 0x221c49480958a3e043a045c08d064e022c095813308ea27244ac81e30129022e19a8125011a23cc0a388a700ca022c6d54125803a04a443d408b811a23cc0a48205114e019417f81f30b5604f40f088dd0a0a3194744808b120a02fc13f887b0ee61afa045c8dd011a23cc0a48205114e019417f81f30b56066409e808b18ca049411788ff05a20a0c35f412591ba023447988a705fe1a6448882cb02490236193821b084a02344ac819d0d8d049643588c3027a051c0a4812511fe096c3d5408d864e109410d821f10d60874461822112a61b4c3ad8131114e0c0c46e808d0a6e21ec05f82f1120a0b44165884311fd14de10d821f10d60874461822112a61b4c09e88dd066a08143b9812511fe04a4266827f120a08bc0e844cd828e05243ac41298042133448d4125840a051c141918a811b14dc181886b027a2374102814702920a2443d8773024a23fc14186bf0dde243439587610252069c04681dc824b2374102886b06060a2443d87730eae14dc181813d028e00fc0ee875d234a24348da812504fe036c4828843845e24423b9c2d105ae23fc3abc0a7110d0a260a38149003a0a2417881a705a20b2c3ab88ff12221dcc117826d120910964e8821f10d6087410d81f9084a1004453800f1086275612d81649087051c0a487ab90823abc291c1131e5110962ac88dd065e051c0a4810f110e00fc72c825b127d1006193812a812b0cbc0a485590a4615242a2893d0386252c4e8810f110e025447981f90436237401f8e68812b10941028147029201a418081f50ed61da422687ab108602542009157007e121c46e81e11d69274608187910e2227360a3814903f23f7a4e4c2bf03950c6618c823c938717c422e49c1861a08841954567853619c203ac05b087201d42b3463b828e0d1431d49b987a2117422f8517136712f437349ab805a0f6c1e3468189a6171c34049a787422acc2dc49a389ae1e0a2d7c1ed0e21063623585ae820b04240824185831a06124c9c3470dd91b661a486d890bb0d1c42e42f1842a0bc24c8c34f2229244e2c489128a17161c28546218b0e1882131c01304c50f161a883c4931317dc2a749878b8a2bf24beca591cf125e626780f892df0d3c006496b869a43722aac5970aa9259e0d0881e8baf00542eb493781520d620b4c58902d11fd600c87f4857b00542c982bc926b465c3de844e922b45942b1810e9227002400581689157005c4854749802e1d22311c01921e5142e2f68622857b142c0ff86f30a02073c15e81b7102918561c7860d22761cb430a43b7868a15e41db86ea8b37166c2c248998ea6288a44bc65b0b791ee626987b891130f8c7354723887a2222035c723226a01aa445c5bd111308ac2f447b98f7229aa440c487089516be3cc87c50b5d1a3e2e18f588ccb0d1434741698b2605a2310c5ed0cca18820d5c5c3035521f62fc858f0d552196019879490c344d4303485f89ae422a428c487131d212e27983d0908f431c877860681c7038c37648458b8e3f32420c149028e3d9a3f4c5430d811a161a2868481c7122c39087c301c503862bc87c30fd2135401980e090770d143764839822603a2313d0a70b8e42e2309c2410c26189a3a2c46b0e89038624180e1070d20de23580368b97135c2e5482789aa410a0f7c72d03dd208e7b285c71ea5207e592814e90332c6431346078342181a40bc5430d8d038e07189a6901b00bc089880b0dd11e0e01781130f061ba2394c7290c9d19fe4cc848b0cfd01ae4d3899900d60012405c71f0195201e2f686650c4d20162e190ac9007199432747ff874217a20d9cb0b065505a655881b302d6292c0b447fd9616014a3fcc30b0d911fd628581ff0a0d1fae14d86248c7b052431e44578e32115a3edc3450292447a34dc3450d351f4e1ec85c50f111f2624d8386881f103c20383388f131cb43d8878906b10ede39687c3076e0d72236c46d06b91f060a3879489db13b41e847a1805639023cac3450dd51e4e1a2911e83e313540f847838e6a03a21b8d15d06e20f423a4c40b16ca25d23a3c7c50f321d1653d835a8b5f16bc1ae4733a2ba1c9c1e740e381c6113a394c6550622232a393c3cb0e76218c23b4713806613542e290e0879300cc1fd85ef07911be614a86728def0c2409743bd89120d1c375857922761f0c2a983bd089d1b562be8a648d7b1b8c3e446a588d614d2323c3470c8d0ed689d83b51ea519de08986768d471524097469b87c64482347c02b00091a1601586ec8cef123c06546618ea64312323d1d913a519165928150838f0e440e3463d805e1baa03ec3d500fa0d9a30ac3670152274a309c65b0b5118461a38b308c1f170c83f460d83421d2c3a98607829e1a3c58045ef868e267a069c24102a1031e06380cb0502034a2efc7a30f8a1aba2ebc50b0af607fc2f1850110be1bca0e3cb1d1241064e0c981970522071a2ead0130b8640622e6c1a50c0d172e23587268893209c22483588b9312241a386f68b6f0e441b345b18b8642c22d3c5c32125155613b85e28aa712241b5454d83da2bc21efc72d07bd1436189812e897345741e784cf07aa0f82236caa50f2511262ea85a6876b12241b44243856a0caa051c32b237215bc24f4099813212e4051417b8a762c52064c48308ed028e04c80c902f6028c2be846108ba090c22d82a5092e) (q (ReplayFast.packedGroup 6 0x51c0a4866d1fc219744aa408f802a063a045c25b0115023607f88a68117241402680630206045411b82b5011a022c43d80a70ece023c479849d03920a74050408f820605240f9808f040a0caa053c08b10f6241411b808d058223fc13e81490eee09bc31680a7054204a44aa88a70c6203fe18b8958814f241411b88ff04fa1dbc15a81150206051c19581e1014d022e4828237011a0ad447f827d022a01340318103029204ec045849d065623cc10281e103e6237405085ab05a208ac35f86d312a5022e4828237011a23fc13e804d00c6051c04587790eea1da48c8808f11e60724053c21511b9023e19a814903e60824106820b1186254c43581bb088a46da046c2c1056a0bf417d8959114e152c363408b856a0afc0a4812904da229c061812f0a8a252a026c08f011a013412a8114809b023c12d808d046e022c08182b50656023c046804d0392093c04f91028143059c04fc57d04750236047804d0116040c0a4830d024a0cac138824f052a0a4c14888ff12aa21ec461808d12220b040e4816702ca162c00886ad013e255c4358605003a37e2046c08b009a0c34081808f024a0cac14a89550da20284453824f052621ec47f808d05920bd407f80a70efa0a9a092c2ab125504561558236814f229c09b804d061a023c046808b02060cac13d824f052a0a4447f8955034e255c05382c10392059c2c586ac814f229c34c89111492036c4438521021d028618681030f2204aa047c1470292023c75780a1024a213c13b81c312963a1c75e848b1d6902860a3808f1d0e023c0a386991d32229c62f81491d5e316c053808d009a022c081811501420cac13d8271120a02fc43d82a105320a744aa88ff1186077416482d11222072446e41dd828e052437791b508561cac8c887770352091c32e826e834f051c16a86050495028604781470d323a6445382ab1222036c44382eb143d023e053808b0206023c05082710656066c04580a70206023c050827106560aac026817d118609dc04688ff0506069c1558911058e051c34c88a7026e0bd40fa91b50efa077415488870cea0bbc36189c712b107d665b811319250286053808d009a022c0818147120a049445382fb03ea0aac0e4832b11ba09ec09487790eea1cac8c880a111fe08561688244814309ec17d814702920a6414d829710f6255446180bf0da206a414485a1014107d609288a70d32029c04581f4842717e42fe86c283eb24440818147047e08dc2fc85fd0d862564128832b05ce0ba444389c701b63de2092c0a70116040c092823704a2095c195408f814e022c081808f114e084c10a832b042e0afc0fa4217920a051c0a4823f046e17e42fe829b1fc60c5c4aa863112b10856155821303a20aac488832d120a051c0a48ce119ba029c046804d0206014c8c988fe8427029c0458103028e052442781c312963f6c109832b0556069e8cd81a68427051c0a482731e52122c7f141a781ee04aa047c1470292044434c808e814f01340a38149062607f434c87ab114d023e2918840811b0134045814702920234435821912a6069c047831303fa229c7578067136224f2047c08d10d60854461804d042223740e481a7014e022c081814702920cf419581e9046e05f4757808f1cb1029e14b80a6834f0134046886b042a230c04581a7064a46ea0d3c08d10d6084446e8215118605540f2804d0392244410c89530116040c0a4832b138227d418983150472229c58989b112b217f42b2893d0d62019c4e38ece811b022c04689530426085c46e88c3034e079c04f41a7809a072408181a702fa07f419e8236834f01340e4808b037a1e5c053c291046d0136479804d041a082c050c953011a21aa026c8f30142022c081814702920134435824d114e01940f987670eaa1ddc05382ab056a0cac13d8129120a0a4414988c310f600740d3412984f60524136826f018a02fc316894b10f60a844aa863112b203f62a187f8814f23cc0a480a1009a21ac12688a700ca07cc3b2877d0b5604f40459159020624440ee888701fa0c6c4ab86cf059e1afc13d80a7065503f617581ca814f23cc050824d114e0524026886b00ca07cc3b2877d1222077444387690b5604f48ac8129120a244418d89570d9e0b3c07e86bf11fe0a04053887a8253244447980a1009a21ac12688a700ca1a648ac8149062209d44ac8e9b1d9e036c09489c6849b04940e941f5864a04aa092c2bf22c1028618082f305fe256448888a7057e28ea026c8f3029201340fa408d811611142f4404da2b216ac3fb808b039e02340508051009a07a4494888710fe254c0928243857e03da092c5ab0fee1d943be81030da610a42f085d112ae1ab43588559025a229c09282431222077606d82cd054d049609c827b04a61afc16988fe811b159420e843f088a24a44a985e10ba217644ab408b864e0814197808d011621ac11682250452272446181250256229a092c9c911ba23cc0a38149026e0bfc0fa8765024a469401a81dd033a0b6416b895702530c6c443412592a61b4c46e81470eca16ac8d28125110e0b5c35f81dd03be0a0c14580450ba623fc4aa892912ae185c3c5412591ba051c087851f0a42255c46f82d903bd022e04688f3065e08140a4808b1186088c11588dd1392254c20088a700ca0bfc0f9876b089a093401a803f0086) (ReplayFast.packedGroup 6 0x64446f81cf086e2c4a030c04d01960afc1608023014e0644046810303ce0044030851509e617fc12d886d0427073c0b2823b0b122bfa107c14920a1081646987df1105064628883cb09e9029e046802301960b0415a82ab057e0134081811903220cac12781a90522029c06582b50556040c0c8832b009a0afc16080230232023412781a90526073c0f389ef016a004c04641918426032c15a82bf0046083c098808d0a0a0784102804d05820aac15181490321085600889d484271f44046420f811a07840fd81ce83bf093c13981a883230874110821f032206bc08381df041e0fc442b80671d95083e76481131e7d077e0a48f86835f09742c581668323051c00081490aee227c44788ad20b63e1c21180e90e6e20bc34185d305b217943af81de8233085408c408d8292051c7ef80cb009a03bc0c880cb056a0aac081808d03fe1c240d78271030a0cac1148500835f0644046870906aa10e400a81ff004645b420881cf15be26b20c8c0cb01ea0132046c02301960b0415a82ab057e0a8c0268103028e02340f681c903f20cac1388191015a00640ca8b0b036e06a4220811909e61ccc393851307ea237c7b88eb70e163cba0c8c0cb056a0aac081808d03f20cac138802305820afc026819109e609440d4419184e2158c2b2850f0a2210641e781190bfe116c0d484a505364302046c1030a0e06bc046802301960ad41558103093e12942ff82771312165c328819105360cf44b441af8046032c16082bf009a051c2b1856b09ea10641e781cf1d72084c429408d8046040c0a38245011a028421c843508a606bc0ddc147114623bc43480651d7104ae0a381ae8143141c20c408d848a051c23b81ba8047032c16082b505560afc0268103028e156429d853d0a7e14e401184e1011a02840d4812b06aa2b5c1228271065607e40ddc20f035f3cc480b848f1fed04ae065804d0a7614f429f853900461384046812a8143032c026853b0a7a14fc29c802309c202342ae80a1039204ac1aa855f0375028612880cb009a14ec29e853f0a72008c270808d056a0aac081832b139a073a046c25b056a0aac08181490352023449f829106560874114808710a606bc765408d856a0aac081814903c2079c19581ad0e2e09cc14a90591cd2414481e83dd126624bc31789268047013429f853b0aba032c0a48023035a02840e481e7135a214c0468eca8143008c050804d0a76032c16082bf02320f3c12782330476008c08180cb05820afc0268119069e15f44b190f28143032c16082bf009a046429d83cf004608cc15a82ab02060cac0f0896904b60282119c2b50556040c1178233052220544b442338aba15641bb83f3002205920d6c2b50556040c282832b04e20ad415581030a0a0cac12781ad03bb160411d41ad856a0aac08181ad000e07742be823312c605ac0e481b11061077608182ab056a08ec12781dc8047013429c853d0256008c122c5f904ee165c32c4023809a04ac29d810301960b0415f81190e66051c8058147202e013429f85390a760d540a380231052083e0a388a3127223bc0368eb88047013429c853f0a7a032c15a82ab0206051c0e481f9065609ec1388829089e228c4a888db12061ef409b86cd060618c4867890705360a7c15088fd118221e4168820f099a02fc01183691e55084e028876c83eb066c18e41238642291418e40cb8196074c091812a822b014c0ce40cb83a607f40fc810301960cac13881f48197085c0cd80ca8217051c7b940cb83a607f402682770e82032c15780db85da287a065c31d03a609dc13381150426048c0a3823d0be6042c06d8ebf1ef2403c80e8f350226122c49a80ca81b7051c06d90150d2e404a06dc14703a20bac176888d116a245c06d8f728457093c13882368247096c11b823d0afa1f74091421383a607fc109812b020624ac127849c842708dc0ff87dd047a15f4091812a822b074c02681030a7e0c4c10981150f2204ba10cc4a3094212fc1c14217833608da10ac4f30a220f3a109c1d30626212402641f584a208da0ddc1470a76214c75c412981e2023e187823e811b157429d89ad010d022e81686972049013604681d3009a023c046892b0116040c0ff8201093a093c14a829112aa0744094816b0afa08f2094c8ff122205240b086db0be6084c356895912ae271c302905c811b023c045804d02060aac15a81bb011a04a40eec505065506ee15a82ab020609cc24e87d1065504ee04086a3010904a604582b504f20236160812911e604ec18082ff011904ee0458291118604a44798209052621ec09d829512aa1b4413d822f11fe0b040268063029207cc0d385ab12ae1afc18d82d3110d04a60458291045e023c053c1c9127d023e095804d03fe074c02681ff002a022c13882750aaa040c0a382bf05560cac7989017011e12d40408229030a1402047c1470386252c245900a811701340818147120a022c053812922b206a40dd855522da023c0e981cf056a205425186c3053a252c4ac887b0c6a030c79941bb811604aa0d4c5ff047504ae0a481471fbd04a6045804d022b051c0a481ff1fbd029e12880a7009a040c0cd849c81ff0ad40e940a78116013405382970206074c15a8830814f241447982f900c6051c0a488c3041209fc0f987670eaa1ddc0d4826f011e094412f862d0b3a))) (q (q (ReplayFast.packedGroup 6 0x23680c8f7309b24012026c04d01160004267915d07a21f8407f808d03fe10340e7809d025e1c2204ec0511359023600084cf22ba013407f809d119616642cb85930b0202343f0808b00c210642ad854901960282077c82909123fea065c08d009a0004267915d013a16643f084190a92165c03082710316061409581ba814308ec2b38130813b013406580a10139032e1a786f30bae16fa050c04d01fe000426788cb22b9027602680ff02060004267915d0fc2041c05080cb065609c40468245011604bc0e18061083200640ca829f0139032e081804d0002133c8ae87e1020e0284046824507a20184155821705be03bc0e8817d0832032c2be822703d2114c2dd8858814307e405041078002133c046804d0fc20f448ae808b00c2040c2ac855b0a92151c206810b020e1ae41f94107848a133c0e1827102620a6c150823b0be6041c0038481017504c626781c3013b051c04e410b809a03fc08181d303a2042c0c4823704a2014a085c001099e0f440e885590fc20d3c1d1800c820f0a7c0ca40cb8fc20d3c20c8453099617ac0f5832d0ce2057c337408d8002133c8ae85410116013407f80cb0b02041c11a85e3026217e4362810307a2023403081470942130404ec1390216135c796900d013a3ad209cc147203a3de479a8ebf013b044c04e4107809a03fc00084cf22ba150406585f90b02040c1e8808d00461f8404581d303a21bcc3b184190942006426187fd017103fe15a91808197040c00084cf07a202348ae8541009a03fc083829b051e032c46590c10941041e02680ff01de040c00084cf07a202348ae8541065607e428381d3045e032c24f40ff81de040c00084cf07a2023411d827104ee128c19581f90a0d03be155819b0479032e26081030002133c1e8808d22ba013411d823f03360ad446590c10946141c2cc801903f206ca04ec895116218c445c408d8bfe0232026c08b00c200042678103028e05244208fe509b2135c7ec804d1fb50236031856d1365022e00084cf02061a64046809d01160c3c38880530eb50276128808d857e000426780f70d320184081814702920c7411b830f0e22074410d82eb065609c47f28fdb09a63f648ae8549162d0186081879100c2093c065808d052224fa046c061013a02341278001099e040c0a481a9014e0f443f083f3013e21b2065c061065a027404681e7021e093c00084cf0292032c1e880a703520a4c00980b48197079c1bb87cf07d902760d6822a811b01841278001099e032c1e887190a3e43da030c10300c2027404682ab056a0cac28286b10002133c0a4851d0a320f4407f408d80c2023407740ff80c6029a077c92b0d590276081879080c3040c3c88060811700042678699057e040c11b871103a20c4c029406180c2040c0e881d312560784045832a80c30274030825b056a040c155832b03c203bc2be896902cd03be15a810305560cac2828001099e052411d80ef014e08cc1e840ef88be126413c409d8206023415582b5027102360e9825d0be608f4046810305560724195821d035d023615a830d09a10186081806103c2079419582b501fe022e186825b046d018609280610206141419582b51065018600084cf02060524030808d014e17fc22f8063019612f419c808b087e02743c683ec813b040c087821504b612ec0d482b505c20874418408b811a032c0a48001014e022c087801104b612ec02e81a9013a0b82045c00102920dd40459055208639bc46f83dd088a0812065c001099e052405385ff0ff5022e0a480cb09b23e140458e4c8197052481d8e6301171a5c04540a7814e41347c084d92071029e05384d709a63dfa053c8271f19023600084cf020605241e887e103a225a40e782b50656087c110821507e6147c38c8063011a029c82a8e6f205a215c4a1846b0fca174c46c40a78292135c7c2894d1c9902360a49045209a253473240638bfe1172030c001099e040c0a4905d1f12135c26c9049207e01362ff89b880471c644d940018206052402680cb057e0aac15a82c100460234053819100c227bc031800101de0cac0f08107030239ac829902907c6237c11682048303023406582b50556040c07781398656078409c4107811a032c15a82ab020603bc19581e105820134083813992d206ba077c0cb05820aac0268891011a093c02680cb057e0b0401180a700c60004155806113de06440a4818101de06a40e48291035e091c82940ef849e09ec0a481810bfe077c0d483ef05220a54077813904ca414c4449028827324c444188fb11d224cc45f892f113a1b3c09c83030412069a0c0c4f30a1e43da031c08d035a032a000c0cb05820aac0268601020e0afc03089ef0046029c0c88001041e018c46f808b0d2e060420982048303032c160814907c640b2045c88d126201144714063811a032c15a82ab020607841958001041e013415f82c10046029c0c88601020e01844f7808b00c610e44d6408b849e052404583e311f618144978013054202d2031c88d126201044384001811a013406582bf0582029c1558601020e01844f782b50546040c00081490aee30f46208e4d1cde399c0d58697105e209444687370fe203a412381d5039207842ed88f906560bfc106827b049e240416986ef0ed207cc0318065030221c2123c04d01960afc1608023014e) (ReplayFast.packedGroup 6 0xca4101401d801615bc2b08573003a114c39d82c10122105c27380d509410076005833b065225ca005c00b16ca00741a685910ae615a488a83e90b1205140a08331067606744cd81ea81470f64126401d80162d9400b8145027e1c242b785610ad21dc416082f301221654278849b1329002e654800b07720bb46118145027e1c2419b833b003a0e440b183bd19fa27840de8ce3033e028a005c34f00160e8a051c391066e0cc419d832906ee028c68d848902c1058e0f0801c82c305140a1899d003e276200ec3b90bea0c0c6118145027e1c2419b83310ad20cec17b81c507920c04160819d01220dd400e83d3041a058437886b30d1a19248a281630db50f4e09f8143136900760a28143136e279c00e8ad2879317d42b78561066215a424f835106ee193432582c10d4e4454346861f0d650bde18183bd06020cdc1dc85610ade127c1a889e1029a0cec0a2813f0e1206f42c783c509060c0c17683470ae615a42f483690b821e8c17b86d5000600121dec3b90bea0c0c0a2813f0e120cdc19885730ad20cec160809106ea27840a681bd0d6617a4346863f0b810ee60a2813f0e120cdc1948279076f17f41d2c2c1047d0dde160832085db0bb461140e38696038a1bac34f06a20b141bb42ed9932051409f870919fe1dc41609159012207b4001837705da139c69a834b06ea1d4c0bb89990346067c6a38d3913c233921bac52506e90bb604880030ac215a427882ed0642099c1108660874715840a2813f0ae6104404143798b8a189a1bbc5610ad20d3c1a884f086eb0fac6724373805e00021b7c02f09ae0c6a106c36f041a34121b7c19f034633aa18dc34b06350d4e88282348667433c115431b8622113a187c347061d0c6615181aa8207040c0a84317833e05da18ac02b00010c4600287c4861f00143f64309868a0d2468b43038ade15cc1d24301827e050c18089df139e03144f3430186022d1c0608a728603030c05f8a8e85f731b46098209188d0be63d7824883c30be40f08d1085f3078468e839318110bd61b9881304690bce2b085690652024409184f085e304fc0a080f285df0d9c00287a2858b158409f81410ad203cc07882c509dd0bb61a383491a61040e110874a8003000408141838002060a173c0010d490b6600083b680d7000403542d580021992071c00101c50b4e000868485a300043ca40e180020382167c0010c390b36000886483e300040f842cb80021a6a164c001106d0ace00083d2855f000440642a980020f22153c00107790a86000899e853f0004323428b8002434a144c0010c210a0e00085ee850300044c9427f8002197a13ec0010db109ee00085c884e7000430140978002025a137c001077109b600089f884cb0004375425d8002129a01bc001006d096600086d684a7000429a424f80022d22126c00114d1092e00086dc84930004372424780021ba211cc001137d08d600090f084670004256422f8002432a116c0010af108ae00091408443000437640058002001210bc0010491071e00086e081cf00040734173800205ca02ac5730ad20ddc198833b00aa07aa06ec001107501565a780dd0ae615a41bb8055038d08560008782838f0004001834503aa071c679420f872207ca06ec5730ad20ddc0ea820f00aa03720e3d0d304821d3a06ec3d5027e0504079834f001a03748ae80910546071c1bc82c1038633346548d63068a31f41028d86838f15842b9841881bb45741fa834f012215bc19b8145027e15cc19d832916ca1c241d281bd184603740e38215029a09e410b839119ca32646a3819f04d6207a10bcb3d12f632441358cf8838f071c67f4215842a071c672421580020d1459e83911a7a351404b82c11a95083e2b9856906ee0cc419d81ea81bb0cec19b81bd0ae615bc1d2813f02820784107820d14ae293c5098ad501ba32d2107cceb167a3412106c1a50346337a104c0011021081600089a283e7000429541e580021e4a0f0cb0f183a0e4469c41b18bf208ea0a4c5f3152d027e0d8824f0292027c0b541df8a8212820eec3930b521cfc1b4408f8bfe0c2404741d784b606a20e4c4cf046106ee13b8333131106ce29e81c2835b165c0eb41a78ce21894263845a8323065410e819683171ab4448810d0d61062636487410a86070a0c2c4c30992116a0c0c5f9218209140b3c4c106a5052600381dd0329051e2fc854e827308a40524095812a3e7c42f9080812b025484784d91f41025626a84d31f59013e02780948263079c0e5412b8576074a08ac5f304ba0c62087c22f06de018a086c47b1385042e14987e2820f0d0419c85eb0219040e1a586ec81b717cc2c1800b04b1032e147819d0566456205dc27304a208ea05ac0b50176146c08740a18b221612046c19f16960542045c02f10710136026808b09aa135c836408ba0e61364833404d9f3a3e4c2698f908003040c02685fd05820234000915907561272000c08d009a000426782c10bfa1a4c081808b014208e418881d11572074a050c04d22b2022c0268001099e0b042fe869302060c5408a408b81160134192833512e5022e046804d0bfa0b04081808b03fa07e41958271047d023602685fd0002133c16080db0d21022e8ac804c80c301847bc8f6f09a63db2030d19509b2135c7ff404d809a022c0308001028e023204ec275025d)) (q (ReplayFast.packedGroup 6 0x109620283ce83bf0e140ef838280ff152403f877a883301d41e7420d8b8e0832209c5c707f6083203bc43900ed10461208b1a881f097c58d44019bb20f646ef42e1813e096c11e823b0b6a141417043f184be051a078c2fb062603c21f7c34d0c45027e138809e87db17f41e4424d84a209321f5c59509360e1e22f845b070e1fcc29d850f15ba03521f4c4cb0cdd0f762c885bd0ffe16ea0f5c58903d645da050c34d014105b6182816d02d60a4409343d78b1e200a188c31108950f4e2e18235105a06aa1e4c2c1051708f4145823e877b17dc22e845b09b6125406a428f805e044c24487be80ef01dc39e428b851e0a2c0e9433d8b8e13641274177867a05da1dcc5990f510eae2bf81d1039e05b44af821d05f505563c2826302a90e8e382802686cb0e446ef40f781ee0e3c55d40f792fe3e8a079c0f3107a03da15dc48315e60d6a0b0c45b099e0582158c1d1039e0aec158836486eb17141ec829e86e316c485a4367a2761cb449b836680eb001c03a43418afa13a41a0845e86cb07e406742a589ba1fea05bc2a5016d0d062be84e90046117219ec069004901d608480748677458c76a43398dbe28e219bc4e708b90cce0e1802300c5036611b80d903a10cc611e83ab00a50cae2fe91d30196190a194c53b082d010e1a3804282930c14093400380060522184c5f10cf90c1e01882588607145c21d80d4860317dc24c845e85f70b7418380ce81b7161c2f980db0b090be6269824e85ef001c0a8835b048223aa0aac505019e0aec0aa42f3868e0ccc55b42f1966608d2176cf391e86121c79d42cb86920992161c4eb23a6043c16142c5956a190c15f871104a20a2e0e8830d00a503ee29d80fa84ff166423b87f30a760352126c2bf03a6014c3ad424b8a7e15140e1417b88b605ec22f4249865a0a5c05a420d89a6096208ac23f0476462416e80ce8007000c08a40db8006036a104c0030ff9008e001802283e7000c37340cb8006032a0f5c003122505a6001816883c3000c39341c78006103a0cec00306e10486001812082c7000c2f5411f8006047a08ec00302390576001879082ab000c4fa4145800612720a1c00310c505060018830827f000c4b4412780062052083c00312e903ae001850680a7000c02940e780060f5a06cc003067903560018338819f000c195405f8b8e134c067405b868a01561ae8047a1b208ca020c347008101162cb9144808700143d18364808300142ef401d8666154a001c01d0006349402a856f0ac215cc2b483f3001e041a01fc5ff08fe097c314401d969e000a005c5c30459000e00586bb1952000c06c800b09da32ec01f8c67022604fc00e834b1152139c68d401d800600fc63380d9001613b465d8ca9079e0fd400e403f8006002c06c8ca916ca0f3c1e885751a220fd4267879b1a35002e00180d9007e002c63381d516aa310c184804104123022020c0031a2e2d5462183dd1a4100fe0018b551886010400180d91952002c0758c67022632ea001c0d9000615842b983cf0016017c20c401f8912071a00ec215085a085a001c0450006016c06c813f02820072001c0d9027e0504001801d82ba0b12001c04501b2002c65f83db0006007c65480d9001631641a280050f320f6c020803f0182097465e835907120072001c003005a0bc465f40418086010201fc141028627140a2814313ba00fc4b8404581b2002c06a802b008a0f6c0ce801f868a092c38381410286075402381e508c202e412081f30516039c104801f004231740aa89d681cf1774602404581b203540058035195231b4089804303c20d1417d4043828a04fc0a08043140200fc4c64043828a04fc0a08045008625da06ccd2501b2035606a8c4e80b730d4595805a81b303643b880e7005a00ac65f40e78ac215a406c877109ea34941a28163028a04fc073870903d632fc66c8cb907b6171c09384d31986018c23087da83d703643b88d25027e15842b484f5068a32a40a1824904fe08340f58d6909aa09320f5c5c703d509fe69280d90ee215842b484f50492357413f8d4f00c611841658d5284ff32a409f814309ae093618d8a93018227aa124c3db03c30f8c6a940e78ac215a427a8345195209241ed8cbf18da044c0f080e70bfe117c0228483055e0fac1338ce7047609041454249868a0cdc198833b065209241268cbf19b22b2c2e384d3024d093612681e1995209fc6a781e11ad109fe6548215040a13546ae424d98da322c63885c704fd09262b0856909ea0836031846103c907ae26c812683c3136410a40d98ee207ac06c81eb079e0fd4692820d16ca0b543d181e119fe0d9c1c88c0683c30f3c1fa82491a4a0b4c3a981791a4a0b4c3a982d50f4607ac01a824914aa32a45b28331067609340c38367072207840e78c290e3a21f2126cc0d07d6067c67242499a4a0d140158ca90492461c0f58b6502c60f4426780e9018a071c6a0420d99720f441e7800307ea2d9465e8b3510b907ae6668d2502c60f4426783451952085463e419589160c6a020c145027e050452d89f7008226020b1c2a307d62d54198833b0d3d0586230846c824f0be41e340d5801e016e0a2814100b5024612f86a680b7016c02a834080bf017c00e856f0ae60eb202fd159058217f400e834d00160cc42b48591024e057c35980910032017c0ca40918676) (ReplayFast.packedGroup 6 0x1b2c0de8eda804310fc21e843b068a055c462891d10de0084703413f827e046c2a189a0827f00d4472813f0992259209fc11b006a23941b1896d023e0d141a58347027e419482f869720c608c408d803511ca0d8c4b6811f068a0d1c09f90650d3a1a5c1a5905f02ae233c1e5814308a2251c49289490846168c25883990d7a11c209fc03511ca055c4678345027e0f2c0a18947124a168c0ac801714ea41d20acc5a308460d141a3853b10e600841cd877f10021e0209fc11b006a23941b1896d02ae233c1a2834b068e02ac4ad853b09fe21cc218915d06da249401180210b4625241cd84b108e5047e1a29078806b0d1483c834b068a41c41a285d103aa073c5288159023623540e88493027e1bdc0f9803503c23e7476f8113115e174c45b40358ba2124c0ea81d102b204fc37b81f30236235408f803503aa07440ac813f0dee0d140ab81bf1f320bec76d81af0226162c34b88b6823f17440ac8345023e124c0b18e72823f17440ac81d5039e0d2c1a281571ce20f941f3811f162612fc26084df0b8241ba0f0c11b068a3d3a0dfc3451e9106f600b8082833b26c44dd83ce82af0d141a5815720e105662ac855d0ab614e42a0819d0b51055e2e88497092617241a185b9027e049c0e981d1043a176c22a81e10a7a0f2c0ac857b06fa16442ec808302ae02b40df4159843a1d242c2820302b20c940de45db866617222ecc4550b0a0df400641f3815614f45b1413f892616e424b84e9015607cc28f80f2824f0a5c15582b5024e04fa2e8c3450b4b0d1c83045a181fe033a239c7a50f8e11ca26fc4df12ba247c2d188c889bf137c45e859f1189137e2d285a1123910a614d898a823717242e88429023616fc2fd84970936139c07eca6501fa283a08dc5590ac6137c2fd811a89bf174426f85d90d160d2c3488545068a41c22ecc4df0a3a0f422e8c5d106960d1c090908c8ba30d1c1a490848b9b003c4b54429885217261a4834520d110a621485bf868a0d2c83845bb8b2226a22dcc3cf07a2100c289458b868a41ea2a2c49b01f90b2e2e282ca88bf1ecc2a241618936058406f427f8b32116c13f845e89d7165c06f849b04fe116a24ac4eb092a162c0d2902285bb08fc16e823a8b63156c29c83ad06fd144e270851289db13b48ae45ab868a011c1ac45a981aa0fcc29c83cc8b17067c24a442f88d619fa1f4c19f02a10a56217829507d20e122c1c2830bbd04562ff834d022a16121bcc4870fcd0bee83c8e7303b63fb2100c379100a189a029c1fb0402014c17d81d08497092c37b457f805e38f22bcc033006238ea0d3c47f034d15de0fc82ab019d0b8600982e084ff006413f45758f3a43bc1cb81a50b9a1fba2b9c345046608e4877856fa26a05440bc824104ce06a22b6c5c7047115a623c8742862311ac245831083bb06940ee424581ea09122b3c5c70f8115861a4803104410bbe01883fb05dd069e2be845d0b0e08f423d81a68abf068413586448aa7121c2a7c4350f86263a156c2570559152e190810f0639152624385de8a8f171c85b446f8e961d4c3504105801e04121abc57d08de0cc20d3c5ff08b606a431582950c82069a03ed13b0e5a01f41ab45458f32261a18fc48b063d1436286823a838b05fc1bf80170b2202b40e2453d887e13b229dc05115190a5e14882970351141e14885068a6f00bc29245358afa0a4c14c823a80eb01d448544f189e208ea297c2b50176033a0c8c57b04ee045600c81910afa0454585823a881b09c40674211881a035201cc03904222b32295ce9b00663b0a27ec4fd0a4a1d2a291c74d10c103861a580e08a430d242e2823886a7134c1a9451b8b7a1c8c2dc40bd911616e205bc0b70179144e26d80d4828f165400c814704ee14360cb823e8a0f08740be81bc84ff143c56e827e89fb06940a841678c32059a078c32701e10bbe1a382ee878f17141e3433d80660cf217cc5c705f1060613b8180840b0d2c102449d8a5a12721e1c5c5078509fe00c827e82530adc09444f1852e13c202cc00f00b10f5e2f683d6866f17ec19b4379875e0de2262c587100d0526148814888f70b8c23d4303898a0c0a137c34904dd0e8e1c981a30746260a188c34b0621087e10f896086a70d4c22742ed85da13f481b8489209513f6245848f205d13c611191b089db144429c80d485670d2c15944eb892a380c0d08df489bb165424d837e895f26bc21a4437931209dc2cb8436888b06a42ff81c30e86111432c858f095d134629c84a50ac613d2065c37701961a9a198c2bf0e220cc40e840b7816e116a266c0170b2a1f2222bc5950bee126c48487290996136c22b44cb8812100c06a84c70779132621e822689871cb43e18744897b00b413244ad8bf20b12253c2bf046d1046133841089470cb40f482b080b3042402c42f78dfe43bc86c8027019a0bda24fc34704c9020e041850d01090c4e189884c893b0d8421083fe892b37ac7f581a31fa9120624084fd0a062ba2240cadb09f62b6217ec52f0d9a0bf431a8d2b0df911ee343889088eb274c8fb8984849f00b4127446d83421912226c4c7095e2c6411d4445864203d43294441869608ca00ec34b003910e60d48437832e0c8221ac347045910ae32a86510616205a0cbc191032e2c2c17d43c787b226941e3442989ce08c201bc4cf006d0aee1c782bb1309)))) (q (q (q (ReplayFast.packedGroup 6 0x11ac0238a6a84cb0084132424f8bea0f220fbd0d9058d050e1ec85c50285071e0cc88968323008411c874d033e06440a8cb4302a105c60108550814f029c7cc40dd95ee3c7a053c3ed1f5e037405381711f563f4c7e280210b8e08b43d88235220a110486c84d307b20f0c1ac8361164d05c67e9802109a6171c11687b11356395c007856112d63aaa053c3ed01ba111c7d781711f1a029c1348f7d00423e342e3822d0f6226ac726800f12d63a6c01881831f0905c6010824f07da03747d781f7038e05c42b68269226a3e8c0d08af71e4105c67e08fad03420e3c24382db02e206fc7e841c780423ebc0e385c7046a44141348b2709163c82134c0210b8e0b5a0e3cfaf1f5a2114010848719b6335c2ce822b05e6433c407838d07160dac1fc8fc70b9e11ac2338fd10c6e1f642c3865b1042071c134866283ef093c1f681f701b90d0e17f838483ef07dc0108faf09a6171c11687b113560d1c2b6913506850d1e6c98ddf001e060c4b58345806236a21a1c5c7088243bc35042ff89062c9a0fbcfaf108a3f1c2e7846b1fa207dc6f3424f80420fb406e84471f5e3de403085c7049e3dac16bc48706a5093e7bc85c71ee20f640c1824f0062392c2e68e9884ff171c16440dd87da3ebc06e8fd31eee3edc13f8fab1f8a00841ec85c7046643644908de484ff3ebc7e985c71f1609fc7df81a10ae509fe7e98faf0b8e17fc7e2802107b208cc11685cf21b21ec4230898708ba00c426782d71d5503767c383ed1f5e037413382ff1ede3ee42e3827e85ff0fb47d78f7305fe099c42280210456064486382d885ff0fb47d7884507da3dcc17f826703223ebc6ef85cf08c20cd603184d10e850bfe133819100423ebc2ff822d0f6208cc86c8ddf0802173c4c384610062018c6d484cf05af2ca416b42d9882a377206ec3ed1f5e037416c82ff1f710c2e4908dda85ff171c791826b04fd0b667d7884505b2037217dc90b1ca10bbe2e28fc685b3008411c874d035209041f4815303aa370c010822b218e1cbc4cc40dd80423ebc7b78f790b8e08cc86c80dd058f3dc47b583d91242374206ec0211f5e3de42e3822d058e3a6401880dc858f3de42e3802106a2005c48582c685af005c40d8a74839b29540e6403d87b6093c57d803c858f12f47254159802e05641c2426f85b209bc0f283c107c10a361ba8fb284ff024c0cf8dda843b06840494191833e024a022c1910089084601082390466055c3a6879d08c2184c0a840c987ea0322069c021012608e4133874d01a62c6a049c0210125021e26280870a15081e12f84c48007004c001405580420f8c02a41f78042067c1158233218e43bc0bc841107d107ce2c4816d802605b207ac1c3064203d422241e187220d6a0e3d0cf218e0da437a8178838b161c2f8878e837f099c207416d84b605b20acc159070505a600c801302d105b60d4816d063906f62fb84ea8143161c05041af8042121c17a41979f0a0cac82a4167819e06d413c4163871e0bba0b0cf0321460fec848415b80421f520acc493038d055e0108b36804717dc22e80230e35050e2fb8160826f16b40b3412f84ee17e41d2412d84ee17e411f82770b2e065c0d841278c9e1be432c410d84060cd413c407780ee0f3a060c5f7077a138422e40ad86161b1a043c2e302b501b6202821080d317fc13f402186920d140109068809f15742d84021868a0d2c1a3906120e2013c01084030a26124c2b4402180420f3a027c3d100430d241a2802120d100d628880348043008408685bf038613843a1804f0e2a02b4033843f08f2144a033c087011e04ba032c0170701013e2df8021038613843a183030bfe02b40868345068e013c768837f09ba164422681d3024e073c76b84c909bd013e0338021021a16fc38a8ae3038613843a183030bfe0d2c1a380691276228448c8531026e0bfc03284ab10ce10fc29d851311ae0614263820710ee250406086d1051a12443e6841b058e0b5c027888480d3019c010810d0b7e1c5457181c309c21d0c181806900da10fc452889b0a26131c459812d075222ba096c42109560d241a283470b3e1274096839880cf008408685bf0e2a2b8c0e184e10e860c0c2ff80ad068a0d2c1a388ed11e2224c4738531095610840a1806710b610fc2898185098e21d447b80c109221f2c37183990b3e0ea447a4143868a3b6a034c06d00d2215209fc5ff051502b61a280ad0b49047e21f873c815b043401085bf068a04fc2b5843b087a0dfc1c084dd0b22005c08f80ad0ce2137c83a413f8b7e0084086915d0a2604fc1bf858103ed04fe08680210b7e457427083030e8504b63d387b6823f08740e2410d821a174208dc5950bee132c394410d8b7e10241e58433004204341e585bf004211e422c410d81aa00d628b84588043047c2e88021006a10241e5840b02360d141a581bf20fe41c476d849301aa147428f810d01e641ec7cc812d0d2e044c45b403580420d2c1a285d120e2124c2764021868a04fc01a811b083a10cc21d843d02860d8c010907e8287055c1a483471176238446b88d10a660562010c0210ba210cc21d841d06960d1409f815720e2126c83e86b702860d241a388cd128a248c0acc3ff0f6a1e020a1c34b068a17440df843308761cec8139071093641f4135813f090619ec33c915d087e10cc2ae84e91f32) (ReplayFast.packedGroup 6 0x29e0538378861f196c57641e187220014187879909062bcc0f0436d86fa3c221b1c36315ed0d96267821486ab006c485435387f61e6a1a2c56303bd0cde0f180ce85531354154433580660992185c033005e1e8217fc34f0b7603f217dc43505e31f0c89d84870d5d0bbe1c88366843f16443a4405180a2087a171ce2d029a38ba16cc19f0b6e0e440bb421f843e073a15ec005031902ce059823281fb0cdc48485fb09ce037c24b80fd0a321a442a2868a850b09ac1574281805e0a12118c0dd1f69034e06e80471f5e0a7c1188fb501a608ac867828d1f0e165c7e5848705010a367c385991f4d0a16110860c842300b472b40dd81ba032c7d78047108a16542cb829f1ee608447be82851ef508460d08573071503767d780470196211414f8f7301ba08447d582851f35084606e829f1ee6011c7cc82330b0215ec1428dd7072e06942ba821081bb03747b9829f0196011c7d785991f1621147bd82330b3216042bd8dd3072e06942ba828c81bb0a7c7b980cb1f5e21140d0822b218e15cc06e8f9a853f09fc7de421184223ea2146c2111f110a162c0822d0c7644ec230845b09060a064c18de084ff011c2c98f8704633dcc7d780d302e23782106c03f046203441718890839300b472741bb814e16da0a0c2770bf206c411f806105360ad42bb8141035906d6142825882e719bc52f829b047503de243831a817b02f4227407b93b610d2023cf9900f6011c2aa8faf02e6034c16840c98b8e032205ed105046901ee02380bd01ee01ec7cd8faf1f2e1714116913b06f23a740a4c5e303fe14043798149039d01ee7d7807b1f9609a47e6407b808e3ebc03d8fc506ea3efc15e8eab00620b2a03dc0d3090e08b489d87c306f2113c03d8fbd057a3a9a03dc38f053e0ec403d40f79f4e03dc7cc40c984b2032418d417b841a08b41fa87c305fe11da07bc0471f5e1fd400c834d01ee00c401681c881ef034c00c834d045a1e243e982ee817b02f407b8f93008e05ec7b740a38b8a028a0bdc12f1f5e3ee42aa8ea10062159a07bcf9901ee02f47d7817b036a21141c08fc2836b3ebc0278fa31f5a171c7d2823321b22ab46eb417b81ee02f40b1804682e700c4753416384ee06ec1908061056a19a4067857702b306d40d640f7817a3e6407b8faf008e17dc1a88aaf0bae06f40b140f79f5e011c07b81bd06a217dc55782bd0b0e034c0ac40f79ee206f42e2817a817b011c7d780bd01ee3e4c0b98fb0849f00c4132417382e60a347d0417380323ecc2e287f5049d03de7cc8faf02e6211405e80471ee609fc116872d05020bc400a80f7106a0b62178c35105e20dd47d342f19f4a0a7c177c3db05f50a067d183811f7509fe05e8173008e00647d78845087201a425a8229045a3f0c75380310fa508a638481ff0a0208a40c941c9921638ea0b9c5fb017a011c7d783c50bae163413f81631f2e3a747c781c902e5058e0b185c502c60e0414041639f763e940b18ea484ff0f147b985d70032034c7cc85fb05b209fc1ec822d0e5a1f4c4a7834484ff09fc75142d99d4a0b1e01887c0834f097c0d340bd9f5e0b1c05e82d906163e4a16ccf99017a0b1c7b98faf108a0cd423082d90b9e0d940ab42d98b9e3e9205ec0bd1f69072e4858e56817b3e640238faf05b200642ff811500d20a5425a8fc306fa00c475385d706aa269c1b680bc8093012415581ca85b317c405042cf901208aa163c0cb1f690a0674f827f80620df20acc03d045a1cb43d8827f02b2261a13fcfa505023a92127cea10062028a0acc031058d050e06a83a102b1011e0238f8681a717147e140a7a19e08aa030c5f9085608fa023c2cf049e050c22380a71f5e011c7b4804d1f3a3e542e38235220a08ac86385f9082a2c9c13384830cb21ad417882a3047d011e0538143049e3ebc0698061008e3ebc26985c70bf206441648de280c3111c7d78f7900c209fc7ba40d3859e029c2fc824f1f5e3dcc06985c7032208ac863825f0362099c16c40d39f82068417780d2859f093c0538faf059e3e747b485f90b8e0e12167c24f0286029c7d782cf008e0e6c7d784d30b8e0b241a9439b9f5e0d3426985c7045a1ec44d5839900620b2475488ab1ca90e662e38264859f3f342e3822d045e1f0c41582cf164e1184241862107ae1a5435a8680808f3f1c0238fd0871b00c4209414382863e621c5c5f7070b06446ea438187b208b41ba872d124237720a1cfaf049e029c0a183811edd0c2e7d08fb3108a0f64116872d06150e0642285f90322376a0a1c24f014e050c7d788450bee0e040c885cf007a118422d845d093213d42948d92870306446ef41f7a1b208ca0a1cfaf108a3dc40a1817b83ee08ca0a1c5f71f5e050c24d803102f6133474c437d800a117a140c0310501013e24d85f701be05ec027845a86c708843a9404f809e2c521b0c22b108e08ca1a9cfa9054e3c9a010c0210ad90d2e0108536820700840814349804213f217ac02105e90d1e01083d285e30084178400b8042002a10ac021042901ae010806a855f008415742db804218f2150c0210541025e010809684db008413642d780421492123c021048d08e60108238846b008411a4233804208ca117c021045d08b6010822c84570084115422180420882002c0210009085e0108216858f02642bc424f849e029a023c0210b8a)) (q (ReplayFast.packedGroup 6 0xa92040c04b0106013c01081430aca125c06e8049064a4092024c591009e005c57781ff022a140404e808104ea059c02481388107013c00b83ed0bfe070c3a1850f058a03ec27a4021809600840278017010605bc04780dd011240141f6804b024e0cd406e40898096013c00b83ed0bfe0d3404480fd104606446e440fd9c3e067c1b1802b0761022601983990bfe022441181911b9d0226485803306c606842a383a91cfd020e025804f002e0fb405c808f01ba020c7ec81051fc9020e02580b9207a012c027801707da008405c808f01ba039c392404b809e005c57785ff08160f3c8ae813f058a138412580830112012c21f8b04811f0afc091808f066100867f680fd02de0f4c06e83ed1e9241a4019827d06c600840d0907681fb03f481340b9809e005c2cc81ff022a14041148193096a088c4e440a5821612d405c825104f20c9c18680a50101065e11c913504d62bdc0e382ce82e700cc1084165807a39b209ac0112235049e0f7900481cf0db481e40dfa0a2170c82d40919f0e00cc1e4406987b626944d5404f812201a406f804e8123039c0b2809082370b4c72440698242013e065806902de013c048410d84ea065a034c06901ce40f2074c0190b32069c23b40e787de0246048830f01d2039c789409181d23ae418780e90bfe0d3408d8091027e0ccc15182b5099e3a4c0868f030b22057c78483471e21024607480911e290436135816f0c5a04342af411b81d203f476540e9861e0f840748173061e3cc409f80e706660a8c1b28f7681d30c3c1f0813502e63cc47b9802f050a044c2418221048e070c3a98735099e266421680e881bf165424d80df0236049a09ac1731fbe0c3c0b985ff026a16647b983c71e6105ce187834d0502164417f8173027e0ccc0af82a3099e0ada181cfd31f8a0d1c7e742b7856e3d947ac83471ec10ade10a8fcd1f920d1c7e14173823616442ff84e906f60d0409a80630386124c24b80f30606146c058854b02e619ac11d82b704f1046e17f85910936037c3a184db02361374588830485030c3c2ff8281027e039c19982a3099e0fa410a8f6287d30b147e5428181fa0c3c2ff813f058a0ccc15182b5099e0fac14082c507d618b410a826b07d23ef21f5cf41042a3e1a1f4c46d021b259c12081d5047604340e741b38fd206cc36043e189d20cca093c4e1024d03f600c85ff0b321434138813f078603aa048c30f012203f2187c3d7061d0c761208642861f03740348ef5019600bc1f442cb8b32001c165810685033d5c1408f24826b0d0409a43058742144a073c595093617dc06f845708b613841e7837f1622039a170c1a5072e0bda165c0eb07ea0b2a14bc2a104710a46157881d042d08362ff82e102c907ce048820c834f1fcc148899482db1cc43c389f080d3032c0d3806902de0ebc027c16503e6013a0b2c16d0bfe096c25d801304760c1413c832d052e14d40b2801304b60b140f380b4837307dc1ad41a787da069a027c49b01be165402784e3024d069e0dc81a7075e08e413e83d701b90bd62ff83af045608e4863874d04fa266402381ed0c8627241208b2084ab0b1406e41ef8b8e40620dec1ef0459069e2e38f1482d317142e390ba81270b3c1878092820b09f4010406982d204140de81a7019605a42cc80190bfe143413a827100d2065e28280cf04aa0aac18e4069875e08040b480190bfe1664286826700d2120c0de819707ae03741f083eb1ec60bd47b043eb832e00cc0b480190bfe1664286826700d2120c0de83c707d63c6c75e82d700150fae17a8f1087d3080413243e1803217fc2cc850d04ce01a424181bd07c20f1c7ae82f51eb50f8678682f51e150c262e283d900b5049e3a185ff01760c2423c86730cce049a0d3c47f0612124c2ff81a7081e097c40c43d78bfe0b121d4c5ff07510f4e2ff82bf156a265c09143cb921638e2165c1ed042d0a462ad8416837300c41658031000a008485c4169837205a476785c71d820414763822d0e5a3b245568dac837305a40dc80050a423b220dcc3af058614aa0b4c031079104161488169075e414408282cb006214aa082c2910b120f2401680311c7a079c32b81b902090f261659050878f0064034843909060f1613382ae864b171419a42918b3a032c0cb420d834e08320b1c59302c5059e1488166853b0aac29740f1864a03c2124c29d04910f0e0fe8576822b166408a40fb8a7203ea1e0c5f707d50eae0168578801300241d5403f834e00fa05dc5f90175050e249814286db171c82d4197832e413c2cc80190872099c034884f075e120c198829f1eae0abc78143318bfe0d4415f8643137a00320cbc331075e065c14f902700660db20cbcecb01ae17fc01883bf205a0df40cb43bf80620e621b6c5ff06fa4142198c3af06620a7c01983bf1db617fc1b643bf8b22006421c826700d2120c1d782af07821cec1fa8ac715ae018c23083bf09ee1eb486c8f4914d63d621e0c0690906164400c843904ce0abc01985ff07120f047a7837d1ebd0f0601984d91e920f1c7ac43318b22006421c82750bfe0cc21dfcf65055e3c5212cc03309aa09621dec1911b8d0ec62e68e7a8287164424b8142875300b40f2c0050f660f6c4d58afb03c90e9600287468737121c2448f4c8717122412e438587820efc8954381822225e21bcc4890fcd) (ReplayFast.packedGroup 6 0x1477f8041000a3d52020c005036a010402183ed021a42ca021c04301fe01fc38884e503f21dec46380cf04e209342534043891e3ed401780431c550106002908d034e081c7da400587da0014020810d1e26121c02780eb1d4d013e78a84270aa501061f6810d07da0014020804f01ee03ac2438f6281ef3f2c7e6824b05f5013e017804f01ee3d8a020c489008200bc10780eb81fe1c443ad807f03f2075426784e5089e04cc3dd88c721de033c0a982710482129a03fc7110d3201fc8ae404f89ae071c85e40058282001477381b507da040478d80190b32069c07581071d5617cc20484d71e2e272c02785ca820306d41f68e93003216642458f15034e03ac0838ea70be6102426b8f1113960404027c3d507120d14167400587da013c0da80051ea1013e16481b507da001402781a71e49013e00c8599036a013c7b0400583be072c84f82051f561c4415f82c50be6426c235818d0972001403f802912f908161508205031a0a8c068909a8397081c00c834f034e03ac2f98fcf031a001401481ca840f006410341df8502077c14880291f4e39dc15f822885230c447d381932129077e14081df05920a420efc0190b32122c235831f15820f541c484530e76077c2a08563059f069c42542c98be603ae2cc80190a1a09c407583c305150a460d38fc88503122c01782af06360c4413384d70502103c84e42818b32006414883f5020d06d68388edb042e06d47a48489050106d6838821705920fb474581b501810b2e0158e9c8593050410b839b0b063e6415f8229057e1d6c3888a330336231c17584a7235620fa0eecef103ba36ca0a0c2770b2e0edc0a04217842e3b6a160c5c72109085e830821707da0b02163c1ed03aa2722160c201045a158483442bba17a0e648554217842e3d2206cc3c301b1085e00c8599034e03ac08381ed07ea085c7cc4045808a0d342c9815f0bfa0b041db8a6704ea291c17486da856f1e643d182ba854b00bc0148e4e8083122402041b59dbe170c76c407b87f600c40da807a851b0e441da822c850b0bcc1c890688433086474040fb81f638ca05fc0291cf5008e05f8022841f3f3412580c080870e4410780a900850a0612e906884f30fec27b424b8b863f0a123c5f108fe02da114c1d30e1e2964272877a844b170c11140c98062134c0644223834a0e5c116823904661cb43a6879d089108662e18e8481f7170c71b404f805e013a07cc021062603e407d8219094215ac19442118ac2421a0e2c593038908362e282c683ff00847a8418f86a2242a0a4c1f7129d050e019831a8277421c269909c802b07fc00a8143029216042c986f3039e0b7c15a813b044a033c13884f1031d040e0198102813b122c04e83810329082615085b2808b0d340224207859625ba0f7c5810589079615f828b0b021d220d3c0190b3203ac07f875b020e07e4104807f094e231c206414383fe1c4208cc017081602ac07d811881fb0fb407e410f8bfe0afc55a8643021e2964271883e81fb069c7f68df3203203f4093814281fb069c199813f099e0a8c07e81e483930f9421241a787da404c0e490172016069c802901909a63fb41ec87b906ea272c2309011040e40520e4d00b034e40141349018834f402c1af834f075e0fb480c81a7202e17e4256828b1ee60a8c26b81c9017205340f2d013068e40520e4c5551d72085479841a7a0160bc41f681a6838f0a0c2a441af845a11ac1ef82c8834f175421a41a38e2228cc3ad41938be60b120c1c5630ab613ba0b9c323065e080c16f4167868e1d4404b416580560012091c38f0245050e2ff81398722048e11590cf06d22bd40dc411586ba0dac1ea83f5079901c602c807114b104362cb81408173031405c410b84ce129a07ec333027e11ec01f40e78bfe061423c8251067103161f685d4818308b43e184890d52007205fc51308f2030205cc0bf01723fdc1f690191ee63cc4244854e817f3f7c05c90111fee12b480b82c50be6405451881ae817302e41eb900a817340147fb900b1fbe070405c8df11fd602961c880a481730e9c6f98fed1e620e4c0d1813f06ce092c3a98a4f144602fc06283a2814b0d9c11640a3805a3912047c02d04c9020e0198000809301243e04069851a011a02fc02d09a60f6c0348a7900bd013e23583a4809708b41ed87888093171c85a4021809e005c1e0834d0bfe00842c8804f002e0e1c0a18565092e242c23e87fb054a145402480a5047608fc12882b500a6142409d4021809600848558021009e0fb40258017069a242c87980830172023c2ff80e7014641f2073cfe301ce41040b2902a814705cc1f6816904420ea43a587531cfa181c730409d9016091a010c20d0041022601981c88103027c0864021809e0fb402580830042050c100808901ba020404e80a3200a17fc0c88e1e81470fb402582010066028c07e84d90306404a051c04f07da17fc2c8804b040200cc00b82f5014606446e540fd809e005c1a6890b006617fc1be81e51d050276040804b010600840278143011203741f6834d0402159424b8017013a012411c82d51216398a04ec04b01ba16440248033009e005c05190508103012c0418021009e050c04480dd07da17fc100808120d23fb41de803306c6067c70340818096020c24b8021009e050c2b280890092020481040898bfe))) (q (q (ReplayFast.packedGroup 6 0x170c07282328147169c84c409d87f60c1a04ac031014501fe1c68f4e80eb183c83c40618026096c03d815d00ea15f411e823b055602d4149806080eb004c12d807500f704d40f3857d042501d60ae826300ea018603080b480eb004c130824902d501a618583ab1f5d012e016804a80c324542da405f854a0b2c71f4035894a00d2027c0210231012619680e6808b17e414e4043801e0e72020c015000900e609e8038806f04f4566401f866604fc267831880170f5401b83d0800f3ae400c900b000a3f7c003800b0be6034420782bf04ce02847b990111be600bc000889880170fb400583bf20363fbc235826f1fdd002e005900720123fa42358ded04123dcc0f78357024e400c11a81b9037a1a5c3eb838920022b2430582410cb6129c2de85070e21002e07e801f001640542ea822d0e5a08e41a780411fde11ac485835d07aa0a8420c8f788083175411a9105045a3fb42358ae11ee607bc020400b9ff23ff47f38ff50d2e11ac2e1800b047208d43e191350fae2b845648f6b04821c442a684a680830d3439687c306ba0d6c22583d50712120c03a837e803f3fb480a8e5f00520af200cc021000f03f47fb40058032001c00f800500423fda00cc01f04ee17e42cb8019000a01041908045093202ec1f8837702c602b449640418bf2051c7f9401f800a03f200cc141088e001e0028eb9000a03f47fb80052016001c002900507da032480c4007834e00147b98f31202e402c7f6802f09160c4415781bf20290016002804904ee0c8421b80070bfe011400c801f08a2010a00cc0490b2e09dc00285ff064201042158989008a0a6c1e181ad026e066400c865b0906090435580dd02060084770816303b9012600283d700323a4c002804901ba006402780cb0c6617fc11c827d1da604e46d9404f80423b8406581051dd9012600c800500be012424685ff045a44ec03081c5009e3b740918f04809f061c054804e80c3017c00c848d045e20ac0028333027e133c15180611e363c340d58f1680c3001419984cf00321234116913b0bfe061c1fa83cf07aa013c2c986ab00c23c240b38f1080c33b7c75680990235013e247804e80bf0484002404f9db611d4781404980423b9a021c0ed016d006600283d7000a010c00c85ff0092032c7a9882300f501260028043003204847b28f2505121a3c21a404584ee0c8412281c280870014021827701ea126413b8321131204bc0b180ad07e20602021c00507ae001402280430032034c06582a10f6642f413c90aa808b00141f0800500860ccc09f84cf054608547e5404380320014010848f00860ebc1fd87e7067e1e7c38f804503660f5c247802115c6034c0898677153a2a64133863109a206a454d80630c3610a2022c021067e123c1a882c3057205b40698189022619dc54e8a9904ce18c40d48a9b0fd6243c2144043803200142ff8043008a095401781e11c3d011600c8005024201141f08333027e133c15182151f8501161f085ff008a170c09c823905423782022c333027e133c15182151f99010e83c9069000a04841f080190c1e3e641a584348033085c00c83af000a17fc12a80310bfe008413e845f2125007e00f8062803300640ff80048083032c002401f93120c0405880f28033001401090850bfe0ccc09f82c5099e0a8c10a80211f4d001600c8eff000a00c41f68019009206d2002c019000a428200cc0411d26010c00c8041000a007c78985f904ee08fc13d807e803f0a9c1c281950776007a00cc041003201147464019800a01040228e8f009e00b400c834d0795013e002804107da18cc0228e8f02f63a5a022c041000a05bc02180450b2e17e413b812d036208fc16e8019048236c41db8ab5056a01843198069053600cc12c83c3019e0d240ac8160808b0fb40218041036a001431980451dd63c6c1a685990032017c4858e46808b001402083ed0c66122c0218041000a06d40b782b305ce1354269804f1e31010e02080051de9010602080450716001402185f904ee04bc4118ab50129010e02080450716010c7b140958552034a022c041036a0014022812f012a3724411828c812b00140208045025e09dc2fc823f054642b4147807f857e034a022c07f0087010c020800507da208c0538f5280870014020848704ba387c0028041090e010c12e82010509010e19583b7078a034a020c04100863d4400c812d1ec5010e02080050086011404e90970bf209dc11f8ab5054609fc04a8214813b04bc84b40458082010c0da800507da384c074824f210642241cb81a5025a0bdc2204043808601140da8019025a027401881690f81027600c812d00ff00148554043836a0064096800507da38d400c812d057600c485290af044a42a2020c041036a00147a9820d1eb1010600281b509160104021859901d201fa021c043008206d400280d901d6027406d40eb81d600c484240eb862204ec0ca409d891605bc133827504e20abc03482bf0e2202740fc80310052033c2518e7481b3122c31680eb22da0ee40fe81b701b103ae1a6815f003205bc1338295055e01a41ab871103f205f41ee40e985824262021c041000a08040da848b00fe0064021407f82de426411682e706de0844027c19300d1010e316816f01d20a5c03482bf01f21c42020c48b000a0edc2fe816f04ce0abc1628068800b) (ReplayFast.packedGroup 6 0x3f2022c1010e9a00a2004ce1f0012000a011c0210046000c0308ff10bfe04ac7054023809e014200ac33309c217fc162813f008a00540114051827e0a8c19984cf07da01840108ffd03e63fe41a38ff4809f00840078e1280970fb4075404180c205bc2c6859a807b0aac15a80b0806b15941f280d8802b15ac19984db0136005200dc00303360aac16f823704ce037a00ac1fb00da019a008c0a321de076c1f1805502a6182408a400f807a000a004c5ff0255000e02c800f0082003c001801b0012175c03d80688013003c2828035002a079c0088657026a00245a0800d05ca05fc06782b502610056007801b000600540344035813e003a00dc00f013e003c158800f00a2079c0018095017e3bd2007c01b001e000c048903c8037000c047903c801f010c73440038006003c01a84e906f6012c3f083f30ac6006a01ac04f204e021c0018021009e00d47be82ef1ba500d600780030042013c169903505de365200dc021004600d406a400f8006063c010804f0036000c00783d109b6013c02e81e903aa01ec01080a901f6040423c80430e9a054c12083390bfe0612007c04f000601740ea8121001e416c1ea8057048e415c04b905080bb003c021818f0042073c2b8807300ba0f9c024801a80e701cc08f8076809715642ae84e50c71000e001804f208d004e05982030482265c2534003809e0d3c0018113204e004c15f8125010e01f402580a51ba601d416b846b0196415c48585f301420b847c140a586e63b2a03ec3ed20b6409c04387c300260afc0018113088e0d3c03a846b20ae01f44c782ed029a03a405280c11b8903a68189033027237da03ecf7d01823c72009d027051617cc0744003802603c4009903507da416c001858910fa02946fd812702ba374a001c00301823cf2001c38f010e01f4235800320ad004e0a580128227004c07d40f181e2407a069c0611ee5012e20580ab157a133c1ea80ad021a0e2488280d28027044c4b58013204e044c09d903d12d637a40078e59002e0f6c0948591009504ee0898de9157a087c1ea812982763f72089c061000d043e0308ff2821312dc05140e783da039a05ec48909ae02f2078c0c11e6d01e6710804b1b4101c62448112808701c408482bf0486010c52c853f03a62b7c03c877a8087042419582bf0486296429f84ef0a1e1444021870d09f20a6412b81e3019e03c438840718bfe04240948351121601c408740e9827a415a038c2ad0c860afc128833700e1012607c83330392144c02480b1819e078c0744029805202c2047c029011d05060148360827b00a40d7400b8052002a02dc02900b50276014809c827700a40a440a580520292025c029009504e60148222826f00a40dc41338052065a097c0290e49024e0148092817b00a405e405580520152096c02902ad04ae0148190824f00a42a941258052110200ec0290039048e01489aa823b00a417940e18052038208dc02905b5046601482a6822b00a413641138052094a086c029046901ee008825b00f5030601480c0821700a417d4105805206ea081c02903ed0406014823881ff00ac02c40fb81fa3f5a076c029095d039e014815a81bf07b406ec02915c9032601487c0816f00a416640b580520b42056c0290b55029e014822a814700a41194087805208b2040c58f0b0e034412f8991010d01d60148688807b00a40b84005800a01d47654005807a17fc0f5800480eb00a403080070bfe06446dd4063805201840038191046603246db403d807a3b2c00281d7007a3b2c0408004807b07cc0108f1100c6099c02c80ad1dc600f403a80a2807b00a4010822b218e018c13380a7015a3b8c11680b7021e00f2056c02900c2087400340a780c202b400340758052018400385ff045e087403a882b003e3c0201ec02900c2001c11990ef0bfe02c476b8e43007a3bc2031c02903520184003816f0bfe103c7888063046643bc0588f008147018406e803300c2001c77880b51da501d605180211dda028c76f80751e0d018e1208063014d02ce01480b2814f028c78a40639d9600a4053846100c6133c1a382a30642099c1198239226a43bc030800702a607540e640c58052127a051c02101463b4405180211dca008409080a31dc214841848461160e09f474f40a39db600a42fd81391b750236014827280eb00a4091405984ca00a61f6802880a3175c0aa40298052013e0208505024a027c2d0402981be03ec07680c508de03fc014802107da028a014c10101da03ec062846f07da0dc401480e7000200bc246804f014500a61f6810101da0314237807502061234014816f01f605cc07680c508de1cb41a7890b08320f54028835d00b211840f180430e1a090414c808d019e07b4095410381f60fb407580a2805300a410c410181da03ec062846f01ff0fb41778074818b018406240fb87da080207cc2ab03e903de86280f58482042a079c4ad1f5d03b61f680fa81d7079402740e9839e04740e840e784963f3205ac5ff0169039603080fc81b70f4452e83ce81b307641e840d3872a0192014c02905ad032e0658e9b00523932065c02b0afd032687780b0816f1cb489d84e90386018c2418461022902d60d082b70e9a15ba058c1a102a20872056c4151dad02a61e783d109b601b202dc23904ca0b540168fae8017002c02d40a78d2e)) (q (ReplayFast.packedGroup 6 0x24030816f080e02ac026844f221a120c254846100ca10ec22181c1092a021457c848103da0bf40ba400d8012000c005806102de003420383830742110c24a80e70109003600283ed0aba1594004801109de1fcc241834d001600347cc804d02860c6c0178ed2801b003434c8243109e004e05784a68023100c08340098022002c76d800500360064009800907da002c0c9804d1e920d4c834401b80320024060800b1e9100660028015801641c2009c005002200241f6800b002a021c14387b1003241cc19d8ed504f200c404e8013099e1a6408885af00dd00661f6800b0012021c3e180150022006476f84d309663a2a00cc08722760fb4005837900fd005600283ed0016004400a8ed320ce41b468a8d1920d63d1400480870f861c840308011000e122400e80bd00e2113c1fb83fd0026119423484cf0aae1a6437d800f0222031a00ac00b0012005400c8005001641c4002801507da035c01a80090022002c0608f4f1e963d1c26b816707aa036a00cc043000a3e4c0608f1e802b0024008800b002a017c06240158012006c03081a28023004400480610031004e0058f988023001400f85f9001601840088e011bd6365c70281db010e040418a874d1baa0c740a940118bf202ec01e828a80170084002800b0202004c6ed8015000a002c0128e2f017617e4009800300c237bc1f68e29004e0d3c025828b001200f430a8d9d1c4e004417140258026002c03083ed0c5a009400f804b004f009c0154025800a002c08080131bb600561508db480270014030800b1bde0afc02180d11b3a0094716400b8016005415f800300c2001c0b7875b03a6075410d8012802b3784001800b00c200b42fc8029002a021c1b98315016e363c6d9887d01420262016c0030016021c080802d023636fc0718da6805b000c6d48de500d6370a014c0610016001c04387c302020fb40048029005a3784001875b0e2207540f680b301ea0372016c2831b8221446df40298bf2000c005800900c212b400a858f0052011c0608dc28053000c00585f9095a00540048101050602dc6d9813d01023c4200ac0a321de01840038029010e018c1b98ddc8017000c1f6800b01d6002400a8087018212b42fc80bb051600f46c883151b85002e0018087001600b40048015006604640478d908067366c18a80f2805b002c043802d1b3600cc18a8de08067002c00b8033010d00b60058017010e1ec40168de100670afc0f780d1098601e2016c4d50e26048c6cf400b8b9a018400480fd0006005400483ed0016389408c8dce801717e4005806100860a7c05b80bd1b9100ae00282311c620cf470d4027800a38a41ec8e1a804b0044714402180060184007800700420afc38881ed020244d48628267046e09440294021804a008400480d300c2001c02d80b50066173472e402587da0084004806101d6008e00780068043018407e8105014e0e4400180210046040c1ac8503083e067c8678701218e0da416c8027004a0c5c0bc84a90a5a030c105802b006e00ec064402b800a327a011c391025a0392010c391026e000c072819f08ce118c230839101da021c08080ad020a0424242870304421d3489a83d507ea107c0bb83b30482009c012814f079e033401d80390dbe312200cc00f01f9002e02280028013001400c80230012010c7d3400980460024005800f0042008c004800b025e382a005c08700c23fc402180831ed5002600180210046021c08087c30086002c235802b005a003c2918e0f0012020470a402d87da0ebc030816f01723ff47958ff9131e0204077402b80c23dac0078dd680470084011802b00c2396c0078d98805700ac01680030eb61c440ea81ed020202cc89a80f6805b000c03084ad03261c447958ffb1ff207b4217402b80c200b47b5802b016900b600780ff1bad008e0028019821e003c00c40219bfa01840078fe6803f000c00ac009000a38aa004c015003e008401180611c1630546088ded010e050400440238042007c01183ed04d241fa011cdfd0043005400f8021005a008c0218dd703e23842011c061090e02dc0468022805b0184705848707da023471281270047010c14f4021802a007c03080211c16121c1f6808d1c4a049c08e8e1d053e0e241ab81ef02663722010c0211b320fb401683db05f23862010c3ed04d238da00fc0151c2e388c08c8dcc802b005400f8e170182373200fc0051c5d005600a8e12803300147064015800a042c7154009890e44ec3e18ab706d6220422784b10842149c27d839e800b111c0018061000a0ebc080827d0462028c87780a7218e00642fb8009002a2ad4120826702a60b1c8624019888e000c0308005075e0164019823102de0f4a00ac5ff0c8500260308018800b018401180fd00120fb42ff82c5010e003c00a80051c12379c1698da4802b000c09f82b50666136c2ff82c502de00841a8804906a90016001800901f20fb40c5803f021a20b405390c7219e003c080813f05460ccc26785ff058a008c0108351000a010400a801f022e2664135848f071207b404981cf009e089a00fc30302ca368a00ac0f907da062c01f801e800b002407c83ed031600fc086882d02021ce4199813f0546133c2ff82c5002a0014028808b003f3d8400f8f5880a33e647298fc900223f0a027c5e70339002601180610012) (ReplayFast.packedGroup 3 0x2801500c2002400083ed01d6001a000c00b00c200047f4800f1bfd00060068011001200042c880170006002c08080e1226a3e6400982670b5e4312009c4a7033609440a287108003001400485cd002e25ac00183ed001601840b784950032021c08087c3226a00040f78343075a05e40c182670026090a000c08700160224000401987da002c0308fef001e3822008c01100c2008a006c0610012003400b8007800e003c008c00b1c0d0036006800300160fb400485950b0201840f785910aba1b04008800702563e6408d8dae80230014005800307da029c86380870f8615942ae84f3083a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28686 : (runProg 6 (evenMask 217) (s28686,get4 s28686 0) p28686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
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
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h69 h73 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s28686 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3831,Z7540,(R u1 Z13 1)⟩,⟨(R u85 Z1188 85),Z5064,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2002 u55 55),(R (R Z5968 u68 68) u75 75),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2946,(R (R Z6841 u68 68) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R Z347 u69 69),Z4148,Z7769,(R Z347 u69 69)⟩,⟨(R u32 Z1419 32),Z5261,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2183 u98 98),(R (R Z6156 u55 55) u119 119),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3126 u57 57),(R (R (R Z7027 u55 55) u118 118) u119 119),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z692 u10 10),Z4461,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1581 32),Z5415,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6418,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,(R Z7158 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z969,Z4769,Z969,Z969⟩,⟨Z1813,Z5745,Z1813,Z1813⟩,⟨(R u113 Z2512 113),(R Z6686 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,Z7416,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z160,Z3863,(R Z7589 u98 98),Z160⟩,⟨(R u96 Z1236 96),Z5133,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),(R (R Z6012 u68 68) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2993,(R Z6860 u68 68),Z2993,Z2993⟩⟩,⟨⟨Z403,Z4223,(R (R Z7799 u55 55) u119 119),Z403⟩,⟨(R u96 Z1458 96),Z5298,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2238 u75 75),(R Z6268 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3175,Z7075,Z3175,Z3175⟩⟩,⟨⟨Z742,Z4581,Z742,Z742⟩,⟨(R u32 Z1642 32),Z5547,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),(R (R Z6550 u98 98) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3428,(R Z7298 u75 75),Z3428,Z3428⟩⟩,⟨⟨Z993,Z4804,Z993,Z993⟩,⟨Z1850,Z5787,Z1850,Z1850⟩,⟨Z2646,(R Z6728 u68 68),Z2646,Z2646⟩,⟨Z3649,Z7454,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z262,Z3882,Z7610,Z262⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z6051,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,Z6893,Z3035,Z3035⟩⟩,⟨⟨Z519,Z4289,Z519,Z519⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5348,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2274 112),Z6320,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3258 u119 119),(R Z7097 u98 98),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4639,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5624,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R (R Z6586 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,(R (R (R Z7328 u55 55) u75 75) u119 119),Z3460,Z3460⟩⟩,⟨⟨(R Z1038 u68 68),Z4904,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1891,Z5827,Z1891,Z1891⟩,⟨Z2680,(R Z6747 u68 68),Z2680,Z2680⟩,⟨Z3703,Z7478,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4009,(R (R (R Z7737 u55 55) u98 98) u119 119),(R Z298 u69 69)⟩,⟨(R u74 Z1347 74),Z5229,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2136,Z6117,Z2136,Z2136⟩,⟨Z3077,Z6957,Z3077,Z3077⟩⟩,⟨⟨Z628,Z4355,Z628,Z628⟩,⟨(R u96 Z1548 96),Z5389,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,Z6351,Z2332,Z2332⟩,⟨Z3319,Z7137,Z3319,Z3319⟩⟩,⟨⟨Z926,Z4715,Z926,Z926⟩,⟨Z1770,Z5695,Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z6636 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,(R (R (R Z7392 u55 55) u75 75) u119 119),Z3531,Z3531⟩⟩,⟨⟨(R u85 Z1122 85),Z4996,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1942,Z5862,Z1942,Z1942⟩,⟨(R Z2864 u55 55),(R (R (R Z6789 u55 55) u68 68) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3767,Z7498,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,Z7545,(R u65 Z23 65)⟩,⟨(R u32 Z1206 32),Z5069,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2014,(R (R Z5990 u68 68) u98 98),Z2014,Z2014⟩,⟨Z2965,(R (R Z6847 u68 68) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u69 69),Z4172,Z7774,(R Z352 u69 69)⟩,⟨(R u32 Z1430 32),Z5265,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,Z6164,Z2204,Z2204⟩,⟨Z3147,(R Z7055 u75 75),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z702 74),Z4505,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1601 96),Z5459,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),(R Z6432 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R (R (R Z7163 u55 55) u118 118) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z979,Z4773,Z979,Z979⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R (R Z6700 u55 55) u119 119),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3618,Z7420,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,(R Z7594 u98 98),(R u1 Z195 1)⟩,⟨(R u96 Z1244 96),Z5143,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R Z6022 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2997,(R (R Z6864 u68 68) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z498 74),Z4235,(R Z7810 u118 118),(R u74 Z498 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5304,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2243 48),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3182,Z7079,Z3182,Z3182⟩⟩,⟨⟨Z749,Z4601,Z749,Z749⟩,⟨(R u96 Z1646 96),Z5563,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),(R Z6560 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,(R Z7307 u75 75),Z3436,Z3436⟩⟩,⟨⟨Z1011,Z4825,Z1011,Z1011⟩,⟨(R (R Z1868 u68 68) u98 98),Z5807,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6733 u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3656,Z7458,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z285,Z3894,Z7615,Z285⟩,⟨(R (R Z1330 u10 10) u25 25),Z5189,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2105 u9 9),Z6071,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3043,Z6900,Z3043,Z3043⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4303,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5359,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),Z6328,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3262 u119 119),(R Z7102 u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4671,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5668,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2436 112),Z6596,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,(R (R (R (R Z7358 u55 55) u75 75) u98 98) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R u85 Z1070 85),Z4916,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1897,Z5834,Z1897,Z1897⟩,⟨Z2736,(R (R Z6771 u68 68) u75 75),Z2736,Z2736⟩,⟨Z3712,(R (R Z7483 u55 55) u119 119),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z310,Z4025,(R (R (R Z7744 u55 55) u98 98) u119 119),Z310⟩,⟨Z1369,Z5233,Z1369,Z1369⟩,⟨Z2142,(R Z6132 u98 98),Z2142,Z2142⟩,⟨Z3087,(R (R Z6967 u55 55) u119 119),Z3087,Z3087⟩⟩,⟨⟨(R Z644 u9 9),Z4385,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1558 96),Z5398,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,Z6374,Z2339,Z2339⟩,⟨Z3323,Z7142,Z3323,Z3323⟩⟩,⟨⟨(R Z932 u81 81),Z4721,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5704,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),Z6650,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3540,(R Z7401 u98 98),Z3540,Z3540⟩⟩,⟨⟨(R u85 Z1129 85),Z5020,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5866,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6793 u68 68),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3774,(R Z7523 u98 98),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3854,(R (R Z7553 u55 55) u119 119),(R u65 Z67 65)⟩,⟨(R u32 Z1215 32),Z5077,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u119 119),(R Z5997 u68 68),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6851 u68 68) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z366,Z4197,(R (R Z7783 u55 55) u119 119),Z366⟩,⟨(R u96 Z1444 96),Z5272,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2211,(R Z6238 u75 75),Z2211,Z2211⟩,⟨(R Z3156 u117 117),(R (R Z7063 u75 75) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z724,Z4533,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5480,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),(R Z6534 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3388,(R (R Z7167 u55 55) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R Z984 u81 81),Z4779,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1822,Z5775,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R (R Z6715 u68 68) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,(R Z7445 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,Z7599,(R u1 Z207 1)⟩,⟨(R u89 Z1284 89),Z5147,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2050 48),Z6032,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R Z6868 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z504 74),Z4241,(R (R (R Z7823 u55 55) u118 118) u119 119),(R u74 Z504 74)⟩,⟨(R u85 Z1500 85),Z5309,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2253 48),(R Z6288 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3208 u118 118),Z7086,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z774,Z4613,Z774,Z774⟩,⟨(R u96 Z1650 96),Z5576,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z6570,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3443,(R (R (R Z7316 u55 55) u75 75) u119 119),Z3443,Z3443⟩⟩,⟨⟨Z1017,Z4848,Z1017,Z1017⟩,⟨Z1873,Z5813,Z1873,Z1873⟩,⟨Z2671,(R Z6739 u68 68),Z2671,Z2671⟩,⟨Z3668,Z7468,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z289,Z3977,(R (R (R Z7623 u55 55) u118 118) u119 119),Z289⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5202,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2110,(R (R Z6088 u55 55) u119 119),Z2110,Z2110⟩,⟨Z3047,(R Z6941 u118 118),Z3047,Z3047⟩⟩,⟨⟨Z590,Z4331,Z590,Z590⟩,⟨(R u32 Z1530 32),Z5374,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2308,Z6338,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7128 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4689,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5679,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2462 48),Z6604,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3500,(R (R (R Z7366 u55 55) u75 75) u119 119),Z3500,Z3500⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4932,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5849,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2748,(R Z6779 u68 68),Z2748,Z2748⟩,⟨Z3758,Z7487,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z331,Z4041,(R (R (R Z7750 u55 55) u98 98) u119 119),Z331⟩,⟨(R u89 Z1388 89),Z5247,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2157,Z6142,Z2157,Z2157⟩,⟨Z3103,(R Z6994 u98 98),Z3103,Z3103⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4399,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5406,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,(R Z6384 u118 118),Z2343,Z2343⟩,⟨Z3328,Z7146,Z3328,Z3328⟩⟩,⟨⟨Z941,Z4742,Z941,Z941⟩,⟨Z1798,Z5721,Z1798,Z1798⟩,⟨(R u112 Z2484 112),Z6664,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3569,(R Z7406 u118 118),Z3569,Z3569⟩⟩,⟨⟨Z1165,Z5053,Z1165,Z1165⟩,⟨(R (R Z1975 u98 98) u118 118),Z5872,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2927 113),(R Z6800 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3810,Z7531,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3859,(R (R Z7563 u55 55) u119 119),(R u65 Z130 65)⟩,⟨(R u32 Z1221 32),Z5104,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),(R Z6002 u68 68),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2987,(R Z6855 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z379,Z4212,(R (R Z7793 u55 55) u119 119),Z379⟩,⟨(R u96 Z1451 96),Z5286,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2227,(R Z6258 u75 75),Z2227,Z2227⟩,⟨Z3164,Z7068,Z3164,Z3164⟩⟩,⟨⟨Z738,Z4559,Z738,Z738⟩,⟨(R u32 Z1627 32),Z5524,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2386 112),(R Z6539 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,Z7171,Z3395,Z3395⟩⟩,⟨⟨Z989,Z4783,Z989,Z989⟩,⟨Z1839,Z5779,Z1839,Z1839⟩,⟨(R u113 Z2617 113),(R Z6722 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3641,(R (R (R Z7449 u55 55) u98 98) u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z250,Z3878,Z7605,Z250⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5161,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2065 112),Z6046,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6885 u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4249,(R (R (R Z7845 u55 55) u118 118) u119 119),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 Z1505 89),Z5334,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2260 48),Z6298,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3233 u55 55),(R (R Z7091 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4625,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5597,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6578,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3449,(R Z7323 u75 75),Z3449,Z3449⟩⟩,⟨⟨Z1028,Z4875,Z1028,Z1028⟩,⟨Z1881,Z5823,Z1881,Z1881⟩,⟨Z2675,(R (R Z6743 u68 68) u118 118),Z2675,Z2675⟩,⟨Z3686,Z7473,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3993,(R (R Z7628 u55 55) u119 119),(R Z294 u69 69)⟩,⟨(R u89 Z1340 89),Z5211,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2131 u73 73),Z6110,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3051,Z6946,Z3051,Z3051⟩⟩,⟨⟨Z620,Z4341,Z620,Z620⟩,⟨(R u32 Z1534 32),Z5383,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,Z6346,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7132 u98 98) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z922,Z4705,Z922,Z922⟩,⟨(R (R Z1735 u2 2) u50 50),Z5686,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2472 112),Z6620,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R (R (R (R Z7388 u55 55) u75 75) u118 118) u119 119),Z3510,Z3510⟩⟩,⟨⟨Z1113,Z4946,Z1113,Z1113⟩,⟨Z1930,Z5858,Z1930,Z1930⟩,⟨(R Z2755 u50 50),(R Z6785 u68 68),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3762,Z7493,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z343,Z4097,(R (R (R (R Z7759 u55 55) u98 98) u118 118) u119 119),Z343⟩,⟨(R Z1411 u75 75),Z5255,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2166 74),(R Z6152 u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3108,Z7007,Z3108,Z3108⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4413,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),Z5411,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2347,Z6394,Z2347,Z2347⟩,⟨Z3337,Z7150,Z3337,Z3337⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4757,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1809,Z5738,Z1809,Z1809⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z6676 u55 55) u118 118) u119 119),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3577,Z7410,Z3577,Z3577⟩⟩,⟨⟨(R u85 Z1175 85),Z5059,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1988,(R Z5956 u68 68),Z1988,Z1988⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6815 u68 68),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,⟨Z3827,Z7536,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R Z7541 u118 118),(R u1 Z14 1)⟩,⟨(R Z1199 u119 119),Z5066,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2004,(R Z5970 u68 68),Z2004,Z2004⟩,⟨Z2958,(R (R Z6842 u68 68) u98 98),Z2958,Z2958⟩⟩,⟨⟨(R Z348 u69 69),Z4153,Z7770,(R Z348 u69 69)⟩,⟨(R u32 Z1424 32),Z5262,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,Z6158,Z2189,Z2189⟩,⟨(R Z3130 u57 57),(R Z7030 u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4489,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1582 32),Z5416,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6422,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3357,(R (R Z7159 u55 55) u119 119),Z3357,Z3357⟩⟩,⟨⟨Z970,Z4770,Z970,Z970⟩,⟨Z1814,Z5746,Z1814,Z1814⟩,⟨(R u113 Z2513 113),(R (R Z6692 u55 55) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,Z7417,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,Z3864,(R Z7591 u98 98),Z161⟩,⟨(R u96 Z1238 96),Z5137,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R (R (R Z6014 u55 55) u68 68) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2994,(R Z6861 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R Z404 u68 68),Z4229,(R (R Z7804 u55 55) u119 119),(R Z404 u68 68)⟩,⟨Z1466,Z5299,Z1466,Z1466⟩,⟨(R Z2239 u75 75),(R Z6270 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3177,Z7076,Z3177,Z3177⟩⟩,⟨⟨Z743,Z4583,Z743,Z743⟩,⟨(R u96 Z1643 96),Z5548,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,(R (R Z6552 u98 98) u118 118),Z2401,Z2401⟩,⟨Z3430,(R Z7300 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z999,Z4820,Z999,Z999⟩,⟨(R Z1865 u98 98),Z5788,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2647,(R Z6729 u68 68),Z2647,Z2647⟩,⟨Z3651,Z7455,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z263,Z3884,Z7611,Z263⟩,⟨Z1322,Z5185,Z1322,Z1322⟩,⟨(R u112 Z2074 112),(R Z6062 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3037,Z6895,Z3037,Z3037⟩⟩,⟨⟨Z522,Z4293,Z522,Z522⟩,⟨(R u89 Z1511 89),Z5353,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2275 112),Z6322,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3259 u119 119),Z7099,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4641,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1659,Z5649,Z1659,Z1659⟩,⟨(R u112 Z2433 112),(R (R Z6588 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3488,(R Z7330 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R Z1039 u68 68),Z4910,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1892,Z5829,Z1892,Z1892⟩,⟨(R u49 Z2686 49),(R (R Z6764 u68 68) u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3704,(R (R (R Z7479 u55 55) u118 118) u119 119),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z300,Z4013,(R Z7738 u98 98),Z300⟩,⟨(R u74 Z1350 74),Z5230,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2138,Z6118,Z2138,Z2138⟩,⟨Z3078,Z6963,Z3078,Z3078⟩⟩,⟨⟨Z633,Z4361,Z633,Z633⟩,⟨(R u96 Z1549 96),Z5391,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,(R Z6362 u98 98),Z2334,Z2334⟩,⟨Z3320,Z7139,Z3320,Z3320⟩⟩,⟨⟨Z927,Z4716,Z927,Z927⟩,⟨(R Z1786 u51 51),Z5696,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2477 112),(R (R Z6638 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3536,(R (R (R Z7393 u55 55) u75 75) u119 119),Z3536,Z3536⟩⟩,⟨⟨(R u85 Z1124 85),Z5001,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1943,Z5863,Z1943,Z1943⟩,⟨(R Z2865 u55 55),(R Z6790 u68 68),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3769,Z7499,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R (R Z7548 u55 55) u119 119),(R u65 Z27 65)⟩,⟨(R u32 Z1209 32),Z5070,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R (R Z5992 u68 68) u98 98),Z2016,Z2016⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6848 u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4173,Z7775,Z353⟩,⟨(R u32 Z1431 32),Z5266,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,Z6166,Z2205,Z2205⟩,⟨(R Z3152 u117 117),(R (R Z7058 u75 75) u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 Z703 74),Z4509,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1602 96),Z5464,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3382,(R Z7164 u118 118),Z3382,Z3382⟩⟩,⟨⟨Z980,Z4774,Z980,Z980⟩,⟨Z1819,Z5760,Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z6704,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,Z7421,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3869,(R Z7595 u98 98),(R u1 Z199 1)⟩,⟨(R u96 Z1245 96),Z5144,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R Z6024 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2998,(R (R (R Z6865 u55 55) u68 68) u119 119),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z500 74),Z4236,(R (R Z7813 u55 55) u119 119),(R u74 Z500 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5305,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2247 48),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3184,Z7080,Z3184,Z3184⟩⟩,⟨⟨(R Z771 u75 75),Z4605,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1647 96),Z5565,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R Z6561 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,(R Z7311 u75 75),Z3437,Z3437⟩⟩,⟨⟨Z1014,Z4839,Z1014,Z1014⟩,⟨(R Z1869 u68 68),Z5809,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2664,(R Z6734 u68 68),Z2664,Z2664⟩,⟨Z3658,Z7459,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z286,Z3902,Z7616,Z286⟩,⟨(R (R Z1331 u10 10) u25 25),Z5196,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6078,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3044,Z6932,Z3044,Z3044⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4305,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5360,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),(R Z6330 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,(R (R Z7103 u55 55) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z883,Z4673,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5669,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2437 112),Z6598,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R (R Z7359 u75 75) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4921,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1899,Z5836,Z1899,Z1899⟩,⟨Z2742,(R (R (R Z6774 u68 68) u75 75) u118 118),Z2742,Z2742⟩,⟨Z3721,(R (R Z7484 u55 55) u119 119),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z314,Z4029,(R Z7745 u98 98),Z314⟩,⟨Z1380,Z5234,Z1380,Z1380⟩,⟨Z2144,Z6134,Z2144,Z2144⟩,⟨Z3093,Z6968,Z3093,Z3093⟩⟩,⟨⟨Z647,Z4389,Z647,Z647⟩,⟨(R u96 Z1559 96),Z5401,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,Z6378,Z2340,Z2340⟩,⟨Z3325,Z7143,Z3325,Z3325⟩⟩,⟨⟨(R Z933 u81 81),Z4725,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5706,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),Z6652,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3542,Z7402,Z3542,Z3542⟩⟩,⟨⟨(R Z1147 u118 118),Z5024,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1972 u98 98),Z5869,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2892 u118 118),(R (R Z6796 u68 68) u98 98),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3793,(R Z7525 u98 98),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3855,(R (R (R Z7557 u55 55) u118 118) u119 119),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1216 32),Z5078,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R Z5998 u68 68),Z2025,Z2025⟩,⟨Z2978,(R (R (R Z6852 u55 55) u68 68) u119 119),Z2978,Z2978⟩⟩,⟨⟨Z372,Z4199,(R (R (R Z7787 u55 55) u118 118) u119 119),Z372⟩,⟨(R u96 Z1445 96),Z5280,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,(R Z6239 u75 75),Z2217,Z2217⟩,⟨(R Z3157 u117 117),(R (R (R Z7064 u55 55) u75 75) u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z735,Z4535,Z735,Z735⟩,⟨(R u96 Z1606 96),Z5501,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),(R Z6536 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,(R (R Z7168 u55 55) u119 119),Z3392,Z3392⟩⟩,⟨⟨(R Z985 u81 81),Z4780,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1828,Z5776,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6716 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,(R Z7446 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3874,(R Z7600 u118 118),(R u1 Z212 1)⟩,⟨(R u89 Z1287 89),Z5148,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2058 112),(R Z6038 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,(R (R (R (R Z6874 u55 55) u68 68) u118 118) u119 119),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z505 74),Z4243,(R (R Z7828 u55 55) u119 119),(R u74 Z505 74)⟩,⟨(R u85 Z1501 85),Z5312,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2254 48),(R Z6290 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3210 u118 118),Z7087,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z775 u75 75),Z4617,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1651 96),Z5581,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z6572,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3445,(R Z7318 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z1019,Z4854,Z1019,Z1019⟩,⟨Z1875,Z5814,Z1875,Z1875⟩,⟨Z2672,(R Z6740 u68 68),Z2672,Z2672⟩,⟨Z3670,(R Z7469 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z291,Z3981,(R Z7624 u118 118),Z291⟩,⟨(R u89 Z1337 89),Z5203,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2115,Z6092,Z2115,Z2115⟩,⟨Z3048,(R (R Z6942 u55 55) u119 119),Z3048,Z3048⟩⟩,⟨⟨(R Z591 u10 10),Z4333,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1531 32),Z5376,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,Z6340,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7129 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4693,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1723,Z5681,Z1723,Z1723⟩,⟨(R u48 Z2466 48),(R Z6610 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3505,(R (R (R Z7373 u55 55) u75 75) u119 119),Z3505,Z3505⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4940,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5850,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2749,(R Z6780 u68 68),Z2749,Z2749⟩,⟨Z3759,Z7488,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z332,Z4047,(R Z7753 u98 98),Z332⟩,⟨(R u89 Z1390 89),Z5248,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2158 u10 10),Z6146,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3104,(R (R (R Z6997 u55 55) u98 98) u119 119),Z3104,Z3104⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4401,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z5407,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,(R (R Z6386 u55 55) u119 119),Z2344,Z2344⟩,⟨Z3331,(R Z7147 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z957 u3 3),Z4745,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1799,Z5726,Z1799,Z1799⟩,⟨(R u112 Z2485 112),Z6668,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3572,(R (R Z7407 u55 55) u119 119),Z3572,Z3572⟩⟩,⟨⟨(R Z1169 u21 21),Z5055,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z5934 u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R (R Z6802 u55 55) u68 68) u119 119),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,⟨Z3813,Z7532,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3860,Z7565,(R (R Z139 u68 68) u75 75)⟩,⟨(R u96 Z1229 96),Z5122,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u119 119),(R Z6004 u68 68),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2988,(R Z6856 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z389,Z4215,Z7794,Z389⟩,⟨(R u96 Z1452 96),Z5289,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2229,(R Z6260 u75 75),Z2229,Z2229⟩,⟨Z3165,Z7069,Z3165,Z3165⟩⟩,⟨⟨Z739,Z4569,Z739,Z739⟩,⟨(R u32 Z1628 32),Z5526,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),(R Z6542 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,Z7172,Z3397,Z3397⟩⟩,⟨⟨Z990,Z4790,Z990,Z990⟩,⟨Z1841,Z5780,Z1841,Z1841⟩,⟨(R Z2626 u119 119),(R Z6723 u68 68),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3642,(R Z7451 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z251,Z3879,(R Z7607 u118 118),Z251⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5164,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6048,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3026,Z6886,Z3026,Z3026⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4255,(R Z7848 u118 118),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u85 Z1506 85),Z5336,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2261 48),(R Z6310 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,Z7092,Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4627,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5603,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6580,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,(R Z7325 u75 75),Z3452,Z3452⟩⟩,⟨⟨Z1030,Z4877,Z1030,Z1030⟩,⟨Z1885,Z5824,Z1885,Z1885⟩,⟨Z2676,(R (R (R Z6744 u55 55) u68 68) u119 119),Z2676,Z2676⟩,⟨Z3697,(R Z7474 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3995,(R (R Z7629 u55 55) u119 119),(R Z295 u69 69)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5213,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2133 u73 73),Z6113,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3052,Z6950,Z3052,Z3052⟩⟩,⟨⟨Z621,Z4345,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5385,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z6347,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7133 u55 55) u98 98) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z923,Z4707,Z923,Z923⟩,⟨(R (R Z1736 u2 2) u50 50),Z5692,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2473 112),Z6624,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,(R (R Z7389 u75 75) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z1114,Z4951,Z1114,Z1114⟩,⟨Z1931,Z5859,Z1931,Z1931⟩,⟨(R Z2756 u50 50),(R Z6786 u68 68),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3763,Z7494,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z344,Z4101,(R (R (R Z7763 u55 55) u98 98) u119 119),Z344⟩,⟨Z1413,Z5257,Z1413,Z1413⟩,⟨Z2168,(R (R Z6153 u55 55) u119 119),Z2168,Z2168⟩,⟨Z3109,(R (R Z7012 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z671,Z4433,Z671,Z671⟩,⟨(R u32 Z1578 32),Z5412,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),Z6398,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,Z7151,Z3339,Z3339⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4758,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1810,Z5740,Z1810,Z1810⟩,⟨(R u113 Z2506 113),(R Z6680 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,(R Z7413 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u85 Z1177 85),Z5060,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1990,(R Z5958 u68 68),Z1990,Z1990⟩,⟨(R u113 Z2936 113),(R Z6816 u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3828,Z7537,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3842,(R (R Z7542 u55 55) u119 119),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1201,Z5067,Z1201,Z1201⟩,⟨Z2007,(R Z5974 u68 68),Z2007,Z2007⟩,⟨Z2959,(R (R (R Z6843 u68 68) u98 98) u118 118),Z2959,Z2959⟩⟩,⟨⟨(R Z349 u69 69),Z4159,(R (R Z7772 u55 55) u119 119),(R Z349 u69 69)⟩,⟨(R u32 Z1425 32),Z5263,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2200,Z6160,Z2200,Z2200⟩,⟨(R Z3131 u57 57),(R (R Z7033 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z695,Z4493,Z695,Z695⟩,⟨(R u96 Z1599 96),Z5417,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6426,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3359,Z7161,Z3359,Z3359⟩⟩,⟨⟨Z971,Z4771,Z971,Z971⟩,⟨Z1815,Z5748,Z1815,Z1815⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6696 u55 55) u119 119),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3616,(R Z7418 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3865,(R (R Z7592 u98 98) u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z5141,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R (R (R Z6016 u55 55) u68 68) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2995,(R Z6862 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R Z405 u68 68),Z4231,Z7806,(R Z405 u68 68)⟩,⟨Z1482,Z5302,Z1482,Z1482⟩,⟨(R Z2240 u75 75),(R Z6272 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3180,(R Z7077 u118 118),Z3180,Z3180⟩⟩,⟨⟨Z747,Z4587,Z747,Z747⟩,⟨(R u96 Z1644 96),Z5558,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z6554 u55 55) u98 98) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,(R (R (R Z7303 u55 55) u75 75) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z1005,Z4823,Z1005,Z1005⟩,⟨(R (R Z1866 u68 68) u98 98),Z5801,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2648,(R Z6730 u68 68),Z2648,Z2648⟩,⟨Z3653,(R Z7456 u118 118),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z267,Z3885,(R Z7613 u118 118),Z267⟩,⟨(R (R Z1328 u10 10) u25 25),Z5186,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2076 112),Z6066,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3041,(R (R Z6897 u55 55) u119 119),Z3041,Z3041⟩⟩,⟨⟨Z531,Z4299,Z531,Z531⟩,⟨(R u85 Z1512 85),Z5355,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2279 112),Z6324,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3260,Z7100,Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4643,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5658,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2434 112),Z6590,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3489,(R (R Z7354 u75 75) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R Z1040 u68 68),Z4912,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1894,Z5831,Z1894,Z1894⟩,⟨(R u49 Z2687 49),(R (R Z6766 u68 68) u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3706,(R Z7481 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z308,Z4017,(R Z7740 u98 98),Z308⟩,⟨(R u74 Z1353 74),Z5231,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2139,Z6119,Z2139,Z2139⟩,⟨Z3080,Z6964,Z3080,Z3080⟩⟩,⟨⟨Z634,Z4367,Z634,Z634⟩,⟨(R u96 Z1556 96),Z5393,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,Z6366,Z2336,Z2336⟩,⟨Z3321,(R Z7140 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z930 u81 81),Z4719,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1787 u3 3),Z5697,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2478 112),(R (R Z6640 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3538,(R (R (R Z7394 u55 55) u75 75) u119 119),Z3538,Z3538⟩⟩,⟨⟨(R u85 Z1126 85),Z5007,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1954,Z5864,Z1954,Z1954⟩,⟨Z2866,(R Z6791 u68 68),Z2866,Z2866⟩,⟨Z3771,Z7500,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3849,Z7550,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1210 32),Z5071,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,(R Z5994 u68 68),Z2018,Z2018⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6849 u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4181,(R (R Z7778 u55 55) u119 119),Z354⟩,⟨(R u32 Z1432 32),Z5267,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2207,(R Z6234 u75 75),Z2207,Z2207⟩,⟨(R Z3153 u117 117),(R Z7059 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u74 Z715 74),Z4511,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1603 96),Z5476,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3384,(R Z7165 u118 118),Z3384,Z3384⟩⟩,⟨⟨Z982,Z4775,Z982,Z982⟩,⟨Z1820,Z5764,Z1820,Z1820⟩,⟨(R (R Z2574 u98 98) u118 118),Z6712,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3620,Z7422,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3870,(R Z7596 u98 98),(R u1 Z201 1)⟩,⟨(R u96 Z1247 96),Z5145,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R Z6026 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,(R Z6866 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z501 74),Z4237,(R (R Z7814 u55 55) u119 119),(R u74 Z501 74)⟩,⟨(R u89 Z1498 89),Z5306,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2248 48),(R Z6284 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3206 u118 118),Z7081,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z772 u75 75),Z4607,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1648 96),Z5573,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),(R Z6562 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3439,(R Z7313 u75 75),Z3439,Z3439⟩⟩,⟨⟨Z1015,Z4843,Z1015,Z1015⟩,⟨(R (R Z1870 u68 68) u98 98),Z5811,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2669,(R Z6735 u68 68),Z2669,Z2669⟩,⟨Z3661,Z7460,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z287,Z3938,Z7617,Z287⟩,⟨(R Z1333 u10 10),Z5197,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6084 u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3045,Z6933,Z3045,Z3045⟩⟩,⟨⟨Z565,Z4307,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5362,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),(R (R Z6334 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7104,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z894,Z4681,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),Z6600,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3496,(R (R Z7360 u75 75) u98 98),Z3496,Z3496⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4926,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1919 u69 69),Z5837,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2743,(R (R Z6777 u68 68) u75 75),Z2743,Z2743⟩,⟨Z3724,(R (R Z7485 u55 55) u119 119),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z320,Z4033,(R Z7747 u98 98),Z320⟩,⟨(R Z1381 u25 25),Z5236,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2150,Z6138,Z2150,Z2150⟩,⟨Z3100,Z6969,Z3100,Z3100⟩⟩,⟨⟨Z654,Z4391,Z654,Z654⟩,⟨(R u96 Z1560 96),Z5404,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,Z6380,Z2341,Z2341⟩,⟨Z3326,Z7144,Z3326,Z3326⟩⟩,⟨⟨(R Z934 u81 81),Z4731,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1796,Z5707,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R Z6656 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,Z7403,Z3564,Z3564⟩⟩,⟨⟨Z1148,Z5028,Z1148,Z1148⟩,⟨(R (R Z1973 u98 98) u118 118),Z5870,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 Z2921 113),(R Z6798 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3794,(R (R (R Z7527 u55 55) u98 98) u119 119),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3856,(R (R Z7561 u55 55) u119 119),(R u65 Z126 65)⟩,⟨(R u32 Z1218 32),Z5083,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2026 u119 119),(R Z5999 u68 68),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2984,(R Z6853 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z377,Z4205,(R (R Z7791 u55 55) u119 119),Z377⟩,⟨(R u96 Z1446 96),Z5281,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,(R Z6242 u75 75),Z2218,Z2218⟩,⟨Z3158,(R Z7065 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z736,Z4536,Z736,Z736⟩,⟨(R u96 Z1607 96),Z5505,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),(R Z6537 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,(R (R Z7169 u55 55) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R Z986 u81 81),Z4781,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1832,Z5777,Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R Z6718 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3637,(R Z7447 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z247,Z3875,(R (R Z7601 u55 55) u119 119),Z247⟩,⟨(R u89 Z1293 89),Z5151,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2061 112),Z6042,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,(R (R (R Z6879 u55 55) u68 68) u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4245,(R (R Z7829 u55 55) u119 119),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5327,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2255 48),Z6294,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,Z7088,Z3211,Z3211⟩⟩,⟨⟨Z777,Z4619,Z777,Z777⟩,⟨(R u96 Z1652 96),Z5585,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6574,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,(R Z7319 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z1022,Z4859,Z1022,Z1022⟩,⟨Z1879,Z5815,Z1879,Z1879⟩,⟨Z2673,(R Z6741 u68 68),Z2673,Z2673⟩,⟨Z3680,(R (R Z7470 u55 55) u119 119),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z292,Z3983,(R Z7626 u118 118),Z292⟩,⟨(R u89 Z1338 89),Z5204,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2121,Z6094,Z2121,Z2121⟩,⟨Z3049,Z6943,Z3049,Z3049⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4337,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1532 32),Z5377,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,Z6342,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7130 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z920,Z4697,Z920,Z920⟩,⟨(R Z1733 u50 50),Z5683,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2467 48),(R Z6612 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3506,(R (R (R Z7379 u55 55) u75 75) u119 119),Z3506,Z3506⟩⟩,⟨⟨Z1095,Z4942,Z1095,Z1095⟩,⟨Z1924,Z5854,Z1924,Z1924⟩,⟨Z2750,(R (R Z6783 u68 68) u98 98),Z2750,Z2750⟩,⟨Z3760,(R Z7491 u98 98),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z333,Z4067,(R (R (R Z7755 u55 55) u98 98) u119 119),Z333⟩,⟨(R u89 Z1397 89),Z5252,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2159 u10 10),Z6148,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3105,Z7001,Z3105,Z3105⟩⟩,⟨⟨(R Z668 u69 69),Z4407,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1575 32),Z5408,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,(R (R Z6388 u55 55) u119 119),Z2345,Z2345⟩,⟨Z3333,(R (R Z7148 u55 55) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z958 u51 51),Z4750,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1800,Z5727,Z1800,Z1800⟩,⟨(R u112 Z2487 112),Z6672,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3574,Z7408,Z3574,Z3574⟩⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5056,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1977,(R (R Z5938 u55 55) u119 119),Z1977,Z1977⟩,⟨(R u113 Z2930 113),(R (R Z6808 u68 68) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3823,(R Z7534 u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3861,Z7566,Z158⟩,⟨(R u96 Z1232 96),Z5127,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R Z6006 u68 68),Z2030,Z2030⟩,⟨Z2989,(R Z6857 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z395,Z4217,Z7795,Z395⟩,⟨(R u96 Z1456 96),Z5291,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,(R Z6264 u75 75),Z2236,Z2236⟩,⟨Z3166,(R Z7072 u98 98),Z3166,Z3166⟩⟩,⟨⟨Z740,Z4575,Z740,Z740⟩,⟨(R u32 Z1629 32),Z5529,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),(R Z6546 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3424,(R Z7294 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z991,Z4793,Z991,Z991⟩,⟨Z1843,Z5784,Z1843,Z1843⟩,⟨Z2628,(R Z6724 u68 68),Z2628,Z2628⟩,⟨Z3644,(R Z7452 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z256,Z3880,(R (R Z7608 u55 55) u119 119),Z256⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5173,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z6049,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3031,Z6888,Z3031,Z3031⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4275,(R (R Z7851 u55 55) u119 119),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u85 Z1507 85),Z5337,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2269 112),Z6314,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3235 u55 55),Z7093,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4629,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5621,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R Z6582 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,(R Z7326 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R Z1036 u68 68),Z4900,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1886,Z5825,Z1886,Z1886⟩,⟨Z2678,(R Z6745 u68 68),Z2678,Z2678⟩,⟨Z3699,(R (R Z7475 u55 55) u119 119),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3997,Z7631,(R Z296 u69 69)⟩,⟨(R u89 Z1342 89),Z5217,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2134 u73 73),Z6114,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3054,Z6951,Z3054,Z3054⟩⟩,⟨⟨Z622,Z4349,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5387,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,Z6349,Z2328,Z2328⟩,⟨Z3317,(R Z7135 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z924,Z4711,Z924,Z924⟩,⟨(R (R Z1737 u2 2) u50 50),Z5693,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2474 112),Z6626,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3527,(R (R Z7390 u75 75) u118 118),Z3527,Z3527⟩⟩,⟨⟨(R Z1116 u21 21),Z4957,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1934,Z5860,Z1934,Z1934⟩,⟨(R Z2759 u50 50),(R Z6787 u68 68),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3764,Z7495,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z345,Z4124,(R (R (R Z7764 u55 55) u98 98) u119 119),Z345⟩,⟨(R u32 Z1414 32),Z5258,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2169 74),(R (R Z6154 u55 55) u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3115,Z7025,Z3115,Z3115⟩⟩,⟨⟨Z679,Z4445,Z679,Z679⟩,⟨(R u32 Z1579 32),Z5413,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R Z6410 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R Z7153 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z967,Z4763,Z967,Z967⟩,⟨Z1811,Z5743,Z1811,Z1811⟩,⟨(R u113 Z2508 113),(R Z6682 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z7414,Z3591,Z3591⟩⟩,⟨⟨(R u85 Z1185 85),Z5061,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1995,(R Z5960 u68 68),Z1995,Z1995⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z6839 u68 68) u98 98),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,⟨Z3829,Z7538,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3845,Z7543,(R u65 Z19 65)⟩,⟨(R u32 Z1203 32),Z5068,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,(R Z5978 u68 68),Z2010,Z2010⟩,⟨Z2962,(R (R (R (R Z6844 u55 55) u68 68) u98 98) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R Z350 u69 69),Z4169,Z7773,(R Z350 u69 69)⟩,⟨(R u32 Z1426 32),Z5264,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,Z6162,Z2203,Z2203⟩,⟨Z3141,(R Z7054 u75 75),Z3141,Z3141⟩⟩,⟨⟨(R Z697 u10 10),Z4501,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1600 96),Z5453,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6428,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,Z7162,Z3372,Z3372⟩⟩,⟨⟨Z972,Z4772,Z972,Z972⟩,⟨Z1817,Z5757,Z1817,Z1817⟩,⟨(R u113 Z2550 113),(R (R Z6698 u55 55) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3617,(R (R Z7419 u55 55) u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3866,(R (R (R Z7593 u55 55) u98 98) u119 119),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z5142,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),(R Z6020 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2996,(R Z6863 u68 68),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z497 74),Z4233,(R (R (R Z7808 u55 55) u118 118) u119 119),(R u74 Z497 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5303,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R Z2241 u75 75),(R (R Z6276 u75 75) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3181,(R (R Z7078 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z748,Z4597,Z748,Z748⟩,⟨(R u96 Z1645 96),Z5560,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6556 u55 55) u98 98) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,(R Z7304 u75 75),Z3434,Z3434⟩⟩,⟨⟨Z1010,Z4824,Z1010,Z1010⟩,⟨(R (R Z1867 u68 68) u98 98),Z5803,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6732 u68 68) u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3654,(R (R Z7457 u55 55) u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3886,(R (R Z7614 u55 55) u119 119),(R Z270 u2 2)⟩,⟨(R Z1329 u25 25),Z5188,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z3042,Z6899,Z3042,Z3042⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4301,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1519,Z5357,Z1519,Z1519⟩,⟨(R u112 Z2280 112),Z6326,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3261 u119 119),Z7101,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4647,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5666,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2435 112),Z6594,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,(R (R (R Z7357 u75 75) u98 98) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R Z1041 u68 68),Z4915,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1896,Z5832,Z1896,Z1896⟩,⟨(R u49 Z2698 49),(R (R (R Z6769 u68 68) u75 75) u98 98),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3708,(R Z7482 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z309,Z4019,(R Z7741 u98 98),Z309⟩,⟨Z1360,Z5232,Z1360,Z1360⟩,⟨Z2141,(R Z6130 u98 98),Z2141,Z2141⟩,⟨Z3086,(R Z6966 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z639 u9 9),Z4383,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1557 96),Z5394,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,Z6370,Z2338,Z2338⟩,⟨Z3322,(R (R Z7141 u55 55) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R Z931 u81 81),Z4720,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5702,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2479 112),Z6648,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3539,Z7398,Z3539,Z3539⟩⟩,⟨⟨(R u85 Z1127 85),Z5015,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1959,Z5865,Z1959,Z1959⟩,⟨Z2885,(R Z6792 u68 68),Z2885,Z2885⟩,⟨Z3773,(R Z7522 u98 98),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3852,Z7551,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1212 32),Z5072,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,(R Z5996 u68 68),Z2021,Z2021⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6850 u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z4193,Z7781,Z356⟩,⟨(R u96 Z1440 96),Z5271,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z6236 u75 75),Z2209,Z2209⟩,⟨(R Z3155 u117 117),(R Z7060 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z721,Z4512,Z721,Z721⟩,⟨(R u96 Z1604 96),Z5478,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),Z6442,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3385,(R Z7166 u118 118),Z3385,Z3385⟩⟩,⟨⟨(R Z983 u81 81),Z4778,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1821,Z5765,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z6713 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,(R Z7444 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3871,Z7598,(R u1 Z205 1)⟩,⟨(R u89 Z1281 89),Z5146,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2048 48),Z6030,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,(R Z6867 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z502 74),Z4239,Z7817,(R u74 Z502 74)⟩,⟨(R u89 Z1499 89),Z5308,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2249 48),(R Z6286 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,Z7082,Z3207,Z3207⟩⟩,⟨⟨(R Z773 u75 75),Z4609,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1649 96),Z5574,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R Z6564 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3441,(R (R Z7315 u75 75) u118 118),Z3441,Z3441⟩⟩,⟨⟨Z1016,Z4846,Z1016,Z1016⟩,⟨Z1871,Z5812,Z1871,Z1871⟩,⟨Z2670,(R (R Z6738 u68 68) u98 98),Z2670,Z2670⟩,⟨Z3665,(R (R Z7464 u55 55) u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z288,Z3973,(R (R Z7619 u55 55) u119 119),Z288⟩,⟨(R u89 Z1335 89),Z5198,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6086 u55 55) u119 119),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3046,(R Z6936 u98 98),Z3046,Z3046⟩⟩,⟨⟨(R Z588 u10 10),Z4311,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1523 32),Z5368,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R (R Z6336 u55 55) u119 119),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7106,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4685,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5674,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),Z6602,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3498,(R (R Z7361 u75 75) u98 98),Z3498,Z3498⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4927,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5848,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2744,(R (R Z6778 u68 68) u75 75),Z2744,Z2744⟩,⟨Z3756,Z7486,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4035,(R Z7748 u98 98),(R Z326 u3 3)⟩,⟨(R Z1382 u25 25),Z5242,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2153,Z6140,Z2153,Z2153⟩,⟨Z3101,Z6970,Z3101,Z3101⟩⟩,⟨⟨Z660,Z4397,Z660,Z660⟩,⟨(R u96 Z1561 96),Z5405,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,(R Z6382 u118 118),Z2342,Z2342⟩,⟨Z3327,Z7145,Z3327,Z3327⟩⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨Z1797,Z5712,Z1797,Z1797⟩,⟨(R u112 Z2483 112),(R (R Z6660 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,Z7404,Z3566,Z3566⟩⟩,⟨⟨Z1154,Z5043,Z1154,Z1154⟩,⟨(R Z1974 u118 118),Z5871,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2924 113),(R Z6799 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3799,(R Z7530 u98 98),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3858,(R (R Z7562 u55 55) u119 119),(R u65 Z127 65)⟩,⟨(R u32 Z1219 32),Z5097,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),(R Z6000 u68 68),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2985,(R Z6854 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z378,Z4211,(R (R Z7792 u55 55) u119 119),Z378⟩,⟨(R u96 Z1450 96),Z5284,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,(R (R Z6254 u75 75) u98 98),Z2226,Z2226⟩,⟨Z3163,(R Z7067 u75 75),Z3163,Z3163⟩⟩,⟨⟨Z737,Z4545,Z737,Z737⟩,⟨(R u96 Z1608 96),Z5508,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R Z6538 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,Z7170,Z3394,Z3394⟩⟩,⟨⟨(R Z988 u81 81),Z4782,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1834,Z5778,Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R (R Z6721 u68 68) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3639,(R (R Z7448 u98 98) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z249,Z3877,Z7603,Z249⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5152,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2064 112),Z6044,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z6880 u55 55) u68 68) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4247,(R (R Z7839 u55 55) u119 119),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u89 Z1504 89),Z5330,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2259 48),Z6295,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3223,(R Z7090 u118 118),Z3223,Z3223⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4620,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5586,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6576,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3447,(R (R Z7322 u75 75) u98 98),Z3447,Z3447⟩⟩,⟨⟨Z1024,Z4862,Z1024,Z1024⟩,⟨Z1880,Z5816,Z1880,Z1880⟩,⟨Z2674,(R Z6742 u68 68),Z2674,Z2674⟩,⟨Z3683,Z7472,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z293,Z3989,(R (R Z7627 u55 55) u119 119),Z293⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5205,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2130,(R Z6108 u75 75),Z2130,Z2130⟩,⟨Z3050,Z6944,Z3050,Z3050⟩⟩,⟨⟨Z618,Z4339,Z618,Z618⟩,⟨(R u32 Z1533 32),Z5381,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,Z6345,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7131 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z921,Z4701,Z921,Z921⟩,⟨(R Z1734 u2 2),Z5684,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2471 48),(R (R Z6616 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3508,(R (R (R Z7384 u55 55) u75 75) u119 119),Z3508,Z3508⟩⟩,⟨⟨Z1108,Z4943,Z1108,Z1108⟩,⟨Z1929,Z5857,Z1929,Z1929⟩,⟨Z2754,(R Z6784 u68 68),Z2754,Z2754⟩,⟨Z3761,Z7492,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z336,Z4091,(R Z7758 u98 98),Z336⟩,⟨(R u89 Z1401 89),Z5253,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2162 u10 10),(R Z6149 u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3107,(R (R Z7005 u55 55) u119 119),Z3107,Z3107⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4411,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5409,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,Z6390,Z2346,Z2346⟩,⟨Z3335,Z7149,Z3335,Z3335⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4751,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1808,Z5733,Z1808,Z1808⟩,⟨(R u49 Z2501 49),(R (R (R Z6674 u55 55) u118 118) u119 119),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3575,Z7409,Z3575,Z3575⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5058,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1984,(R Z5954 u68 68),Z1984,Z1984⟩,⟨(R u113 Z2933 113),(R Z6809 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3826,(R (R Z7535 u55 55) u119 119),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3862,(R Z7588 u98 98),Z159⟩,⟨(R u96 Z1235 96),Z5132,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R Z6008 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2990,(R (R (R Z6859 u55 55) u68 68) u119 119),Z2990,Z2990⟩⟩,⟨⟨(R Z400 u68 68),Z4221,Z7796,(R Z400 u68 68)⟩,⟨(R u96 Z1457 96),Z5293,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2237 u75 75),(R Z6267 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3167,Z7073,Z3167,Z3167⟩⟩,⟨⟨Z741,Z4579,Z741,Z741⟩,⟨(R u32 Z1633 32),Z5537,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),(R Z6548 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3427,(R (R Z7297 u75 75) u98 98),Z3427,Z3427⟩⟩,⟨⟨Z992,Z4796,Z992,Z992⟩,⟨Z1844,Z5785,Z1844,Z1844⟩,⟨Z2645,(R (R Z6726 u68 68) u118 118),Z2645,Z2645⟩,⟨Z3647,Z7453,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z261,Z3881,Z7609,Z261⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5183,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),Z6050,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,(R Z6891 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z518,Z4277,Z518,Z518⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5338,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2273 112),Z6318,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3236 u55 55),Z7094,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4633,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5622,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R Z6584 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,(R (R Z7327 u75 75) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z1037,Z4903,Z1037,Z1037⟩,⟨Z1887,Z5826,Z1887,Z1887⟩,⟨Z2679,(R Z6746 u68 68),Z2679,Z2679⟩,⟨Z3701,Z7477,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4005,(R Z7734 u98 98),(R Z297 u69 69)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5225,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2135 u73 73),Z6115,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3075,(R (R Z6955 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z627,Z4353,Z627,Z627⟩,⟨(R u96 Z1547 96),Z5388,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨Z3318,(R Z7136 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z925,Z4713,Z925,Z925⟩,⟨Z1765,Z5694,Z1765,Z1765⟩,⟨(R u112 Z2475 112),Z6632,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,(R (R Z7391 u75 75) u118 118),Z3528,Z3528⟩⟩,⟨⟨(R Z1117 u21 21),Z4992,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1941,Z5861,Z1941,Z1941⟩,⟨Z2840,(R (R Z6788 u68 68) u118 118),Z2840,Z2840⟩,⟨Z3765,(R (R Z7497 u55 55) u119 119),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z346,Z4129,(R (R (R Z7765 u55 55) u98 98) u119 119),Z346⟩,⟨(R u32 Z1418 32),Z5259,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2172 74),(R (R Z6155 u55 55) u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3121,Z7026,Z3121,Z3121⟩⟩,⟨⟨Z680,Z4449,Z680,Z680⟩,⟨(R u32 Z1580 32),Z5414,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6414,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R (R Z7154 u55 55) u119 119),Z3351,Z3351⟩⟩,⟨⟨Z968,Z4768,Z968,Z968⟩,⟨Z1812,Z5744,Z1812,Z1812⟩,⟨(R u113 Z2509 113),(R Z6684 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,Z7415,Z3613,Z3613⟩⟩,⟨⟨(R u85 Z1186 85),Z5062,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1998 u55 55),(R (R Z5966 u68 68) u75 75),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z6840 u68 68) u98 98),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,⟨Z3830,Z7539,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28686 ok28686)
