import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s36564 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3539279) (lf 2113602) (lf 2113602)) (node (lf 3288719405) (lf 8855220860888101011472) (lf 3288719405) (lf 3288719405)) (node (lf 14027448463) (lf 9371846809433940754486) (lf 14027448463) (lf 14027448463)) (node (lf 201219084517454) (lf 1157552661676752978) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655849) (lf 8043555121041219354652) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 9371927887421373104206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310323383) (lf 891789699281633292) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870386419851410) (lf 1080949679992627228) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325179) (lf 9150485867354883948574) (lf 17114325179) (lf 17114325179)) (node (lf 14967070931) (lf 141296640294924) (lf 14967070931) (lf 14967070931)) (node (lf 1153061709118619870) (lf 8560181045397803286550) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 98967590600836) (lf 927843783054745658) (lf 98967590600836) (lf 98967590600836)) (node (lf 126458200129735) (lf 8855337969871575646252) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105561) (lf 1157532867514368038) (lf 2105561) (lf 2105561)) (node (lf 3440925) (lf 9076843034835289964626) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989886728896521) (lf 3490135) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686377) (lf 8043483061248158040088) (lf 16174686377) (lf 16174686377)) (node (lf 101553901283135817486237712) (lf 7527172404258653405242) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443662547) (lf 137449758998636) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854093) (lf 3506557) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622825) (lf 8043600157037493141532) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151126) (lf 9298239996915272777818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238745) (lf 7231925395697705566222) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 155037179789340) (lf 1116979577060089886) (lf 155037179789340) (lf 155037179789340)) (node (lf 2105535) (lf 9298239963929923944478) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 1044923633766301710) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 9076743931454231822374) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981531660455) (lf 1135019264605519939) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 110514274869385) (lf 7527109347266800336942) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 891810593559330866) (lf 16443547845) (lf 16443547845)) (lf 3522857))) (node (node (node (lf 900812294652559497) (lf 3260771) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1482805) (lf 8855256894083166552088) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 9371909862027747311674) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 882780301003620360) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674638256168252833928) (lf 918813493921603600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548349) (lf 9150566931048665137180) (lf 1548349) (lf 1548349)) (node (lf 8191327264458147414166) (lf 747686057956655112) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 945833994321805326) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 6375596055) (lf 927836086473351212) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 7379535391378320605224) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 141300398063636) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 891820485607211076) (lf 3211529) (lf 3211529))) (node (node (lf 15637749897) (lf 1080983764853276739) (lf 15637749897) (lf 15637749897)) (node (lf 14698537165) (lf 9150512897748741242926) (lf 14698537165) (lf 14698537165)) (node (lf 1621361844068098088) (lf 1157533969039278148) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3424565))) (node (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104730989123407757334) (lf 6715326497336932417564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 9371909869724328706120) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827109511223) (lf 7305586270103599759372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252047979033067543) (lf 1080947480969371672) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091061) (lf 7600842271570151194654) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 1125988426656464904) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 108858899480596) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270367) (lf 1116988373153112110) (lf 270367) (lf 270367)) (node (lf 1026937276696404100) (lf 9372062974519473537064) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 761945) (lf 1157522970835828758) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 9224471022924181962820) (lf 3277077) (lf 3277077))) (node (node (lf 1433647) (lf 8043483056850111528976) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 7822239241346715402292) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 1126007667640188996) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227975)))) (node (node (node (node (lf 9799024772) (lf 3227987) (lf 9799024772) (lf 9799024772)) (node (lf 7583703085) (lf 9371765723749927010320) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378695822) (lf 9371873831031705026614) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1974385) (lf 1108000967859552338) (lf 1974385) (lf 1974385))) (node (node (lf 96217938927759) (lf 3506553) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 7527055294175667142684) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 9372062995410194464846) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 8560235083095773691916) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84628054252200188107194376) (lf 774706001822973982) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 7896134291938117009438) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 1157562552583929868) (lf 1810525) (lf 1810525)) (node (lf 1153061708849987774) (lf 8560235088593331830806) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 125356406571140) (lf 1080966172667043898) (lf 125356406571140) (lf 125356406571140)) (node (lf 40136939708425) (lf 8855364991469339918380) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 1157540564095877158) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490079) (lf 1126015363751706706) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110510650499205) (lf 3440987) (lf 110510650499205) (lf 110510650499205)) (node (lf 168228903354419) (lf 7822131139562495524888) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 9150485882748046737466) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 1126035157578367094) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 3441023) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341811) (lf 7822257242551085383708) (lf 4228341811) (lf 4228341811)) (node (lf 135804250415303) (lf 9372063014101892137072) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 8560172033800502018062) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4093878293) (lf 783718698635870248) (lf 4093878293) (lf 4093878293)) (node (lf 2105533) (lf 7379481348182792060968) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 1098966829294845966) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 8560172053591711318066) (lf 3285391) (lf 3285391))) (node (node (lf 1384489) (lf 981897974504865859) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 9150422825756193669166) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 1044932980890206258) (lf 15638257863) (lf 15638257863)) (lf 3260715))) (node (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 12416622771) (lf 8043618169236979400728) (lf 12416622771) (lf 12416622771)) (node (lf 120410819158163) (lf 9371927876426256826426) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461525) (lf 9076689871766028861448) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 115460667523219) (lf 981863889644314640) (lf 115460667523219) (lf 115460667523219)) (node (lf 8389107771) (lf 9372080982320913285148) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 1157532865501102088) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501002938) (lf 882787994900283412) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 34636696838159) (lf 1135001672419401772) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857246274) (lf 9371783751342576058408) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967070935) (lf 141301337702420) (lf 14967070935) (lf 14967070935)) (node (lf 3260685) (lf 8560235113882099269700) (lf 3260685) (lf 3260685))) (node (node (lf 163831125229612) (lf 1117024657037197379) (lf 163831125229612) (lf 163831125229612)) (node (lf 14698520715) (lf 9371900848231422787630) (lf 14698520715) (lf 14698520715)) (node (lf 136904835915977) (lf 1157540566109143108) (lf 136904835915977) (lf 136904835915977)) (lf 3375425))) (node (node (node (lf 112710479093893) (lf 3441009) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642841255) (lf 7822131141761518780444) (lf 105015642841255) (lf 105015642841255)) (node (lf 51132995510293) (lf 9372026963314640552008) (lf 51132995510293) (lf 51132995510293)) (node (lf 1684415537923153974) (lf 7748380185467472363532) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 118207768879251) (lf 711654507528044572) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 8043591150937750011934) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 88520081440780) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975676) (lf 1044950569250865172) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319071) (lf 1080962874132160564) (lf 1319071) (lf 1319071)) (node (lf 12027664488512367419458) (lf 7600842279266732589100) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 729121) (lf 945844442500841494) (lf 729121) (lf 729121)) (node (lf 3277079) (lf 9002956972751445442630) (lf 3277079) (lf 3277079))) (node (node (lf 385039) (lf 7379409277394614468624) (lf 385039) (lf 385039)) (node (lf 12249124504285802504204) (lf 8855274923874838855732) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727060930637) (lf 945864782056669254) (lf 68727060930637) (lf 68727060930637)) (lf 3375433)))) (node (node (node (node (lf 1155205) (lf 3391829) (lf 1155205) (lf 1155205)) (node (lf 11879702701) (lf 7600977371862391160848) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 9150548930943806783542) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 1157559260223012968) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113811198828687) (lf 3244411) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639157) (lf 9371729701549977747484) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470487) (lf 9298239993616737894484) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372058511608756486326) (lf 9224317869750525509644) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7969822190145161576584) (lf 837756396606275614) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 8043735266125826129950) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 747686058359308302) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 8560172046994641551398) (lf 1056889) (lf 1056889))) (node (node (lf 161631296618535) (lf 927851479636181059) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135164195684672269221896) (lf 9372062976718496792620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 1098969579348983846) (lf 1990885) (lf 1990885)) (lf 3227943))) (node (node (node (lf 92919001391241) (lf 3408225) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617462112403) (lf 6641584554839210524696) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174948553) (lf 8855355991966666555450) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 891787497707831304) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 702640711203520528) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254873651) (lf 9150422815860589019164) (lf 8254873651) (lf 8254873651)) (node (lf 122609976631447) (lf 17247862817) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 9224254820455253835790) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127663781805736230924) (lf 918826688061136936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9150368779262130241576) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 1157562552718147598) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 7748524321546269409330) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678582280) (lf 1144027563506122819) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 7896107279136445759534) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1157559256599134258) (lf 15503777959) (lf 15503777959)) (lf 3506477))) (node (node (node (lf 42334217805837) (lf 3178861) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925874) (lf 7896161310237346398232) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 133605092909203) (lf 9372062984415078187066) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 9076743914961557405704) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46732801187861) (lf 1143993478645571600) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 6862963501421172195358) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 1157540562082611208) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 891820483057057812) (lf 2072701) (lf 2072701))) (node (node (lf 105014031999119) (lf 837765192699297838) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111478853765) (lf 9371846801737359360040) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038159) (lf 17247862804) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 9224317900536851087428) (lf 3244303) (lf 3244303))) (node (node (lf 1417261) (lf 1144050653250650179) (lf 1417261) (lf 1417261)) (node (lf 15772377227) (lf 8855419035764380090414) (lf 15772377227) (lf 15772377227)) (node (lf 128108474212521) (lf 107762944933956) (lf 128108474212521) (lf 128108474212521)) (lf 3506497))) (node (node (node (lf 7526974222789667537028) (lf 3178869) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802505322663) (lf 9150296715071022415900) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 9371900864724097204300) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672215) (lf 7305793435686459179020) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100615985488019) (lf 819740898585133084) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 9371765731446508404766) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 747686058225090572) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 7305793441184017317910) (lf 2089087) (lf 2089087))) (node (node (lf 12148121769) (lf 954863182198366262) (lf 12148121769) (lf 12148121769)) (node (lf 1468220762757849154) (lf 9371729710346070769708) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827025) (lf 88520753250326) (lf 1827025) (lf 1827025)) (node (lf 3490073) (lf 9224416980828165046342) (lf 3490073) (lf 3490073))) (node (node (lf 105015105872015) (lf 6420241635954756255760) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738501) (lf 9372080995515052818484) (lf 14832738501) (lf 14832738501)) (node (lf 1639378441600868428) (lf 108862456561734) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3490121)))) (node (node (node (node (lf 22541666230281) (lf 3359063) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 5829873772398985314328) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 9372026953419035902006) (lf 5436448785) (lf 5436448785)) (node (lf 140753663295664) (lf 1157562558757945448) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 927837191354318991) (lf 3391869) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622761) (lf 7822230220953321111580) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907479) (lf 9372026971011221946454) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445950812216) (lf 7748308128972945932302) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389981) (lf 954849988058832926) (lf 6107389981) (lf 6107389981)) (node (lf 1564861) (lf 8855419026968287068190) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 891801246435426318) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 7748524314949199642662) (lf 2105593) (lf 2105593))) (node (node (lf 127005338443943) (lf 1144024264971190339) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485861384) (lf 7896026214343152943150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 133056612319460) (lf 1125991177113255974) (lf 133056612319460) (lf 133056612319460)) (lf 3408169))) (node (node (node (lf 756688309946753156) (lf 3514795) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1089973376620331187) (lf 6715425574329711493144) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12470404365078758056002) (lf 9298086856935755857978) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 68727329169461) (lf 7748434226463977652232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6493974569610265067656) (lf 783705504496336912) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126004373065261234) (lf 8043699236229295472668) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804653068487) (lf 1157503178686709768) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936633724986) (lf 9002902898769591320590) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 990895282853224588) (lf 1144006672785104936) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 565315) (lf 7379517376979811090472) (lf 565315) (lf 565315)) (node (lf 8523604059) (lf 141298384551956) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 945853785531105330) (lf 3514795) (lf 3514795))) (node (node (lf 11342766217) (lf 1080981565829988419) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443769540) (lf 9298077843139431333934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 1157562555134066738) (lf 66528037642281) (lf 66528037642281)) (lf 3277107))) (node (node (node (lf 1207006484530167821) (lf 3342701) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 65424633258007) (lf 9372080980121890029592) (lf 65424633258007) (lf 65424633258007)) (node (lf 1089988771796639890) (lf 8855365006862502707272) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298262528114529304756) (lf 7748272099076415275020) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650343447) (lf 819738699561877528) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 9371720695450234617886) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 1098966828892192776) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366077) (lf 1107993268392067092) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 999903581619609750) (lf 954858784151855150) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125908377182341) (lf 9371909852132142661672) (lf 125908377182341) (lf 125908377182341)) (node (lf 14966972575) (lf 141303753916436) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 1098986069003436100) (lf 3457297) (lf 3457297))) (node (node (lf 11068532865974057410572) (lf 6420169578360718196752) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 128657491853450) (lf 9298239972726016966702) (lf 128657491853450) (lf 128657491853450)) (node (lf 136904835670185) (lf 1107993271278157892) (lf 136904835670185) (lf 136904835670185)) (lf 3293509))) (node (node (node (lf 7527046286980976582788) (lf 3228023) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9076653869361651925142) (lf 6862945485923151052828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206611) (lf 8855401038958056620110) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310421719) (lf 9076680866765797359628) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819742003801809042) (lf 927827290380328988) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341855) (lf 9297996769550045495326) (lf 8523341855) (lf 8523341855)) (node (lf 12765696389844770185298) (lf 891801246301208588) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8523800671) (lf 9002893895968383074326) (lf 8523800671) (lf 8523800671))) (node (node (lf 15369412777) (lf 1135007169977540662) (lf 15369412777) (lf 15369412777)) (node (lf 127008023109831) (lf 8043618180232095678508) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810641) (lf 1157560354231730198) (lf 1810641) (lf 1810641)) (node (lf 3277083) (lf 9224471024023693590598) (lf 3277083) (lf 3277083))) (node (node (lf 104465417232526) (lf 6862972500923845558288) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695823) (lf 9297996782744185028662) (lf 1695823) (lf 1695823)) (node (lf 8523751503) (lf 1157560357452955718) (lf 8523751503) (lf 8523751503)) (lf 3490125))))) (node (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 3288719377) (lf 9297942718657935556624) (lf 3288719377) (lf 3288719377)) (node (lf 14966972615) (lf 9371864823832450269238) (lf 14966972615) (lf 14966972615)) (node (lf 201219084517422) (lf 141301337915474) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573217476) (lf 9150666037728258162766) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204310192311) (lf 9002902897670079692812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13745439023113) (lf 1116978477548462108) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 7600977379558972555294) (lf 12819292335) (lf 12819292335)) (node (lf 16846151899) (lf 1098966829160628236) (lf 16846151899) (lf 16846151899)) (node (lf 1153061709118619838) (lf 891795196839772182) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 125356406571176) (lf 954865381221621818) (lf 125356406571176) (lf 125356406571176)) (node (lf 126458200178887) (lf 7600977387255553949740) (lf 126458200178887) (lf 126458200178887)) (node (lf 1777825) (lf 891803996489564198) (lf 1777825) (lf 1777825)) (node (lf 3490077) (lf 9224416987425234813010) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989886728962057) (lf 3539287) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686353) (lf 6420178589958019465240) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 7600959380553625829434) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 141304022384748) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 3539325) (lf 26939175854089) (lf 26939175854089)) (node (lf 1531963) (lf 9371765730346996776988) (lf 1531963) (lf 1531963)) (node (lf 103367511432038389123694614) (lf 9372026973210245202010) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812360920) (lf 7748434229762512535566) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 155037179789342) (lf 1134993975838007326) (lf 155037179789342) (lf 155037179789342)) (node (lf 1548473) (lf 9372026940224896368670) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 1157552657113350158) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 9224317884044176670758) (lf 3219847) (lf 3219847))) (node (node (lf 126455515512999) (lf 1144026463994478659) (lf 126455515512999) (lf 126455515512999)) (node (lf 128107132035271) (lf 7600896323561772761134) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007269) (lf 1157533967831318578) (lf 2007269) (lf 2007269)) (lf 3162411))) (node (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 9150404799263056248856) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605092925651) (lf 8855419042361449857082) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 9076680864566774104072) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013723795) (lf 927820693310562320) (lf 12013723795) (lf 12013723795)) (node (lf 4094124085) (lf 9298140883638609985564) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571222) (lf 1157516372826439688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138005018534075) (lf 9002956941965119864846) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 4228112399) (lf 981879282807103532) (lf 4228112399) (lf 4228112399)) (node (lf 11953868503918762827842) (lf 8043618178033072422952) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8523604047) (lf 108862456250388) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 9002902928456405270596) (lf 3293449) (lf 3293449))) (node (node (lf 8560118009301034123400) (lf 1117012562409111619) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15772278989) (lf 9298086850338686091310) (lf 15772278989) (lf 15772278989)) (node (lf 1621357445551554600) (lf 945863679390810145) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359031))) (node (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730988573316399126) (lf 7379409283991684235292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135158341) (lf 9298140907827865796680) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440148023) (lf 7748308127873434304524) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047979033116695) (lf 1116976278525206552) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12684992669) (lf 7895990176750040891422) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 1157562552315494408) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245789) (lf 1098987168514752532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270365) (lf 1135002771931029550) (lf 270365) (lf 270365)) (node (lf 1026937276964839556) (lf 9372080988917983051816) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 761937) (lf 882794047717539862) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 9224480030123436720196) (lf 3293461) (lf 3293461))) (node (node (lf 3154436111) (lf 9371648630159615164432) (lf 3154436111) (lf 3154436111)) (node (lf 59928551661581) (lf 9371765743541136310324) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 1157562556342026308) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260743)))) (node (node (node (node (lf 9463472261) (lf 3277139) (lf 9463472261) (lf 9463472261)) (node (lf 3288670225) (lf 8043618164838932889616) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 7896161326730020814902) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 1157560358258262098) (lf 7584194665) (lf 7584194665))) (node (node (lf 113810124972175) (lf 3539321) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825541145) (lf 7600842270470639566876) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254355) (lf 9372081009808703979598) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372063017957968232630) (lf 945832894810177548) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 828750302635278472) (lf 783713201077731358) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325167) (lf 8855364983772758523934) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 88520215658510) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 945838392368316438) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 1116994970222878778) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 9371873825534146887724) (lf 57729259986953) (lf 57729259986953)) (node (lf 2900034) (lf 1044926383820439590) (lf 2900034) (lf 2900034)) (node (lf 3522847) (lf 9224471030620763357266) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92919001325701) (lf 3490139) (lf 92919001325701) (lf 92919001325701)) (node (lf 168229171789875) (lf 8043492068447412797464) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 9298059835337991585850) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 1157562559697469558) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 3506559) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516155) (lf 7896044218846057807900) (lf 516155) (lf 516155)) (node (lf 119311441649815) (lf 9372081028500401651824) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 882783599538503694) (lf 2056315) (lf 2056315))) (node (node (lf 6241361941) (lf 819747495654899752) (lf 6241361941) (lf 6241361941)) (node (lf 1515697) (lf 7600842277067709333544) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 1157559254183215118) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 882803390747803698) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 1080977167783411779) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 9297996778346138517550) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1157552659529269298) (lf 15638257831) (lf 15638257831)) (lf 3309867))) (node (node (node (lf 24740957921293) (lf 3228009) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685058227) (lf 8855274908481676066840) (lf 12685058227) (lf 12685058227)) (node (lf 133604958691475) (lf 9150666026733141884986) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664461493) (lf 8560235080896750436360) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004497941) (lf 1080943082922860560) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 8043537107742221467678) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 891801246032773128) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034554964132026) (lf 891795194289242132) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882882575) (lf 1144008871808360492) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 7896107275837910876200) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 127554154201108) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 945863681135755332) (lf 3293453) (lf 3293453))) (node (node (lf 19998818348) (lf 1135039055815114819) (lf 19998818348) (lf 19998818348)) (node (lf 15772262539) (lf 8855401021365870575662) (lf 15772262539) (lf 15772262539)) (node (lf 128108608430249) (lf 1044942876494856260) (lf 128108608430249) (lf 128108608430249)) (lf 3408193))) (node (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 7895918118056491204636) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 9372062992111659581512) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684412239320891446) (lf 7305712370893166362636) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100615985504407) (lf 774704902311346204) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 7600878300367170224158) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 141296639574028) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 115455969345556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319069) (lf 1144013269854871604) (lf 1319069) (lf 1319069)) (node (lf 12027664488512367419458) (lf 8043564137036567134252) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 106390194915959185433296928) (lf 1157540563022135318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408153) (lf 9076743949046417866822) (lf 3408153) (lf 3408153))) (node (node (lf 3154436111) (lf 7526983229984559317008) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114897932) (lf 9371864822732938641460) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1157540566243360838) (lf 68727060930605) (lf 68727060930605)) (lf 3408201)))) (node (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 11879702697) (lf 9371864802941729341456) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 9371909859828724056118) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279994892218925104) (lf 1108013062487457896) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 783713206245908618) (lf 3277179) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639145) (lf 6715425576528734748700) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 9372026969911710318676) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 882783596853755918) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320454280) (lf 900806791725080606) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 499761) (lf 8043744273325080887326) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 1157516373229092878) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 882796793678037030) (lf 1056881) (lf 1056881))) (node (node (lf 161631833489447) (lf 1080973869248479299) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754491495030974873608) (lf 9372080991117006307372) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1925351) (lf 1157559255793827878) (lf 1925351) (lf 1925351)) (lf 3260711))) (node (node (node (lf 110511187435657) (lf 3440993) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816485367955) (lf 6715371531134182948888) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027399313) (lf 9371864826031473524794) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 7231799291609604079624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316511015053) (lf 711647910458277904) (lf 97316511015053) (lf 97316511015053)) (node (lf 1007675) (lf 9297996768450533867548) (lf 1007675) (lf 1007675)) (node (lf 135804116164807) (lf 141303619682337) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 7748524301755060109326) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120957017759884) (lf 927833887450095656) (lf 120957017759884) (lf 120957017759884)) (node (lf 2105521) (lf 9371729708147047514152) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 88520752545812) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 891810590002561074) (lf 3416479) (lf 3416479))) (node (node (lf 10920940896786848227336) (lf 1080980466318344259) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 119310502109321) (lf 8855337970971087274030) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108013067185733798) (lf 1107983375673507890) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3162419))) (node (node (node (lf 1206988891270283277) (lf 3195245) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1499191) (lf 8855401009271242670104) (lf 1499191) (lf 1499191)) (node (lf 133605361344659) (lf 9372080998813587701818) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513076) (lf 9224317867551502254088) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1243039680132481045) (lf 702645109250031640) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107741) (lf 7527046288075924013086) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 1044923633363648520) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 945863679390810132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122606218043535) (lf 900815587818102830) (lf 122606218043535) (lf 122606218043535)) (node (lf 125908377247941) (lf 9371864816135868874792) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 134151224066068) (lf 17114587351) (lf 17114587351)) (node (lf 3293455) (lf 9003056050843736145988) (lf 3293455) (lf 3293455))) (node (node (lf 7315267629) (lf 1144052852273938499) (lf 7315267629) (lf 7315267629)) (node (lf 128657491869900) (lf 9298140893534214635566) (lf 128657491869900) (lf 128657491869900)) (node (lf 136905372803273) (lf 141300398391364) (lf 136905372803273) (lf 136905372803273)) (lf 3522881))) (node (node (node (lf 7527046280383705464964) (lf 3277173) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135801968320663) (lf 9297870667660967264284) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 9372026965513663807564) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672183) (lf 7748515293456293724172) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118208171532435) (lf 837755297094647836) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 8043618172535514284062) (lf 4228309023) (lf 4228309023)) (node (lf 8255152219) (lf 1157516373094875148) (lf 8255152219) (lf 8255152219)) (node (lf 8523833463) (lf 7748515298953851863062) (lf 8523833463) (lf 8523833463))) (node (node (lf 11611218053) (lf 963870381587324982) (lf 11611218053) (lf 11611218053)) (node (lf 118211393167559) (lf 9371765739143089799212) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 141297311383574) (lf 2105567) (lf 2105567)) (node (lf 3522841) (lf 1098987168515063878) (lf 3522841) (lf 3522841))) (node (node (lf 855780697969049742) (lf 7600833256674315042832) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13758931085) (lf 8043618185729653817398) (lf 13758931085) (lf 13758931085)) (node (lf 1639378441600868396) (lf 141300532609094) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3539273)))) (node (node (node (node (lf 40133852274697) (lf 3408215) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 6641530511643681980440) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 9298276005921082507318) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011328954544) (lf 141303619682412) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837191354310794) (lf 3416479) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622745) (lf 8043591149838238384156) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 9298276023513268551766) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445145505848) (lf 7231871352502177021966) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107389983) (lf 963857187447791646) (lf 6107389983) (lf 6107389983)) (node (lf 1564857) (lf 9150566932148176764958) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 1157533965415399438) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 891803992932794406) (lf 2105585) (lf 2105585))) (node (node (lf 127005875314855) (lf 927853678659469379) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 9150404811357684154414) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 1157562554328760358) (lf 16443580645) (lf 16443580645)) (lf 3424553))) (node (node (node (lf 900803498022609028) (lf 3539297) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1089971177462849682) (lf 6862999526919656341528) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1522263958689046594) (lf 9371873833230728282170) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1675407238955171892) (lf 7305793433487435923464) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674566190327676371080) (lf 810727102260609040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 9371864809538799108124) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976533143) (lf 88519813005320) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140459) (lf 9076689875064563744782) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1302559) (lf 783720897659125804) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 8855256902879259574312) (lf 581699) (lf 581699)) (node (lf 6376087583) (lf 97867339808788) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 9224317890641246437426) (lf 3547567) (lf 3547567))) (node (node (lf 15637749927) (lf 1117010363385823299) (lf 15637749927) (lf 15637749927)) (node (lf 7969930299079227113608) (lf 9371864819434403758126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 891820483057057825) (lf 62129453998121) (lf 62129453998121)) (lf 3309875))) (node (node (node (lf 95117487743115) (lf 3162479) (lf 95117487743115) (lf 95117487743115)) (node (lf 65425170161703) (lf 6346391615862070296604) (lf 65425170161703) (lf 65425170161703)) (node (lf 1089990970819895442) (lf 9371873840927309676616) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298276040562678857908) (lf 882782497342128140) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47830836387863) (lf 837753098071392280) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 6715398556030482104350) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 1157559253780561928) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 1126007667169984532) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581619609742) (lf 963865983540813870) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1026937276964864197) (lf 9150666016837537234984) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587295) (lf 137449758998548) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 1107993268392394820) (lf 3490065) (lf 3490065))) (node (node (lf 11879686285) (lf 6641530507245635469328) (lf 11879686285) (lf 11879686285)) (node (lf 128657491869834) (lf 9372026949020989390894) (lf 128657491869834) (lf 128657491869834)) (node (lf 9150666052579048063176) (lf 1157560357318737988) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 8043537106642709839900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 9150548944137946316878) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421687) (lf 9224254819355742208012) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191877664914) (lf 954848888547205148) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325111) (lf 9371783745845017919518) (lf 12819325111) (lf 12819325111)) (node (lf 14832853203) (lf 945844441829752844) (lf 14832853203) (lf 14832853203)) (node (lf 8523800639) (lf 9076680872263355498518) (lf 8523800639) (lf 8523800639))) (node (node (lf 12148121733) (lf 1144014369366499382) (lf 12148121733) (lf 12148121733)) (node (lf 1035945575865450695) (lf 8855274919476792344620) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105565) (lf 1157562553255018518) (lf 2105565) (lf 2105565)) (node (lf 3293467) (lf 9224480031222948347974) (lf 3293467) (lf 3293467))) (node (node (lf 855780697969049742) (lf 7379481334988652527632) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 7896107283534492270646) (lf 5302181903) (lf 5302181903)) (node (lf 8523751471) (lf 1126008769299300422) (lf 8523751471) (lf 8523751471)) (lf 3539277))))) (node (node (node (node (node (lf 1204357) (lf 3162451) (lf 1204357) (lf 1204357)) (node (lf 3288703017) (lf 9371729694952907980816) (lf 3288703017) (lf 3288703017)) (node (lf 13893165199) (lf 7896134305132256542774) (lf 13893165199) (lf 13893165199)) (node (lf 201218144714798) (lf 1098993768604794962) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 1216014783430656015) (lf 3449251) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639543) (lf 9371720694350722990108) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269854716114) (lf 9298239990318203011150) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 135805189939383) (lf 9076689873965052117004) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84628054252200188107210772) (lf 1134992876326379548) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 8043699237328807100446) (lf 12819292319) (lf 12819292319)) (node (lf 16846119123) (lf 1157559254048997388) (lf 16846119123) (lf 16846119123)) (node (lf 9445881521099733975230) (lf 9076689879462610255894) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125355869667460) (lf 963872580610580538) (lf 125355869667460) (lf 125355869667460)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 1157533967026012198) (lf 2105553) (lf 2105553)) (node (lf 3359007) (lf 1098993765584830546) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432581) (lf 3359067) (lf 84122371432581) (lf 84122371432581)) (node (lf 1466419) (lf 6862900447727854010392) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 8043681238323460374586) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 1157560360539963508) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124083) (lf 7379535384781250838556) (lf 4094124083) (lf 4094124083)) (node (lf 119311441748167) (lf 9372081016405773746266) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 7305793436785970806798) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 1144001175226966046) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9372080983420424912926) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 88520216379406) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 7305793456577180106802) (lf 3227907) (lf 3227907))) (node (node (lf 126456052383911) (lf 954876376337989699) (lf 126456052383911) (lf 126456052383911)) (node (lf 114912455614601) (lf 8043618181331607306286) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876165) (lf 945853789087875122) (lf 1876165) (lf 1876165)) (lf 3195179))) (node (node (node (lf 1155211) (lf 3342691) (lf 1155211) (lf 1155211)) (node (lf 11363716799950966136882) (lf 9371765728147973521432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118211795902611) (lf 9150566947541339553850) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028021) (lf 9224254817156718952456) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 954842291477438480) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 9371927859933582409756) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 801729253485199368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501134042) (lf 9076743918260092289038) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 6375596047) (lf 1080958476085649452) (lf 6375596047) (lf 6375596047)) (node (lf 1459208065542299714) (lf 8855274917277769089064) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 6375989279) (lf 141300532297748) (lf 6375989279) (lf 6375989279)) (node (lf 3195149) (lf 9076689904751377694788) (lf 3195149) (lf 3195149))) (node (node (lf 3959808045) (lf 1135026961187029059) (lf 3959808045) (lf 3959808045)) (node (lf 13893214347) (lf 9371873826633658515502) (lf 13893214347) (lf 13893214347)) (node (lf 1621361843598065704) (lf 945863684692525124) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522871))) (node (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669491) (lf 7526983236581629083676) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 9371927884122838220872) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 7231871351402665394188) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421443301523) (lf 1134990677303123992) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091053) (lf 8855220868584682405918) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 725157614727577612) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245757) (lf 1107994367903711252) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 1144009971319988270) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 6862972516317008347180) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 891801246972297238) (lf 729169) (lf 729169)) (node (lf 3326229) (lf 8560235114981610897478) (lf 3326229) (lf 3326229))) (node (node (lf 385063) (lf 6346391609265000529936) (lf 385063) (lf 385063)) (node (lf 12249124504285802504260) (lf 7822257255745224917044) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9150666052578913616040) (lf 945864778902454305) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293511)))) (node (node (node (node (lf 1122437) (lf 3293523) (lf 1122437) (lf 1122437)) (node (lf 7583703081) (lf 7600959357463881646096) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 9371900852629469298742) (lf 5436465229) (lf 5436465229)) (node (lf 7584194641) (lf 1157562557281550418) (lf 7584194641) (lf 7584194641))) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639529) (lf 8043564128240474112028) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587159) (lf 9150548947436481200212) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 9002956940865608237068) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 972865490711134344) (lf 810734798842003486) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325151) (lf 9371873817837565493278) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 141296773791758) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 7305793449980110340134) (lf 1056895) (lf 1056895))) (node (node (lf 30239724216359) (lf 1135009369000796218) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 9298140892434703007788) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 1157552658723962918) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 9224480037820018114642) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 168229171806259) (lf 8855148807692109463576) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948557) (lf 9371846811632964010042) (lf 16174948557) (lf 16174948557)) (node (lf 16846315699) (lf 7231754255613330292744) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072136) (lf 3539327) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 483379) (lf 8043618171436002656284) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 9372081032898448162936) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 9002893891570336563214) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 4093878285) (lf 837761894164414504) (lf 4093878285) (lf 4093878285)) (node (lf 1515681) (lf 7895990182247599030312) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 1157560353694859278) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 9076680887656518287410) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128457) (lf 1117005965339246659) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 9371783754641110941742) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 97867340283954) (lf 16577781959) (lf 16577781959)) (lf 3326251))) (node (node (node (lf 42333143965709) (lf 3309929) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443154611) (lf 9371864807339775852568) (lf 16443154611) (lf 16443154611)) (node (lf 133605361377491) (lf 9298239979323086733370) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 945830695786921992) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190542357) (lf 1116971880478695440) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 9150341752166807830558) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 1157533965012746248) (lf 8120901719) (lf 8120901719)) (node (lf 9298289549712696230074) (lf 882796790993436692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52231030431767) (lf 810743594935025710) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840344261) (lf 8855337967672552390696) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 141302814277652) (lf 17114587355) (lf 17114587355)) (node (lf 3162383) (lf 9002956971651933814852) (lf 3162383) (lf 3162383))) (node (node (lf 19998916652) (lf 1144046255204073539) (lf 19998916652) (lf 19998916652)) (node (lf 15772377295) (lf 9150548926545760272430) (lf 15772377295) (lf 15772377295)) (node (lf 136905372803301) (lf 1157552660737228868) (lf 136905372803301) (lf 136905372803301)) (lf 3440961))) (node (node (node (lf 112711552966797) (lf 3506545) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968418983) (lf 8043492070646436053020) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 9372081006510169096264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1684415537855774774) (lf 7748434228663000907788) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 118208171548823) (lf 783712101566103580) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 8043600158137004769310) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 725162012774154252) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606779068) (lf 7231871356900223533078) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319065) (lf 837769590745808950) (lf 1319065) (lf 1319065)) (node (lf 1468216364308684866) (lf 8855220876281263800364) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1827037) (lf 1044923634303172630) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 9224317901636362715206) (lf 3424537) (lf 3424537))) (node (node (lf 4228243471) (lf 8043492064049366286352) (lf 4228243471) (lf 4228243471)) (node (lf 14027432133) (lf 9298140896832749518900) (lf 14027432133) (lf 14027432133)) (node (lf 62129722466349) (lf 1044943976006484038) (lf 62129722466349) (lf 62129722466349)) (lf 3424585)))) (node (node (node (node (lf 1613957) (lf 3473749) (lf 1613957) (lf 1613957)) (node (lf 11879702673) (lf 9372026932528314974224) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 9298140897932261146678) (lf 5436448841) (lf 5436448841)) (node (lf 140753663492304) (lf 1157560359734657128) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 927828394321764490) (lf 3342715) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639129) (lf 6862999529118679597084) (lf 12416639129) (lf 12416639129)) (node (lf 47834326425623) (lf 9372081013107238862932) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 891790796242714638) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959676957) (lf 918821190502998046) (lf 3959676957) (lf 3959676957)) (node (lf 466993) (lf 8855401012569777553438) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 801729253887852558) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 9076680881059448520742) (lf 2105599) (lf 2105599))) (node (node (lf 161631833538599) (lf 1117002666804314179) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527523827993837576) (lf 6863008546213539004462) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990887) (lf 1107976778603741222) (lf 1990887) (lf 1990887)) (lf 3309863))) (node (node (node (lf 110512261177481) (lf 3473761) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816619585683) (lf 6862963498122637312024) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948497) (lf 8043708259921224646714) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 7748308125674411048968) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059469) (lf 756683906732064784) (lf 114908697059469) (lf 114908697059469)) (node (lf 104466222637234) (lf 9371783744745506291740) (lf 104466222637234) (lf 104466222637234)) (node (lf 118211661586583) (lf 1157502079175065608) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936701104186) (lf 8560181040999756775438) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 120958896832669) (lf 1080956277062393896) (lf 120958896832669) (lf 120958896832669)) (node (lf 2105505) (lf 7822230227550390878248) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 141297310679060) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 9002902918560800620594) (lf 3449251) (lf 3449251))) (node (node (lf 11879653543) (lf 1144030862041055299) (lf 11879653543) (lf 11879653543)) (node (lf 128106595131529) (lf 9150485876150976970798) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1157560356110778418) (lf 1908841) (lf 1908841)) (lf 3195187))) (node (node (node (lf 1207006483456327693) (lf 3244397) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 30239992635415) (lf 9371909843336049639448) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089990970954121427) (lf 8855355999663247949896) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298276040563618382004) (lf 7231763265011608305676) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1243039680132513813) (lf 711652308504789016) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107381) (lf 8043555122140730982430) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 1157552656710696968) (lf 5973385241) (lf 5973385241)) (node (lf 68727732019293) (lf 1044942872669356052) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 855771900802154638) (lf 918829986596020270) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 117111747289221) (lf 8855401018067335692328) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 141303619682324) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 9076843027138708570180) (lf 3408145) (lf 3408145))) (node (node (lf 7315365933) (lf 5756068777307456864272) (lf 7315365933) (lf 7315365933)) (node (lf 119860593524874) (lf 9371927869829187059758) (lf 119860593524874) (lf 119860593524874)) (node (lf 136905372803241) (lf 1098986072023400516) (lf 136905372803241) (lf 136905372803241)) (lf 3547567))) (node (node (node (lf 7527046286980976582794) (lf 3342709) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7010591510958326464662) (lf 9371657643955939688476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771155) (lf 9372062994310682837068) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775440055) (lf 882782500026875916) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118209782145171) (lf 900805692213452828) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 8855274911780210950174) (lf 8523341879) (lf 8523341879)) (node (lf 8255168603) (lf 801729253753634828) (lf 8255168603) (lf 8255168603)) (node (lf 8523833439) (lf 8560172038198548529174) (lf 8523833439) (lf 8523833439))) (node (node (lf 15369347241) (lf 1080963973643788342) (lf 15369347241) (lf 15369347241)) (node (lf 127007486189767) (lf 7527109346167288709164) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 1098966829831716886) (lf 1826977) (lf 1826977)) (node (lf 3195163) (lf 1107994367904022598) (lf 3195163) (lf 3195163))) (node (node (lf 104465417232550) (lf 9371720687753653223440) (lf 104465417232550) (lf 104465417232550)) (node (lf 14832738445) (lf 8855274924974350483510) (lf 14832738445) (lf 14832738445)) (node (lf 1639371844329504812) (lf 1098987171535028294) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3391821)))) (node (node (node (node (lf 40134926016521) (lf 3424599) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686381) (lf 6862891440528599253016) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 9372062982216054931510) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 135250735710316) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 9371756723147742019612) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151174) (lf 9372062999808240975958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955257345633878072) (lf 7305658328797149446158) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 155035032076316) (lf 981871586225709086) (lf 155035032076316) (lf 155035032076316)) (node (lf 1564849) (lf 9298140884738121613342) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 945844441963970574) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 945847188461338662) (lf 3162371) (lf 3162371))) (node (node (lf 127005875364007) (lf 981896874993221699) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 9297978763947629002798) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 882803394304573490) (lf 15638241477) (lf 15638241477)) (lf 3457321))) (node (node (node (lf 900812294115631236) (lf 3195235) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1089973376486105234) (lf 7379517368183718068248) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1522266157712302146) (lf 8043735281518988918842) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104664576213) (lf 7748515291257270468616) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674638256168252850316) (lf 837748700024881168) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 137451571470514) (lf 8043735265026314502172) (lf 137451571470514) (lf 137451571470514)) (node (lf 135804116066455) (lf 141296371138568) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067229371) (lf 9224263827654508593166) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 2080563215) (lf 837764093187670060) (lf 2080563215) (lf 2080563215)) (node (lf 680003) (lf 9150404808059149271080) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 141299189956628) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 7748524331441874059332) (lf 3383707) (lf 3383707))) (node (node (lf 128104447402121) (lf 1135024762163740739) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 7896134300734210031662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 891820489163980868) (lf 66527500509225) (lf 66527500509225)) (lf 3326259))) (node (node (node (lf 112709673787531) (lf 3211631) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633159703) (lf 6420178592157042720796) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089990970954113170) (lf 8855401035659521736776) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2023543) (lf 891789696731086860) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 927825091357073432) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 6862972508620426952734) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 1107974028146950152) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 945864778902454292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 981880382318731310) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 954875284611965060) (lf 9298239969427482083368) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9371950412022486253726) (lf 141304022384660) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522833) (lf 1126007667170312260) (lf 3522833) (lf 3522833))) (node (node (lf 12684992653) (lf 6862891436130552741904) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 9372062977818008420398) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 1126007667169984545) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162439))) (node (node (node (lf 25840603766799) (lf 3277175) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651826838) (lf 6862963500321660567580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 9371909873022863589454) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 7748524300655548481548) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386017198226) (lf 963856087936163868) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325103) (lf 7600959365160463040542) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 1157540562351046668) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 9224254824853300346902) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15369412781) (lf 900822184887869498) (lf 15369412781) (lf 15369412781)) (node (lf 117661570236615) (lf 9297996777246626889772) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810593) (lf 1157522971909570598) (lf 1810593) (lf 1810593)) (node (lf 3375389) (lf 1044950569519480914) (lf 3375389) (lf 3375389))) (node (node (lf 104465350049934) (lf 7527055287578597376016) (lf 104465350049934) (lf 104465350049934)) (node (lf 12322848423588720590862) (lf 8855337975369133785142) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 7583948847) (lf 1157562556476244038) (lf 7583948847) (lf 7583948847)) (lf 3359055))))) (node (node (node (node (node (lf 1204363) (lf 3195219) (lf 1204363) (lf 1204363)) (node (lf 3288702993) (lf 7379517363785671557136) (lf 3288702993) (lf 3288702993)) (node (lf 14966972559) (lf 9150512902146787754038) (lf 14966972559) (lf 14966972559)) (node (lf 201219084238894) (lf 1157559258746617938) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 1216014783430770703) (lf 3473785) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 6862972507520915324956) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716100) (lf 9372026966613175435342) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372063017957968363734) (lf 9224263826554996965388) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 84628054252200188107210760) (lf 1144000075715338268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 9371864810638310735902) (lf 17114325175) (lf 17114325175)) (node (lf 1126021967399051474) (lf 1157560353560641548) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153061709118423230) (lf 9224263832052555104278) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 125356406538372) (lf 981886979388497978) (lf 125356406538372) (lf 125356406538372)) (node (lf 57729259987013) (lf 9371864818334892130348) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 945847192018108454) (lf 1712289) (lf 1712289)) (node (lf 3408159) (lf 1108000964973789266) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92918464454789) (lf 3391835) (lf 92918464454789) (lf 92918464454789)) (node (lf 32439284441139) (lf 7600770210677578252312) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 8855337977568157040698) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 1157562559563251828) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 3383707) (lf 44531361882121) (lf 44531361882121)) (node (lf 499771) (lf 7527109337371195686940) (lf 499771) (lf 499771)) (node (lf 135804250415315) (lf 9298276037806919712880) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 7748515294555805351950) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1946329101) (lf 774711499381112872) (lf 1946329101) (lf 1946329101)) (node (lf 1548449) (lf 6862972514117985091624) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 141296774512654) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 7748515314347014651954) (lf 3252619) (lf 3252619))) (node (node (lf 126456052433063) (lf 963883575726948419) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107668906183) (lf 8855274920576303972398) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 1157540564901183538) (lf 16577798375) (lf 16577798375)) (lf 3244331))) (node (node (node (lf 1171595) (lf 3178857) (lf 1171595) (lf 1171595)) (node (lf 11363716799950966136852) (lf 7822257240352062128152) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 133605361361107) (lf 9298140900131284402234) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641074869) (lf 7748524298456525225992) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161436819) (lf 963849490866397200) (lf 14161436819) (lf 14161436819)) (node (lf 4094124061) (lf 9372026939125384740892) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 882794046778015752) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134010) (lf 9224317870850037137422) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6375858207) (lf 1116987273641484332) (lf 6375858207) (lf 6375858207)) (node (lf 1459212463588810818) (lf 9150422822457658785832) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 8523603999) (lf 115459526115348) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 9224263857341322543172) (lf 3244301) (lf 3244301))) (node (node (lf 163831125229612) (lf 1144034160575987779) (lf 163831125229612) (lf 163831125229612)) (node (lf 15772377293) (lf 9150539919346505515054) (lf 15772377293) (lf 15772377293)) (node (lf 132506789404841) (lf 945863682545041476) (lf 132506789404841) (lf 132506789404841)) (lf 3350935))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 7600770212876601507868) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 9298239987019668127816) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537923154006) (lf 7305658327697637818380) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 100615582834835) (lf 1143997876692082712) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091037) (lf 7822230222052832739358) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 1157503178955145228) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606975708) (lf 1126008766681628692) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270353) (lf 837768491234181172) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 7527055302971760164908) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 1157533965952270358) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 945864780647383110) (lf 3211543) (lf 3211543))) (node (node (lf 516143) (lf 6862900443329807499280) (lf 516143) (lf 516143)) (node (lf 12249052440094493409292) (lf 8043618184630142189620) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2056427) (lf 945864784204152902) (lf 2056427) (lf 2056427)) (lf 3342663)))) (node (node (node (node (lf 13221568645) (lf 3342675) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 9150485859658302554128) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 8855401025763917086774) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695761) (lf 141302814310504) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938911371) (lf 3219847) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639513) (lf 8855220867485170778140) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907539) (lf 9150666041026793046100) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957162926262) (lf 9076743917160580661260) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 972878685320454294) (lf 819741998096760862) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 516153) (lf 7896161313535881281566) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 725162012908371982) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 7748515307749944885286) (lf 1056893) (lf 1056893))) (node (node (lf 1324087980348211239) (lf 1144016568389754938) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485877828) (lf 9372026947921477763116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 141298385125414) (lf 1925349) (lf 1925349)) (lf 3211559))) (node (node (node (lf 110512261111941) (lf 3375457) (lf 110512261111941) (lf 110512261111941)) (node (lf 102816619602099) (lf 9371657641756916432920) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 8043699252721969889338) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 7748272096877392019464) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849055752) (lf 684626312694005776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8254873651) (lf 8855274910680699322396) (lf 8254873651) (lf 8254873651)) (node (lf 135804653068499) (lf 10805583892) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 9076680867865308987406) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6241361933) (lf 900812289283219496) (lf 6241361933) (lf 6241361933)) (node (lf 2105529) (lf 8855220874082240544808) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 1125988427059118094) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 9224254840246463135794) (lf 3326211) (lf 3326211))) (node (node (lf 10920724719606218145800) (lf 1135020364117164099) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455598217) (lf 7600959373956556062766) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 141299190431794) (lf 16577781927) (lf 16577781927)) (lf 3391789))) (node (node (node (lf 42334217707533) (lf 3342697) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443220149) (lf 9371873814539030609944) (lf 16443220149) (lf 16443220149)) (node (lf 120410953375891) (lf 9372026955618059157562) (lf 120410953375891) (lf 120410953375891)) (node (lf 134705544077493) (lf 9002956938666584981512) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801155093) (lf 1134986279256612880) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009373) (lf 6420241643651337650206) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 945844441561317384) (lf 5973401625) (lf 5973401625)) (node (lf 9372076526007534436538) (lf 882803388063301652) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 86441664369572614550765582) (lf 819750794189783086) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 112713432342661) (lf 9298059825442386935848) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070879) (lf 10805411860) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 9076743947946906239044) (lf 3211535) (lf 3211535))) (node (node (lf 19998916654) (lf 1135043453861691459) (lf 19998916654) (lf 19998916654)) (node (lf 14698537099) (lf 9371909855430677545006) (lf 14698537099) (lf 14698537099)) (node (lf 136904835899593) (lf 107759387836449) (lf 136904835899593) (lf 136904835899593)) (lf 3473729))) (node (node (node (lf 6346382602072256233604) (lf 3539313) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968418967) (lf 8855148809891132719132) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762089264516544363790356) (lf 9298086866831360507980) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775538391) (lf 9224173754562449391628) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782161559) (lf 810733699330375708) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 8855256897381701435422) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 1157507577001721868) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204125884) (lf 7231925400095752077334) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319057) (lf 927841584031490102) (lf 1319057) (lf 1319057)) (node (lf 1468220762355195970) (lf 9297942734051098345516) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1827033) (lf 1157552657650221078) (lf 1827033) (lf 1827033)) (node (lf 3473689) (lf 1044943972449714246) (lf 3473689) (lf 3473689))) (node (node (lf 97318524477583) (lf 9150341744470226436112) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432077) (lf 9372026952319524274228) (lf 14027432077) (lf 14027432077)) (node (lf 68726792233005) (lf 1157552660871446598) (lf 68726792233005) (lf 68726792233005)) (lf 3457353)))) (node (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 9372080975723843518480) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 9150666024534118629430) (lf 7583965261) (lf 7583965261)) (node (lf 140753663492272) (lf 1126027460996972648) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 927837190414786698) (lf 3375485) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622839) (lf 7379508363183486566428) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003799) (lf 9150666042126304673878) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943288) (lf 7231799294908138962958) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107160605) (lf 927828389891956766) (lf 6107160605) (lf 6107160605)) (node (lf 96718788214909369626001440) (lf 9371909846634584522782) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 882794047180668942) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 9224254833649393369126) (lf 2105597) (lf 2105597))) (node (node (lf 100617059377319) (lf 1135017065582231619) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877768) (lf 7600878309163263246382) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 1157560355305472038) (lf 1990891) (lf 1990891)) (lf 3326247))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (node (lf 133603213631667) (lf 7895990173451506008088) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 8855364999165921312826) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 7748380183268449107976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697043081) (lf 774698305241579536) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126004373065261234) (lf 8043681221830785957916) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804116164759) (lf 725157614459142152) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702428837122097210) (lf 891790798793261070) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 990895282853224588) (lf 1116985074618228776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 6863008542915004121128) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 91270269943828) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 9224263847445717893170) (lf 3482023) (lf 3482023))) (node (node (lf 12416524455) (lf 981902372551442499) (lf 12416524455) (lf 12416524455)) (node (lf 128107668906121) (lf 9371846805035894243374) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 1125997774183022642) (lf 66528037642313) (lf 66528037642313)) (lf 3227955))) (node (node (node (lf 1207006484530069517) (lf 3309933) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 65424633258023) (lf 9372026936926361485336) (lf 65424633258023) (lf 65424633258023)) (node (lf 981902380739747986) (lf 9371864833728054919240) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9150688575524852891828) (lf 7305550241306580729868) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1237015) (lf 783709902542848024) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 8855211861385427648542) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 141296371859464) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366109) (lf 107759387836436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 999887088878010510) (lf 927837185984978990) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 125907840311429) (lf 9150548923247225389096) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587343) (lf 135250735710228) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 9224416979728653418564) (lf 3440913) (lf 3440913))) (node (node (lf 7315234829) (lf 5829873768000938803216) (lf 7315234829) (lf 7315234829)) (node (lf 128656686547082) (lf 9150666020136072118318) (lf 128656686547082) (lf 128656686547082)) (node (lf 132506789159081) (lf 1157559257807093828) (lf 132506789159081) (lf 132506789159081)) (lf 3178821))) (node (node (node (lf 7527046286980775231620) (lf 3211639) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 6641584557038233780252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785989) (lf 9372081008709192351820) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775308983) (lf 9002893890470824935436) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 918820090991370268) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 9150422816960100646942) (lf 4228243487) (lf 4228243487)) (node (lf 8255135827) (lf 882794047046451212) (lf 8255135827) (lf 8255135827)) (node (lf 8523833407) (lf 882787997585014806) (lf 8523833407) (lf 8523833407))) (node (node (lf 12148088965) (lf 1116992771199623222) (lf 12148088965) (lf 12148088965)) (node (lf 127008023060679) (lf 7600896322462261133356) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810649) (lf 1157559254720086038) (lf 1810649) (lf 1810649)) (node (lf 3244315) (lf 1126008766681940038) (lf 3244315) (lf 3244315))) (node (node (lf 96768768655502) (lf 6715398548333900709904) (lf 96768768655502) (lf 96768768655502)) (node (lf 990906280989720716) (lf 9150422830154240180278) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1639378441399271468) (lf 1157559257941311558) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3457357)))) (node (node (node (node (lf 40134926082057) (lf 3473751) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 7600761203478323494936) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 9372080996614564446262) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 141303753916524) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 3473789) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 6863008536317934354460) (lf 12416524441) (lf 12416524441)) (node (lf 103366625961301253300994070) (lf 9372081014206750490710) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554793) (lf 7748380186566983991310) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 155037179559964) (lf 1080950779504255006) (lf 155037179559964) (lf 155037179559964)) (node (lf 1564833) (lf 9371927861033094037534) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 1157540562485264398) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 9002956955159259398182) (lf 3187075) (lf 3187075))) (node (node (lf 100067236446375) (lf 1080976068271767619) (lf 100067236446375) (lf 100067236446375)) (node (lf 128106595147973) (lf 9371765740242601426990) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908965) (lf 1157532868319674418) (lf 1908965) (lf 1908965)) (lf 3506473))) (node (node (node (lf 900812294652502148) (lf 3228003) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1089973376620322962) (lf 7896026202248525037592) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1522266157846519874) (lf 8855401027962940342330) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 134706483601589) (lf 8560172030501967134728) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7674638256168252850312) (lf 900799095143686160) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451705688242) (lf 8855419025868775440412) (lf 137451705688242) (lf 137451705688242)) (node (lf 9076798002144061571270) (lf 725162012505718792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067032763) (lf 8560235084195285319694) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 4228112407) (lf 918828887084392492) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9371765736944066543656) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 107762944606228) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 8560181070686570725444) (lf 3178761) (lf 3178761))) (node (node (lf 15637815465) (lf 1144031961552699459) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443753096) (lf 8855364992568851546158) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098120) (lf 891820487016497220) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3391797))) (node (node (node (lf 112711552835723) (lf 3244399) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 6641539521041959993372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 9150548940839411433544) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 7231799293808627335180) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447049751) (lf 981868287690825752) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 7379481342685233922078) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 1157560353292206088) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 1044943972181000212) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 1080959575597277230) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 9372026945722454507560) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 778329) (lf 1157516373765963798) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 9076897070334237114436) (lf 3178773) (lf 3178773))) (node (node (lf 103365905588364) (lf 7600761199080276983824) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928820162629) (lf 9372080992216517935150) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 1126007669787672644) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211591))) (node (node (node (lf 43432789811215) (lf 3375481) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653868811560468630) (lf 7822194192156302082076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 9298140911126400680014) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310323415) (lf 8560181039900245147660) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419859607) (lf 981870486714081308) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325087) (lf 8043681222930297585694) (lf 12819325087) (lf 12819325087)) (node (lf 16846135515) (lf 1157552656979132428) (lf 16846135515) (lf 16846135515)) (node (lf 140204578889919) (lf 7748524306153106620438) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 15369412741) (lf 918836583665786938) (lf 15369412741) (lf 15369412741)) (node (lf 126457663258823) (lf 9371783753541599313964) (lf 126457663258823) (lf 126457663258823)) (node (lf 1777873) (lf 882796797234806822) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 9003056058540317540434) (lf 3391773) (lf 3391773))) (node (node (lf 1450033) (lf 7600842263873569800208) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 9150485880549023481910) (lf 14027448519) (lf 14027448519)) (node (lf 8523472943) (lf 1044950573076250706) (lf 8523472943) (lf 8523472943)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p36564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424e2b98408a1230c842b9815aa0e315ac8388470a11f15ac37e88a5105d423616f908b82d604d2844c21103bd421e1a583baa10b1394242461b8e3610c430d50838e36186a840c51f0a420d8a83fc7cb062d3e7e2c58f9f03952bf6305860495bf2bf4040807f15bd2bf657e807d175d1a3e30e86888d171a2c2ca868e8efb22943be507d8c4a1a1a83dc73b107541e639a8882a0ef05ac297907580da04da839c56b08de41c6418906f9136204241bc739106e15aa3fcc2d10f6314642f781d907d61ec441c87f8914b229c45247758eea1d9e4478766a0db13ac353477790f61dda835c59d06c141a62ec86a8a0cf176432847818262091c3c087c1910a1f02832c6250b31042e0b6810a82ab05a40aa506389ca10ac830c34b077d417e69b8d39066d417629686eea0b70bec15a50598ef2415e43087a8a0ab18b42cc411182da13b4088505382da0442828c2fd0575413e0b482ff02a941360438791092321ec3a8448d892212342b5504b91361dfa824c87b1121411e1cf837aa08b168c2cc50438c521662820c56b093a20bc40cc8a710311ff645387fca07f17cc81ec7a310a32234428503b8e3e21442f850399f6a06423b4c79310c21da281bc71b0e2e1c5464585fb190940d638b8b6f177140ce2bd8573066a0c8428380c502b140c638d87170e2a2f7c5ed85e9177540be2bd8573018e141a816c333064207d2815c5850af60024007902980160fda5a3c585066a0ccc03380bc96831c6c38c8b47168216dc5a24ff18c4e3fc280ad01506d9409e41687e48e631e5c21f8731101d40960f181cea04702c404a4ff380863fca810c0111f713f4e38d87191fa5407e39887aca03b1cc43cb501b8f2e0dc43f3c7310fcd2f1e19e8bc68e9f223c3a74fed9fda06527f3c2571fce3f8a80bc33b0e361c642ed85dd070a06a41b68191202b1f94416879499bf0e141c3838b1bb6337c007835ea01f003c0045007870a0e1c1c58ddb19be003c7f78360982f1c6c38c85bb0b7a305a5e4c33d17913f4e2dd85bd192d2f262498bc786e210fc3ef888f100d1b0e38b871506520c842f386c30d961b1431682b48e531f5c38f871d8e3a0002361c5e70e2e1c5428287290d861644363818b0546401c6e483391f223eba420cfa103911b0e39490170d8615ec28284f10bce062c38c87150b020ccc197832103ea166430f86250c5a12046da82771b4e36c46cf81e508c6403c5e48661178d1ca680b86c30a0a13c42f3818b06660c8480d901503ea166419e818b0e321c5419783210c4a18b46da82770b160794420900f0e52202c7e9843ea02b179c28286c3202e406c38b87150b22405280dcda70c5a16942cc50178a0a179c0c587170e2a0ccc19085950d8e0a8c0fa901703ca3e543d38727107e380c80d8fcd1c01406e2d48fa3067637aa80cc01307e60d8a80bc5e70e2e1c542ca9015a00e1b1a21ec33d0879401e19e82a31f4520167e38804a00b0cbc1948250a003179c2ca90008ebf22343af46c38bce1c5c38a83290642089436185951ff93fd6093812099a30cf431a863304563fe421e4c1b905a20324b9c86110151b0e28282250ae6062c2c0832f064240142c8861f0c4a1b0c13b8c1b1c16381c12b8cd1097e25cc7fa4cd19c16095c0c5822506420cbc13b833319a210140fd8d1f03d60ab45ca4cd19c16095c0c5822506420cbc13b871b0e320dfc1c28cd11b920ce480386951c0217740d481930f1a1e3c44687230fae1ed41a386370451401e38d87190e2a307460b85f9180d33460c5871906660cbc1d0839f19a238040e1869503562cf260dcc1b1c4a0cf47fac2ad1fe9306e803818b044a0c8419782771835404e0f281ca983713c460d87291082404619e858a98370cf438c87170f72202c1148c1b0879403e19e87190e2a07942c58b9f1736210432f8729101610fa806c2ad1fb5401e12b8e25067a13c4803900b887a402640587291fc1401e2338d58a00b0894801c5e720031c5c38a8fff86520c847fec2b50d8d3fee19e843f045a3fe6406882d0f753fde0f5819492e71c6438a833d12ee25ec4b9865f1c153fd612b8fdb8b163f6c1164ff3802600227f8c7190e2a0cbc19086870d1212dc13a4fef8892002260dc6370c72306a7f6c78f0e461ed41164feb8b1a1c6c38c85850b0216a41dd85e49fd3049c06a4fe7832a3e5c3da4fe584aa35e27f1c25704593f86420858a9fbf090c7eec58b04563f6e4208fd990c21ee2392c87b0e493f5e7d081cc9fab010c04b4fd38cc63f463328bdc9f9f198c6444fcd8c163f327dfc7190e2e09343294b6f8e361c5c7df8b6e9f9b1c6c4af858a9f971e94391878f03212d6e38d87190e2a2d845ad85fb16613f2611f825303293f1e44687d69f8b1c6438a84b30d0d3f0e02180b1012d3f06063823e9f7f1c6c38b85ed0bde2f627dec1951f6b3ed43c74b6f96de17a45b6472d8b16210c395c72d0e5600027ddc0c30011016609380589f73010c0044fb78fbe3ed639187218e4200027d9c58b06e220f47d8c88f0fbd3ebe2c58f9f039d3eb643d87a69f373e6c0e74fab8e4e3ea641f858a9f4f1a1c13784c09f4b165c25a845c9f473e547d0c58b1f3f1e9c7cec87b107d3e6e0ca8f998f4a3e5e447878e9f2b07940e74f938b5e1a227c8c1e51b1110e619e84389f1f16142c083730771) (ReplayFast.packedGroup 6 0x1c6c60c8717183e16142c087dd002e0d1460185e9062630343198e1b0fae0efc6e9859b0ca2188470184651aa11f5e2d0871f802a0d8a189c5850fba005c2c08feb077a16d438f833f0e2a1c6c60c83451806105c38b8c1f0bd2146438c8c1d0e161f5c02483eb0fea1fdc399873710ce227c3098313041208343708b73167e18d485c4feb8e3e0cfc38a871b18321c5c60f8345180617a465884170a321f7400b8719183a1c2c199832f06420e7c70785b9167e070c2d881a70fae01241f590bd0fea1ccc3aa88310ad63fac504820f216e02aa7f5c7150b0a0cd419980bf011a022485847d78e2a0d1460187dd002e161419a8333018242d4504471f8fba005c2c0858507761c5438d8c190e2e307c1a28c030bd215ec19a832f1aa2044c2418a45020635cc06284b501f90d163ee80170e361c642c285810af61c7c1a2834b077e3fac2ee859b090d0d1638a871b18321c7c59f87dd002e1c5c60f8581066a0cbc1a285eb217e2dca1a2c7170e2a307c38c8c1d181a18cc38d8c190e3e2cfc2dc83dd1c1e386c2cd83448e3f1f7400b87150b0a16042bd8335065e0ca4815871f0b6a0efc1a58c0d1aa2044c52280cd1f8d1c7e81590cd1c360f7470785d121a20d161c2871512f61c6438b85810ae6196c32882410c3a18843118e1f1c0636bc11487b30e3e1f5c1a28dd3073e37cc25f8493182543468158e0f0ba2172c8668e1b0fba005c38a85810af60cd4197834b210e35440898483148a188408185991ae60f0c84c50cd8e2a1c6460e8717183e16042bd86310c6630341a58486a0571f7400b87150e36306438b8c1f0b0a16042bd85eb21aa2dcc85d8a0920560fdc1df804900da16d455190cb181a42f48699074a17b1f7400b87150e3230742c08335065e136c85e50758e2e1c5460f851d0e36306420f820f02ce1c6460e870b066a41d2865c7170e2a307c28e871b1832107c10781670e32307438583350c66134c83ac69d11061cd43ab8833015615ac0a2807b21222bc2815c7150e36306438b8c1f0bd62dcc86a87dd002e1c6460e870b0b0215ec19a832f06520cfc1a58c0d0c66134c28a902b0b6a1a744408733102211c40898a45019a41d2815c7170e2a307c1a58c0d0e323074319834d0e3630642f58b7302e2196c3058e108fbb1c5438c8c1d0e36306438b8c1f0b0a16043ee85b50b722cfc8158cd7077e17ac2f485a516e6300c0b8834b17c6196c31a8cdaa0571c5438d8c190e3230743ee85b9167e1c5c60f90d1006e00d45228a0902ca107c8158c030a3217a485a8049015e1d541f4c7330fea0fa285ac7150e36306438b8c1f0bd2340402690cca0571c5438d8c190e3230743ee85b9167e00d45048037148a435c86885850af640ac1fb834b069a432c85a8b73009643368558aa2a16b1c5438d8c190e3230742dc8b3f0e2e42d40b8865aa1971c5c38a8c1f0e32307460686330e3630646808d050bd6196c0b88b72a0571c5438d8c19083e1c6460e84db02ca15ec19a8329009202bc3ab87590e6a1cdc3b687cf106a041c0a68fc7826a2a8a0a6c0d70e2e1c5460f870b0ae60cd4190851d05a615ac18b814d02b22bc23eec7150e32307438d8c190e2e307c2c285810af61f742f585e916e6300c86a8fc7219a0fdc022804900ce01b45048aa302ce083c28e82d318121d54399877f0262432c24184cd09b6304c52284452056433a86ac7150e3230742c08335065e0a3c86b90bc9f8f1c5438c8c1d181a1c5c60f86330e3630643ee85eb16e63f1c66a8cdb0b36196c3288595218f05c42ee4fc78e2a1c6460e8c0d09a61c5c60f86330e161a7444387370f3a220c39a87570e3630643ee85e9180617ac5b985850af6434460483f7069a0ed470881b30cb605c459f4c098092019c5048167218d1f7638a8719183a1c6c60c8717183e1c2c66b8e0f07560ed48688c0910d21cd444190d70fba303431984d30d391f7638a8719183a335c86b8e0f07560ed46e98df3070a25ec22f90d5099a0dbc1a38fc70fb9435e146828f167e00dc52250d599ae383c1d583b50e2a1c6c60c90d1181221a439a88830e32307438585810af61a74869c631090d302638a871b18321c2c2c2857b0ae6184c20b8411083e300c6048a0907ee02c420450d1841a083c59f80351411433e2c08335065e044a866c7150e36306438b8c1f0696300c2f48cd7076a383a865c7150e32307438d8c190e2e307c38585850b0215ec19a8329090e04d43188aa30d3a431409388830bd617a439a8b7318061d5c1fb80671412432610790c7883e02ba83ad07515454316169851d0d3a1b84861c8812183226c44c50bfa176282400c90bd8226291285dc585066a0ccc03380c08fb320b43ec50b982e22f8a85bc07b03f142d638b8715183e1c6460e8c0d0c6642a23b9c73b0ee542ce6ac86951a9942c6604854515e142be71382af1b6142b63948344a153341438a90ab21522a8a855c57b066a0ca409c50a9824e3552853c32906421b0c15c50a58c560ada851c5911f8142860f28d8ea13f168c7dfc6231f7d42761578ffaa013402421f48099f5a202284dc5850b02004c00583be8f1b00843c6873f911a1cfa3f3c7970fce0dba84cc4b50705425e38a85570b112a0e17f815a94fb29f416482c5150529f653e82d11565425638884cd0a6a15aa843c42b210d)) (q (ReplayFast.packedGroup 6 0x31dc38d8c730f02005c01a8a1302ce083c20f80af0eaa1ccc3d7814917d605c45c385eb17c5052638a8781006e293401a8a130e3231d438b8c770c6a05223c0c1ed00221c5438c8c750e2e31dc2bd833506521e0431a8beb02e204d43cc4abb818e00223ccc585066a0ccc03c8077008602fa3c0c1ed0022012438c871518ea1c5c63b85850b020cd4199832f0f32284c05f8043160e2aec03b851d05a605c45f582890f02032c600478182c61e02583c3350af60ca409a479983da00442bd8335065202743cc8171026a01e23ccc7150b020cd41978beb1802052638a857b066a0ca40a480cb026a2aea0a4c7190e2a31d426d82890e2e31dc166871b18e6107c107816703da01243858573066a0c8412387bf0e661d543b587cb0156041418b807b01ae05240ae8b0683db0ccc19481df0e2a1c6463a871b18e607b42db8c570b722d4c60c8a130e2e31dc2bd833506522e1c2f58d0100961e6260cc585066a0ccc01a80c083db1c542bd8335065207b47f5879982722aea0f6c799205642c438a871918ea1c5c63b871b0b0a16042bd833506660cbc5a985e303da18cc6388487076a03040898a13149a00646618cd70d861b4c67141eda0561c6c38c871518ea2d4c14685e3216207b23ccd02b21621c5438c8c750e3615ec19a83290c6204e455d8feb16a6178c14681ed8e2a1c5c63b83290af60cd409c8abb05a614740b18581065e42d450981ed002e30620f6c71b0e2a31cc20f820d0e2e31dc3858333064206cc3cc879b0e661cd444c87570f9a1b84056831700f607b40fd9030a16b1c6c38a8c73041a1c6463a870b0b0a0cd419980c1002e00cc0d98a4d0f3a136c39b88870d393fae38a8feb17d640ac38b8c770e3631cc2c28335066605c40bb81c1170e03040928a12a163167c38d87190b5606ec2ee4feba056167c38c871518ea1c5c63b871b065e0c8412086351fd6386c84f86531b5e165430e85dd1c3e06ec83ad0751b1d3fae38a871718ee1c6c639833306523faa854c225065e0c842d585a71b26389483ac27704ae0532815c32906661c5438d8c730e2e31dc7078feb8bd6077c5c34cc98d8e386260ec4cd0d3918fe3108e010e2a353431f87d718e211946e64c1980323002604c71506660c840fa8d9303ca2eea601c77f11361daa600c1131499049609281d10bd6012c03c8d0096e71c6c38c85dd006e176a551c71b0e3238442f2c1c10bc717942c685e2953b3334664838719a91fbe34e8399110e196e43587ee8cab196c2c886549413033c0668a9c913f002c004486981122f7a1a2c333065e0c4e0e1800d0011053638d87190e2e1c5438585810af6307c60c8c1d0626300420d84d70b6e0d1444f814d16e608242f5861310d21cd43f68a0915460e62504cc0300921c5483a8a45062630042c283350666005c00d80c11411300e38a871b18320c4c600841b0e3230742db8717183e05345b985eb0e160824433c61310ce1ccc3d78be385a207620a6c7150e36306438c8c1d062630042db8717183e3fac31a8be3029a300c2f48e0f167f1c6c38c817d20552a8e19f8486829b1c5438c8c1d20ea291414781650626300426b871b1832106c8548b3f00da019c5518a09041e30243ab87590e6a1cdc3b687cf106a05340834b3fa1521c5438c8c1d0e2e307c7f5863517c641d4522828f0e3630641898c010b6e135c20d85850af60fdc19f817107322cfc3f9820d03661cec3d04feb8e2a1c6460e9075148a0a3c44f871b18320c4c60085b709ae106c38b8c1f0e1616142bd8e1b0d3a17a44438c030e6e1fbc85483991fd60cfc1fb50a98e2a41d452283131802005c00d90bb141141d638a871b18321c5c60f889f2162386c2f48c0320ea0d142c0857b066a0cbc2438485021e0054062800900be42a2858d075113e0d1418987150e32307438b8c1f0b0215ec199832f065218d45f1848704a200542d28c0d06be017c0ef5075913e0d1438a871b18321c6460e8313180216dc38b8c1f0b0215ec19a832f16e617ac7078487022616740078fc78382061244fc7150e36306438c8c1d062630042db841b0e2e307c385857b066a0ca4318889f16e608242f582d10c26219c39988990dc214747e3489f913e166c38c87170e360c4c2ed85950ca640ae0b885e49fd7012438a871b18321c6460e8313180216dc26b841b0e160a3c34e88830e6a3fac0b287571546018c504820f015d3fae02487150e36306438c8c1d062630042db84d70e2e307c38590c520ea17a45048067180530362c08335065e3eec087489f8c621c5438d8c190e3230741898c010b6e135c38b8c1f0b0a15ec70785eb0bd22dcc6018c0d07ee0124033806d14122a8c44f9074981b1c5438d8c190e2e307c38c8c1d062630042db8e0f0bd2300c1f987150e36306438c8c1d062630042db8717183e383c2f58b730fbb0ccc19481de868b1c5438d8c190e3230741898c010b6e1c5c60f8c0d0c660d1400a836120d6168470843458e2e1c5460f8719183a3034319871b18320c4c60085b70b0a15ec1a28c0307ee012481587dd1fd6386a815c57b0b0a1c5438b8c1f0e3630641898c01068a300c1fb80490e3230742db8e0f1fd717ac5b9806700da282455190cb113f0a3414490b9167d1f7638d87190e2e166c32885950bb50d162f483411ba50c4e38a8719183a) (q (ReplayFast.packedGroup 6 0x43de38b87150e3632ac16880f3164606b438c8ca901ca295c14784db02ca1c2c0a681a701b20bcc8538a15040e006c854c317020e1f343b6c8850ed9429e2c283350666023405f40f38e7a03cc5048c038ae60cd419080c302b103ce39e832f064203cc601827901e22822601c3210ae60cd407981ad04e60562079c14d0e7a03cc504c01100111f0e563851d01963024601810484c31f3418b40f38e2a1c6438d8ca90ae60cd419082610cc6326407981588e7b0cd4021909084c315cc19a832102b2035c0d6818b0e2a1c6438d8ca901ca295c14784db0e2e32ac385857b066a0ca41908a09026a18c456386990a3a0b4c43f88810e7a1ccc3e1889904c21b7417586ab0572313a0d6c71b0e2a1c6465480112152011400480c3035a2c8c07880f3029a326434586631b2e36d436190a71c5643361588c4e835b1c5c38a871b19560ca48548011008a00242bd8335026a2b1c16980e514ae282431880c301ae1c64654828f09b605943858333065e0c8487b87330ed61f2c44081070d3a1a6400b85b50cba070c13b8b5f029a06b486650f78e2e1c5438d8cab065242a40088045001215ec19a8135158e0b4c28e80e514ae282431880c50e1615cc44c86dd022e1aac876c5071945282638b87150e3632ac38c8ca90b0215ec19a832f0652030c0628251090a04d45f78c93141218d46aa50a980221c5438d80e514ae15cc19a832f06520c8487b80450012440c85490ff04a142a638d87190e2e1c542c08573065e0c842d1909f21da09d4328814d01ba326422284c12152130a881c71b0e321c5c38a8bef2206168c8768652a2071c5c38a871b19561c6465486350af60cd41948d550196440609a8ac6a1db1c6c38a85810ae60cbc190861d0c4209f426190eca1ff08c40a6815901b22c8a87ec0d9029943ee2ce85daa1eb1c6c38a8333064201ec87a50f9818e094287bd02d1abe1c5438d81e517b543d60f981e317b543ce28c856aa1e3059408480af21df1db44428756a1db326406e814c99a3167c2ed40e5a1ce43b406b871b0e2a1c5c655871919521c2c0728b0701d2039c06180c516462b1c64c814d0d161334331828505e6382c6da8117022a33446278699214e222c130873b0f8943b68748a12a1d7229c3e150e98b020cd4197800b0225439e19a832f0b02043a872c04521c71c6c38a857b066a0ca41e48047194604dc8488ac7022e2c8a870c88921bf20e43b850dda1ae43641c390db83ca363286cc1e51b09435e0f28d80a1ab011c0044c758b7631d2869cbb7178a0d9c5e750d181de414a866c2f3062d3fae139868898130b4c0984a9d98122a746e0838b1b99330e38d8715198616dc7f54cc38e361c546618c6883db16e40f650cb8f0a20ba862c76d110a20ca39bc7370eb11e164538784a17f04246018130a17b19b43da8877911e21da85dc1b91fc942e638c87170e2a187434386890ca61224129824108763fe411450b79ae636bc197832104f2387c85ac259029942a638c87150b5a1a2283ac7190e2a0cbc190827504ee18742d684bd0d0d302654e838d181130ce6f98e030926387a5f1c71b0e2e1c545f18c33195540c62cb8650a05736bc70f832f064241d27f5c5bd16bd3f962d18186998716e45a84c75803a3352639c7170e2a1c64656871b195616142c083bf18da16dc00d8cd498e3198c64c4c578e321c5c38a8cad0cc6327a619c5ed17252f8e38d871517c530261c48dee98031c6c38c85e30e2a32a452b8b5f18d216f400f8cd497d736d47f28d9697c717a42f78b8e9777198c6bc4b87876a0d7a5a9c483149b031c509c04500111e9e38d87190b5606f42ee478182063542391c0270052178a31fc73b0eb907b600c8cd4831b04f469141498e2a1c6463a871718ee1c6c63981ed002205245a985b9031a2e1c0c285eb0b3e383a0c6c7810e2a05245a989a30e3231d438d8c7306660cbc190817d0e46427c31f90b10bc617741c285a90b4e07d413b8bbb029a06346cb8d850bfa198c7db83688c7f1e04391909f0e321c5463a871b18e605245a985b90e2e0ca4190863f14261e9c2c98ffc8f4f1c6438a8c750e3631cc0a48b530b721c8c84f87a7142736ac38a83290642386415b82af18651e9e38c871518ea1c6c639814916a616e439187810c7e05f42f385988e471e040f681d10e321c5463a871b18e605245a985b90022268c38b8c7714261c8c70786d31c321e9c5268bbb06660cbc194832103ea07e402181a5001208c41284a4d8e321c5463a871b18e605245a985b903c207940d18d8c8f4f1c5c38a85930b2a1b1c2c582a3107e1c9e39387a703991c8e38a871918ea1c5c63b8a130c6631c43c0817d0e3605244d18333064242c42ee85930b5207d45dd90a10da6162c41e87230fbe1c5419090b1066607d45dd871b0e3205242f1838518e607b42c0857b090a17f438a89a3008a0f64282836d1bf9284e38c871518ea1c6c639814916a616e470890b118111e0638c871518ea1c6c639814916a616e40f680110e2e31dc5f581870c6a168c2cf8e10829307b400880490e2a1c6463a871718ee1c6c639870b0292315c26b841b0b6e1e045c3817102ea2fac1af8635059a0a2434e88810e661efc12288671c2242a42ed48678e321c5c2c0857b0ca6195431084828f0308242f58866829307b402487150e2e) (ReplayFast.packedGroup 6 0x15ec604804d02920fdc1a580e998d21c5438d858506660cd402d80c1142a16041978113197a006c52b40a98e2a1c6c2c28333066a016c0608a1510221dfc38b8cab0a3a058c38c8ca90af618cc26980e9181211c4026833f015103a638d87150b020cd419780cd01d103ae38a871b0b0a0ccc19a805b018228542c0832f196a006c074c11314ad028e38a871b0b0a0ccc19a805b0182285405087330fea1c5c655851d01460cfc1a58149009a10641f340a3a1621c5438d858506660cd402d80c1142a16042bd83bb01460134054c3f70291028e2c0857b066a0cbc67781130906121c06284b5213e41d407e40a18e2e1c5438d8cab05a6058c02d871919521c2c2c285810af60cd4199876b110202845f780a314ae136c1478107020a005c06680c11926285400c801b16be31a40b88b8f009603a41df80a9090d03a6103833f0696052420c87b0815318c42da869c8147160419a832f021e016c38a87190e3632a42c283350666028c50a80c1035a00c40198c7081471c5438c871b1952028c64c80a117de02a4074828d0eaa2d7a074c7150e3602845f780a319321f2c0b187170e2a1c6c65582d30e16220405483171062160419a832f0226003419787150e321c6c65484cd0e160ca40758009181a03a412886310d3103ae38a87190e3632a42668717195614740b1805b0e1603ac59185410f8615aa075c71b0e2a15cc19a80eb029a0bac1788c4f17b6023c5414755866a0cbc2c08113002e1c5438c871b1952133441887550e2e32ac28e81630e1600dc634841d0ad602b42a0807b21222c8a051c7150e361f2c38b8cab05a6058c38c8ca90e1603b40778b23029a0a1417983170e2a1c6c0508bef00b61c646548581066a0cbc08980a30152285401881ad18e3178c3d7cd4d01e7049c67f40a98e361c54105820716be05c45c740a38e361c540198037142a082c5af40a18f961e1c3b587170e2a1c6c65582d302c6016c38c8ca90e16161419a83330512039452b80a90abe133426b8c9918d2439c07680ef164605341798317029e01ec05e8a1501461c6c38a8581065e0c4410580a116be053c01b8b2301da414a051c7150e361c6465480a909ae31a42668c990abe1dac0728a5705121f2c3c3871719560b4c0b1805b0e1633bc07680ef164605341798317029e082c0518b5f006e32d2054c7150e361c64654876b01ca295c1448717195618d412088810eaa058c02d870b0b020cd419786990d3a044c08780170f5e03a400480f3035a28546388d05015202ba638c05b0f87106487181488153005c38d871506660c84105820316be2f6c01b8c69083a42ec054807b03e506b60188033198503ce09380f281d31c5438c871b01d232a2079c7150e321c6c65482890e2e32ac31a870b11021a6434e876b01ca295c1208581066a0cbc07981131aaa1ebc0d640e981d2039c64c866302991ebe016802b198506b638b87190caa0cd419785810226005c32e88310fd61c5438d8cab0a3a058c654870b0ae606b419f85a108f635243d7834b18d2330c0188a15083a15ac1c8848f06ca12fc64c47af8e2a1c6c0a4835f009a00cc50a41ad8b46219a079c05b19d50396144816309b6032c082405b8e2e1c5438d8cab0e3232a402480e514ae059426d828f00b62fbc0798b070f8503ce38b87150e3632ac38c8ca900b62fbc31a80f31646039452b828f09b60124385832f0642035c06c814d035a09e432e869911021ccc3bf87af160e2b1a3d7c1650a3a032c60441ad8e361c540728a5701e62c8c06d8c9901ae016c5f78011035a16042bd8573066a0ca40d784c3018e00240219101019604f4686405b80b6427c02d80110e2a1c6c0798b2301ca295c3d780450012030c11890fd1aed1ebe02d80110e2a1c6c38b8cab0e3232a42c0857b0c66324c526848483b342cc6aa41af8e321c542d7826d01eb18a4344405b835a42c4197832904a206b438d871503b216143d7858100b60ef42d881a3034a42fc5af80f316461c6465480e514ae0a3c26d81650e2e32ac385832f064218c42d080f504f2197430e86870d3219441b988830696321c39a81490a8a103441990f281eb06b42d8818b0e2a1c6438d8ca901ca295c14784db02ca035c07a8a150032082c08381af0ede2d1e435879c81eb161419a8333017e429c7f980f50705016e85f81d90f5e004407283a10072401405885a103b200442c28573030a016c5a38c710b2610241eb4c71835a0ccc1908c70a17f07643d78011035a03942c2858106660c841df83b9007216c40588c7183f2068a5ddc165217d1ebe00880e5007e30020ecc0110e2a1c6c0798b23035a039452b857b066a0cbc19482512162168c0dc81710c622e3c0ec87af029a03645dd90e50d1e31c407c8007026a0fcc03b468f8e321c543474c718e2a1c6438d8ca90b0215cc6bc84c318e1439638c871708f618843284bbb8e2a1c6c0798b2301ca295c0a680d9035a1c6465487170b0215cc2ca85b10b5e194423d84bf193203fc5dd47af8e2a1c6c0d683290642065c5ed81c5056a313a0ecc7170e2a1c6c6558b8f05a200440798b23035a1c6465480e514ae0a3c26d816500921c2c2c28581065e0c841df8c69153a16c41bf838121ee065c5ed82f704020c5c3e587cd0e661cd43d7888303b21a645f1865d029209e487280f50011)))) (q (q (ReplayFast.packedGroup 6 0x184463647ef883616dc26b87ee8c23168c4338335065e1604089800f006e3f92154c5a30e321c5c12086530c3a187c311886714ae19541658715195a0a240b189d300b61c2c26d80cb1a9a34f46ae85b718da0d2c63b889d1aa2035c30881050b161dc441f883910f61f44448831705521ad25afc279163d2d26066813515912cfe6a68dcd08ca3802591c7190e2e1c542c08573098202a460f868b11312c7e44c8c1e8f7f1c5c38a83350af615cc1948321008e0f2415a815b026e314c3df8ac8958f18742cd85a70b312b162e58598956b31d46364a91896a03ea1f0c3e102912a1600783a106bd29d62bd83f694af168487248998e2e1c5462b8899193d28560b2828f09b60414870869c8f0720e43c14a058c3a16624fac71b0e3216a42ee49e3874200fa44ec05b0e2e1c542c08573066a0cbc19084c3216e043c13c85e9029a315c64f8a59113303746bc481186aa0fda3d8c7b106520c8484f82b48f8716842cc47558eaa2b1455a811b14e91d563aa8afb022e31223d8c57b06520cd409b87b10e321c5c2c2857306661f0c40885070c42168c329865108920024006817b0f96030433e48118e2e1c5430f85e70d8d1f7601480c08f9716142bd83f706ae43923e1c7cb213e1f0a3e5c7170e2a187c36447c38af60ca419a81370e2a1f0c3c58c490f96424408b8afa8f971ec438c87170b0a15ec20283d507b6163c2c9859706fe19441a583f68f170acc3c547c38e2e1c545648ac5156a1ac43c5c2ad1b711cee39d878a8f7f1c543aa47b1808e15ec1948335026e16141998321017a1f7433e83c503f21ec42bd8329066a04dc02d87170e2a1efc56485eb15091efe19a8585066602f402d87170e2a1efc2f58a1717be322c025808119cd1efe02d8715171617f45b847b186660c840fc8585066a02f438a8d011a4e07a45028a9100962dc233ec14917c619f23bfc3a100791dae02d87190e2a31442dc8b488eab046408a8b1e8e671c543998a908e730acc0e64735824e417a399c71517aa04645d646e185662eb233ec71506660ca468081df099b13344f1805113e91336026804f150902866c68e1504ae36aa02dc71b0e2a15ec19a832900b6028409c8ac687d70e8401d43e197c63402142c0a9033d091614282f1062d02a6197832104ea16bc13c40a18142035c38d87150ae60cd41908159164602a408b8ca281d708bc15c40a98e2a1c6c19085730142035c19a815916460ca40a08115189e03ac649824514ae033405486ab0575091605080d721cd03ae38a871b064215cc05080d7066a05645918115189e028c2c0832f01d6043c52b40eb8e2a1c6c19085730142035c19a815916461c5c655871919521c2c2c0857b09b60a3c06d80d91932053422084c30a0e1974342867d0d56166407586310b4a1202075c2d30a3a1b74861869881531c5c38a871b19560b4c28e816300b61c64654870b0b0a0cd4199863309a61b7444c889d11421ccc39a87390ed620c440987830ad611c460483e102920f046438413081e285463480c1183200cc00b8b5f14ae0a3408440a386520c842f382ba814302a4051800d01421ccc40887170e2a1c6c655851d00b61c6465485850af60ccc19480eb07ee0cfc1a585a5192618cc2698471019a295c01b80f383be0612075c14900b60ccc19480f301d63402079c05b0e361c54199832900a20faa075c1df17c502a6051800d01421ccc44c88110e2e1c5438d8cab05a6147402d871919521c2c2c2857b18d2135c0548c930c661b8407483f702920d045f18dd708e219540b880ea81d316941b040a981421ccc44c87bf0e2e1c5438d8cab05a6147438c8ca90e1602a407580e917de18d414486dd01e609121f5c1df171d03ce11286ab0e2a1c6c194832105724332075c05b0e361c5438c8ca91986178c07940e98146028439988990e2e1c5438d8cab05a6147402d870b0b0a15ec0b881b903822e3c07480eb0c62427c36e86e117c605241fb847b0d561c5c38a871b195615ec2b9832906420adc62786b121d903ae2c0857b065e0ca41288485018e011c1a240e98e2a1c6c02d8585066a0ccc05e8a15009633cc87a8ce68153028c05087330f7e1c5c38a871b19560b4c38c8ca901522fbc074863101d6070438c87150b0215ec19783291a6a094424281d9035b12dc137868a81d71c6c38c8cc30bc63532074c7150e361c5c65580a10e661c6465482d30f7e02a45f780e9167e05c46618d4c81d31c5c38a871b19560b4c05087331132147438586e102c61dfc60481d7171d02a631a8289048d028e05087330e2e1c5438d8cab0e3232a40d686310c6a2fbc07580e900b61c5438d858506660cd40608a150e2e32ac28e816301421ccc3bf81ad0c621c64654863517de03ac604804d029202a4649858101464182075c71b0e2a02a4649858506660cd402d80c1142a1fd438b8cab0a3a16042bd832f01d6044c2438a57067e0d2c0a4804d083213341f541ad8e361c5405087330152324c2c28333066a016c0608a1511321dfc38b8cab05a614743858581065e1b840d6811314ae032c5f780eb01460efc1a58149009a13365f18cb502e200645af40eb8e2a1c6c19a832f0b02044c52b80cb17de1614199805b018228546348c0101d605c40258b8e835b1c5438d858506660cd402d80c1142a1c5c655851d02c6) (ReplayFast.packedGroup 6 0x39400b87a7031a0aa41d585e502722b240b1879d14b20a3c26d869d111220e43b8810701ae1efc60c85dd0b4e131413e8b1e8f7f070401c479d8e2e1c54194857b066a179409c8ac902c600ac07282a9076a063400b85b50b461c646568581065e043c5b98033006e165450b8b630ca20a3424180c500121e740268c771f7e1efa3cec05b083e083c057875b0e7b20e43cf81b28bcb00ac07282a9076a06342d187a7002e16d438b87150e3232b402d83350b0215ec199832f064201242f28a59021e2dcc01980370b2a285c5b1865102ce083c20f828d090602bc062875b001220e4021879f03e606c40f28bde8bcb01240728017005616d431887170e2a1c64656805b0e16059414784db0d3a220c44287570bca432450b45e58e2e1c5438c8cad09b60a3c072801702ca18c401585b50e161a7444488390ee2041c06b82a90756168c38d83350b0215cc19080b1006a05742ee8b250b4e036c2628c9e855300ac07287190e3617920c6c00d01cb00ac2da86310e2e1c5438c8cad0e160cd42c28581065e044c52c818d0552035c50a80e507761ec400883158e2a1c5c52c83350b0215ec19481351592033464a8483018a12d4004873d01f5039638b87150e3232b419a832f0b02044c52c84db051e18c401585b50e161a7444488390ee2059415480d7020e0634440889b0fea16142bd833306520cfc18a834b18ee1e7409c80c11592285c0728019009a2fc45b187cd82e20f823cec05b082e1c5c38a83350af60ca402481351592146c1f343158e2e1c543858631005616d419a832f0b02044c52c8719195a0aa406b8a150af60ca45a48c94855306342c2858105520c541dd834f06a21f5a18ac2a900221ec2154c18d0e2e1c5401585a3062a27d415483731916016c01587170e2a06ec2fe902d17bd0aa601583150b5206341cf87b10e2a1c5c19a832f0b02044c52c85a30e3215ec154862316a6194218ac18d0e2e1c5419a832f0b02044c52c85a30b0a0eec52b8fbf06291a5e38c87150b4e1a1a18ac5810ae6130438c871516460aa6122861d0d0d091638b8715065e0c845af418d8e2e1c5438c8cad0c620cd4197858102262964147802b0b6a1c2c26d869d111220e43b88883110a1f342d1871b0ae60c8463685e30bb616542d385a90b56194c0b88fbf02ee2e4c13b902b183e2f8c63b818d098a22620c6c7170e2a307c02d82090e3232b452c84db051e059438583350b0a16042b9833301ae041c00d8a17018202fc02e806500122b2406282cf097e091443480fe80570cd42bd8329026a00aa018c50d07cd00be0f68b6280571c5438b82a917e21c64656805b066a16142c08333065e00c40158113077e29646368c730b6e2a7450b8d4d062a33543d880bf003e040c0218b631ade03140bb8008805700c438a871705522fc456481630c621c64656805b0e1616142c0832f0642005c015828f09b606342db85b918da2d8c1dc802f006a1ec450b8049041e107c057875b0eb220e443588890ede1a64083865d01ae1a5c004873d164a036c06c8c9f183e3e3c13e819719161e662fe8bde8d2f001c0b8806e831b1c5c38a8719195a00ac26d828f002e00c456481630c621c2c19a85730642353418a869d019a222464a88390ee2041c06b869700160634004844902b2329408b8b24831b1c5c38a873d0086063459246978e2e1c54308c7af159112361f183f718ed00ae00b80310e2e1c5456481630c621c64656805b0e160cd42c28581065e2964087802b077200cc01b87b1142e2d8c024820f083e16e414680af062a1d6c25a8839193e222460e402b866a0cbc2c087150e2e2964087801700622b243188719195a016c3858c6d0b6e135c18a80c500562d8c106828d0d3a221c435879d036500ae38a871714b200ac00480450f5d0c5638b87150b0215ec2418b3f192900c638a871705522fc456481630c621c64656805b0e160cfc2468c6d083616dc26b8d4d0c22005c3f78399062a0a3414787ed16c6296444280310eae285c09380ae8c23016c38b87150e3232b42db83350b0a1604199832f0226335452c801f00362d8c50b8171018205dc1f98798891b0cfc38a871705522fc456486310e3232b402d870b066a16142c0832f091a044c1de8a590f620a3c26d804900260fcc63b8799082e146c0b88b630b721a74440889b0fea0f9a246c7170e2a1c64656848d09330a341478b63006e2962246c3a1002e295c31887170e2a1c64656805b0e1616042b9869714b2136c24685b916c600d450b820f083e219c34c865d097e327c24c8c77069632540668d490c22351224cc1630a360134057875d0eb21f54435883b0ede15ac24c810690cf016c20f820f0e2e1c5438c8cad09b6058c4418889110a20e43ab8771015e042402680cd18ee0d2c64a448d8e2e1c5438c8cad0d2e296426d83a1002e295c0b1863100b61c2c2c085731a9a380434e80cd1106222464a888510720d2c419877118ee041c20b851b01ae12342608c9e8d2f0e8400b8a5702c6168c31887170e2a1c64656805b0e1600cc01b8a1716c6083c20f85b91c0237bc3088e150d2e18744418651110a0d2c3ab8c77009a02ba308c7170e2a16042b9865d092612fc64f42a98e2e1c5456485a30c621c64656805b0e160cd42c0832f04820a24433833f0552296408980170fde)) (q (ReplayFast.packedGroup 6 0x2450b841702ce02b43ae87d5107612142228449193e3294286909480bb018c017807b0e2e1c5438c8cad00b60cd42c285810af60ca402181371592058c04785b70b7231b45b183bd006a005c3df8037142e296420f828f09b602b43ac886b0ede0174084408f8e2e1c542bd802f00860ca419a81d880c700bc38b87150e3232b402d83350af60ca40318c6d0b6e023c7f981d9826e1842047c015011e018c01585810af6031c24280e8811f018c02d87170e2a1c646568c6d0b6e0762031c7170e2a1c64656805b0742023c2dc8b6303da00ac38b8715066a16042bd832f0652044c1cc813504a2018c52c41ed8e2a1c5c38c8cad00b6023c2dc8b630742005401583350b0215ec19481ed000e031c6068485073204d452c8c95019a2b220f6c3a1065e0ccc38a87170e3232b402d808f0b722d8c01783350b0a16042bd83291fe6030409b8ac902260e6452c805d819a032c64a805d17e1023e1d080150e2e1c54199832f03da2d8c0e185b1011d07666d587170e2a0ca419081d8811f33540158e11005e1c5c38a83350b020cbc1948d4d022629640818d6f011e0aa61288dab04862fc2047c0c304d6002407c808f034d07b62d28015005e00ac38b87150e3232b402d83350b0a15ec199832f065206a40c38185219e29640f68a170182019c7f9836321f242120ecc2b5055a314a0d8c71b0e3216a40c6c39f21f503962d681b080bb0d2c0b8867c80670a340d9402f806600ac38b87150e3232b402d871b066a16142c0857b06660cbc194802f142e02fc05e800d01ca31b42db8aa300ba07642d48cd080bb1694074835f090a0174033800921f20622072c02b0e2e1c5438c8cad00b60e841d5803503b22d8c2dc8e10805f00cc01587170e2a1c64656805b066a16042bd8329005e00340728139159206341d083ab090e076464a8e111aaa341406885b900962fc45b181711725063638b8715065215ec19a802f001a039409c8ac900b6027438c8cad18da00f42db81c10f5d039600b805b083e083c0b3803306ca1c5c38a8719195a0124057875d0eb21f54435883b0fe61dbc0728c6d0b6e135c1cb40e5802e00cc01587170e2a1c64656805b0e160cd42c0857b0ae60c841d083ab090e3254269818d03b234ac7088dd70b7211a45b1856b006e296418a828f01ca041a0ecc7170e2a1c64656802b0b0215ec2438c95031a0cbc19484670f3a18dc6e48dcd17e21a541288ddb0c5e16b47e2418d9aaa35040ec84630b5a06c46a4402f806600ac38b87150e3232b419a85810af60cbc194811314b206340248011055231b40178cbd1aaa00645b18399073e121c6a08c9508c618dc6a48bf1149a09421ccc02b1aaa1c5c38a8719195a16042bd8333065e0ca40ec81c30b5a06bc1288bf10c6e325424281b18c4e3f12017c7170e2a01241548c6d066a0cbc2c0811314b20274019802b0e3232b402d857b160e2b240668c95090e0e7c0d8802e85531c5438b8335065e16040898a5900561c64656805b00360e6466d879d1979063638a8717066a0cbc2c0811314b200cc015805b0af60ca409c8499159203340658c9517e2121c2d2818d009601345c98c7702e20d2c5b189f51569063619f87170e2a1c64656805b196a0e6400c8c6d16c60d2c3e640338b0a160401982a9031a0ef2154c2a90e2a1c5c2c28333066a00cc05f8a170e3232b402d8c6d0b6e06346918cd5013e33fa0c6d0b1031912666758cbd013e3432154c7170e2a0cd42b983210552056c592448d87e6011403842a98e2e1c545838ac9009216141998335006602fc50b8719195a016c2c0832f0226296400882a9067e0e6463683bd0b3a123400c8b630b9606c46868d4500fa01fc80b90b11a7112360198cb90bca33321ccc4db083e083c0b385b7003602bc1cc875d0faa1fca154c7150e2e0cd419785810226296401585850af60eec2438c6d192a006c0668cbc83631c5c38a8ac9019a032c64a8bf1069605c403c40338e2a1c5c02d8719195a00cc2dc8b6303720632031cac901962fc2019c7170e2a1c64656879909321e643df87a7076a158c38a87170066285c0b3801700c620e43ad80ad015e06c443787d50f4206cc0e08b628363012402d87170e2a1c2c2c2857b0c2617942468dc080c71c5438b87990f4e1efc00b8719195a1e7c0c6818b037a2d8c14681b080671e643d383b50f7e005c38b87150e3232b419a8585066602f401a803316c62964146816509b60aa44338c9510d22e4c0318ac9019a042439e877090d31c5438b8c770056016c2f68e1b1ba61e746a84867805615962c0857b090d0aa638b87150e3232b426d8049005616042bd806700ca2e4c56482cf0552033428b8bba8ac7005c01587170e2a1c64656805b066a16142c0857b066615942b1841f082e285c63b80bd006a00cc033806500922d8c52c8b9315920a341678bbb019a0aa23ebc3f301791efe02d87170e2a08341078b63006a285a3ccc7990f4f348c6f785e58e2e1c542c2857307f617923cec02b0e2e1c542c0857b067e11ac15447998e321c6c2f181bd031b16142b98333064206322f2c40919150aa62438c94831b10240fd87170e2a322c3cc805a829720e43ad40ab841e107c05540e582ba052c592402b805616d42d186310e2e1c5438c8cad0e361c2c19a85810af615cc19783290642) (q (ReplayFast.packedGroup 6 0x2a8e6cd8e2b1c3229d42d48dfd06762a8c2ca85810ae608fc3ad8acf8186031c2604723824a164c38d8719066a161419983db07ae40bc04b800900c21c8c060486986660c840fa832905761c6438a832f04ee1e2c59b85a9159e2cf41fc8869141a43643798c5116a705343318b4986763eca59fc05b005605242f490a090d30c8419782770e361c5c38a8bad17562e9c5ca86ad174a0f045d085e910d12cf638a8b3b141a1bcc3d78c3a96771c6c38a8ba3175a17e45d34acf9b3629d45674b3786420cbc13b90db01422e52592c32906420aec38a83331a6207e469185ab0b4e2c8e1598d131a5a07943798bac963f124c8044025804a0302564c71b0e322b2460b8bfd0b722ffa586c80d087d2c2e70c82b31f352c1e0e7833b1f412b865f5825704ba3582567ce2b1fce36e2564c71b0e322cec59e85b716712ad60068fba9547094c7de4a8f974e1abc5ec4a8d9b560abc5d14a838e321c546618b6094eb07946cd4a598de6181a3adc7190e2a1d6a526cd6f1b561bcc85a4a1798fa17ec63c475b8eb6285c330865f1731285e38a87190eb605343318bce90bb223c42e4a1580b6182c8504a1197ea2fdc2dc8b36941b07946cb4a01a03606524ffc60b1c4527f62db8b5693f3362412b8da6913b38947058a571bb52266422858a910f12241b84881994e2d742de8c6690df04942c285810772403c1de48699b1e387c12b8dae90cf1c5c0a68bf30d5a2fe23f3c6b30d6200aa3e6c1d10b1a383c0eb8cff0f4f00440c2467d826e32043578c7e899b0acc7d741378e2e1c5461a8c3b0d5a30e2092c5950b261c6c38b8715066a16142bd857306660ca41908003099a01ec0fc867d0d8e1b145418045079e0f2405e813703be0492399c33d1f4119f619984cd00f60c840fc80030e361c5c19a85850af615cc19482bb0f9a011405e81370e6610241e283cf0b6219f43f381e9110213342b9858500f61f3439984090b620114199832103f20f141e7832905760cd405e857b026e19f43f3886903d20fe400380030b2a1e2c11f825310de3fda399c57b06520cd4022813700f60ccc2c280bd06420aec0fc80030e361c5c44383c903d21e9c399888313fe2a2c5d1886700963422443c57b06520cd409b807b0666161405e8321212207e438d8717024b19f40f48883110e2efc5e189ff024a2a2a443c5f9140201fc572488396da17e45b447a78e661c6c3d385f917a122065d38a87175604944fc486f8f2a20b43a98085010e046c38d871717a22f4c0928a8c90d333cc0eb8d8e8fcf0cd403d90910fce078c5b58acf02362d923f3c7170fce366a433c1c50d5e2f0a266c047099a16542c987170e2a0cd42c2857b06660ca41908045078a0f3c05e8ce7026e1b140ef8d271a620aec33e81d70fcf0acc3df879d8d5a2df2266c0470b2a164c38d87170e2a0cd42c2857b06660ca419081f9008a02f467381370f9a349c0eb84cd0fce1b141e4867d0f3a2e123f3c71506520c8469882bb05662d945bf85ff16ed133638d8715099a2dbc2ff85fb17111f3619480450666077a3dfcb790d5e2e323d3c7a70f5f17fc2fe805a8f4f1c6c39985f9174e046454747a193fa284404189ea8f3f1c6c38a8b0d161617ec570479d8bf22e0c2f58c6e8f332ebc62d85fb18b11d4656f8a0c8e4b04f404380010e4a1d4231ec163019a0a2c08446138c7a19242cc420d8e2608342dd86128ee3086c05e475d8a9a1c223adcb9b1fa22f323acc435044602fa39ec2e70dd91bae21585210b111a5e0b680ed02b9184621980bc8bcb193429486ea8ac71c5c14e86450d4904e60b581388a1b086c0ef44d7818e117224cc2d30dbd11a6007859d170d0f860778295005d0e6626f8551084a16221cbc56b2196053a18ac4d106820e42154c167009a146c098424582c60b3c0258130846301b4171908883b30a3c26d856b218a0412047c04507a900be271810e8057023c38b8715002200bc0218b07159200ac004408f811e003401780470e2e1c5400490ab00562b2202ec6250d8d00ae02e802b0e2e1c542c0857b065e0ca42438c9503b203440668bf114b2303412841d98e2e1c54015858100ba15ec2438c950e3232b419783291aaa350431b846317e243e46a4408f8e2e1c5419a858506660ca40608a17011e077c38a871718ee2e4c02783e0811f161453a805d805e0054023805d0011018e3f3819280bb076402e802b0e2e1c5438c8cad066a1604197832900c635541da811314b2023c64a863717e2094411880c31806307c69a80d91649076602e87170e2a0cd42c0832f00c60ed40898a59011e32540668b071591023e01585810af6121422580c7088a031434b824480c701742ce802b0e2e1c5438d8719066a16042bd832f06c2176c24285a7018e11140628245021e296202ec02f00f61c5c38a8719195a016c19a85850b0215ec1948063011e3254269805d0b6e16e46368b63077a00d401b80170f7e285c52c8167083e02b4147875910d61dbc5a4810880bb353438a8717011e325438c8cad0056384431b8bf100ba0cbc194846704a2380400a8aba811f017404781d903db005400441d99a9a00ac70887170e2a16042bd832f0652121406382a8811f0174031802f00f600ac38b87150e3232b402d85850b0215ec2db85b918da2d8c1de834b06a200d400b87bf18ee) (ReplayFast.packedGroup 6 0x2cbc40583f9166e067c0ce8199112a2b24332883c833f16c40cf826b03362d4c5a28b559bd6125c6b34b53912a1f7c2fd8a14968b124c24d8d6a942b1c6c50a419f824a00242ca819e966f1c542ca85930e2e16c42d586c509e237bc5e48e00901716ac2d8886f0e2a16542c987170d8e1b1427882a30e361c6459b81e1033a066440588099bde380419d8493039e202421f4b2f8e2a16542c987170d8a16c45968125001216ac43785810ae612fc2c6871b06660ca470a8df91c162cbc1e08cdf1c3e182c6338c5d18aa12542f78d79170209ac07e90e903bd2cbe38a85950b261c5c36385b11bf20cec1518b2f166d2cfe1358100966f04940048595066a15cc190809b02b209ac0cfc23b02ee067a597c1e11f5d2c7e38a85950b261c5c36284f11a5a346c19d8505163e347a541c7150b2a164c38b8fff0269202e56488950cca198464b85f918f51cd638a85950b261c5c09a86c509e21b1c151812506660cbc1948321150607d44058ae10d8610141eb809b012e0f7409d8c03013a048c004877900c2218467987490e6a0152596c7150b2a164c38b8b278a0a1b12592c75b1c29202e2c987150b2a1c5c36386c509e20a8c3618d971b0a0cec2828d89092610fc40588610f52073c591c7af17912b86190832905692a8e5708d5f17d609646be4a83826a1b0c68947e5824a1c6c43783450fca22542fd8a149103225438d871911021abc5a08c4b0b7a309a440c71b0e321c5c4404a4d9c1612546bc4a1596aa3f4c62e48958e321c5402d8cc3150616ec635483d8cc22d5c7e98c5e8fcb1f7c38d8715101a1f941fc836721a617e45d9480d9abe12546c447e5867606543ca8797105a1f1c3f2886506da18142db85bb16b51f7e38d871916491f762dc85bb17691f366f7833b06e21f7c44787a50f9a0722391cbd7165e16f45d946e1949a38521b4c7190e2a016c64e85b916b104d6194832105761b8439185b10b5e04d450a82b306d21bcc3b5819b11290da62d885af056620f42ca871b0e320da40e787ab105a20343ee823f033a066c5d48ba70b722c9a3eec33b0186031c6bc8e0b09ee125421f43698b5e16c42da871b0e321c5c1b4819b0ed617ec6268c4b168a1ab42de8c43184e40bc4374369907a0da43ee4a15826a1c8c2d785b10dc21e2c50a8b071079285639185af026a1e2c2d886e106520c8415d883d06760da43ee819b0ed61bcc7ed8db4907b37e4379805b0c1637ca1b4c7af0b6a04942c6871b0e2e16142c0857b0ae60da437985fb189a1ab46218507200e10dc61383b91c3e0cfc369889c86d30cec38c871500b6314430585b70b1620f44478e1f0fbe198c1b441358e4616bc2d886e106520c8415d8e2b154604d450a89ff0e361c642c085731896198432f8bf5187e09ac26241358b6237f42d78e2b0e361c642c08573026a2c8c0ce826b033613146bd849b164b2f3459685b917952c8e2d88dfd0b5e38ac09285950b2608fc81780c307b635ec1fc8b0a826b16c46fe85af1c5616543d78135047e09ac6bd8b0b89362d2209ac7af1bfa38ac38d8715066a16042bd8573065240bc60180c3018e13146bd81351c1a126c3aa8bc90bf6046c58a4aa38b6237f419d85af1c560ca419082bb0f1636e450a8aa3159f17ec7d74aa38e361c646258a4b8cc23f6a50ac9ff00b51f7638d814d0bf62fd2391c6e10b6a0ca419082bb024a1c6c38c87170e2a0ccc19781f50e461f7455182b3142a2eac5d48ba7175a1ab42dc8ba5164e40bc1894a158dc21c8c3ee8aa306520c8415d8869056615cc19a826f02b21a1438d8581065e079450a8d5f0bf630fc57a80db021e292a551c6e10e461f74199832103ea16d419482bb024a1c6c38c87170e2a15ec2b9832f0f162a8c5d58ba9174e2eb435685b9174a2c9c28381c3001a0024054c44f018a02a43454aa38f161c8c2d690d906762a8c12981e51fb635f2551c7230b5a1e2c37087dd0b6a0ca419082bb0b1a1c6c38c87170e2a15ec2b9868b14ea28542fd8c4d0d5a310c1e08507089e1104437835b21ba309a53ac7af0e361c5461b85fb18751f76199832103ea0ca415d8d9b14ea1f743c5886904a606543cb87c7108a3f3471148698b5a165438c87150b0215cc3458acf047d1f7638d871917522e9c7ca85b91f951c8e199832103ea1b842da832905761c542d98723164634c2391c1250b260cd42c2857b0ae60ccc190840507b60f5c04b809b0a0e056481984b500120df403087dc8dc30ca419082bb0e2a16042b986e10b5616c42d78e191c2a37bc37982b310d21c8c44a826b098a35bc24d8c40912b1c5438c8c510b2a16042b9814d047e198c06184c518811c8e6f7833b056636ac391888784a63f6a434c2b3024a164c1fc87af07b6073c27887ad8f5a1ae43e388948e471c5438c8e150de631445a98dee8dc30ca419082bb0e361c6438a833303ea1b842d385ad1c32436c6c68def0566073c585833b175a2e9c3d282530bf2223c34587df110d1b86199832103ea2c9419482bb0e2a21a45518b370b521c8c59f8b5d0dc2365a5aec5950e2e1c5415981cf175a2eac3d286ad111e2e943c7902f1f912cfe19483210576165438a83350b0215ec2b98a0d03ca1bcc1598b3f0782312427b8d89018e117411f84c501ee04d43aa4b3d89122d2259bc71521b63854370c6f30dc1))))) (q (q (q (ReplayFast.packedGroup 6 0x39c06387190e2a16cc4378543142a1e7c09e81ad1add22462d480e70eb60ddc25a85431122386243ecb2d01cd203638b8715164d1f7e430887c8f2f218444946858cca2b220cfcacd00fa27ba073c13500f60ccc19080e70b6216b40fd819f091207a434281a90f2e1d6c6cb8e0b067a40e23cbc68501ce16b42d885a9065e0c8413b8a1704f91a1609a80e70b6207a40cf807b06420ccc0fd85ad0b521a143ef87970d8620347158ae11b6a2ca61578b3a8f2f039c2d485b10b5a04d403d8321066607ec0cf81e90d0a1e5c3efc7190e2a36346cb8845161e1f7a406c685026a039c2d881e900f60c8419981fb0b5a16a409285930b0a15ec40687971c2a150c1eb83db205e002484d834f07ed211638d871916562f042dc8bbe8f2f1a1409a80e70b6207a40cf848900f60c8419981fb0e2a1d6c1298ff70f2e1f1c4228b01161e25942c54b0f8e361c6432f85f917ad2c0638c8715178a197c5e0480d8e321c546c68d971b361bcc3efc05b17ba16e45994685826a039c2d881e9033e122403d8321066607ec2d685a90b2a164c38b871507f20dd42a18d8d1c2a1d6c12981950f2e1e3c3e3888f10ca1e9430390250de60a8c664419f826a01ec07385b106420ccc0fd85ad0b5216542c987170e2a16042b9832903d21a140cf83790986285c15a86c70faf1e2c59d419f826a16c40f4807b06420ccc0fd8b01026a01ec2d88321066607ec38a81e9179e1c645e6871b179616b42d48375176216dc0cf4685826a039c2d881e900f60c8419981fb0b5204942ca85930e2e1c542bd857304c60de41bb85431b1a0f6c58f880c84c704d403d85b106420ccc0fd85ad0b521c545e787df033f363470a86f30d863862073c13500f604942c983350b0a16042b9833306421a142d585af081212fc0fc819f0f8a098c0f48b0f07f60f5c6fc875b0336150c1dc87d701cd2c3e09a86850b5e067c0f485ab0f8a0ccc190807b03f215cc2c284090e362efc3058c3295071c542ca85930e2e1b1c817823e901b1b1c283419f826a1a142b9858500f610242c085af097e0ccc19081f9033e1ebc58040e78b0a16041de886f101a039c01c4a1587f637ba434cb0f18f920362c28581069e0ee2342c5950b261c5c38a86851ffe04d403d85730b0a102409285930af6141c1ed45438e32150a1b4c71906d22d023eecdfd142a38aa3e6ca831b2d0d1609283448f8b37bc70a84931c011a1609a85810ae61f742d381e90f8a122434284c110d2285c15187cd101a2ad61fd8d84901b164c2b98585026a01ec204812507b613c44068def1bd60cf4398819103562ad4666480d87f604d23e6c13503d201ec190833303f615cc2c284090e361c645df8bc1165616e43e647c5826a1f740f4807b06420ccc0fd85730b0a10242d385950b261c6438b87150d16094c1378b01101a06543cb87c7108a2c7c3638b2f0e361c6438b8715177e2f145e08bc317461abc6fe8e190b6e1f1258fc32906421b0c15d480d901a36123eec13500f616142b9833306422c7c6fc8d97067607cc20483fb0d861c5c09a81e317861c545e28e2b0d5e3e8481245438a861f7459885b716512c7e2c08573097e04d403d858506660c840f9840903d21d6c1298b1f15063fdc3cb878f0f8e223c42287a5039630cc5918b2f87f640446f54b238e361c5c5df85eb17852c7e2b98585026a01ec2048b018e361c545de8bcb0bf22f3a541cd850926362250bc12506660cbc55a81c293fb1c644fe8a16949b1c6438a8bfb149a318250ac4931c1927f638c8a151fa627f2507cb01176a01f45074a4d8cc2199462f436d86760db250bca1518be16e45a546e186760ce46e042f58b5a0c8419782770b520ddc25a8aa305ea2b2437048918de6053444a8d8d04ba35ba433c8670fce2242500c4f71891224638b814d10ce1abc60a483f8e361c5c02d8ca10d5e310a054c7190e2a02a241ec6d30c16272a3f0c33b06e2181439a87e0902313e437e882b107222aa405c6d30b161adc824883e90130cec50047e58e361c543cc47c5867640540ca473590f6217a391c5850af6204235cc6b91f562242012d0e9066a161419980248a871c6c38c872285eb366c70c82f515910da62dc8c2885eb36e412a8d7a84c7098c5aa8df884c72d14526423399122f042fd8c82833f1c6c38a8a17177904d638a85950b261c5c09a86c70e3216042b983330642067c2d785ad03ea2a0c5968263046a030c11942638b4e16bc2d68b2d0d8636146c6822504c6094c1378685101a1f92131c5a70b5a21bc2d78d8d024a0d1444a8d850cba1c5435587190e1616042b9868b1592122426082f501ae098c3e287d5115a1bf42a18b4884671304345419f8e2a16542c98717026a1b1427886c70546163438c85810af615cc39a85ab0b622a0c58f8b2d097e067c00282350466300c0618653090a202c40483691bd6359c6fb8d45092e20f21b4c5b10b0215cc25f85ab09e216342c28b4506d20fe41e0836307722c8c528860b1792380a591c7190e2a016c64e85b718c10da60928719013606641b48a510bf22c3e602866118f5294638d8719192e198460748099bde38045918808907b119c34a8c8c901716042bd8485066a0cbc0878573097e37e47058d591af238942338495161e302c06c8a50833f16c42c08573165a12fc2d5871910de) (ReplayFast.packedGroup 6 0xd1a34cc7110d311b6e38786da86d70cec1b5436f86760dba057c167015d04260b28108820b0594082410782ca041a36ec70f0db91b7e38786de904320e441547f1907220823e3c8390fe11e2641c878880031f1c00047bd8f8e1ef23b2c7c70ec91dee416877a8ec720b43b1474b905a1d2a3a1c82d0e851ffe43587fe8fef21ac3fb481d910a2072409c88510251fb644287ec904f226c41347f591361fd2412c8a71049210e43088728ef321843bc476190c21d82210c87b084120ee43d88548e8f21ec3a34835911e21223a0c88f0e8120ce446887090632234423458b9086162a2b5c83b0ad520be41a856a900720cc2b547d1906215aa3e7c82f0ad510864018420862f1f4418b472f8f9e0c5a000c72f0001204638785390d5a143c408443b867a10ea21fc33d087d02b60b380ac86e30cec1b8414f82c2053a106c41b04191a5e2aa86968ebb1c543ae45e58e2e17924fec71920d91cf638b873c8ee305bc3b8461182de1842246c013091900be0b6802e81d3005407449ef85ae4222055c16701552256272908691271c5c82e48918f5e40da060c16f018102ee0b780ba817305bc05c40bf82de02fa05ec16f017904ce0b5813290fb02a47f8415d82d205720acc16902b1186638d86188c2f1c6c30b46158e361852089c16d022504360b6810c821f05b408746ef8e2e1bba354c7190d511c2638a87088d4f1c6435346a58e321a92351c7190d4521be0628fa482af05a40ab415b82d2056a383c7150e0d1c1638a87048e071c5438147018e2a1c02376c7170dd91ba638b86e88dcf1c5c373475982de1d621f0c16d07c11a3e054868e90d30b8c83b479b910a1e6a42fc22d0f7207323e9c3170ad641ec3e947c98f920c5a3eac3170faa1f4a422c22d039e1ee682b87b883fb162c7ce885e83ef07dc18e81fc8faf07ac1fd87248ea71d4c3d7875a8f970cec03147b18c42166235cc0a90e321c5434482530d7104d605487190e2a16042b981348f1f031413c476b8772003c1de4753829a1c6438a88688d73162c4218fdb105a1f9c586454386761ae42a183708d730cec7db46858de61ae22a1c7af1f79017638b871500b904de09b87e70a850da602d871b0e2e0da233ec6d31c21150e38b87150cf90da661b86af19090d16379805a866b090c6ae43138c72326a17ad04d03290a164168752833f193c243419989360dc209ac6291f4e1a22092c6851129039e19d833d1bd502a6199832f06520c8409a807b024a02a42d485b10b5a07ec0738277154640040f482b50f162e52054c3290642049480082b70ae6161409a807b033e102405481990f1606b653a8b3a833f049480081ac81cf02a407380c50689049605480e7024a1654063819f033600240bb823a833f039c06380a9024a0ccc197819f0b520c4a0cfc13500f604942c985850ae610240cf8ab507b621f458f8a8304a60cd20cfc13503d215cc2c2807b08121c5c190833303f62f0c38a8bc5065221f415d8ba3033e1abc5b48b231c45067e07380c70b2a0ca4190887d057608f40b880a8829b1c6438a819f1f9e05320cfc65f0cca301a054c13500f616142b9833306520c8405485ab0b6210240fc82f520020adc0cf82851126150c50a8a8d1c310a1617a8333064204d403d80a903f20a1407342f590fa02a407380c711260ccc190813500f607e42d885730b0a10242d785ab0e2a067c2a18a151c2a38643798bc4833f07a409a40a981ce04d403d8333065e0c840f980a9033e40040d685a90b5a0bd40f48277164906b61948321056e04d40f485730b0a01ec204833303e61f5a0cfc0a906660c8409a807b03e61c540cf85a90b5a07a46c68e150d86224470c82530de606544b28fb4833f04d40f485730b0a01ec20480e7018e0ccc19081f30b2a1c5c38a832910fa06b415d85a7047e094c19a8bc517862e8c0cf86af1c550cd609a81e9156a06543c7888f0f4a0cd41fd8dfc866b0acc131c1e9039d067e38b8715178a2f0c5d18b010d5e366c4048dfc81530ccc190813500f607cc194819f04c607a42a180a906ea16b46cb8db50d860adc5948e2a81530ccc190813500f607cc13181e90a8616d407381250b2616142b984090b660f6c054886e84c716d41998321026a01ec0f980e7024a16542c985810af6031c13181e90a860dd41bb800908b2426c1a883d70f96121a131c5b506660c8409a807b03e607a40d6419f86660c8409a807b03e60cbc32e819f04ee098c0f4854306ee1d6a131c19f10fa1e2c09a807b0b6a197443e819f15c2098c190832f04ee0ccc0f987190ed621bc2a18ac916820da433088810b7630a2131c65d06420cbc0cf827701ce16542c9871b0e321c5c38a8329018a2a8c15a86c70f1628420cfc65d0b6a0ccc190813500f607cc07381250b2a16042bd80c7033e07a42d98543108a0ddc004826308b2426c1a88487161e1ec20cfc333064204d403d81f3033e0dd40f48542833f21f432e80e7018e16d41998321026a01ec0f981250b2a0cd4197832921220aec11f827d10de150c1b4819f13de3eea1b4c1e31b35067e2a1871911020da42db85bb033d0da644088950e321c5c1b48a0e93df0cd42c28333017e002c05e4285818a0a12449c5b10b5621ba1b4c3690b721abc5a7479f8d2a19aa342c68513f906b62b98585026a01ec20483352122)) (q (ReplayFast.packedGroup 6 0xca415d80c50b0a15ec07790a3008e09ac1eb8009205a15941fb464f808a28222b2c0611fa90d6602283f307ad05fe062858506b212d40bf8009008e424a0bfc359096a163c25b817f018a000c2b2844107b2004439145658b4a163c406859108b60f042cf86e11f1e15940068a9c8acb1e2c1948321056e1c6c38c87170e2a309c6158c2d185230842f48e1f149636ba1acc0c50b22117422c83cf00120d642d180c50b22159422c417f8b4a193c2d1817e8c9f163c406859106520c8415d8b8282ff03142c885810af605fc2438009079e116a077c58f101a1644054833306520c8484c81f905762e0c851864f01de169401fc5850b02167c0bc817f077200fc54e87e48c9f03142c885810af6116432785a5090d328e02180130b0a16042bd832906be0ef4058908b00e1327e22f834681eb02a438c871501e932766dc8fe112e622643de872110ee02a41148c9d1af60e0424484bd0cd638aa64ec2410e321c5c64d8e270caa194c22f861d0876125c7154c9b866a36e25dbcbb7087d3266197832101ca12d413c4c95801a06e401f4c8b801a322a649c489087d3236054837e942b02a450a4c8b83720612644cdd718be37242338d408ed716142c0876a98ab31541154c87832240744274c8586520c8415d4c8381520ccc19081a503e9319619e8fa898c71c5c38a8c2518ca1abc631405d86520c8415a805c98ff1a54333480d8c56203263ec13d010d31ee6bd87251a6100a60048029012931e67008ffb1b551eb63d681ce98ef369c0d78d8898eb118c43d4c7383d606425d0cba1068d10e623184388e531ca41a340f181e205624fac9f518e342c40d48d9b18df07940c84a8f8e361c5c54743698f5e17ec1b44c618e2e20fc2fd8c61174905ee002817b047931b686087d098c317ec6304b898ca2117c423423397121c6c38c8715046531ae19e8c6983ca3ef2633c1e503292f662fc8bd88cd31a5437986690fbe3f82630c6af17a52bbe6cd8e2b04ae36e2520ca4101b62bba62fc46308d6352262ec2ad1b61316e402905e98b3382c3798e0c98af38643798e1498ab3fe421e4bdd83d2079468948838e361c544414bb789e20a8c3644bb38372068a5c5c6af1f5d2e263d7871b0e321c545eb85f917b92dc66fe8de3070e3862441cb8911062dc25c4c7af0e361c545c485fb17151f9638d87150fca1ebc5d985f9176d314e14b86a6989f000c05e80bb043e00fa620c2d9027130fe00a835e98770b8c0ef4c39842e186261bc1f703f2084c0d24c358612056a01bc037053e044a60fc4e509ba0dea60ec5a108fa0e7400983609833182c5b085f4982f1a542e04c15847a08ec15182531f35303604d8095181708540604a8383c22a0a604c5710985221e0f081c5110d301e1488278980b061c16e908898070ab47f34c019ade35b419b4bff8dba430483f4bfd8e8e3ea25d1c59f03820eac5d1818506fe08745a94bfb83c22fe61298844910f221c0d34bf784ba064a5fac5a503a2062412083dd0bde221422f863a961b07445864bf1864a0cac1284bef84b208b208fcfe10ef2047a5f5c15901352f8e16e8211066d2f7e4308f2697b733f467d8336831f095c0c74bcf84ae08a25e6c0150b4a2ebc110835f085a420a5e5c4e9021d2f262168bc5843a18625e0c7df0f252eee2d58bba977f1b6428787d2977b109c1bf4bbb8376068a5dac1890532070a5d8c24d04752ebe00a85a50c36088410e8184975310bc3b8405783ae015a5d1c59f03820eac2ef4ba1870a12241c04b9b8b1a0dfa5cad01f10c92e4e1c28b4e965b16a41bf4079876a2cb203ac079000601d25c7c6cd0d8e0c1c3ae4b8d8d9e1b1416d86ee970f0b843774b85852e1a925c1c0c7047909fe3dc822a84f709fc18d827a97030ab47f14b7d835240e25bbc2ad1fbd2dce36886f10d892dbe0d5819296db16741cf835e96d7168423d836296d3196c4174b5996b2116a5b2c4e507712d8e36686ef06321c225b0c8510e392d7e2d0835e96bb3c3c0f18ea696b711645acc00506c52d5e315845c96ab10b430c4b53884e18625a7c60b0b852d2e30f859b0b312d1614287aa96830e141a14b3b801e0e841b04b37851e1f4a599c39b06fd1b2e2d4839f06fd1b2636585970d912cc60f481ca965f07a47cf4b2d801e41aa594c5a916512cae12e81948f131e2418b4b29873e0e02593c2a1164b13843524b238b3a166258fc1e303952c3e1708892961b06a40c24b0184a606a40d2487b90f6162a570c72b0f7608a2566c243045121ce2d288729593077c0c44ab58a620b9c09c4aa3836a068a419c8330f652a3604f80569507094c0d34a5189120fe41c14a178e961eaa50ac3f906fd284630f86e30d9920162328804941f027c7d4874700ad278e31680c304d608fa453c1a9113707840d147c38c3e1f0a447c2ad0456073412081d10311223616b81de910b16941b1471f8b4a1c7a43dcc1b087521ce00a818890e31c847d8836e900b10ec402834890d7187c82248618c5a030c11f4855867a1cb2424c66d087e1bc427886ce8e630cf439841d982ca0762423c33d21711fbe38887ee8c7b135431e483994a2016a18ac415062920b600789e28eff003c3bf44998e1e1262415c71920d10d2619c83488d3b1c4434e469b8e221a6a098c16302611bf638686fc86870ce41a143478672) (q (ReplayFast.packedGroup 6 0x214c7cb876710761c6405487150b221a2412986870912079c07787e11b4e31dc0be81351fee35ac68f80e3008e10140ca813b03c2026a3f0c71b0e2e3ea419c822d1b921abc2ce89cb0c1638023cec46103ce03bc3ce87bf0d5a17dc41d8c648f7f164405487150e321a1c24485648f3b163c1ee857b03ce1aac01485730f0f141c355871706660ca419083d9008a0aec0ef87bf0fce1e72230c1e701de00a435584610efa316419e86f30b463894369859f0be738543058b610be51df602d85e90055118623086f30b3e1dd62d1848a8cfb090422f865488c3382c19e84608917016c015860b0cf9118638e8c1910a238542fb859b0da638920f3c0ef005216442c787170e2a079c362848b08c238aa245c59101521c5438c86870912079c01487150e2e16442c786c51c1a0cf42d285a31bc631d471344619c1a1c6c38c85810af616942d1859f1bc612047138e1908c6182c34a8c8e83cf1dd424584f101de00a42c8858f0e2e1c542bd85730a0e1b1c36181e71b1211847d68fa9067216946e4448f8c162512230c2a301de00a40548333065e0ca419081cf039a07840f481d71a3e2f6c0238011034e08d400441e7854611842d182a3067a3ea47d68fe112e61de421f81cf087a07340918121092e123c0f481e70a2e07540eb814f0f0e412c098846508ce16946eb44618b4638942cf833d1c2a3f847d4860b0ef225cc7d6805b0246048421e81cd05f2151c233846103aa075c37e877d02611dd601485910b1e1c5c38a857b0ae60ca41908ffd0a0d122e27880290b2202a438c87150d0e12242458e0d0acb0cf4804448b8e3202a438a85910d12094c343848909e200a42c787170b0215cc19086c70d860a8c24584c102b201740d7902d1abe159468984050e47011c04d4565827a048c3ba80e2891716442c7817d00b903be2c880a90e321c540778d730aca388c3618d8f1fd600a42b28e2301de35cc38a87170b22163c36286c70546380c70f8e230d86363c278833d015215cc1908fe112e610fc2448c330706122c202866502b63f6c6d786e181862cfa245c02b00b613c419e8cb101521c2c7d48fe10eee25cc21f843d0912122c247851507060f040a484170fa2048486084988acb00a40e2c03f1c05067e7da8ff682fb02a438c871504de1a22077c0291c060cf42c8858f0e2e1c541948321007e388c36286c70d8613c415a8d8f035e387c036c497201100fe19e87150af615cc19483210d5613dc159850705763124567883e8053163c38a857306520c8440680ef005201b46b98e2302b20aec159817d01ca101470f803f0de604f457d417d80da37cc0bac33b0e5901b60ba860b038a163c406832906420aec0be819f0e4601b42fd86e10fc216842b247e1960e37da370c3290e2e15ec369898d1016045c8458ab28acb1b847d7406d8b1e20340ba817d06420ca415d81c5027600a438a8333005617a42f5814916fe0f040ef806d0ea9067e0be858f101a0c8419482bb00520ccc072840503f200fc0f481cf12a23e820bec58f101a05d430582b30e4505d60e280290b1e203419483210576067c1e08175056600a42c7880d0f1605f41fc859101521c6438a8dfd0aca1a1c0d784891b3607943f045658b1e20340778d7b1bfa00a41fc8b0b1c5505f62c7880d06420ca415d805b00520fe4077871b0666039420281f9007e07a4547895f18f505d602d871b0e321c5c2c28581189a312c61885ef16f605d42d285a30b3e05f45f486351c4e384437988811c4a03941dc419f8b1e203419083290576016c17c871b0af615940cf80c70f16422c6218117155d15962c7880d06420ca415d80290e360ccc072840503f200fc0f48ba702362f420cfc59108b611742c7880d06420ca415d802901de10dc2c285810af615cc20484c5008e19741ec83530aca1e2c0cf8b828acb016c38d8717189a204462141c581de163c40685910e2a15cc194832102b20aec0e2805b00562bec2f5878b15b205f45c141c58b1e20341908329057603bc2b9815900520fe42c8871b0e2e15943f28b2115ea1e2c3578b831bfa35ec44f81c502fa2b5a44fc71b15ca1f84816849b035e38aa3f2c32106520aec2b981590bf6182c39182b312221332391c59f1c3115962c7880d06420ca415d80ef0ae6056401483f90e360ccc072840503f200fc0f48add15ca0acc71185fb0c16021c70c82850362378c19c858a82ff0a14043403f9a4e34c469686f300b600ac30586d31a46166c695403d968a021a014c58f101a0ca419082bb0b4a05fc07785730642163c0ac880d0b2202a4199832f0f16031c5c190a3007a039413e837f007e00a40fc8bb28053011c014403f8b1e02a42c2858106660c841df85d1034607e4023809507ae002403080c0807b163c406878b018e03bc2c28581007a167c1dc403d807e00f4022889e807b163c2c2857b06660fdc1eb8003008e02f40bc803c807f0c842c785850b0215ec199832f20a6193c1fb83d7008e07e401f417f81de15cc190858f02b202a438d87150b0a16042bd8333035a07e4023809507b60f5c1fb80b100c200242278383077605fc2cf8a9c82ff159461340ef8b1e20341998329064203140bf82bb0b4a03bc3c5872303f206b2391c58f0b0a15ec02383d7001200441fb4565984617e461640ef8b4a163c406832102fe) (ReplayFast.packedGroup 6 0xa4054871b0e321c5c38a833306420cd42cc836f0be61a1c34481af0912094c0fa909f01ca11841e68bd30bf63282230c89108c1039607a86d31b2607940ca87311c0e03942a18df68be70cd401480a90b3203d41b786f30e361c5c1998321213e389436986531942272c81783d1079a224423081f5216217cc00480110ee9194e38b83330642182c2fd85f918ae42c40fa8bc3079a2f4a1b7c71506660c840a483c3078e32043d78bd5213e07d41b4d0b109150cd607a833506520c8415b878b068b1b4c38b898d10150cd61948321056e03d401480a90e321c5c38a83350d0e0da43298241068a36d4157867d1fb90d1605487150e321a1c0148333065e0c841a286f302920dbc13b81f50ea61a161e1859886df00a405487150b320f1c62482af216236aa19ac32906420adc01487190e2e0cd41b486510ca6117c12080f50ed61a14157867d06dd1a162c085731b6a367c1a28a570d0a36aa3b5c0f5005202a438d871906720dbc2c582af0fb236d41a286f31b561df45a085da8d0b06c425f467d8e2a0cf419c898f0de622721b7c0f50d0a22646da87bd04550da61948321056e03d438a8e25215e1bcc4c78684866b122407a80a90e321c543448253066a42bc6d8909d1c0e03946fb834786763f6a19ac71906520c8415b80290e2e15ec2b983330ca2117c19a81f510fa0d1c283878b17490d1e43e8029015207947c888471af90cd638c80290e2e194422f80a90e2a1a24129848906520c8415b80f50e3616042bd82730b320cd40728347079a0f1c0a48369090642c400a836f0c162a3c0cb818503a219f44c488408cfb03d438d8717055e1abc6d389cb10f50dbe1598c78868f20fc30590b10fc2380219ac5850b0215cc2608a5708820f8485883b918c6325454e40f5805202a438d871901ea37f419d8899203a0cd470c8c710bb90cd619a80f51bfa0cec7118721106a3ea441d80290b6a0d1c33e83850ed60dbc347c60b0b862c342fa436f86660ca42da80f51bfa0cec711836f1c4e226419a83470cfa1dac1c28721106a3f84421901f00522fd44ff85c3035206140ef8ca3166234c233ec029187d0d1e19a80f51bfa0cec71183dd07e634240eb8c18866b03d41a383351c310d1e01480a90e361c642c285810bba176c0e083ba866b378c07a8dfd06760dbc713858b0fb20e1c19a834686df03d46fe833b0d1e38642c58c1b0fb2409c44c87bd0152427c6dc836f19c627d452b8e0d0fba1efc33e825315de06e40d249f58b0a16042b983b916e2378c4fa8e0d0fba1efc33e84bf1c56094c52649f580521c6438b8621193e19421b7cdfd00521c6438b838b06de1f743108a570ca2327c6f147dd9c1a1efc3ee468f81ea37f419d8899203a1c6438d80a9005217740d490b1213e366c0c982530d1e2bba07ac02901ea38640d88de30672226480e89f4866b11ac6ae40f595aa0cd484f8e270d2a38ac07281af01ea38346cd825318d50cd656a8e23066a182c02d859700521c6c38c87171b722b5c71586950cbe1984713865304822b8419e89b912ea32647064ad59c46182c38d871913922b5256bcdb9066a165c05487190e2a03943448e0d04a60cf43df88991c4e1ef464d8228866b2b5c6dc8ad901ca383419e87bf1132389c3de83351b721e2c1154ae5880a0f6a56ccad71b72388c305805b1c562b64572865f0cc22bec706833d1132162c3de8c1b0cf92bee01480a90f6119f638c8717087619f41144ae595b22b5c711860b005202a438d871906660c844e487210b3220d431085bf1c1a0e146468c9d080a094c57781f9034d2b66715832906422b5c15b8e230c161c6c38c8e270d2a1e2c6254ad79c46182c01480a90b32188c314862f1c4e38ac7068695067a2b567d487210e6a20d42df8385191a28542028afd03d234c2567c3390e592ae61ed838309e2324a525c54705f2423a504c721106a2d3a44fcab9160a0454617488194b62b5408c8ad0900b20d443b85c5160219aa0a4c77d02910d1630583448fcb00540c247e19a9a383c38b832f065206bc6d587bf1c220944369824317d91efe01480a90e321c5c30e8b888f3b0acc0e7478780521c6c05487190bb60e141b647759c3e075c683470b8d2a182c4e446f7897a09da35ccc47022a2b0a1efc2af10890a3613580f883cf41e4401417d83fa296209ac0a903c2068c85040ef818e031485b4029805203bc0f3813502fa1b4c2d18e0682fb04d4077802902fa182c2cf8e0082fb04d401485a31c0e1c6c38b85810af616942408dc918be324209ac5a301de079c0be86b9026a0cf43058fa9107617c438e883100b61bdc37a80290e2e1c6438d8ca70b0215ec2d284811922074c0ea8c890a26134c385846307be0d0465987d3051a170a35cc1e701de04d4305805b0de61b4c35c85a31c491ae6305805b0d5a1efa09ac59f02691186015871b0e2e2f645e1413583ce0cf407780290b2202a438c871508c218c4369848b0de6385434386890912094c35c8dab035e04d46c68899203a3fdc0ca8d23080a2242230c5a31c2105f60f380ef02fa1dd40f3802901de05f402d860b00561b4c3c3877d0b2202a438a871908c21a1c244859d0b36375c4028d548f0f38042cd8e0682fb00a407781e70f3a11840be86ab0b1e15ec2b9859f1c02182c2fa83dd0f0d05f601488590f7a)))) (q (q (ReplayFast.packedGroup 6 0x1742c08573097e4364249860b107100a6072833d005600942f3880d00ba1c847d8802901521c6c38c806b0142436c2ed8385024a1ebc09b8d850f9a0daa09bc0e5067a00942f38bdd01ea1ebc023858b183606c420290d707b605342788438824b1b0c01240f5804a179c015805d1419028603580e5067a00942f3802b00ba00a4054871b0e3202846cb8e1516fa1772035c0e5067a00ac01285e7101a01742c58c1b1fc21c5c38a85810ae642c46d580e7097e1f145db806a81cf039401285e701520ccc19081a703f2011c2028ab8814300942f3880d00560174072833d1fc23f642c58c1b0e2e16042b9902d0eb6122425f80e71b563634050843b179e18e45ce40e781ca0cf43908f97005202a438d87190bba06c40d48c750056367c0c78d808147039c072802b1b5e009401f861f1c360cf47f08fd9014608aa073c02b055a36ba072c0250bce203407a8deb0ae61604015805d097e00fc30f8e071c06039c390885d106a382c0728e010d2a02a438d8719065e0c840d785c10b7e325c0d4838506ce049457e889b04ed03d601285e7101a00fc30f8e071c0600ac02e80e70e42217441a8e0b01ca380434a81af0b7e0e146468a15080a2bf40f48d1e81cf00942f3880d00560174705803f0c3e381c0728e010d2a1c6c38c81af1391039601285e7101a039419c80e703623722072c7190e3602a401485dd035200942f3880d0056017470587211f2e42c46c489f9032501ae38c87171fb225cc115843b0c6e0c4a01fc02b20060092015c0250bce00a40549054804b03d40128437007d009601280f5005601ac3108627026e03943798e1e826f1bcc71240e580560094035862701ea18bc0be82af06520c8415b871b0e2e1b4c62680e50c16315a072c32906420094035862f056e00ac38d87170666313485881f50bf62eaa035c02b01ea009438d871706660ca41908e0318b218743148e07056e369c36982af131a0d14626858b09e217ec2fc81af204e04dc5d58e0103f210143c38dea8057009407a802b00d618743138e070da6380a035c02b00b603d4012871506520c840d6806b1c0617ac3698e070c460adc6d382af131e226480f90b11f220722035c0250c5e01ac858902a80d70ca419080250c5e0adc310802b00b603d438a8333029217ac36990af1c4a2dfc07281df00be01ac00441ad804a03d40d681c51c1e3804310848a838b0ca419082b700b6009407a87190e2a06bc31081c51b5e386c70f82af0d2a31420e2c60b00b506be3058e02835b009407a862f0c46122c701417d8de636d209ac6b9163903be08b8ab281cb009407a832f06520c84310862f08a603146d88d7704f20ae412c88668147090c6a8406b802a16142bd806b07ed009607280f501521c6438a857b0ae60ca41908025190a028c6d782af026a05f407780c50d0e0564227908b0ea905f607a87150af615cc7018507140104d607280f5004a32140518daf055e00a405485990e321c543798e1f0d12094c11687b71f5a073c38d871714ea17ec1e68c4d0d5a20fa051c0f5018e0712012c0e501ea02a438a817d03fa028c0f090a103d21ebc09a81af1a4e387c02386f3034e002404b826b004a009c6b98a4f0f02335a051c0f5056600a405481fd0b3205f407283330642073c3d28877068e028c6b9836903f206b21b4c0f501ca06bc70f86f301520da4129866d0912126c1c18df286d3011c00480a9047605dc0d240a3805202a42cc826b014608fa1a3c02901521664199832103ea06b605181ac83fb05f407280f506520c846d782b7055e29d407280f51b5e0abc1948321056e02a438c8715039e3eb40fe86891c3e1bcc4c78fa883fb03d41578bf882fb039407a80a906520c840be8daf056e0abc0fe836903c207a469384051be6069c129834686d30fe41b44335866a2eaa1b4c0e501ea0abc05487190e2a073c42287a504a621743448a591c3d0cd65d686ad174907f601480a90e2e1c54199832103ea42845d68bab0d5a16641e68c6082fb0fe407280f5005202a438b8599079a0cd40be902d2142072c0fe89631f4107f6850902d01ea1c540fe895d0d5a25920bed09f1c361c6438a90b1035e383c70f86f30d2a2e444e8866902fa094c09a817104750cd6072909f1c3600a4054859907860fe407a81d106d20cd41b781fd216206bc7078e1f0cd22a0c0be41fda14211840fe860688c32e2c07a436f9a0200a4054859907860fe438c87170e2a1614199802b0de6387c3438689035e1224129902d1b1e42844048bb91be6013c20280bd14050da61e683c300520cec19e83391be6380c6e9845d06e630fa19ac57b06520114008908b00ed039601480a90b3203d407287e70e2a0ca419083350d5a016c0a485eb07860da415b8a75131e21021b4c0f501ca1f9c19a86d30d5a016c2f5814907860dbc84f836901e90dbe0a480f5005202a438d871906660ca419081f5110606b40ef82b707e6427c6eb848b1b260ce42ee81e516f90cd607a80e50fce1c5c199832106de0cd40fa846112c60f0c81a81d110810cd61b780f501ca1f9c38d87170be6150c19a45f381ea03943f3802901521c6c38c87170e2a0ca41908689035e094c15b8bab189a26340cb860b0bba3f6c6d545438056182c8588c5686df03d401580e50fce1c6c38b85fb066b321462640e581ea) (ReplayFast.packedGroup 6 0xcd42e98a7b00820064670425f8aea0c7c38482c90e1e05a40b58a6d05da05bc4f085d502be161c198865d0ce62a8406c82830c322afc10782ad0f9243ac12f44a1900620742504a2582d205ac57b8117156103be0b4816b01dd1e260b4816b02da287408b8a24826b1aac2ba831f0e0e04d239bc0ab024e0412397c1150a3a2c722eac16902d605b451581151441079e388828f09b6079c34d43358b0e0cc42ea9082826b15f419386ab0dda05a40b58755026a2df45568c4705a62bcc2a382f902de282c38685870662186462185fb041e107c19a816d149205bc505816915e6057c198831f03ea07e403d878917e6065c5a18019051602b439b872e8f1303641418789029d04d60b4816b0d661abc09a4b7d82d205ac35680ef81de2be25bdc1e518051c5e1f980130e2e0d625b8c29104f92d8600385e70a0a0ca422a852716af077401f4b45861607ec2d787089423148450842bf8a4a0afa5a0c33d067238f259fc33d06723d223d7cb0d0f5d2ce614d84e902252cd60f4860496430a7432386a8962f086c0604b1588fa11fc01f4b0d870210941c1410d821a138c2748454807b00f40e74b0b87b2108c1ed4697801e0d72076c69709c603b418d810e9613109c8414b0787420e02582c52101d210ac3a64b01849a188c32c4afb8b2e163c577c651053a1962570c3f307a92b662f38b8c95af0f341e083cf0e31122e17d818909163f92199c4230c56028c3158b570666116a56ac47320d52b160058fb8957314a4296871e953b169c5914a919f522a3e39a8afc95070cf48054a778b520e7c2ce85de94eb06ec2ef4a5783ea024a52ac16f02d6004403846f7865a05a418f816d01f21bdc07d4a53801a00ea528c16902da303c58a80d914a5293e0b4816d18262c5c06c8a54944f05a40b68a2701ba2c22526c5870afa2c8c1fb4a3d82de05a404a4a3182de05a450bc405012928561c2803a941b05a40b680c51521281e12a8d82940b05bc0b4809294071db41304a01864e0c7c15d438d82de05b459c8a3d0032281a1c3c38d070e332a3bac4290ee90a6614c8291034927fe0f882b493f3149409c49f587560dfa0c0c1df0301227614784db020e43bc056489b8afe12fa448c4df097d221603e82f7029d220e20c8513100521f61498213032e070a433c28f0d31211e2ad815c9087031c3178847047e413c17f815b0962210a423c62f018e0c1407b815b1087153c22e41dd89ca13741c041db83b607740154841860e154c3418708835b06b41c145e585c2179241fc047080a0f5a41cc3730e3630fc29380e89057186c5de9082901b16c41a3838309be0efa405c21706d6186c1a348098b56177a3f3c5af20c91f8627086a28fbb10b461c47cd884e18523e2c1a506060a4401247bf8b4a061a0bfc17f10c51ebe1df83808f170c342ad815a8f0f148c3764781860e1c1a3bec5a314091dd610a808d01791dae27584e701d115ce18585728ecf1b24367861f0ddd1d6e2ab8753860e1c123a6c549007e1cfe26f84dd01d11c6e02d855101d2137401f4719802a169438bc88507b230fc272854b0a3e109401f471586fe0e0c24dc54909351bae30585f48d87155461a467d98da1b72334c52f0271194e0c482990309008604f80208c7300340dc85be8be7149c01f45bf830a0b740c34589837616ac0d2458585be01da2c0c5570e0d15ee04280210e7e1d322b9c5570e1115a62d881a68047040c011403789da00da2a1c50516ad126e26f805c85b30b64845449387e20e7401f448b8526113a07bc30501ee11862aa815c889f086416b802a887716340d1443782de05b421b4439824e34da21bc00d086d0a360b4816d051910de0dc8038824b16b40924399892a2f1a1b7c62f08b10dae2138369842e420a1a3c5b106fd0d162188614866f15540ab433389ba0cbe2a8803e865314141ec43218c5a08f2189c62d04750afe171908a857b011c2f383d88467138435341fd89ba110426141c98ac2159c2b486af05de2ffa0e2c0c5096e189c22c41b1854220aa0d7c0cb099e04120bec55302f906b604c818f8aaa03dc182815882fb0c1c3418704829b0b9437641498446030209bc5d11589049625e838281eb075c02b8a170395039e5188b35019a29da072c5050c5602a61ec800708b5028e290852708b5028603b8071043602fa035c74f0ece021c52880e2804b00945f1405d804a1baa02dc025073100fe01285888057009419b4029857a0c6415f4025804a00fc30f80290056384485886c31b2500ae012802b0e2e1c54194832100b60ad4364405b81ca0cf401580250bce0174051858b183600fc30f80290c16016c6d88e2509e210fc62e86651fb500a6072833d004a179c015805d065e0c84014825304ee42c4050806b201a36d2050c0e5067a00ac8068daa80d7028c30580e50052094c19e802b0e4221dc3cf849309121a5441a80a90b7e0e141c0900d1b4500a6072833d01461c8441a871b0e3200a403580a10d2a182c60b8bd70352320a050c0e5067a00ac05180250bce0174390885d15fa02843618d9681430fe4072802b004a179c02e833d0146162c60d8721106a02a40738df907f634b402383db034a13c40d4843f06ce2d3a035c0a903c201ac0d380f480d7078405481a70d2a07845ee806b080a08ca035c0e50056028c01285e7101a)) (q (ReplayFast.packedGroup 6 0x5b4524816f141605a4579816b05f2050c09f82f705e61d5444e8ba517e6097c00b801910fa2d0a055c141083e083c3e98317025604bc0a590df015604f40824141841e05020a3c20f09b60a3c16981d90283051c0a28141062e052c86f873683b30b4c28e841f041e136c14787d30ad6050c09f863f0156049c0ec40af840e00cc0b68a4902d62ab40b78a0b02d22bcc09a8583065a057c193857d048a02bc1458283050e2d0c5f98be7066a0aac6218755083e151c10586ef0d4a06c435c865d184a147426c8a4a841705b4524816b155a05a4579815f0c62191c3228c3d0d72145c26a867c840f00cc2c383310e2606ce30c8c42815f00cc1238245015e05b4524816b155a05bc505816915e604d42c1832d02be0c5c83f826121be43043cd820b1686006431e8c3d040e1aa42da81b2841700cc1238245015e05bc5058135066a082c20f8c42848f05a4579816b05f20bcc3aa82ab17e509160b58033155a05a457983270afa0b2c1698be708e21ae2105c16d149205ac556816f141605a4579858302be0c5c83f90df2182082c61281b1040e30f428b84d5019a1f4c0a081048417437c0a584d90585081e31886430d72147436e40af82de282c105820f16860cd46214033826a05bc0b4815f02d617541038115058e27b4019855f0ace158426a84cf09b2136c5888b1315fe2c6c05781310eaa091412387d50416083c56582ed1631091e2c1816905160a1c5658ae90c8e06c2122c583065a05a445688a30dfa197435286310c860cfa098c575063e04263388708815f05a40b582eb05de2bb41558754806705a4103811502de27b416385d502be05ac0988acb0032082c122875515622c64389841f048e0bac57682ab163616e408480af0eae1e6c01941098516082c00c812702121dbc5a38032848f0a2c1058019062e0b140a582a4848b1754145816f02d204544f6820b00320b1c0af858706621c3417782c5062e049c0a580af083e0912098c169040e04540b789ed0baa04d40af816b064e15f41238131061e0a0c147828715da2c6c57483351632107c15587550686197433b8b130a7e1bf445588370e5e11c632286ee868705a40b5811505561d540b789ed083e0b1c2c1815f0ac62e143978b1d0d9218c471486dd11421be441b42ab8aea0c7c339870882630aac09842a986620c7c0fa4131840e04540b7816913da161c1988131041e0912098c207022a091c0b7816913da0b1c2ea81350b06057c3ea8261062e228c3b6814b05862bfc0988ae905522c6c0d886310c8a1cbc19fc6dd16390aa6103811502d204c457485d502de27b40af8247058e09843b6831702960b0c57f82ed16321e0c3ea881711462474193857d067e1bbc318864d1622145c154413182be081c08a8247058e09843b685d5019604c408442a9819a0aa48568470867f081c1638115026a05a40b5872f163a126436e86350bd62ba40b8888085db161c19885d721050b0e00d841d02120a9609380ae848f05a4389871116320cd458d413182d2081c08a8587066204c438982458c322c62098c20702d2045448e85d502de27b400087db101e006c57f801701960b1c09a858302be05ac2c3857d0faa098418b88170eda1e0c08282a9113e04c458883430696377c1df85d10b96179c2cc8b4b0c561202098c2a902de05a42c3857d0a2e09140988049141e0fdc685833f008e285c2378d43092a10fa103c5d502de05a40af816b064e15f453689e105da081c56186ef0c620a94322864315362af41618287019e135465782c514f60cd455f820f04c21f0412342c58032082c5018108854b15f4193816b040e2b0c377816914da0bb42ea858706622b0414784db0d36420c55f8aa111160b1416182a515022a6c0b88a7b0b7209346d4488b82d605bc4f0820f09b60a3c38886310aea057c18f87d511162ada550c16b040e2b0c2be83270f931bb437786db8c3e1b5e2f386ce8d3705ac56087110afa0c9c37686ef0c3e18c40b48a6d05da05bc4f0815f0b0e0cc42da859b0d3a18644458abf041e1f5416282c315022a6c12f86cf0b26431a12fc575063e1aec5638708840f05a40b58a6d05da05bc4f085d50b0e0b2412f8ac1051e136c3e486d70b6a081c36886c909b60a3c387857502be0c7c3ea888b0d351b5e368828f09b61f24364870f02d605bc4f0857502be161c198831f21062afc10787d5062e222c0a590df0dae1a6e550869a8daf228c36886c9026a1b5c36d86951c3a2bde31285e70d991b5e0b583310b0e420c55f88a3111605bc4f0841f09b60a3c38788ff02d229b409a815f0dae1b742b586330c6a05140a08899015604143b28fe88daf136c2ba831f0dae2ade4338aa18cba1c223e4c16b02d204d42ba858706620c7c71087c90e0a1d5455b85b521062a8255bc16902d629b42a3870f02de27840af8ab1157e083c20f87d50fa6222c36b869c9563161c19886188f931c3c0b5816f13c2057c2c3865d0f9216d434d888b0faa081e103820f15022f1455f47c9826a38840b5858706622ac212fc6d102d6175409a85870662097c3648e210f922ac68418e171543182c55f47c9826a38840b5816f13c205a43e48abf0bd2227c5158ce10036006455b85d914f528ae0b785870afa05b451585d9076a40a401c4a2b82de05b40e080408f9305ac0b789e102da) (q (ReplayFast.packedGroup 6 0xf6c1eb85490a42141a38cc4030acd1aa614e86a88e2f0a6c271905280df05ac0b7806e8d83137424346bb8da61ada35cc2ad1fad1a7617d802a8acf0fbc2b3469985f61a62341c5910b1a1a0a34dc2b520b61a6617e85688d0b0e143944683894a077422c4681855a08aa197c3db16160cba33ec56d0ade121a33cc5790afe121a33bc54f02ad043e14a810e8ce7085405f466f894a0e9c164464586161c1a320c5230dcd0a8606382a08c7b20cc31d42a184da08ea135c2a10d51091613582448bab031c11d458b8b1613543ec8ba08ba30e9c25583808b97147c29383d886671414188833307b5171e28f803e87570eac1c0456b897a0e022b3c3f5007d158628380328abf126c1ed44d9983e120226bc1e51829052e0b3814a8253059409444d5867a21ea0d9c165036512662d48ba2892b011438b449382ce220a245c5a3091511c62d2883887d30e6c249436f8e320f5a143c045140906be14381ae80631034018419986760662077c5a701dd02ae2d380aa8687168c580433f8c5e135a19ac3b115a90ca60238a16862f011457041fd8a9207f2188c5e706510a36061828c861f075c0e540e58bce03920ecc30103b10bbe2738b2085db011c51842eb8b620e0a166c5a913e90b2e1868846859316c41c042c789d606c20a4c43502910b16063836e829b14b40a642c38c5e3f02155c5a5187d0aa63178b82854f14c439e42a5885202f2145c2e5050714a437642618b621662123c35f06ba16842424245818608ea113c4671505082e0f58ff70c0e1cd43c842078b5e09cc0d341e78442171c58441d98d82153438341c98aea0c7c2d387088317062c0b4816b06620c7c03d81eb03f629720d9c4db051e42a20afc19703e9052e20c804d07d21f420a3cce10de633720a0cfe90ebe1c7209fc16902da001407d4135808a0f62098c695100904b62d785988257189c259845c8253136c59b41058de619b2077c59b0d3e176a055c59b0d3e1772031c6f30da6274a019c16902d600cc055811b02322ac4537816d143215d418f80ef0b2604a403187090cfe2b1c34080ff14d6298406e8d710c1635b2031c1290c6203bc2c9810502d600cc055811b02de05a408c89d7156229bc20f820f0e2605b450c88e9026a057c193857d0eaa1d9c17786ed1c4229cc305850f05921b7470b88a1114616ac2d488370faa36646fd84cf09b20a2c1418062825303bc2ca8593020a05ac01980ab023605bc0b4811913ae2ac4537841f041e1c4c0b68a19026a160c19683270afa1bbc0948a730d9a1d5428782c91c420bbc305812b1c2e136c2d386a514e103be082816b006602ac08d816f02d204644eb8ab114de107c107871302da286409a8583065a0c9c2be80ef0dde29cc28782c902521d5436482ef1c4217a42fc860b14ca299c70b812b099e136426d8a6b14c629c435285cf0cde1a12095c16902da05ac50c858302be1f3c3e988a505060a3c37e8a6114e219745c241298afa0c9c3778575063e1c2457b870681df04140b580330156046c0b781690232275c5588a6f083e083c389816d143204d40af863101de29cc28782c90dba228441b84d5099e136c5348a6b14e2191c0988a5f0eaa0a1c0e440ef820a05ac01980ab023605bc0b4811913ae2ac4537841f041e1c4c0b68a1902be0c9c2be86ed0c3e03bc322864d0c9629c45348599051e136c28586bb106e1d5417782a7062d03be2be83270dda04140b580330156046c0b48119156229bc077816b02d2297c2be83270dda187c0b789d7083e05b450c857502be0c7c38486bb0cba1664309864114d229c428580cf1a9e182c0f34105806602ac08d816b02d204640b68a190aea0c9c2be831f0a6a14e453587550e121c1c34186790cfe29842f385990d9a1bbc324864b14d2297c11c80cf044e34ea055c1690156244439640af8dde1b32055c3270afa02bc3e480aa81df179c3b340ab82de05ac019811713ba2ac4557841f041e05a405787550e1a02ac29d8789026a057c07786c90a1e38842f4860b154e385c0828a25051e136c3e988370db2222434e410582de05ac4ee8a2b19c2006c00c8aa50bb229e2057c16b0066045c2c38331015e186455740af8066045c0b5812b150e02ac0b789dd0a761e242ba83270afa0c7c3848707020a197451284db0252143c55986ef0d7618c405788670cfe1a0443f8aab153e1e1406f8884825702ac019853b022e1e242ba816b064e15f4198831f0e121c1c32e8105144a136c094850f15661bbc35d8631015e219c33f8b450d0221fc555807b153e1e1406f814e825300cc3c484db051e05bc0b5811713ba107c1078713015614ec0af83270afa079c3e988370b72222453c86990c621bbc0778a7d059a05c454a41058aea0c7c384816f02d6045c4ee841f041e1c4c29d8789065a05a40af83270afa0cc40b682ab02622a7c07f8aab01b20a0c6b884cf0c16300434f86ef1aea2efc07740af82d60c9c2be850f0a162acc55486130ddd02ae0b7816b0066045c4ee878902d20c4417c8143027e0bdc1798755150e2a7c55882ab155e289420f889d003229e40cb82a8806700cc2c38331036605b40198a49015e311426d828f040e05ac556816f141605a4579815f064e15f4107841f028e1ae437686ef020a02ac16582cf025204b45f38b7921e200640b88b42820b) (ReplayFast.packedGroup 6 0x5bc0b4816b13b2020c4eb49df82d205ac027807f009a296a1c5c38b009a299a1c5c16f02d627cc02889de870f0e2c1c38dbc948b07847cf4a3f948628fc32f8a44980f095412e8db2980709bc07c438b870e372c1c58cc6942b0cb40b7833102da06a40e18a150f952ffe7cc8ff697f7135c6884a2381ba037c5114a6782d205ac545807d14cd2e5e5cb89f700fe2b6a5fcc3270662077a5facd111a2a29f46874aeb8b5a0cb40b4831f02da0ddc07d80ff018609da513c13d02d2289c5754b718aea161c2d4840895bf33d467682ad142d1d460b781690ea12b765b885ad208528061968169064e0cc418f8d0b20be356c69981e3056604f456e49fb940200ca1c3c38719a60e246f649e9857600ca3a8cadf0ea227ec04189e88ea305bc0b4875097e713c4151803297db0ad40194be98ed60b1c1cf86a90f7d2ec63118bb0853f0e841cf81c2805f0a7c0174be78aa2130a5cecbdd034e0c24015421b8c5e031c17f8b9c837f167c0df821a97c713a407f4bdd834a084c0d346e98dd21e1c23c86ec97b3138c274845897af087c0604bd58b56069a5e9c42500b60dcc1dc83bd0b42003c8404bd18b3e3f1a5e7c30501fa055a5e3c0fd02b12f0e12886210b4619425dfc22f180d2d7e2418b5f09092ef62d281848f1f0b1422b84550c4e1e3a5ddc21503f119a60328668977315e409c448b886a122a11ec623049a08f210dc21b03092ede2d8863885bf0b7c09c447988f22e2a34ec295176d0a46148869c84ff0ab413f87c095470cf439541ef83de2a8a530ca6103952ede27190d09767147c2a6803e96af2d5c20447bf802a1efa5d6c62f018e116a5bfc5cb16fd09962138c388493092413285d4975709bc3484ba78c5209b42d7869096e30b0c5b882a8974b217452c4ba3a102141a5d0c0c302b12e76182823e8bab18bc2ea4b918c5208fa5c6c5310271122e11180bc847b122c11e4b8b8c42116a5c4c4eb0d452e0e2ca859307b2116c22e852716ff13741974b7d8a3e13742a4803e96c32d841b04b7989360fc402d83da96c30d8c24d845a8be70d841af84dd0be52d1e1f9835e968b167c2cc40ef8b4e03ba0edc01103b52ade2128ab690fb21f42a14a0b808a282a2afc0470abd1a862d486a08667179c1994b05960a1c7a24cc00d093107c62d781f09603166c5804a058b5a2812150c62705410fae00783ea8ba316a42e843ab8b520eaa2b5c5ad0ad52d0e18481fa966f0e9c02e4b21844220aa58ec21905ca077a58dc2d705692c662188bc48f8b167c3e241bd8b5606f40d24715808e1c520edc187031206dc0ed41f184e207c40d34b138aa61912588c5e11613088430c47c58b561f12580c61d0d3e1942540cfd90f2e08ac54086b6825b18740964aff843e02fa57bc5530e011d7618e875c95e71bcc3d64aed861a1c223dec2ad0f79280e19b815708060e0a3dec257140501ae09e806a838f1ef480f8005055a08b411582530482069c0c481e103a2071a574c1bb03092b8609e812295ab0a7c82949f5837a1e6a2b0c255055e27d215cc31f0afa0c9c15c856094db16b45364acb8aa61c1a561c27304da0322560c40507051a861d386a10bb5285e09e8a171fc127b64f6868681df1a7c07785e104422d4a55fcfe10fbe0412050c52b01412af62f383da911f1eac4474ab78af215c42158aaf8a0e0f5231cc4370c712ab62ec89fc9557179c832455f85da10142af883e95531a7c3434aa787461862552c5e720a9223e3dd888e8c7318e45d981b9191606940c3821106060a64015445188a21662550c72104ba2a7e7cb8c668f8b2eec0dd81870f8a0612012c299004929e636686c50cb30c04384429d8cb21944119c29d0465289609e817e9133179c51248879132407c4434a6d94da081c53c81250ab230d2547c2330cad2a063688a80950f179c31585989503090432c4a7d855a09540f28f9a94f73b2c0628edc94f304945368091040d29ce7d6879c94e30c2c2c04a6f83c215a2536c273097a15ac0d2803701fd29ae43381eb151e1e42531c13d055a298a534c3f914c707a401e4a61a07a17d252ec10301a5292e37186c490fb16341c18b0d0b22100c5b0451b90fa08b20a5c51b029529263058eb49463163c2c680070e2928ae0f4817e944b282c28184ff0e6d05fe0bf8afc942f1de40914a0f855a3e52505c3db0e320f62502c4a907520e0238ac83f080a0bb438a4a0383c63fb2443c2ad0f82221c0e749f583ca3fb24f6c68d060e16024f0c3c1068e126c17548a389520e0238ac71507b5211e45180c7108d277677b80c31e5522b676780c31d91229676780c71da5228e77780c51e4d228617f8158913f1fdc417489d9d92031476948158cb6205235cc33b0d71222e14a810a9113169473a48858b4616947a648838b4a168c77c48818b4a3caa3d9c5a51e511d7e3af87b2854b087c15248219042228243fc21d210521f6091877b0f751a06121868090cf09547fb47d786761f5a423c0c31de5170e30581ab190e170a41cc3fb106f07a4419c13d0079205e0f48724900b0cec39547d9855a3cba3e9c42d0c291f260d3829303451f0615681cc8f3706945fd81a28f0b096485e476f800e1dba3c1c13b01291dbe0588fc3012a1db618481588eaf15b42bb84c08e7b12241754737808a159c01f83ff07ad1cbe15d823e8e53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c0688d111b320acc19d84cd02de05a421f89e701062d2221fc0811691039e0298169018605b407340d19a3237ec159838c80bf014c061816902da039c02f800d00be0044029828d087e120c0688cce8907014c198831f051a07cc0b4816d018603e4129832d02de0c9c198831f01a234745ed81e3013e065445c8fb4887f13c42b28d8680bf014c061816902da017c02980c314262fe402980c306620c7c14681f3087e34446788483079e0022241c0c307160f24004443f80a6030c198831f051a07cc278800907920f3c2418d1d087e2a7c40344838716120c67d438b82de05a40b5838b0f4212145b3804b1511121603e80811605120e3988ff6871b360c12fcbff2049017e12980f880a7017c0b7816b00a6123412f405380be097c02f8cf5071a369419e816f02da12140ba8da105da0fac68a8cc5013e3ea43a38053024e34ea1c6c05f071a120c67a448583ae36b2241c05f141a36842828db705660cec27884659a76118e7fa87771f510e36112805f04bf2b3c6ce422582de05ac246413f864e0c7c2828bec80bf04fc02f8a0d018a05a40b680f904a6097c129822502de0c9c18f82ad056a08b401987bb09e21cac28d88bd00fa211212fcd191be20ab442f81d7204233e20cdcd191b0615d40b781690b0e0cc418f81fb081207ac5cb413f8b0e160c0cd805f141a097c1dc813f086e0e1c062838c886f05bc0b6803a871b05a40b6846301f509de0238a56827f017c09f84890336283412f833b001a0e1c438425f8336017c506827704be00342c185870776167c0dd8ab1101109de02f80c5044a0cb40b4831f02da03ec07c84b704ee00240228bf90b3e2ba20cdc19b044a0cb402f80c502da05a407c831f01f612dc21b82768337017c062816902da066c1c6844101f50e3611282b9864e0c7c5f6419b80be0314112838d044a017c0e282b9070a0cb418f819b04ee05a40b680ff08c712240e3c33b10e1066e2c1805f141a161c15c83bd018a05a40b680fb089a066c1e881c6871b0c9c18f8033214a116a15cc05f018a071c0b4816d01f6089415c800306c20d742c883c908b50ae6193831f08822fb214fc47b15b1097e02f80c5044a0cb40b4831f02da04fc07c84b704ed071e02f80c503d907061aa845a833716ac591419382de05a40b6800d01f203ec01c82530912070450a41899556064a069c16f02da294a065c5870662420c19681c3063e07ec3a88d11196e34843cc81ab169a17e45a8405f82ea08942c1857d01a60cf402f80cb159e064c0c4819b0b5a15ac25e8257070a120c6e881c70352097c5048dca84bf2c0434f825f20f9071e2d680050b0605bc2c3833102da00e43d786190155066e0c480d30196017c112832d02d20c7c0b6819b04ee03fc19e85a30912089400281c705720ddc1b0845f10f5071e567819b1bb22dec6bf419b844a168c0c9818b8c3e179c1304189844a032c0698acf000a001c02f833d0b060cb40b781690b0e0c7c0b68d431b7a168415c818b01fe094c0c48277033616ac01c83bd00020d847f0880f08be3f6421e8bf3045906260b68169031603fc19e82730b4e06220c5c33d0b0615d425f85a70b5e06266f6816f02d205ac2468cf9024e04c451e809307f207845488df08263360c2ba816f02d6161c198831f1a3210240fd81eb0316276403f8a8a81cf122407d40cb81a605a40b680fb0912039c1128327063e0ad202fc0d3067a08942c1832d02d20c9c2be816d090a09440658d431aa6071c37b80fb0b6229b42448d5700be34fc231858a80bf10dc65d85b1002a1c7c07485a5053e00241ee83850312352c17681d100be04c46858ce90e8a2a320e3c32d02de0cc40b68005159e34fc1f580e90b4a1efc14f83850352070c6a585b114da355c34a85c5038e213a14fc39f20d5039e01980d189e21592065c57d0b061214069822502d20c9c18f816d01ce090c6fa829f019603445148115056a291a14fc243044a0c9c18f829f150613c45f6429f864e0cb4128857d0b0612140b7816902d60cc40b68465019e37544ea8a190e3e03a43df829f071a28841e082ed143e01fc694438d82da05ac0b48a19064e046c34d878881cf0894193832d04a215f42c18485067a05bc0b4816b066205b41c6846508ce37546fa83eb19b21d8c50d89db14be006400d80e7152e0a7c38f873d02363f7239ec16b15360f0439e85648ec705bc0b58127091a340a1c6c16902d62a645738117022a3152069c2250b060cb4193857d1bce034c56781931a8e37141c68e05090a0944121822502d60c9c18f816d056a0ab451d8be5019a2a521c6c5b104ad0ae60c982578bce1f0a0c9c5750571034e1128583065a05ac193857d063e05b437b8d87000a2b3c6a38dc513e2382413b82571256034c702848504a2090c5f08a39019a2a4a069cd8704ae05b40b783eb199e16841b0845f01a606a40c987931fb22e02069c38d13e608a43da87bb1f2e1d8c0c9801f01a527ce12081869257361c0b6816f07d6333c1968331073e0a7c6ff81ab16de24ac7da49f182da05bc11286f7159e37141f58ccf1a8e00146c3832d02d20cc42b584bd073e0a7c07f8dff04a62dbc3c98fd9159a08a470282410b42061a3e5c16f02da00e401d81a9070a1f2a4efc16902da300a1c5c16f02d20e2c4ef89f300a2279404189f093e7) (ReplayFast.packedGroup 6 0x345c021806f1b8a0bb46de81f3050e179c09f83db067e0fe459e428793f607ce07c8d1705da0ae40378dc5033e33dc28282870e56377c0f087ab0f3903e60378dc5000201ec09e81f301f20a8c1468505006507ce0378dc502d20c9c18f891d0a0a0a3415d8910833f15f42c3819f009101be2be85870092067c0378cf6823f078c7e58b1e81972b8c06c8a3680df011419e801100de07440658b2f1a2d032e19e8a45050d012656781f301960c9c198804903bd032e56780cb0002047c09e8d17008e0bb40cc82bd062236f41fc84f10732371208fcacf02de05ac03a811f19ed04760008fe10ef204720e4cfa303ca1c841518f971f91047e1a481c8823b04f408e8bf3023d0d260b7816902d60d24532804b13d50d260b7816902d6014402789d6853f0aec11b4199808e28f2065c29f000205bc0b58327063e05b4567819919ee01d402281d10196073466387ab1a7e040c39582bb11b507260b7816902d62b4c52d804d13c90666567829f039200040b48327063e066468b8349057604f44884349959e0a7c7d48fad039a075c6e8419980020bb46de80470aea05bc0b48331063e025404983f903c21c1c0fa81cf0f4a3ec40cc83711bb212245d342b986760ce46de429f959e0a361598dde84ef04f43798924823f04f408f424d8566366211bc0330aea15f4283422580722b7c67241c983922b3c0f9ccf7008a29520e4c327063e0adc01984f1039236746db8339056611920e4c2ad006613c40f98ddf0392074439c87ab1a7e1dec7fa41f3855a00cc278833900920c9c19881df03e6118c6a741f387c6075c5ba41c9800205a40b68dd103ae217c56880d9146905060fc80550716345468c8d2503ae1ae202ac00119ea339467c82ad1071000601c80011aea0c9c1988055039216840a08015049a2b220e3c575064e15f418f850713d105060e4803902820f740008d75038e11ec38f41c7807207246b4833d1fc225cc0e3845f087a13c415c41c782820f7438f4141807205046b8805519da075c193833103be179c18f81c7078e27a20e3c93f0e59050601c81411a1e07a401c805519da35c40e387ab061d071e01c814100aa33b44028d650e5600e468780011aea05bc198831f02da0cf419c8d691ac618842d083eb04c232fc0fd8193813e22e20a0c03902de05a4023809303c2071c02a822519d9000601c800119da015601c816f02d62b3c2468d62800300e40008d0f038e064c1208631065a0c9c1288d33028200e4233846b1ad2358c063801521a90006000803902de05ac69981f308be11ac6b1871f07ba049c4588bfd00a907ce0c98001048207ca112c72b0f560c3c6b841f3807234cc0b7816b0282049c45840018072027c65f8193048218c42c1816f0afa05b4000845f090e0fac6b2833b028300e40a08d32800300e404f8cbf001a05bc0b681f307d601e401c8d6506620c7c1968039064e300419d871f07ba03a41c285a50002213c42c868f1ae107ce01c809f197e34cc0b58d63067211ac0f980010fb60d24026804f14fd07ce01c8d3308d60ce40c9816f02da05c43428040839300e40e441938072064c0e4cacf1ac5064e01c8193044a33b20c9c049064e0cc40c941c780720cec1768d648327169400a8ac88303290c06d8c10826f189434640f98072345c50b8d6281cf189401c85830aea15f426084410cfe0a7a068c16f02d60cec19c848d1b79032e0b7816b001601c202fc13100a7350c0938cf880730344061828d00be014c0198169064e0c7c0b680f9045e08dc0738003008a0aec2f380cb07a600e419683270662034c0e1818081a72dc45a2403980a600cc18f832701ce0aec2f380cb07a60fe4068816902da030c07c8003046e094c07d848913be0a3402f82a30b0615d40b78587086e00e41c28373026e12fc1dc8bad08f6034c1c68a1506da36546c58d910fc61f7c3cf40d39a22064c68c40cb80a600cc18f832701ce0aec068816902da030c07c8045046e03ec4ef85830aea161c0e380cb01a6072425f83b906962eb20e4c16f0b0e15f40b683eb07ed032e19680d1051a0cc402980c313be05b40b480fb006603e411b80e7008a08bc001831f064e0aec0e381c301960e141e285e703920dfc2c681868393160c2ba84bf0b660e1c5d683530b31071e2f385830aea15f452685a9039212fc5d68ad90b0e15f423d83f68197039c1e2805300660c7c19382bb0bce03440b4816d018603e41178045046e03ec4ef833100be0a340f985830aea032c52685a9097e2fec5d688950ea1032e2f381c70b0615d42c3857d063e1c2406583f7077a2bac3e141c78aea15f418f870915b1067e02483f681cf014c019831f064e05a406880c30576179c1ec83dd07b600240b680f9046e08bc07d8489051a017c2ba8587081228341bc859906ae135c196832706620c7c6c38c5b1afd034602982b880bf014c019816f02d20c9c198831f008e024c0fa828d13fd014e0b7816906620c7c029828d04ee014c146805f141a1414061862f063e0c9c15d823f04a6034421f80e7067613c40cf8d2f0566071c65b87cb0016342c2318ce4838f0cec0b7816b1a16118c0e38ce50712123468b419f80be014c061843f051a2834282862f063e0c9c15d823f04a6034419d819e887f039c029805f051a283428280c30c5e0c7c19382bb047e)) (q (ReplayFast.packedGroup 6 0xbcc2a2814e8ba315fc27082c90811171e18c832503f117168448211063207e22d9ca8507422e6a2c5c2150179161e1cf86cb165217442a883ff0b07070401f83f106b515f62d0862116b102a623b80a906c62d64001859707b102a623b858f0b2202a22bac35d06b600142c8845a8acf0f4c1ea858f00060d8a0b7c2fb02dd00060008bb08a37088428d4565876241aa298c36707f9146e2eb861a89af163c818431589261fb418a44cd8ab60562261c527093710ac01f40c9885e0322056c41f0159125606d8af4891b143c36e882109f1121e0f48e9e890b0b5417e802a8907182c5a785f51076212a238c0150b62068c0d287bf177a0c0c012446ba0320bb418b4327864e2c2c25a84050806115c2e5829e88cb1e145f7446389d6113e212803e887f12e41c1443d874600fa21ccbcf02b510de27f83d882431eac3bd812087f708440fa43e9844618621f1c2b3055a39ba1ccc4cf0fa1083e1119082815b083c056438d8b620bac586854b007d0e2e09e904c8713001c1c1859508b1014e2748052870f153c2aa833e81c706543b480e286eb1bcc15981e50f590dc629882e7211508fe31380c704da08fa1b7c423075a0d7a1a4c62108f60d221b6c4dd097d0d960f1803c86af179c38a43498692116211ec4ff007d0006000823c869300045b0402580020092199c0010be50cc60008b7e865f0004197432d80022f4a193c00117050c7e0008bb285db00045be429180020a4215cc00116f10a7e0008b56851b00045ce428780022cda0edc00103b509d600087c4849b00044f0423780022262112c00110f907f60008a0a83f7000419941f38002159a0e4c0010e31071e00087368383000458a419f800212520cdc00115ad0666000849a831300045824181800211c20b7c001089d05b6000874c82d7000438d416980020fa20a3c00106dd0176000805c80b7000402d413f8002425a01fc001007d00ae000802a826300042c683830a962c3422c86830b8d04761f6811d00060f5a08ec39b07da2e6c1af40e78002011c1be8b7d07b5032e1378b908193019c58b405581f6014e14a8112808716a482340398b1a0dd41af40338b4a1f92000c04302d605bc24681750e5a01542c180390aea00cc262800102d205ac0b6805311a623a406d88fc8127179c2a18505000e0f6a02fc62b08a900ce021801500660c9c18f8bed02da010c0b783eb00aa00e42c18575065a0cc40498505098603242d885a90386017a064c0930aea00e42c180550a0a130c0198383079e00e40648008812713c402180330aea0c7c02a870505da05ac0b7848d00720cb413c816d07d6000419881f90ad2062408e81e3180e253c4fb8b9f044a027c0a340338086169407381310b32032c0198093078e1c7a049c0550086032c019832d063e00e42d280e7012609f4098859903fa0f3417540cb8086169407380ca826318b431781c681cf010c0b5816f091a00542d2832d02da0fac2d883310b52070c0c2832703bd032e193831f154a0aea049c2c3154a08da02fc32d063e00e413e80430aea0cc438481f5156229dc04980cb01ce17ec02f40cb863e15d438480010196293c2fd8b9881970c7c2ba870902d2032c56d85fb15e1032e2c1832d0d4e00040b680db030228fc51985b91c25024e000816902da024c5208a5080bf00040b4816d00be032a073c00102d205b452780df01ba28ba049c00102d205b452880df01ba28b202fc00102d205b4511405580aa017c04980c70aea161c28285e70a862eb425980e701f30f4c15e840881cf010c1a980e71549024e02f80550086024c2d685a51549024e42a805f0bce0004198831f1bce03e43f38d8703ea1f5c0498d1c80bf0c9c18f829f064e0c7c4f48055018e18a4193831f00be09b4397405f80be0c7c2ba804300aa03e4383816b02de123419382bb0586094c08e8131027e014c19d8c68827f0aa4314804300720c7c56e85ad09660f34162868706f60e7c1774131800205a40b5816d02620cec46988e901b623f42598ccb0206350a098c055018e18a40e4411d863e0c9c15d8001065a05ac198816d19e2417c6608439049a040c50e405f808601540b5816f091a031c193831f02da0fac00790d505760b0c129805f06761cac7f087950ef2319c021816b02de12342788cf10872093409040f98b4a010a02ac0430b4a04c401c832d063e03e413a8331023a01540fa809280ab01540cc411d8c4e15d418f85ad09661a4409f870680ab0d9419d804302d605bc2468331063e07ec01c8327056a04fc0c48055023a049c500413180720cb418f80f904ea00042c185750b0e0cc40fa813106ca1304049818908120fec513409382de05a40238092826303e4000813105da368453e8d82833300e4196831f04ea00046d08a070335062601c8bf48263010c0b5816f091a03e409885ad031104c602a8131024e350a0a0c005038103e602185af0312189c2cc816f02d60c9c198831f056a00cc24683c7079a077c0cc814101a712cc1754043959e010a037c00d17a101260f18832808701bc1fc804309e200cc02483270b0e15f418f82bb0bce0f6c068c04507ed01be2be858700920fdc39680491ba2010c2788033000205a42c38331067a03446e282ed1a2e04f448b83c30c32247c3058dcb064e0c7c069862b0575010e0cf8cf701f2) (q (ReplayFast.packedGroup 6 0x7a42da84d480db01b4069846709ef1a0415689e089ab12444ee4497856600f2248c3f913b1089e2d18f5883df3d2c0628ef681a728c40694179941e1ee434040d3959e05d42c8858f000e168c2cf8f431e823cfc069823500da0cf430582271f5213c427b873507b20f6c7a383dd07f21f6c5b9860081a7124456781750b463d0c0698f3d00da090c0628ef10b3e3cfc7a0858d055a29f43058f0d03de1e6c30b817912d112460ba8acf092201b2069cacf02ea034c19e84918b462ddc7a1446782ea2b3c7528497018e3a9c19e822b1d56119c4ec83f911522a42233c49700da2b3c0638ea70b463ab42338eab045605d42488ea4892f08ac56781751d4a08e4755860b13b20ffc2da86150b463ab41fc858d055a01b434082431fbe1ed44b4885d02f22bf43cd88a889230cf42c6871d09aa20c4244838107060e141fc8689169d08e624b833d159e05d479284911d4208e42cf89d907f207a44ed4497959e08e44234491959e05d45188f24847305d45678f250b3e276451883f91d4207a43d94235959e05d479280c71e790556182815480db2b3c0ba8ed100da3b640698ecf114a22b4063833d13b228c41fc8e93027a08d47668ac30e4a15a211ac1eb010e124463240d3959e01b476c81751da208d476682391da6034c1fc8a6d1d920ab451888371d2508e6567822b1dae0cf4390885d0c162b3c0ba8ed113b228c41fc8b351d2508d65678a7d141e1ccc44e406d959e01b411a8b7b1d9908d6567806d02ea3b442c68887055a0cf444e8259146221140f48e9280db08d45678ecf114a0cf445685910b1e001c03684f109ee0f6476d87b704721b343258b0e846b2b3c45288ad092e0cf476785910b1e094c11a8abf1db61c847f0887712e621223dbc2a3159e229419e88ad02ea3b445508faf14de3b32115c59f159e08ac3db82ad1e511ede0638b3f159e030c77a81751e7e276451883f9102e3aa2115cacf0f763d2476a80c71e5222040ba8f3f045628c43db89df1d5127863db89df9f5a098a3ddcacf02ea3cfc5188ea913b20fe43dd8ef5067a205a3ddcacf018a3d240618f291daa22043dd822a9103090c2d18f528e4b078439247b39d421ecc512888093bb3d247538a251e95276e56789dd15222b3c3d980c31de927662c6837f0b1e1634003838307b606641eb49d7835631ca4eac59f0b5224ae58885da915307a40f28e9a914f13ec01f431f89ca0c7a240c80908820fb424040f1860a03c23b4c36709960e42070c0e10ed206521c6c51f03ba0e3244cc1bb03490a8615786d305410c9e06283268d1b011434645d189d61742298c53d0a61039e20280e681df166c07746298c522eaa2c3c59d0b0d21f62d58a748d73187435c457d88f615f236ec00f0db917ce31585f290f700345db436f8b3a0dba43ac2fb177d21c60098b468c73003431c46a18b361a820b7c29302dd1afe16d86be8987139426140cb8186032a427c55b15d9212e219803515fd162e4a0890900fe020c45b858b1275203e86a800900760114627475f800a16a43af4777800a001c04d80950eee203c605483b886602ea3bbc0070eee30321a0c3410a262da41c7406580ca0fda41cc4df086600fa419c1e51d390c562688314904f12a401f482189ba110424083ed06bd206e413881a901f10bc1af47bb95461eea32cc383080600fa1cbc5530cb105960b2853d01b60e5a404c5210a9200fa3aec75d2105201e2a584ff07fe00fa31ec5ad09660dea150c63d04550a66150826d0b5e0a620ecc5d50c5e0cfc16281d90d22169c17748058bce14141e947ed92ba2324217858a8fcb12cc20185ad08c60e023f1c26303d22e943d247db8e3a182c81d47d78c4e1172090c7390566048214dc29b1795057e109830302bd1f462d881a28f9731bc7cc90128ebf0e7c3af476d812a1db404b4349800e000c2d083488f8b07a45988b9515f9118618484608f87056c07f47a18a5a1bb235fc6bf0f0d0fa621a83e88ecb005413a44c18ae215fc260463b9fd218ec3b288748f3f179c1e9478987da00fa34dcb890d4611cc1b0468d8bce0d645a39019084a1a6a0ecc2c303b21a2a14cc299058504761ff811c8d13229c54844858d1a1a241808aca85332f740d3829909090b5616a85b10d322f743c44799808e07ea3cac4ad08ee00fa15fc3f107da100c0b485ad114600fa038c071057e01ca3c4c299005501762d1862108f61c7c074865109d601723c2c58f0b2e195a3bcc58d0b2a195a21fc5ad087d1dde212843301291d8e20083d68ebf16741c0837f06de1674199475187022f9c1bf41418b4211ec310835b02820d82214c04707a90236214808c8e9b1edc115474784ba038a3a2c0c700011cf61c18b3308d51cde2a78c348e63011c572472f80060d841ae858d078a0dfa1ccc165073108de022823685230b54148471b8f9e1c6640c849e8bc316a42f08aa70bb90cce2a883328def01140fd46dd8b4a18e235cc5a715511a9e25d840306f91a6e2f381c10696140c1ec422984521d7c52e46758c4e116c22c84fb094e00fa2e4c2970cea17244fe408d811a19ca347c5b1034902e610f80b88d0f20744544685813e03d230dc33108b504c62c8813108b917ce282845a8a8b0cfc1988bac899b0c3426644378c5a0c8411c8305174103ae16a82fb01d50bce2f38436829f) (ReplayFast.packedGroup 6 0x182c30b87231152257a087c5e70c3e166406683390676141415c80e3066211140018045008e1ccc3c5810f1e823b44738812703ae23fc47488eb023623cc3a283011635043e28285e70572033430f859901c611d419880470f16043c02284450e660ce425a818b03ee397c76488a910cd043e06685e70c3e166433f85530672035c262818b03ee210438488a90636253c4858bcb01b2235a071c5050cfe179c3788339067612242f98bad000e03141ed83791e8a3c9477882ad08c9033630f83390676038c087812d0bce141437b8045026a1b14367806d018e031422283db07ea0dc4543832f06f21384271864b1da23d147928ef10cae096443a88d912e20334478428982062362096c12d021d095e0eb903f0399043e071861f06720cec2f385050d8a2ad415c810f100a039415e861306f23d047388ed11d4a049c0f481d711d61714476410f81c6179c28282b90c3e1b1437186cf054618c419c833b07ba0fdc215842f085a2c2c00380470be61924326864304ae098425a88a903ee043c45c895f11ae25344a9896100360a2212bcf411ce23b4412b8ea485730d242be82b9028104b62d0826281c70ce419e833b01c63cf42d0812d04c7004c346412d86760cf4071861f1cfa08f409682631db904b633080e306760cf419c8f3d047a179c2d08f67111212fc563812d1eca0d1430589cd065a0f5c4d5804703ee1b1e2ff895e865b187c02d832d1495198630f80e306760cf419c8f3d1cfa08f42f385a11ece3b74131835b06be222423f8003097e0704093813307ae2b1c2138f650c162402131c33b067a179c19c8f3d1ece0f743c483f10a920cbc367804705463acc12bc26303ae1eac3a58058847b0ce419d833d0e7e3cf2071c0e3095212ac27084df0afe0ce419e85e713c2185411a8c1d1e963d3c7a4860b139a264c4e486610b7a25d449a8293047a0d1c4d5827d0bfe0c0c4af423d8bce0de443542358afe179c4f0861509560ce419e823d080a0de412b8f4b1de63d24753860b066e08d211ec5e709ba137c074823c891b1db40608c0b063a2faa11ec57f0aee0fdc41f873c81c708f42b685710aa2038c2f382370f71038e11e84bb0aa2152425c85330ae215b431886ab067a12242d086c705461fbc1ee85e7046e095c0c58731065e27841bb8003000e1cbc087880f0d0a0cf42468f871e3a3b040718f0a8d0b3df475f8e891c9607a4342448d867a16d43058615139a26ac4e085ff039e29843d181d510a212342f847ef8aa215243cf46db8c162382363c23d0a921b6a071c25d01c508f630f87ef0d8e179c367811d04791b1e30f8339067a3d2c2f3823713c21b3c3638e731e9213fc36886e50c162e3401f89e5107e3a9c0eb903f1661279619e83390c1610b43f189008fdf0ce419e87ef07ba08dc3c48e7306720cf47a585e713c23d2430581d70bea215c3a580591da527862d48b4a8f130fc43c447ef8c3e179c3f783d30d8a0ffc371803e8fdf179c41f823705460ce419e84f109fe00fc08e8e731d4e1fbc13149df827a242a4eec1e912d5276e19c86f3114e09dc77c49d98d2a24824b9c3391ec63d8477e8eb10d2a04f44904497827a125a4b5c2b30f3a416457049699eae180475448f78de63cba13bc3391ec209dc75648ad8052254244fc89f07c9229e2da86950d462742452c103115d228e451804b009a24fa451c8f7009e23aa44ec4b3072d22262a4855107a5221e4bf88bd009a23ca3b1c0470ec5221619c8bad0be600a43ec8910910702a401f42df936a033c066896b05be241a440c6f3024e241a433c12711d9215647286ad11cd212619c833d07b21cc475381e90fd91cf626f8339067a12241a384a5095612a439e47b5907e148439843578af2101402384b509760ddc2158357155d1a9e20286a707da0df4255803e871b16c422c838d08b91d4e2d48b0d0f6a0e0233dc67b0ea520de29083f68baf175c590483195f22acc08b8c46902f140445347ef8f561dec7fa8ed28fb30acc3ec47e3824e3b4a3edc909124617bc48a466d84ba19b459547bb84ba2fdc336cbc10cd91ee601f83f70a920f4a39ecef31d4e3d3c7878b5d0e79126e1bf83830976126a3dbc52707ed1ed61d3803e8f6706d40db802a8e271c4c3878711194d1ec626e8be285130a243f746d7809a0f8a006c00d0309078e2b686ed0a061b5a071c13d03c6038a016c02d09da0efa3cdc5cb09ca00fa1c3c38711411d6e56788888e8f05f43ad83828e7b04f43a3438b83d60e2c43347338266149423c431385fa171c15a410f89d20a6c5e5810f06360c8c18982b48e5703145e5471b885e2022033c06717510d9e29e836709961c6a189c31305751c9630585b507ba0fb4375861510ae251439547218b461ec238ec1d714c101ae0f4826300d61e92050c06d000a001c1f9901910e21c740478a85007207741cd84050806028401f471d80da067c2c983cd0e791a260368007203221c41ac85cb09ca1a06203803e8c9711d425384548c030acc3f1406d8b4a01b21aec3f306b913561fc87c489230e7445144678da6272a11cc60b046b04f448f422b87f22bf2113c2170c2d05d63058f6481a7206424e406d845601b442a80d308ce2b3c1138885018a220c09e8a2b092201b456781750b463d0a036c85501a6119c567806d0472211c11a80c70456)))) (q (q (ReplayFast.packedGroup 6 0x13f62fe8964897f12fc0668af701ae12b42c185930be60f3427d84fc8be7165c2c984ad01ae03342f9857907fe13f627e8613808e1db441c837e8be712b425280d7007e17cc02384050eda0f541bf8035843e00d40f980c08be7033419c85f3018e1f6401486f3131d17ce06b833708b614ac3798925138e045c4834583897e12b425280cd15ee136438a858307f20ffc2288505102e00fc23c80cd15ee035c19c83370de6276c4b28969037622a22e6c33907b2151429687d90052263c4c685a38d5a261a2c1c4d90e2a033427ec4fd0a0b0ce4109815f03f207dc34c82c30fb2263c4b6825911ed13f626986f309c727342fe89b089b312b425280d706720de42d884e3008e1362271c33907b60f5c38d876d09b307dc45484d38de62592228c06d08a112fe0668af703520ce419d84891e821bcc3dd89cd1e1a182c0dd8f3e890329cc3c8410982122462227c6d3072d10f637988d0872f239400d8996844f089c462436d8da6027c46741fb827a07ea1aec1d70f950cb619689c9132a16ec49b432d865a24bc2db8934865b16f42dc8992846f04f43ed4227919a18cc4674109924218cc49140f9827a245c45980811215039e4a289470b72249a066c0e3019a179c07c80e70c5612b4259850515b20e5c5b140e781f2038c2f380cd02120474113832d0c2a0d24073836d06ba08dc01f85330a9215442a9855511122b642ca830b09761d42185c711067a0cec1d0883b06960c2c1d789b3119627044d5891f09a6059c285841300fe20bc3ff83fc86bb038c07c810901ce0db42f3811d06920334113832d09be1374271818b087a113c009835c889f185419e80bb06160ebc4c988e11196006c72886951c9d0c2e19e8f7f1d7e3a24725809f061510f6007880e875f0cbc1bbc60b0d2a3e12073c5e7023a011c39884050e2a20fc2af80e70a920d642c686a7167612321b6c0cd01c6179c07c8109044e0474196861513920db401f85510aa626b41b8c5f913a10db607181090bce047406680f9044e0cb430a89c909be137427184ab03161cbc471833d06da3c2419e80091dd2003c0818e4a86db182c78580091dd6003c0818e4c869312e4413432f9f0e182c7c0432d8b520e7c2ce892a844f0474270803f0aa212e436587e0821303e4071833d0bce033419c8f4d0212089c7a785ad097a2aac38a84d91de60cdc753813d065a248448b8671124a17e42ff891f1216085c2e68616844f0cf407183391e96179c066865d065e089c38a883f0b523d243f0860b0fa62722113c32f0cba0cf419c810901f2179c0718ea7044e3bcc19b813d1242138411b8c090f71089e197865d02120cf407183391e9603e406684bb095608dc01f8e7306920d1c5968f0f1e921f840f5860b12c2089c4e4434981c6033419c833d10720e941d18e3d0fc2027c466432f867a0ce408480cd1e9a03e42f380e30d2a3d242d4871509b23a9c1968ef3097612ac21e837e865b035c09e8337123218dc319890d170e248a084c33d019a0ce47a680e301f215441ff8373007e13842548f4f13aa0422185c8c50c6e18cc45d8b87119d042619e83391e961f343858f4881f3038c19e80cd067203e42c8862b0c5a042415ecf2706720cf42f387b51d4e3d3427b8ed2821313fc2bc85e707e20bcc1e9800306e60cca07cc0e30bce1ed427f857901f21b14366884105460c0444e83970b5a12f4084852707a630dc1fc856903020122131c33d0fb62454474890900a23a2a024c339067a0122084c5e701c613fc07c86c5067a1b341cb85ad0ada0c04084889d10821ed4066833904c60fc47a6833d06723a9c61b81e912b22584319896284c7038c2f384ff01f21b1419e86cd072e12f42d6889d06020a8c42087b506720bcc1e983f906e630dc397856900933a9c77980491e1d03e60718577046e179c3da84ff067a0ce4296852905e60f4c07283f906f20dcc2cc872f1e963a9c73981d70f8a167c7a440e381c603e4315826309fa179c362852d0a520392131c0f90c56038c0668ad90a0a03e619c833d06763cf400a833b067a179c19c8f3d04c615b42bc83f109fe03e2131c33b067a0ce479e85a50bce3d9c06682630a9206240b6819b09ba0db4240876310420d643128a9d0fce3acc1d78e7d1eca3c6472381d70356047a131c33b067a0ce479e8f6701c6033456c85950c4a18b47b58f3104c6154444d816a84c70ce419d833d1e7a16942f3835907b61e7c73e804707ba075c4478eb30e962a343de8e470c723c6211ec36303320d8211ac0591db9038e19c833d0676154c11a80e31e7a0db444880e883170014036836081c708d42a9818b000a01b40628445098a137c1b080e3150d07ee09388e8831708d42a986f1019a122428281fb0be61bdc3cc800309ba1e2c11e818b0f1211dc402844f06bd08f619c833b047a16942cf8f411e863d147388f3f0d46075c34a8c7f138621e408d8726847b0ce419d85a50b3e3d0c7a28f3f0d46276211ac67f155601b42a985a50317033419c833d06763cf42f987990d8219e42938409100904b64c1898d0c66262a087c2ad131103362d185e7019a154c30f85990cfe043c096823d097d04b609682630bce187c2cc80cd0aa604741bb82350b0504b606685e70c3e166433f855306720cf419d8f4b1e7a27840c583790e12213c7a4831d0616) (ReplayFast.packedGroup 6 0x17e44c7416d8062008c0d480cd067a0cec3ab8f6d1ece13042d2816b02da11ac73e81d7038e0f5458487cb1e3206ec0da8f650e4a182c0ef8b1d1396270416b86b11311071e19d833d1ece008c01884c10b4a1d5c0b5846b1cfa075c77f80cd1eda011c7598337027a162c1598911035b0864446411f8e9608d2039c2b31ed900c619d833d023e00c478c80cd00e63db2018c031008e008c06684ab097610143c483d707aa163c00a8ba2823f00c40238023023e12ac25d84050b621e2459983d505da1c7a08fc33b067a3d9c0668f6d0062011c011801503763eec7b28bcd00520acc305898880630cf419d80311d6606b408f81c71e31047e19d833d1cfa3d9c0d481d7023d071e011876500620cec19e81ad1cfa3acc7b380231eca2f340dc8e470172027c30588ca835b008c00983f3008a00c40668a1300da21c442580b500e215441ea40b590e2004c1f9804517460f5421284088063033401184ab097a12ec3c48583016a2bdc0188177067a160c0b986f3038d05de19e85831d8a0cbc0508e8f035a05dc72841ad835a267a0e3c33d1f06182c4cf80a11d2206340d6c00f074216cc34b82a516be14ac01ac0351195063619e8e911d8e394c0bbc0b9013e232a0b9cf870de63e22018c33d0b06268c4e680311d823df40b985a1150a393405080b91d16027c46840a18142004c5094173867a3e1c4538f84816b12f42d4818d0b0e2c9a018c5ed0bd2252c4e982e515721bb2011c0cd06720cf40118031016e05bc0b98ef3097a2bdc7a786f302ee3a9c0f48965042607dc2d881bb1e9220ac05a4177804600c419e80b702e60ce477984bd1e9e1bcc0668af7097612ac0b78047080a05dc1ab837f0b261ca20bbc405008e0cf419c8b09007e27343da860b0b263d241bf85d902ee268c1ea85e90a46274a0bbc339067a14b426184d713a61b4c7a64173804600c40b780b7019a0ce425284ad096612d457b8efb0b061bcc4e6860b1dea16a40b9840506fe0b341d18047102e0f540f9848c82e716a419c8e9703d225940af889903ed05be19c833d1e9612d477b40b7819a0ce419e8f51096a3bf205ac60b139900c619c833b067a3cf40118ef1018a03347a080310c9e39c40eb833b06720cf479e80c51e8e0acc3278e71037238ec0da80b521aa3a9405c809f117a223445b40b582e605dc49e80290c5e091203bc481032100c619d8339016a3c32011c33b067200c405b8f0d00460cf479e84a7095e033419d83391e8204a40e881d71ce206ec0da8011008a07cc79f861700ee182c153899f0bde272a094c33b06723d1c07085af067a3cf43138f41035207343d28835037606d479f86170c1617044c489450d2605bc24240e186720cec19e8f3d05460abc11f8f24816f0ce419d8031016b03347a38073835201ca018c0230352033419c833d09663d440188f0f00e731bc0f28480806306e4018807303762032039c339067a033401184b31ea2101475380730ad2094c13681e9011b0f7c7934073867a008c2598339080a3a9c1fc84a9097202d40f980451e9602340dd80111e9201cc0e887c4816b0cf40188023097212a401f833909663d2c0d480cd016a3c3c19c833d1ce602dc7538047080a1ed40f8858f0b2e1c1c43d834717ae203404b85d902be3e4a05bc1d706720cf40dc81bb1e92135440640b586720cf4739835d1e9500c61ff833d0672008c2598f4b0b5a06a40188e7303ae1f2c7878347070a175c1d18433016a3d2201ac04d120100c601184b307fe15e406684b9095207cc283808e8047035c0d480cd06720cf419d80231e8a3d8c7a78f5b094a12b4018857907fe00d405b81c7011e164c278861313ba3aba05bc3391eb60cec7a281a91cf2075c3e58f150b620d1c1c285d7074610cc7aa80b58c16120c4658945009a086461d8900806b0ce419d8f4507fe07cc2158e79068e075c3e58f148063033419e83390676008c7a28f4f095a12947ad8f63067a0ce47a7881706763d1401880351cf207cc04783f9080a125c757403586720cec7a281a903ae0c3c3e587a51e2a21740dc81bb101a08ac7aa403183c207940f48f151d5e16c401a8568804706a40668339067a0cec24484bf1e8e3d747a884a5095a2bdc2628023007e205c28480311e2e16c405a81e103d215a47588035808e10140d683d5006a0d1a05ac339019a12240d48f5d06763d1c19e8f51094a12b42628817007e14240188f17016a39ec18787a510ba06e40dd880d04563d5a05ac33b019a0ce47a3833d1ea212b425280d7008a07cc1ea84051d620cdc28289de80630ce46ee8de117ee1eec12e81e50f221e4c37c86fb01c23eb439a87df03960c3c33581d503a639ec14781290faa07cc30687fb133e181401889c080470ce419d8f4701ae06a41ff8023068e3c5c05a825d03ca0c74195821304fa253a011c33b06723d1c1c283a3074a3d5c7228b4f109a1d0c0118eda816b15e40d48f1717ee09740f287910f263eb43ef81cb061e19ac0e88e7b0d26011400881f3038e01cc2c9858f016a212c05b85db1769131619d83390b063d1a25fc0d7097e08842c185f3098a15c430c45f3897e15fc58445838442146c5a98b2d0c2d12fe0d480cd06720cf42448af7097e1bcc3dd85831e1d07f62b685710ade15242a881fd0f71160e19c833d1e96273430581bb1e91)) (q (ReplayFast.packedGroup 6 0x7a426c86f30e42259473b85c70da6224c4e940a980420ce419e8e7300220614036864e8133015c02d81fd019a0f041e4872900b609340cc83c109e20ce402b80cd0c7a12940f9809903ae3d6c7ae83751e25026619c8e791cf60dd4732405b83a2015c010833906763d0402d85490332075c738801107de07cc0c284e10b3e3cfc30a832c80b7015c19c833b067a3cf47a081d10042075c7388011030a01142c7859100da186a02bc021029e0fb404c819909be1e2402b84b1095e0d2c5d680a9073e033419d805b1ef63cdc78382ad01e5016e0a083ed0132137c3c48057096212bc1a58199175a15542a980a9073e03341ee833b0052016c0b585f701ce1b4c4348f35055a24f20b5c33b1e063dd479982b301e7096442f40e781ce17da02dc3ed0132137c3c48057069606645d685550aa60fc402d80a9073e0ed41a683f307ba0cec5c581330eee03cc3048b190bea162c75b40f3819a00a4117814d056620c4073c2b30b461d5202bc3ed0132137c3c4855507e2016c054839f076a0fcc01080cd07ba0cf419d8f671c8e3db473e814f0e721eac3a58057151a02747598047012902a61ee8021019a0cf419d80a901ce3db40a780f30283216480f873881e70cec19e8f670dd63d92073c0990332137c3c483f306960d341a78021019a12bc0738bad0b7e1efc5f880f281cf188414e87a106460b8454740a9831a026426f80a909721e22054c09906e60d341a784df0042033419e83f30f12154c30a80a91d123e0c7be8f8103ae1bcc4e689b11296301411f40a98152185404c84df0f1215542a9853306e60fc40cc83f306960d3459d8021019a05ac0a0814f01ce2c5c194830b135a0dc44e4416b829a00ca0a0c4df0f12154c1b9834b069a0084066829d0caa188c12080290282053e0e8803282830cf413f8f3b0566071a054c02104661efa04cc3f3015203a429384dd007e15541a9835506660bb4010833b02d6053c0a084af09621a6c2df8185211221fc2868099065a3ad407c8f00829f05ac074835306aa02a4010814f06760cf47b2832d10fe06120a7c021029d05ae074835306aa149c05484dd007e15541ee8021097605ac416829b0f7d05ae30a84dd0f2a0ccc0b580bb030f1ddc86a416b867a00841948685065a053e17787be81530fcc074835306aa02a20a5c2db0dd902a601085bf030a061c0ef832b043a177c2f185a70c8e2c92017c10311cd0086011802f029600841f8816a8043008c010802f0296053c26f805b102e02a20a7c2ab0045052e0178023084a108c15540d980b60aaa017c0230e7e008401180cd02960fb44048789095e154c01785a108f618840a082b9175a00a406c81e306460b84556878481b3419c14e402f8042008c0a58789096215542a9853307da20241f8818d019a0cec3738189005e08dc0dd807b042626c449288e7082208fc1fe815f100225ec39d80d9029d084e19d85fb0bf208e44ab891711ba3c1c0af80d912dd06ee0668023004206340a583ed10121e242a983f10dce0624109855507e60cec0dd89b10bf608e44ab8f771d7a17142f5858a837708fc0dd81f684270cec0d68237047226c44e3823f0d62084c0fc82fd131d08e635685f9135108de4e985f9135d06b67bb860b1ee10626066802302960fc437380210f12154c1f6880907e60f740c6817186762c244d589c1139627343568f771d0e075c2ff8a608297008c010818d019a08e411e8597031215f45ac808f07aa11dc00180470dce0d7c42581330a3600dc0a5803f0aa61554258823702e206b42e282a9048905e67b98ee11e3605e47994237846e228c104c209119508de19d8e811cae08dc7304209918617e4468414b8042008c2be82c70a360f54023884b011e063419c840b0ae20eb412e822f0296082413e88c1119e22c402887f884fb0cec4518e810c1639fa0a5c713135627044cf89cb119623844e489010a6e17bc26d814a84bb008404783d5008e033410c81df02e206b42e2831905522b2c0ad8245848a26ac4af85ff1399091612288b3117a046c4644245847e260447c86d7133508fe2fc84fc8313008c0108441031108be4a0822f128908f61e983d70882000c11e42398b4a008a11ac5e9128906360c684ad094a1e241ff83730f2a205c2ba418d895a12943c4816d0b262ccc25684a50f121e5440b856682db047440b83d28043008c0b680a1004100c60f284868043008401880cd067a0acc7c440318042033419e803103ae0acc748403182da008c11581811612074c01080cd056606a419e87cb1e4606e40dd83471f060e14241860b07ba10a40c64021867a05b40d480cd00423e2474881d7006207343e587a51e4620d40dd834717263e0a117c0cd0bf217f44a58b13127508ae1cd83ed055500860b68023006200840e9c54903121374176878901730e6c155403182da008c1ff818080430cf40b680310046074c1ea83d30b66011c2c9837f0b061b2c50180b9070a00847858e8b1c9a3b0409e809f116500860d481d503ae07343d28741106a2d3c19e8ebf0042392a0eac33d1cc6396411c8e8883a70cf40b68031004606a4066848907e20fb41a48b0915ee071c0d681d303aa075c7318e8f0de621cc3dd887505aa39a20eacf871e1605cc3dd84651e3a3ce4439822f05a9074e4a2894b0bf225020e3c9891302) (q (ReplayFast.packedGroup 6 0xf0c02b8339067a3d4483e80ab1e9e016c08b80ac80b7016c47440b7801a0f041e180250aee015c19c833d1ea2100c09d838108c641f40558f4f00b602b647e89070cbe240a055c9c7136e0ce419e89c320fa197c7a7405b8672101419e8ea7004a131c1fc800d00b63c3c16481e9074e2cfc0bf8f4a80b7144419c833d1b8e370c0f58087050a218c30386050a7213e441287cf0c1a3d2a02bc339080a0cf47538f5107f216542d885ad1e1e3d3c0f580570d9e0a8c02d80ab015a04ec1b240ad83d6045c492891b0cca0bd2055c339067a3a9c78781eb03ee23b202dc339067a3a9c78781eb03ee257202bc84f0ae6242c4ae802d822e23b2012c403067a0ce41e183c50782108c00681c9007e14b42978527004a3d4401685950b5a29e2016c33903920cf400683c1078a0f0c2018423007e14bc29380251ce610147538f510a5a142402b802d01ae0b2c19c833d027a247448d88e9123214d409384c909f211bc4098828805b1bc419c8405067a3a9c20183c3078a108c1fc800d1de60e0402d8f4f0dfe2aac536806d1e1e00241058253026e1f0c2e7802c80b70ce419e8ef30cba1c24180830710c2284415e405786720cf4362862d0c3e0af2012c40508060ce4193805f1dfa3ac473d8edb02ae07ea006c339067a033402b8025015a039c076837908060f041e283c3080a0cc400680b71ea23ac406b84b3094a15147b1803f11ee14b412c845108f23d840ab813d02122e14487400d80ae016c056833d0672039c076837908060f041e1840506e6009400686f301e63d3c25483490156072429681410d5a1b4c4e08f4d0c1603bc7a441419292272c4e285fb0d66258c4f7898c81e70ce425984a5096a3abc01f8efb0a5a114423c8f5f02ae1b4c09e892281db039c19e8339015a0094378800d00ae03340768609045e03cc7a886f31e9e12a40a6880901a208da079c02501da17e42fd8957001a0ce40568609045e039c02b80cd095a12940f9803f101227bc2938981175a1f62076c025001a03b42ff8941179226aa076c00d00b60f7453040e7867a0ce4056802500b6003402b8021019a0f74211842b085a10bc1a3822f029a039c05b8f511e2e12cc7b180ed0bea26ac42985ff1f2e2caa076c3390bf2182c461893313223d5c00e82cd1c89039e1f7842d08460094378800d01ce08bc06485f90bf61abc4c089ef12ad039e1f7842d0846009400689cb128a26ac357898913de1b1a056c0250e1a1bc402d800d00ae033419c833d067636ec7a38f3d0de61bd47a284af094e07cc73880ab015a102c211842b045e053406486d30daa03447a18441160221a479f860b132626cc48084d1024e41c2068c6ad04722702064c237139502b619c833b019a3d1c404803f0a5a14bc768812711fe1ab448240ab885a2f24404803f128614b43568948813310ac1dc4041865a178c79f402580ae0094020833906760cf479e80cd1e8e154c0be80211596191457b83010cfe12dc16181a11de23c942b08f0c8083154c066817d001a015c0108339067a1a3c565864515ee0c6418e84a9096607cc78781df03ca24ea012c00d129600945e489cc804b033402b8339067600947a3800d129605344e98041138e1ac402d86d31e8618240e687a510ee0264054c60b1e7d026602b833906760cf479e862100421224055859b1e8a199c34985dd0bc619442c9842b0a4e03441984041819a00344a5814d13a6016c02b8339067600947a386d50da60cf479e802112720f040cc8441136226644da84110b7613441c7881508d90096006894b004224e402b84890672009402083c1033209344d889990b76026438a8b2d0b5a2cfc7aa8f11096a17f43368ef4813316ec20883390676019c468801d07261fcc31f80ad00fe08fc49282111685010601280cd001a252c0a689d30e1e008449c805b00ae0ce419e833b0e62271c033850f11a2059c20f809906e60f144cc8331003a16ec4da839309a21fac32d906f105e11b429d86d3124a3914076804081331cc419c83db008a17143e888a912c9009601080cd001a252c02b85930b1e165c1e183c7136208fc4e382310422241c04c8119131e0bf40fa802503b5026619c908913de16fc0bd87d9131d016e0068057019a0ce419e833b1eba3d047a584ad0966129457b8f5b03e61bcc4a5814d1792274c4e6805b07860f1c4d889c7047e1ac44f7898e80b70ce406680571eba0cf419d8f411e9612cc7ad86f315ee00344a58bc9139a008449c84ad094a07cc02d8017013226641b9855f1362171411f409986720cec2dd820d083621b43e3839280b7003419e833900ae0cec7a080cd1e9612cc57b8f5d1eb61bcc4a58021127212b425281f31cea390406488d1013e0074755855f133100be3698922801b0cf419c81d100ae008404c858f0152075c00687a71ce5003602d8057067202641e380a903ae163c0e88021019a21bc25684b3094a2bdc0f98e7b1cbe39e40c1800d0de61c5c716802f1cb502a604c83c70b1e0cf419c805b03a2015c01080cd1eba3d2c0b7886f09662bdc7ad86f30306003438b8e41005e3b5a04cc33d0672016c02b80cd01321cc40548f5d1e9605bc75584b3096a07a457b8f5b0de62594230813d124902a60eb805b01321cc402b81fd0672074406680a90966129425a8af703e6397c73d8e551cf2) (ReplayFast.packedGroup 6 0x941f9833b067a00341e083f10f12015c73e8de91ece0f74031845f09ca139c274847d1dba3da4053830d17423cc412181330f16133407881270c76024404580d711e223d448188ed11a622c436c82f10406006c0d940a7804a0f04006833b067a3da476e84e91cfa04cc09388d311fa23fc47480db02363bfc47980c30f623cc412188ef17e20a42031c06d000a0cec19e80571ece131c1fc856506c23d941c283b309da391c76e833b067a39f4093813300c623ec47e88ff11a6142c29a810309f2206c24f406386760cf473e8de91bca04cc09388fb11fa23fc469850b019e14d40818eff093e030c40c8f310f9e0ac430780a708421d3202bc05708e60ecc23184ed0762115c02f8455018a189c31086e700c502ae19d8e5d1dc638c474a809f044d021e0938e8680c704cc19d8701010e018c7bd8e87029e3b9a031c33b0156018c3798e4902063b92043c33b02d627447728ee30d2a3b7a031c33d06763c1453d86f302d500961e0800d0806018c012816900ae1e22012c3c307820f140318327001a009435584030672021c084857702f605cc77a85a9074e0e020bdc5ad0c4e1f944f641738aee1d4c3558701067e05cc19c8e3f1e523d54379825912f609ec16484ed11ce040c76a41738d560ce41d583a9140a3ca477a8f5505921c04379825904f625ea084c3c307820f1403180250d56100c211800d007e149c22a86270e021732055c85511bd021e03184030782108c00685b5010e02ac01f83bf0a4e11542ca83808157021c1e183c1078a018c193802508060ce421183f9001a02ac0848e3302e613941648eed03d6275c3c8873515fa3bda0b9c3390b6a1aac22a85950c4e18841c087011df62e2477c86f302e5042619f86ab080a100c0bd810909ce13a40bf85ad0c4e27b20bfc6ab06721c0413d80ed1e2a390c76c8f2d04aa0a22076c6f301da26fc331897a821315dc2da833f0d5611542ca86270c42055c1c0870104f62e24373810904ee1a54076417b8aee1aac20284030b62174414f84550c4e18840ab87010dce0424379827702e71a544e8410986723d7c09e810882df027c452416b85be239a055c3c307820f14031800d004a108c1ee80aa829f049c05640ab8672101419f8ea1064e3a5c2bb85b508061f34755860b015626e40f0814f0b620b242b487c9053e13b43c788e1055e1a641828494810f018c01286ab08060f0c1e283c10846003404381e102d616c416485690f92130c1d4878f007e0c1c2e6416b810e053e20283391151021e006806307860f041e28327004a1014201816b0b6a0cfc3e6814f075228141c0827b0b2a115427381f7010d053e21183dd007e149c0a7416b87860f041e28063064e0034012840508060f7416484c30752053e22a86270c421aac3808157067202ac4ed8f5a80c700942028403067a0ce41e0800d07ba018c16481691d4e07a40a78b3f01563d2a0a7c33d0672100c0068063059205a41e283c3080a3a9c0f480250d560f0421183ab0ea62d041fa852d029e39ca031c0250d561014201833d06720f0c1e283c1084600341ee80630f12072401f8f4b1d4e3c3c739852d03d602ac7a483ab1682053e05d809f109222e446786450d5a2342031c025080a100c19e8339078200340318ea71e1e07ac19c833d08460f747a580ab1e920eac1d38b41029e2c243ee87591172254c00e8928829f0ce419e8f49074e3d2c26385770d560cec3508f4d0dce1b4c4e28963137a265c4e586450a6a106c4e9838f0de6034e06987e881571aac1fc85b515fa182c3e6885b1382257c42886450be21ab44e640638aee0094355840508060cf41e183c508460fe400683f302d22ca43e680ab01761694074876b09d211f437380630b5a15ac82180f30282053c7618ec1089e38ba0a7c33d029e027c1cb8e8b0da63a320a7ce4d1c6e38d45358e388283232c45f85b7119903ce19e8ebf1efa3a24725836d1efd018e355833d0e0204dc0318e891c963e0404f843c80c70cb40d486ab067a04dc0798f211e3e018c78e4137867a3b0c76080631d8903ce19e81eb18e61e4439a860715fa05ca055d00f031613a441682a507d50096201802502d203a40558025078a03be1aa800881db27444dd866512ed039e4e889610bf62722057c33d06ee270408b891e815700341e08025080605a43c4805707e20f0c3af818b057e0e043e684e708fa165402d8ad90e120c6418080ae80b70cf47c48f831f1a1c2c7c5405788e6062c22b4025880a100c19c83c3078a0f041fc800d004a015c19f832700b602ac7588f2f1dfa0e2c78b85b10cde17440ee8f5708aa189c310815712e502ae193833f080a100c19c862b044a017c543815704c2139c27485ad04f607dc4ad890b12c2235c4a780db0cc63bea043c33912a6256c4b0894f12be16dc3318f5480b710141e1805b0c56089413088a880b707a47584057804a101419e83391ea23a9c02b81e90aee016c3788339080a0cf475383c107f2181c4318865050a407c0438c7d1de60b6419c833d039e0ab408d8f2712ba032c2b9405b87860f0416c86c905ce1d9a02bc0ab001a0f041e1802500ae0ce419e8f51080a3a9c201878b00b604f4779838109da03fc07d830700da02de555870880b70f0402d891c815700341e083c3004a015c05584eb070102ae05b800d0782))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb2037c6770176190405580910b16018c3df821903be0c6419181c30b5e1c14045406397e2012a02cc3c903d9012e16e81de807707441f988730482169400a86530066002c006802501260fc41f683dd026600ec40b833f00ae00a43738bf104a20c6402f845f0696016403985930b2e0f2c30c845d018a1cac031806f00f22f5c025406384a20c645f8802906761aa403180c1017a32540fa809b099a05c411b85eb02f101e6037887d17ae07d446188cb0bfa22e2039c3f300160034012809303a221cc12083ed07e200ec40b833f00ae017c22f80590696169400a865317e21b9c014813307b6001c02387d708ba02f4352859516aa018e2ed804b00e5016619d8e811cd63a1c1508e8280970164025806280e70cec4678141119617ac7b740638676241448088ff0bd61ac47bb405f88ae1154003859707b500ee09985a5002a0744329803310e611cc3b58335058a03a45d783b317ae00ec3768bc280770cec170824f0076017c025890511f6240c48085eb0c663dca02fc33b119e089c46585eb1ee50166479804b117900ee014833b07c604b4741402587e60cf419d8f671cfa075c1f9833b067a39f40128f3107ba0cf419d803b0f810096012833b067a3d9c1f683f307ba017c03180590e96215c2fb86d106860704281807280b30cf419d83f31dba0f7402c8e7c80c70cec19e8f6907ba0fcc7b3802500be0a8c73e83f1001a0acc7b685030f12018c2fb811f10ad018e19e833b1cfa018c22f84e71dba04cc093805912061d2431a876101a9018e19e833b00c60c8421b818b01860ecc0a78efe80c70cec19e8e7d0ed6092c4fc8edd024e23ec319890280bf0cec19e805f1cf9009619d833d1ece0fcc73e81d707ba00947b6803b0e7100961ee800b07e60cec19e8f671cfa075c2f38abd0006001c012805f839a00ee08f87aa804b0cf419d82a3055a3cc431683210d9a0004587400b80760fcc00584070ab2155c2b785330ada00941e183c1001a0cf419d813300be39f47598edd024e23a448388fd11fe04f40a1811b11e6018c355808705b61bbc077865d015a19942b1864311e223bc47d8c53052e033c03c811311a503be19e833b0205018e09388e911fe046c4798907067a0cec7b686f30296029a02fc00d078200ec1e2805f01de115a02fc03b07e6002c20385590aae15bc299856d004a0f0c1e0800d067a0cec02f8eb3067a0cec76e8e7d00da04cc09388e9120e23f447f813d0286046c77f88f30186018c355808705b61af4377859901e2040e25186870df903c647e890700da001405686650c8623c42e48360810f049c47e89070d8a029c312861f015a19945c288f080c7049c47488ff023600a4479405f80da00ec1f9800b080e15642ab856d004a0f0c1e083f9001a0cec19f80c50266015c02f844b15b2166437380631dc23b9c7718e95010e00ba031c0630676024404585a70b5e03c4053c127014d03c67408e7f1cd639845358e66814f0cf4474890711fe24140a1881081230cec75e8eb71cae3ae409386d31209018e19d80631d7a024472b405f82660cec02f84550c4e022c75e8e571d7602464408e9481170cec0318e851dca07ec78240638676018c043833b027a39844408f06810f04f476540638676249447486f3010e3b9a02bc47b0c42115201dc00b080e00941e083f9001a0ce419e833b1e7a3a9419f8f25007603145318ef08077117422b86210cf9002e19c833b004a00ec00683c1067a3cf419f8f250786108c0058e3b00ae01b40628ed11de2022c7a2806304b2017c22f8527045200fc12184751e85022e19d83391c763b4477881031e820cf479e86270b3204342d38f3f0f9a1b6a031c33906763d1c71d8ed11de2040c7a282590e021bcc473888b12f5015e012833900760cec7a0833d1e7a0f04211800d0a861f5c22e84571e8e3d1431085271e861b9c01f86d309ce26f44e786630cbe25e433d89d28017108c0128409001a108c1e0803b004a0ce419d833d1e7a002c7a0833f1e4a0f14004805700c63cfc3e6860b1382247c08b811b1202262429782d880c70ce419d833d1e7a03147788a7d055a3c342d589f480af0ce419d833d1e7a03147788f41012203c40ac831d0c32015c53e860b1e1a2f5479f400b800a002c3db845680af0ce419d833d1e7a435406288a1021d00ee01283c50782108c00683f307e21e24031803b0116015c00a876b067a0cec7b28f67081202443e680e70012182c4dc89cd0cbe3dac078868a8117009400683c107e60fc43c48057067a0cec01d8f6500c63d9c263876b0f9a182c4e089b9139a247c4e4853905f2197c24e88110fe2272c45586fd022e1aac15389008077003421183c1004a0fcc1f8878900ae0f141d88109001e01e427484090076029c004403b811600ea084c00d078200941f983f10f12015c1d885b500c6131c0a4833d0676391c76e8e7d067204cc09388fd120e23d429f810b093e207c32d8109071d042e06b810302b2234c18d810a82931e2400683c1004a0fcc1f88057029e0522053c3f107e6062c23e80a6829f0cf419d8e471dba040c06b8e7d0266049c47e88e911a6037c085829511e1052619d833d1cfa131c19c85b507623b74099812711fa23fc47a8535093e207c32d8395071e005c084c41b083a24040a488b080c7018c1e281ec80c7) (ReplayFast.packedGroup 6 0x13bc06180bd0036264403f8912817b235403f88dc814b10bc3394065986a000419c802506763a9404c80650ce60034005809d00020ce4012833b1d4a30d403280bd098e026471d80931e8e018c06180a501aa244c00d88d509d20b1479282b10052244206ac339067a0cec0a2807f027a127c4c889ad103e196c1c785b50b6e0da44d540c3804a0ce4000833b00163d040068ea500c615dc04e80931e8e36fc6dd833d117e230c459840f027a0d9c36a88cf0153171c376408b801a002c0008339004a0cec7528063013238ec04e80931e8e36fc6dd81e1067a39c404f88bf118622cc207813d06ce13cc09787ed1162171c4fc40658132000419d8339004a38ec006800b067a102c216842f07de018c738809f117e230c459814109960e3c29e813d0e321fa2012c00b001a009404e800d00160ce404585010a420f2417580990126000440b84c7018601ec56085950b520df483184eb09da0b1422c80c50eda085410780a900ca07d43ec802905d223cc4c18981130a262c46d89891222145c208871102c9030e006800b0185022e175808a81a7078442240bd902e00fc293805e8153022461a4099802e002c006809d0126000419c833b01320df47a380d5081615c421686451e8202f44d38991099602a205ec339067a0cec05e80e909961da429e87e90ffa206406940d58016003404e809300020ce419d8dbb1b7e3d1c7a087dd01de205c19f80d500de00a43068981130e26144be876909ea13cc2658b6881df0ce419e833b0ade131c32280a9017a103c1c887e90ffa2064074853d01a714c424f80d300f604f43798c35124903a64df85f91371034e19e833b0a7a127205ec9990bf2264a054c339067a0cec4d889a7132226ac37a86f30c1a034c1c840998016003404e800106720cec21580e91e820034005809d085603a400083390676026440b83b7015202f204cc7dd001a002c04e842b01d20784049800106720cec19f805f01aa01bc0148f250a4e130c272884513020fdc04c82530bf201140de898f03ee156c81140e985d60ea440b808b811607da05ec7dd0856002c006809d0126000419c833b017a035428088170e6e130c32283a9123e27347a38ea5027a1bcc77881c51e8903560498339067e03463ec80cf8052262205ec42b017a017c0458b64817b148428083f7158a03143b7409d8002002c0068339067a0cec79e82eb1e1e02f41c280cf1e9602740f080d11582022c2d48b3f0b8638f405883a90652153c0f940d180160cf419c800106763cf404e800d01870bac0fb409d819e011419c833d00020cec79e800b001a02741ed80bf8b260e0a04ec33900020cf400580cf1e9602f4215833b1e7a003417580c3013a0eac05888a9017d030e19c8001067a002c0678f4b017a10ac19d8f3d001a0bac7878fd51d4e07ac4ab88b900fe242c2a78287017f2cfc30a860b12bd027619c8001067a002c0678045017a10ac1c2833b1e7a00341758f0f00c2079404e8ac10b5a034204ec09d16820ce419e8ea7017e030c0df8f4881a3255c04d83e9109e08fc4af40cf817a10ac19c833d00020cec79e800d019e3a9c41b808a819f0ce4000833d1ce60cec79e800b001a0bac78783dd03d63d2c0eb80f514c2027c3058e3d09323d22061c9d703561e3205ec339067a000419d8f3d001600341be402588560df2000c00b001a0094000834b06f902ae3058f8280b317e403f892480af0cf47848ebf1c963a240b78ee8808711cc40b4001804a002c00680570002140402f4001801a002c1f9802500ae0df41d0834d069e02ac02182eb07da0f7400080588157022c2a7818680b3185419e8685017607dc05e80ab0ab6016205ec33d1d82396474f860b03ca1c72055c33d010e182c7268f1d1d1607940c940879356247c03f88ca80b326c411f89cc80030034005802506fa0d3c1a6805707da010c30a83f10de201642a780bd07b6001c1c1843f0b2a02ac04386cf15b21b9417f8001056902ae37886c501562fa457789fc817b0fb4012800d00160df4021861500ae01642a7808b0de20d342b783f10b26165c2f3849b010e02f40aa8690817b165c0558be915f627f2055c6f101921944068805a81171cc4039c59315810166006800b004a0df41a7834d07420fcc0c3800d0016009402b86f10aba140c1e3837d069a0e842b7853307da010c30a83f3017601cc02c4087829a1bb403cc2e110e501ce37882eb067a19742d6812520861df432080c900e63a7c7638e990ac23a8a039c06300f201cc46140798e1a0cf419d816700f226ac4d2841f0a2a13248204059867a016402e407980fe17e448f4063918e269c03f891a80b3018c02c89aa80c7018c039c5f91195018e03f8059123d017676386f31d89016619e832f0bf2269c332865f12de314c4d6405782d20df201dcee11dce1b4c7714025801a002c01283f107e604cc01d8093067a0cec02c833f00ae017c01486e708e60d2c3c4853300ba018c3df821903be0c8c0378981130a23cc4c6897d00e6058c387851d0996103c35288030cba207424e4073867623cc4c68967131618d474181271dc501be15682b31e6d01764a188eb023224f202cc00d001600941f883f30076024c1f683c70792140440b8473058a0164002806d08a603140c583350b3213ac1d9848d026601bc02e877905c2)) (q (ReplayFast.packedGroup 6 0xca031c1e51e3101860f0800100c6019c001806080cf078403180230002019c0d185ab068901ce0f48eb280cf10ec1af40638046000402fc51b0555008e0f083390676017c011807303ca011c78680630346088430c8b53086a025a031c33906760cf479e80271e8e011c00085930b5616bc3b183d921063d143ae831d064a0acc37982bb131d01860d185930b561f341eb402380be07840008339004622a4023883f080a002c2c9858f06fe025c01083450446174c2f0402380be07843e880230a360b2202fc1e10672017c2fd85ff1356019c20288a900f61f442d8802300c2018c543806986720342033c05f0bf60ce419e833b1e7a009c0f28f471e1a1bcc7a280e10532033a02fc00106720cf419d80670b2e017c79e8073004e189c31780470fb200a41eb898f080e1c0202fc59703c2000419c883f00be22a403d84030ad218ac317867b0fb201a2033c1e10672019c454807300be16c43e885690806008c03d806100c62a1c3ec80290f02263a03dc339067a07a4753407386720cec0f48ea480cf000419c833d0676011c039807b107e0f5c1ec8f3d080e009c3808f47139a0acc033898e80f701cc0f08339067a0cec2c985e700f63cf47a081e51e1a068c0d3802301020c1c38140818bce000403289a3139a26c42f685e9079a252c4e9828b08a901ee000840500162bdc271407383c2000419c833d00e6164c2c785e700f6002c259802103460794787407b808e0784000833906763d040f28f0d03e2068c09481d103ae39c43d980110b0a076a039c04700020ce419e833b107e0f5c1ec8f3d0a96009c0f28f471e1a0acc0f88707053201a6014898e80cf00044d1833906761afc7a085e913a5018e036813080c318bc063838c80bf078419c88a90fa2008c1754055907e101400585932132184a020c09f116d00be000871e800b0014036835e804f000407180258622001c2a1401b950a16345834017801a11cc1ce818b0d060d6a006c00d023a05b440b8403110500360c685930b1e165c5ad847308ee00341cd8658801b164c1c0400b80e620fa004c05502010006006800b013a006c012833f058a0f2400b8097085e205c273800d00160274012833f0a020b14261801706fa000400d83c9012e031c004802f21aa087c2178061004e0302004c00b013a003400d8025067e0f242808017012e000419c833b058a130c1be80c70c5e028c049842d102e2f64768809b0012086c0308159178e39c4099826f024e3d1438280ac805f0ce419d8040802f0034000800b06720cec00b805f002e0094006800b013a210c19f8501058a130c063862f067a0cec01789a7122e26442a0816105ee01f426588c3085e019c40b894117b2139c10088dd135a036c388828f093e208c3ea82c1059e19a447c402f802e0094006800b013a210c19f8501058a130c063862f0146024c0008339067601a4041842f102e11d41be8f471e863d04373802e802f0094006800b013a210c19f8501058a130c063862f0036024c0008339067a0cec4ab895b1216254c2a084cb081e014c03f88b9085e205c5ec84e711ae258406d828f093e208c40f87730cb6041c1c780170b6e1d644af405386720cec7528eb10c7a1c042698eae804b006c005800d013a024c000833900a600943ec802900c501a60418081116501962ff85fd1399018e19c833b122225444c0808300bf3a9417588a8804b014c00d800b001a02740498001067200a43ec878b0049014e023801b0016026c00d800b001a0274049800100a6054c0a8802906721f644a889810bfe1c1c4c740538672133401487d9004b25444c785ff1301006e005800d013a024c0008339067602640128f4700c6011c00d842f181602240308abb1e4a0ac403480d3130a244406f8009018a3bc200dc063008e0264000833b0672009471d800b001a02740498f4700ca014c02f833f058a13c444a807b056625f400d88da80f70784151879d0f561dec3c1812280bf0ce419d8f251e8e0ac406982530052261446d80dd1de2031407e405380ca018c023807b0002002c006809d01260ce419d80251e8e36fc6dd809903c2014c7928069056226044c2853d08260ff43fe809502761e743d5877b024613c4279805f0f9e2254265897c80a718bc06382c51672014c11d4069812600a2032c0010016003404e809306720cec0128f4700d200a4000809d004a003400583390676024c7a3806900ca18bc063833f17b2140440b81f3085a3d0435f89ef1196233c2f588b680d30acc45e40658016018c023800d012a0274049806501ae0e1c014406580c6002c0008025008e003446388af099e230c29e809d01260ce419e833b1de2127c06280fd104600240758773117606bc458852f00d23102031c0010016003404e83390676009404c8ea5014a019421588950776017c276873700c622cc09e8ef1018a03ea031c00d0016026405280010672009419d8ea5013a019444a805f0e6e018c0498f47058a3c94158842b077613b405e80d306720cec12980dd01fe3bc2032c099014a000419d8339004a38ec005800d013a024c7a38dbf1b760cf4032856f0a020cfc03780291302261c4c2897d117a104c279801d00360d9c49688db01ae2b52032c099014a30d403281f301150196032800b186a026405280010672009419d8ea51c76) (q (ReplayFast.packedGroup 6 0x242c48a81f70b8e171413081390dd224243ed88e900a21d6a015c001003a009c072801706720ffc40b84a5058a1f64015403b9dfa1bcc77d402f86720cf4289907280570004072801d0a02009c27d83ff102e12940bd870100aa005c25282c5098e0034000833d0052260c4a8897f130a263c2898c3503ee14fc38689110cde1744164816106d6262c27680690cbe236c20b80db0941007600080e5004e005c006833906762eb43ec8029130625444bf802b107e0f4c1ec8135080629c40038775186a263c22b88bd110a1c342a3802106e624b44be801d062900ae00080270672005c0728bad0fb200a44bf800d12a2260c19d859700b611542028a7104ca00841b986c3131e01a4496897d12221c342a3841709a216ec0b08340804f00ac013800d00020ce419d803b005e3d1c7a0879d05661ea43cb80430b1e165c02d84f10d6e1aec3688f4315020d0c792405b88b6001c1ea4043801a1e743d5877b0566000419c833b07a60f5c27880451ce23fd4768402f805600ba01dc02b00021c7c01d83f90056009c006833906763d1c7a0879d05661e943a7885d00863bc463e8ea5080e296457e8f451e7e19d40638f25108a158412985891e19010e013833906763d1c006879d0f4a21741fc802b038a29647a2403b87f200ac0138339067610040178f471d4a0acc3008a691e8a04f40e28ef0805700ac02d819b0056016c01d844900860004155404386a2435201dc05b0056010c278802708ee11ec3738001002a0aac2188433075a0184099806f108601c4151803a80e3016c223802b0b4a01e41e88599004e11dc23d86e700860004155843108660054030813300de210c1d684f1058600ec038819d03ed01c6006807080f3016c01580151fdd01c64768115121500ee0068001007626344b189cb00e2233a01dc00d00020cec01d8091010e06b43d686f10bf208244c0895700e327bc13e406f80020cec037802912fe263444389890bd23a02030c04500e1016e013802b0002016c1ea831707a6000c00380470b1e165c1af845d004200343df80331632012c2e2831d12be255c565823e80b700ac02d806080cb0c04383406180ca00ac23b847300c20004013847b0dce0cec1558425027e00a44c68987131e00ec3568f791e6e13dc75e40658056009c19d806f00b711dc00080d9067d00ae013833906763d1c159805b06760ce47a080271e8e003400081cf0f4a1eac3d48f9710ba1dec7ec8797005613c422087ad0d761bc47a18ed11fea39c40228af31e8a1ae479f8afd07f20f5c2c9869104a608b40ca8f25174e3c32015c00d06760ce40e787a510ba3d040138f4700020194039802b0da63d0c03383f907aa000c3a2802880cf003400086050c0e17a4356899c805700344b182fd06760ce40e787a90f2e009c7a386b51e821bcc7a280670c1200c416b82110056092415b407385b60a0a033c00d039e1e9442e800106720cec302825707f2023c7384065801a073c3d2885d06720cec7a08f47000225444c380631312180c13286ad011e095c7384063800225fc2f685e9127a0a2c4c6405b86760ce40138f47001a00042cb84430c4e18bc2238f45056600a4792805b07a626144228a710cca263a02fc65f01b61054250405b801a0cec014806f12a100c6000805b006217ac2f7899e806300044d085ed1395008e4aa89630bd2257a006c023001a0cec031805f03ca07a401887651d39017e031800d067607a475b403180c6003401880270046000438f8477002a2dac02f833b0dce07a475e8eb91492119a031c03100460004155871f09ca11dc0f0804700c20f540218433012d018620086808063008c0008061008e00c40a34061801a0cec19e807280b700044a48235127d00c6006833d0676011c02d805f00623d9c0f080010b26179c1e681e51e32069c04d854f060a1c1c03280c9135617a44cd405b801a0cec19e8023000207940f48f191d66011c1ec83d50b26018a018c00d067a0cec01180010062016c0f485931d66011c03083d500c71004155871f0dba1d9427283bc80c3016c2f380230f0e0b9403c405b801a0cec19e8023000207a47598047028d015e3448ff28063018c006c0230002005c018800d080a011c0e983d4801b008c0008017001900c6000800b001b00340f087d1067a00c201ac8a3118222c402888b6801b018401085b1161a008c164839d05d6100c01f81e101421f242b480010b4a005438f81b508fe003418c826904a22b22006c03500be0784011802100c20b241ce8b290b622c341758403007e000438f847f04d615a42d2807b01ce14ac294819b006e002c425800d01421f2400d805702ee02b40ad805f00020cf40048007015e0bcc0798f8280af017c0f080e7067a09e40ae8057154a0ebc02d8067026d00d603081e10ad216c401082eb0806008c2d2807b05920e745948b0d007e000438f852b0a52017c0cd80370016212c00680a100361974103827102ba015c03e860b006a075203ec33d1d163b040538eea80f70c1c05b858080cf017c465807d123d0186000802300420cf4155839d001600340184035806a267a02fc0230002017c0304063867a0cec031406180460054030802300020cec033835f0b1e16743e6808100f60f5a040c0230002019c1af859d0f9a2e6a03dc04703d220ca033c0231632) (ReplayFast.packedGroup 6 0x27f4747865f12c1007e0048001055616940138593033e20ec0164019802e0024003833d0022003401080a102fa1a74494896511ae00bc00c801f117220ec4a9402f8de6394200bc5ad002e009e013802d805200ae004877f067a00440068001002a1c7c019822b0f7e2db40fb887f05de2ce449488b912be258446b85b90032392a014c009000e0ce400680010042057c149801b12aa22e400a841916da070c0ff82190e3e21cc49d85e5009e1fe44b1402780120004012884b0555009600480a1001200743b88032803b0ffc59940178b5a09c400b801d17761f4200ec02110960e0200bc5ad00121244050826704da09cc138865d000e0cf4008800d0002005c00e802102be0e0400d82eb161a25544ad88b90222100c2c081670832235c0ae803f12ca133c48585090a7e036c38684a0803b000419e87d1126222d42e381f9056e08444968927009e0abc7364017801206a423840098672004419e80071ea200240108017097a00740fb8339067a3bcc753800d066e277a00ec01d0d1d005e010848906720cf47a88ea7001a2bdc7a786f312ca07dc347825301ee0c0c08281f910f2085c10a8735139a234402c8a5880130ce4008833d000e3d44753800907f2100c00b80250c023d3a012c2c90b620ce419e8f51003a15a40d28a710d221a2c30e85d1036100760068339067a094c136808c802f004419c833d000e3d44004840307f207dc19c833d1ea23a9c006802d0c020acc7a7804912a216b4032862880130cf419c801100020bac1c18f0f0b2616b41e98f4f09e20dd2003c33d0672004400680010bce033400380090f3e0bac1eb81f709fe000c022895512b2255c4ad8383081a14f4264858d06c6370c6e38e73005e049c09988ec8013001c000871f08060fe400380cd0bce0cf419c8011001a3a9c00480170276056c01e82ff060a0ab45ef401786720cf47538dc71b861aac0068001002e051400e82a3039e1e943d5874f10ba1dec0428605083e009c4ac895b099200944aa402783ee1b84189402586720cf4289802f105e1f3c3fb882507ce13e47fa401d86720cf47538017028a035c6e3800d00020cec00e8983130a25fc0e784c90f4a127c3a7881d0926021200ec0d706720cf400682ad0236045479388470c5a1b840658861064207dc5c7895d11da148c846401786720cf4753800d121600f40fb82a3055a278c793400986720cf47538dc71b86003400081571de604f463e8915123624643a782850a2613243d288630396181430384170bda14fc44f4007800203342f3800707ae0ffc201879b059207dc00880cd0002179c00383d70b960ffc201800d0f36254c1ec880709ce258400b80a10ea60a7c0048b3e802f003419e8753053e0024744813310ce3ba2004c00d0b6e16f44af81e71251001e066833d067200440068045000e147c28183cf05d60df40fb84e5007e0e6c1d284331d4e2d040c98e72800f011400380030002033435580110f3e0ffc20180170a1215dc294852b003a30d40008339067a09942e2802304c63d2c760801b027a0024785401d801a000419e895512c6256c4ae88ed0a6a13e41698825112e1b7c2f78023178a24ea00bc00d00020ce419e803f053e13a42d88039087203ec0fb8ea7121604f477940118002009c00e801700220334012401780161014023844107a9004600e80110a5202a400e85e50002009c00b802d0552175416d82fb057500460008027002e0044016800d0022009c19e8001003a258c01483ff080600ac4ad89550a321c3c19f884309f60f3c1e68817121605ec3cd84c709ce13a40b085410e02254c4b088d700be2592016c00d06721f64456402b801a12d42208379066e257414f890b0a5600b2014c00d0022258c00e8001004e005c19c8957005212cc25684b508820cdc3808043011e25744b2895f00761ab424580f91d6100a6000800d0022258c01380170052140405f83d280530bac000800d12aa255c20685190e1e0ce4021895f005624ec2f782d11b9e3d7475583e51e261fec159825f00ee25441298281040a00a403281d90faa096c7ad4043800200344aa83390bd23d7411f82b300ca2542015cb19043a0dec2d48616802300ac13280430062084400e8001004e005c0fb802303f216c418181dd0022193c13a81a5088a06e43d74043804e0ffc1fc8001002e0ce47ae83390002009c00b8eab067a007400681f70b621804159803d03ba3d6c09e881703de04aa015c01d0002009c00b833903ee16c4175909900421104347808f04a60c0c2e281f9042e00c47ae8ef71d560acc035401d8002009c00b80e5003a13c428084fb00aa00ac2c983cd21320144021805303ee0bac1a38021094a1a3c01f8303086207e4108803080a7009c000801701ca007427d850100aa00ac02184f1079a164c84c805102ae00344aa89571216258c2f785e91276257c5e28435086222e403f80528087003419c86bf0f0e171c170895105521f62015c001003a13ec013850100aa13c40728017001a00ac1eb8045071212d4028804300461e1c2e382e512aa24ec2f6895e8047003400080310b8a008a021c0270002039400e84fb0a02015401583d7000e01141c4844d096a0cdc02184a5007e005c006848b08620d1c0fb805312ae01fc45c4051801a0ce47ae8ef712d63aaa021c00d0002)))) (q (q (ReplayFast.packedGroup 5 0x1efc38f85b905de2582002c01106720cec19e80071e7a00340048f67000a003c1ac858f10e20eb4218800a801f0014003801106760cf419c8f3d00123d9c009800d084e0dbc005c17512bd0016003801106760cf419c8f3d0012004c000800b0bce0d6421280051425002e003801106760cf419c8f3d001201140058ab710e1002e003833d067600447b683391e7a00247b385790b1e16842ce83591ed21b9c7b2836b10790026008833906760cf40038f3d001a00040048317026a0fe47b3858f0bce40647b6879d05661e9442e860500ce182403180730062258c16b905080130044003833d067613c419c8f3d0026003400485490a96140c2a683591eda164c2cb879d0566284c3d28af31f2e3dac3488253032a2b0c78c4009801210241ac858f0bce02d2004c01300122e8c2c780568013179c02b40078002001c005883f080a011c010859307aa0dfc2a484df00120ca404b8309001e005401f8525031e01d434783fa802b0004003800b0022101441f859306fe011c0668ab6801f001c20280470002002c1ea84f1019a00440e9800e80130004003800b008e10141ea84f1107e164c1bf8021019a00442198009001e16cc58b8032801f0ce419e8f511e9639cc0eb87e3024100260038047000210141ea883f0b260dfc005843309be13c42c78021019a0cf419c8011001a028405880b31ea23d2c1df86190bba1e7415987a915e61e5c7a786bb0d3e3d32003c001001202e40078007014202ea003c007003a00540108382802b0004003801d00420bac0fb800d00120aac28d895f0e3e255c05c859307a60c7c11f40078002002405c840300360054164839d007e001c00b856914e22ca440585b1001e0074050801900221c7c0cd81b7038214a429585c7051a0b1c01180ed00f90056004801b003a0284201800101720ce4006801500720aac38f819b03ee146c14f81c10a5225744aa88b912b6142401b82c70e26008c29a841907ca235c3fa8398803b005c347802a8037000400480b90301003e0048001001e16cc00d8039004200943bf401980220cf40038ec7002e000400480b9001a394c00c8e910176027c45c81f70b6206940d4802105920bac1c283f90af500660508008802f0024050800100120064003833d0022005c7298ec70172003474880bb013e22e400e81970051007600080090032001c008801701720cf47298ec71d22027c7c4800d017622e461c8a770156232a00cc00f150a16cc1d0801b00da0ffc1f0880e802f002400f8017032e11c200bc009003e16c400e80a10176005c0038747067a004400687c90032259445c82c91652256c02e802f013e) (ReplayFast.packedGroup 3 0xcec19e80071e7a000410a800f008e1844155400f80220cf419d80070002002400282151cfa0ce479e8f6703ae003c2348f650c2e123a007c011000a0004004877507ae179c1ea8c0b0af2002e2b8850680130044003833b067a001473e800d001224ec0eb8f668013004419c833b067a001c79e8001001211a40068005001622e4000801106760cf40038005001a39f44aa804d11da0b8c5dc8f67178a257c2f48b8d12c5002e58b843305550026008800706760cf47b38011000e0cec19e83391e7a0034000800912be2ebc1554009800e004419e833b1eca00040068955000a0ce479e85ed0bd224ec4b18b1d1252)) (q (ReplayFast.packedGroup 2 0x1473e800f002600240008f670062099410b83d707aa179c30c85250015000e008800706760cf40028e7d001e011c7598f670006075c0208e468027000401a400380220ce419d833d000e3cf400084690006003c00480051cfa3d9c0eb88b711462ad40188369086215e42bf8246801f002400280110672) (q (ReplayFast.packedGroup 1 0x340008f6700960c3c15587bf0f4a0e140d48f97106a064478c8765169e3d92001c011000e0cec19e80051cfa003c0098ab500060044003833b067a) (ReplayFast.packedGroup 0 0x1cb4004800304220044003833b067a001473e83391e7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36564 : (runProg 6 (evenMask 217) (s36564,get4 s36564 0) p36564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h21 h50 h51 h55 h57 h67 h74 h77 h82 h85 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s36564 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3688,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u32 Z1203 32),Z4822,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u101 Z2007 101),Z5671,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6632,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z310,Z3859,Z310,Z310⟩,⟨(R u32 Z1418 32),Z5097,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2183,Z5831,Z2183,Z2183⟩,⟨Z3043,(R Z7004 u118 118),Z3043,Z3043⟩⟩,⟨⟨(R Z564 u67 67),Z4175,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1602 96),Z5274,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u101 Z2332 101),(R Z6084 u118 118),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3258 u119 119),Z7364,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4523,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5469,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2482 112),Z6412,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3454,Z7821,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3722,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z4916,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2053,Z5708,Z2053,Z2053⟩,⟨(R u113 Z2927 113),(R Z6686 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z356,Z3878,Z356,Z356⟩,⟨(R u96 Z1457 96),Z5133,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2212,Z5864,Z2212,Z2212⟩,⟨Z3092,Z7118,Z3092,Z3092⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4243,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1647 96),Z5308,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z6146,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7616,Z3319,Z3319⟩⟩,⟨⟨(R Z984 u81 81),Z4615,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1848,Z5533,Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z6498,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3515⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3771,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1307,Z4998,Z1307,Z1307⟩,⟨Z2110,Z5742,Z2110,Z2110⟩,⟨Z2983,(R Z6843 u118 118),Z2983,Z2983⟩⟩,⟨⟨Z405,Z4015,Z405,Z405⟩,⟨Z1519,Z5184,Z1519,Z1519⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨Z3147,(R Z7153 u118 118),Z3147,Z3147⟩⟩,⟨⟨(R u13 Z737 13),Z4339,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1723,Z5363,Z1723,Z1723⟩,⟨(R u48 Z2408 48),(R Z6196 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3352,(R Z7736 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u82 Z1031 82),Z4695,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1899 101),Z5563,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6536,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3566⟩⟩,⟨⟨⟨Z286,Z3823,Z286,Z286⟩,⟨Z1385,Z5061,Z1385,Z1385⟩,⟨Z2142,Z5778,Z2142,Z2142⟩,⟨Z3006,Z6923,Z3006,Z3006⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4107,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5227,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z6026,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,(R (R Z7260 u74 74) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4411,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u97 97),Z5416,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2461 48),Z6252,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,Z7767,Z3417,Z3417⟩⟩,⟨⟨Z1148,Z4763,Z1148,Z1148⟩,⟨Z1937,Z5591,Z1937,Z1937⟩,⟨Z2678,Z6567,Z2678,Z2678⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3701,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1216 32),Z4848,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2028 u119 119),Z5686,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2840,Z6646,Z2840,Z2840⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨(R u32 Z1426 32),Z5106,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z5836,Z2189,Z2189⟩,⟨Z3047,Z7016,Z3047,Z3047⟩⟩,⟨⟨Z591,Z4195,Z591,Z591⟩,⟨(R u96 Z1606 96),Z5286,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,Z6100,Z2348,Z2348⟩,⟨(R Z3262 u119 119),Z7377,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4539,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1822,Z5484,Z1822,Z1822⟩,⟨(R u112 Z2487 112),Z6424,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3465,(R Z7826 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z180,Z3737,Z180,Z180⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4930,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z5714,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2934 113),Z6710,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z375,Z3883,Z375,Z375⟩,⟨(R u13 Z1478 13),Z5141,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨Z2223,Z5870,Z2223,Z2223⟩,⟨Z3104,Z7131,Z3104,Z3104⟩⟩,⟨⟨(R u13 Z677 13),Z4259,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1651 96),Z5330,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z6158,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,Z7691,Z3324,Z3324⟩⟩,⟨⟨Z989,Z4631,Z989,Z989⟩,⟨Z1853,Z5539,Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6510,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3522⟩⟩,⟨⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R u82 Z1335 82),Z5007,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2116,Z5746,Z2116,Z2116⟩,⟨Z2989,Z6854,Z2989,Z2989⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4031,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u32 Z1523 32),Z5192,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z5992,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3154,(R Z7178 u74 74),Z3154,Z3154⟩⟩,⟨⟨Z741,Z4363,Z741,Z741⟩,⟨(R (R Z1737 u2 2) u50 50),Z5372,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2428 112),(R Z6208 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3376,Z7748,Z3376,Z3376⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4711,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u101 Z1906 101),Z5571,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2662,Z6544,Z2662,Z2662⟩,Z3614⟩⟩,⟨⟨⟨Z291,Z3828,Z291,Z291⟩,⟨Z1397,Z5066,Z1397,Z1397⟩,⟨Z2154,Z5785,Z2154,Z2154⟩,⟨(R (R Z3021 u51 51) u57 57),Z6964,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z542,Z4123,Z542,Z542⟩,⟨Z1572,Z5242,Z1572,Z1572⟩,⟨(R u112 Z2281 112),(R Z6034 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3206 u118 118),(R Z7272 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4455,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1786 u51 51),Z5423,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2467 48),Z6266,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3427,Z7779,Z3427,Z3427⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4774,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R Z1948 u37 37),Z5604,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2748,Z6575,Z2748,Z2748⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3708,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u96 Z1229 96),Z4868,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z5695,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2853,Z6664,Z2853,Z2853⟩⟩,⟨⟨Z346,Z3869,Z346,Z346⟩,⟨(R u96 Z1440 96),Z5114,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2202,Z5848,Z2202,Z2202⟩,⟨Z3051,Z7021,Z3051,Z3051⟩⟩,⟨⟨Z616,Z4211,Z616,Z616⟩,⟨(R u32 Z1629 32),Z5293,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z6118,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7591,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4559,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z5507,Z1840,Z1840⟩,⟨(R u113 Z2508 113),Z6438,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3501⟩⟩,⟨⟨⟨Z184,Z3759,Z184,Z184⟩,⟨Z1283,Z4939,Z1283,Z1283⟩,⟨(R u112 Z2073 112),Z5721,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z6755 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z380,Z3979,Z380,Z380⟩,⟨(R u13 Z1485 13),Z5145,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2228,(R Z5934 u118 118),Z2228,Z2228⟩,⟨Z3115,Z7136,Z3115,Z3115⟩⟩,⟨⟨Z697,Z4279,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5337,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z6168,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,Z7698,Z3328,Z3328⟩⟩,⟨⟨Z1014,Z4647,Z1014,Z1014⟩,⟨Z1858,Z5545,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6524,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3533⟩⟩,⟨⟨⟨Z267,Z3810,Z267,Z267⟩,⟨(R Z1356 u74 74),Z5036,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2125,Z5751,Z2125,Z2125⟩,⟨Z2993,Z6867,Z2993,Z2993⟩⟩,⟨⟨Z478,Z4047,Z478,Z478⟩,⟨(R u32 Z1534 32),Z5211,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z6004,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3158,(R Z7248 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z767,Z4379,Z767,Z767⟩,⟨Z1753,Z5381,Z1753,Z1753⟩,⟨(R u112 Z2432 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,Z7753,Z3385,Z3385⟩⟩,⟨⟨Z1095,Z4727,Z1095,Z1095⟩,⟨(R u101 Z1917 101),Z5577,(R u101 Z1917 101),(R u101 Z1917 101)⟩,⟨Z2670,(R Z6550 u118 118),Z2670,Z2670⟩,Z3618⟩⟩,⟨⟨⟨Z295,Z3842,Z295,Z295⟩,⟨Z1404,Z5070,Z1404,Z1404⟩,⟨Z2162,Z5801,Z2162,Z2162⟩,⟨Z3031,Z6992,Z3031,Z3031⟩⟩,⟨⟨Z550,Z4143,Z550,Z550⟩,⟨(R u32 Z1577 32),Z5257,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨Z3211,Z7353,Z3211,Z3211⟩⟩,⟨⟨(R u82 Z920 82),Z4487,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5430,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2474 112),(R Z6274 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3437,Z7786,Z3437,Z3437⟩⟩,⟨⟨Z1191,Z4799,Z1191,Z1191⟩,⟨(R u101 Z1955 101),Z5652,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6582 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨Z158,Z3716,Z158,Z158⟩,⟨(R u96 Z1238 96),Z4904,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z5704,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6672,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z351 u67 67),Z3874,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1450 96),Z5120,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2208,Z5859,Z2208,Z2208⟩,⟨Z3075,Z7061,Z3075,Z3075⟩⟩,⟨⟨(R u13 Z628 13),Z4227,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1643 96),Z5303,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6134,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7598,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z969,Z4587,Z969,Z969⟩,⟨Z1844,Z5526,Z1844,Z1844⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6446,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3509⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3763,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1302 u81 81),Z4979,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2105 u9 9),Z5730,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2965,Z6832,Z2965,Z2965⟩⟩,⟨⟨Z400,Z3995,Z400,Z400⟩,⟨(R Z1515 u77 77),Z5160,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2232,Z5960,Z2232,Z2232⟩,⟨(R (R Z3131 u53 53) u57 57),Z7142,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4311,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5353,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2404 48),(R Z6184 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3337,(R Z7713 u118 118),Z3337,Z3337⟩⟩,⟨⟨(R u82 Z1018 82),Z4679,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1865,Z5557,Z1865,Z1865⟩,⟨Z2646,Z6532,Z2646,Z2646⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3817,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1376,Z5056,Z1376,Z1376⟩,⟨(R Z2133 u97 97),Z5764,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2997,Z6894,Z2997,Z2997⟩⟩,⟨⟨Z518,Z4075,Z518,Z518⟩,⟨(R u96 Z1548 96),Z5221,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z6018,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3176,(R Z7255 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R Z773 u77 77),Z4395,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1758,Z5407,Z1758,Z1758⟩,⟨(R u112 Z2436 112),(R Z6228 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,(R Z7760 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z1121 u18 18),Z4754,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z5582,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2674,Z6562,Z2674,Z2674⟩,Z3639⟩⟩,⟨⟨⟨Z299,Z3853,Z299,Z299⟩,⟨Z1409,Z5077,Z1409,Z1409⟩,⟨Z2168,Z5824,Z2168,Z2168⟩,⟨Z3037,Z6999,Z3037,Z3037⟩⟩,⟨⟨(R Z559 u67 67),Z4159,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1582 32),Z5266,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2316 u37 37),Z6066,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u55 Z3228 55),Z7359,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u82 Z924 82),Z4507,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1808,Z5459,Z1808,Z1808⟩,⟨(R u112 Z2478 112),Z6288,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3446,Z7795,Z3446,Z3446⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4815,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u55 Z2795 55),Z6596,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1209 32),Z4824,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u101 Z2014 101),Z5679,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z6636 u118 118),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,⟨(R u32 Z1419 32),Z5100,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2184 u74 74),Z5832,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3044,Z7006,Z3044,Z3044⟩⟩,⟨⟨Z567,Z4179,Z567,Z567⟩,⟨(R u96 Z1603 96),Z5277,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u101 Z2335 101),Z6090,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R Z3259 u119 119),(R Z7365 u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4527,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5473,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2483 112),Z6414,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3456,Z7822,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3724,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z4923,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z5709,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2928 113),(R Z6688 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z359,Z3879,Z359,Z359⟩,⟨Z1466,Z5137,Z1466,Z1466⟩,⟨Z2215,Z5865,Z2215,Z2215⟩,⟨Z3099,Z7121,Z3099,Z3099⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4247,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1648 96),Z5309,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z6148,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z7617,Z3320,Z3320⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4619,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1850,Z5534,Z1850,Z1850⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6500,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,Z4999,Z1317,Z1317⟩,⟨Z2112,Z5743,Z2112,Z2112⟩,⟨Z2984,Z6846,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z446 65),Z4019,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1520 32),Z5185,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨Z3150,Z7155,Z3150,Z3150⟩⟩,⟨⟨(R u13 Z738 13),Z4351,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R Z1734 u2 2),Z5368,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2409 48),(R Z6198 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3357,Z7738,Z3357,Z3357⟩⟩,⟨⟨Z1040,Z4699,Z1040,Z1040⟩,⟨(R u101 Z1900 101),Z5564,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6541,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3572⟩⟩,⟨⟨⟨Z287,Z3824,Z287,Z287⟩,⟨Z1386,Z5063,Z1386,Z1386⟩,⟨Z2144,Z5781,Z2144,Z2144⟩,⟨Z3009,Z6925,Z3009,Z3009⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4111,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z5229,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z6028,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3190,(R Z7262 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4415,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u97 97),Z5417,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2462 48),Z6254,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,Z7768,Z3418,Z3418⟩⟩,⟨⟨(R u21 Z1160 21),Z4767,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1943,Z5597,Z1943,Z1943⟩,⟨Z2679,Z6568,Z2679,Z2679⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3703,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1218 32),Z4854,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z5687,Z2030,Z2030⟩,⟨(R u55 Z2841 55),Z6648,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z335,Z3864,Z335,Z335⟩,⟨(R u32 Z1430 32),Z5107,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2192,Z5837,Z2192,Z2192⟩,⟨Z3048,(R Z7017 u118 118),Z3048,Z3048⟩⟩,⟨⟨(R Z612 u74 74),Z4199,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1607 96),Z5288,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),(R Z6102 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R Z7378 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z936,Z4543,Z936,Z936⟩,⟨Z1828,Z5487,Z1828,Z1828⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6426,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3467,Z7831,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z181,Z3739,Z181,Z181⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4932,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5715,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),Z6712,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z377,Z3885,Z377,Z377⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5142,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2224,Z5871,Z2224,Z2224⟩,⟨Z3105,(R Z7132 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u13 Z678 13),Z4267,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1652 96),Z5332,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z6160,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,(R Z7692 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z999,Z4635,Z999,Z999⟩,⟨Z1854,Z5540,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z6512,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3524⟩⟩,⟨⟨⟨Z261,Z3795,Z261,Z261⟩,⟨(R u82 Z1338 82),Z5008,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2119,Z5747,Z2119,Z2119⟩,⟨Z2990,Z6863,Z2990,Z2990⟩⟩,⟨⟨Z471,Z4035,Z471,Z471⟩,⟨(R u32 Z1531 32),Z5203,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),Z5994,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3155,(R Z7179 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z742,Z4367,Z742,Z742⟩,⟨Z1749,Z5376,Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R Z6210 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3378,(R Z7749 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4715,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1907 101),Z5573,(R u101 Z1907 101),(R u101 Z1907 101)⟩,⟨Z2664,Z6546,Z2664,Z2664⟩,Z3615⟩⟩,⟨⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1400,Z5067,Z1400,Z1400⟩,⟨Z2156,Z5787,Z2156,Z2156⟩,⟨(R (R Z3023 u51 51) u57 57),Z6983,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z544,Z4131,Z544,Z544⟩,⟨(R u32 Z1573 32),Z5250,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),(R Z6036 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,(R (R Z7273 u74 74) u118 118),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4467,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1787 u3 3),Z5426,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2471 48),Z6268,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3433,Z7780,Z3433,Z3433⟩⟩,⟨⟨(R u55 Z1167 55),Z4775,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1950,Z5624,Z1950,Z1950⟩,⟨Z2749,Z6576,Z2749,Z2749⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1232 96),Z4875,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z5697,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2866,Z6666,Z2866,Z2866⟩⟩,⟨⟨(R Z347 u67 67),Z3870,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1444 96),Z5115,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,Z5849,Z2203,Z2203⟩,⟨Z3052,(R Z7043 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z617 u74 74),Z4215,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1633 32),Z5298,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z6120,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7592 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4575,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1841,Z5508,Z1841,Z1841⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3503⟩⟩,⟨⟨⟨Z185,Z3760,Z185,Z185⟩,⟨Z1286,Z4940,Z1286,Z1286⟩,⟨(R u112 Z2074 112),Z5724,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,Z6769,Z2958,Z2958⟩⟩,⟨⟨Z382,Z3983,Z382,Z382⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5146,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2229,Z5942,Z2229,Z2229⟩,⟨Z3121,Z7138,Z3121,Z3121⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4283,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1656 96),Z5339,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R Z6170 u74 74),Z2401,Z2401⟩,⟨Z3331,(R Z7700 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z1015 u18 18),Z4659,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1859,Z5547,Z1859,Z1859⟩,⟨(R Z2626 u119 119),Z6526,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3553⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3811,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1360,Z5043,Z1360,Z1360⟩,⟨Z2128,Z5752,Z2128,Z2128⟩,⟨Z2994,Z6868,Z2994,Z2994⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4051,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),Z5213,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z6006,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3163,(R Z7250 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z768,Z4383,Z768,Z768⟩,⟨Z1755,Z5389,Z1755,Z1755⟩,⟨(R u112 Z2433 112),(R Z6222 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3388,Z7756,Z3388,Z3388⟩⟩,⟨⟨(R u21 Z1099 21),Z4731,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5579,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2671,(R Z6552 u118 118),Z2671,Z2671⟩,Z3619⟩⟩,⟨⟨⟨Z296,Z3847,Z296,Z296⟩,⟨Z1406,Z5071,Z1406,Z1406⟩,⟨Z2164,Z5813,Z2164,Z2164⟩,⟨Z3032,Z6994,Z3032,Z3032⟩⟩,⟨⟨Z551,Z4147,Z551,Z551⟩,⟨(R u32 Z1578 32),Z5263,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u13 Z2305 13),Z6052,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u55 Z3222 55),Z7355,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u82 Z921 82),Z4491,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1796,Z5453,Z1796,Z1796⟩,⟨(R u112 Z2475 112),(R Z6276 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3439,(R Z7788 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R Z1195 u85 85),Z4805,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1957 101),Z5658,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6584 u118 118),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨Z159,Z3718,Z159,Z159⟩,⟨(R u96 Z1241 96),Z4908,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z5705,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2892 u118 118),(R Z6680 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z352 u67 67),Z3875,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1451 96),Z5122,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,Z5860,Z2209,Z2209⟩,⟨Z3077,Z7097,Z3077,Z3077⟩⟩,⟨⟨(R u13 Z634 13),Z4231,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1644 96),Z5304,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z6136,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7600 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z971,Z4591,Z971,Z971⟩,⟨Z1845,Z5529,Z1845,Z1845⟩,⟨(R u113 Z2550 113),Z6448,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3510⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3764,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1304 u81 81),Z4980,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5731,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6839,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z401,Z3999,Z401,Z401⟩,⟨(R (R Z1516 u77 77) u85 85),Z5164,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2233,(R Z5962 u74 74),Z2233,Z2233⟩,⟨Z3133,Z7143,Z3133,Z3133⟩⟩,⟨⟨Z724,Z4315,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5359,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2405 48),(R Z6190 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3339,Z7717,Z3339,Z3339⟩⟩,⟨⟨(R u82 Z1019 82),Z4683,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1866,Z5558,Z1866,Z1866⟩,⟨Z2647,Z6533,Z2647,Z2647⟩,Z3560⟩⟩,⟨⟨⟨Z276,Z3818,Z276,Z276⟩,⟨Z1378,Z5058,Z1378,Z1378⟩,⟨(R Z2134 u97 97),Z5767,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2998,(R Z6907 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z519,Z4079,Z519,Z519⟩,⟨(R u96 Z1549 96),Z5223,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z6020,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3180,(R Z7256 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R Z774 u77 77),Z4399,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1759 u97 97),Z5412,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2437 112),(R Z6230 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,(R Z7761 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u82 Z1133 82),Z4755,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5583,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨Z2675,Z6564,Z2675,Z2675⟩,Z3641⟩⟩,⟨⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1410,Z5083,Z1410,Z1410⟩,⟨Z2170,Z5825,Z2170,Z2170⟩,⟨Z3038,Z7000,Z3038,Z3038⟩⟩,⟨⟨(R Z560 u67 67),Z4163,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1599 96),Z5267,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u101 Z2326 101),Z6074,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u55 Z3229 55),Z7360,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u82 Z926 82),Z4511,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R Z1812 u97 97),Z5460,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2479 112),Z6292,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3447,Z7796,Z3447,Z3447⟩⟩,⟨⟨(R Z1199 u119 119),Z4816,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1996 55),Z5666,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2796 55),Z6598,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1212 32),Z4825,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u101 Z2016 101),Z5681,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6642,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3861,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z5101,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2185 u74 74),Z5833,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3045,Z7007,Z3045,Z3045⟩⟩,⟨⟨Z588,Z4183,Z588,Z588⟩,⟨(R u96 Z1604 96),Z5280,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u101 Z2338 101),Z6092,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3260,Z7368,Z3260,Z3260⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4531,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1818,Z5477,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6416,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3460,(R Z7824 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z178,Z3733,Z178,Z178⟩,⟨Z1254,Z4926,Z1254,Z1254⟩,⟨(R u112 Z2061 112),Z5712,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),Z6704,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨(R u13 Z1472 13),Z5138,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨Z2217,Z5868,Z2217,Z2217⟩,⟨Z3101,Z7128,Z3101,Z3101⟩⟩,⟨⟨Z671,Z4251,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5312,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),(R Z6150 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z7688,Z3321,Z3321⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4623,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1851,Z5537,Z1851,Z1851⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6506,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3774,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1329 u18 18),Z5001,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2113,Z5744,Z2113,Z2113⟩,⟨Z2985,Z6847,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z447 65),Z4023,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1521 32),Z5186,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,Z5986,Z2240,Z2240⟩,⟨Z3152,Z7156,Z3152,Z3152⟩⟩,⟨⟨(R u13 Z739 13),Z4355,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5369,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6200 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3373,Z7739,Z3373,Z3373⟩⟩,⟨⟨(R u21 Z1044 21),Z4703,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1901 101),Z5565,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6542,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3579⟩⟩,⟨⟨⟨Z288,Z3825,Z288,Z288⟩,⟨Z1390,Z5064,Z1390,Z1390⟩,⟨Z2145,Z5782,Z2145,Z2145⟩,⟨Z3018,Z6961,Z3018,Z3018⟩⟩,⟨⟨Z539,Z4115,Z539,Z539⟩,⟨(R u96 Z1560 96),Z5231,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z6030,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3191,(R Z7263 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4419,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z5420,Z1765,Z1765⟩,⟨(R u48 Z2465 48),Z6258,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3420,Z7776,Z3420,Z3420⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4769,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R Z1945 u37 37),Z5601,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2680,Z6573,Z2680,Z2680⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3704,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u32 Z1219 32),Z4860,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z5692,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2843 55),Z6652,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z336,Z3866,Z336,Z336⟩,⟨(R u32 Z1431 32),Z5110,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2193,Z5840,Z2193,Z2193⟩,⟨Z3049,Z7019,Z3049,Z3049⟩⟩,⟨⟨(R Z613 u74 74),Z4203,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1608 96),Z5291,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),(R Z6104 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7588,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z941,Z4547,Z941,Z941⟩,⟨Z1834,Z5501,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6428,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z7832,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z182,Z3756,Z182,Z182⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4933,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z5716,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2937 113),Z6721,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z378,Z3886,Z378,Z378⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5143,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2226,Z5872,Z2226,Z2226⟩,⟨Z3108,Z7134,Z3108,Z3108⟩⟩,⟨⟨(R u13 Z679 13),Z4271,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1653 96),Z5334,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),Z6164,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,Z7695,Z3326,Z3326⟩⟩,⟨⟨Z1008,Z4639,Z1008,Z1008⟩,⟨Z1856,Z5541,Z1856,Z1856⟩,⟨(R u113 Z2615 113),(R Z6514 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3525⟩⟩,⟨⟨⟨Z262,Z3799,Z262,Z262⟩,⟨(R u82 Z1342 82),Z5028,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2121,Z5748,Z2121,Z2121⟩,⟨Z2991,(R Z6864 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,⟨(R u32 Z1532 32),Z5205,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),Z5996,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3156,(R Z7217 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z743,Z4371,Z743,Z743⟩,⟨Z1750,Z5378,Z1750,Z1750⟩,⟨(R u112 Z2430 112),(R Z6212 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3382,Z7751,Z3382,Z3382⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4719,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1911 101),Z5574,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2665,Z6548,Z2665,Z2665⟩,Z3616⟩⟩,⟨⟨⟨Z293,Z3831,Z293,Z293⟩,⟨Z1401,Z5068,Z1401,Z1401⟩,⟨Z2157,Z5788,Z2157,Z2157⟩,⟨(R (R Z3025 u51 51) u57 57),Z6985,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z545,Z4135,Z545,Z545⟩,⟨(R u32 Z1575 32),Z5253,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z6038,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3208 u118 118),Z7322,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4471,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5427,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),Z6270,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3434,Z7781,Z3434,Z3434⟩⟩,⟨⟨(R u55 Z1168 55),Z4779,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1951 101),Z5645,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2750,Z6578,Z2750,Z2750⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3712,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u96 Z1235 96),Z4900,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z5700,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6668,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R Z348 u67 67),Z3872,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1445 96),Z5116,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2204,Z5852,Z2204,Z2204⟩,⟨Z3054,(R Z7044 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u13 Z621 13),Z4219,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1636 32),Z5299,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z6126,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7595,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4579,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1842,Z5521,Z1842,Z1842⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩⟩,⟨⟨⟨Z186,Z3761,Z186,Z186⟩,⟨Z1292,Z4955,Z1292,Z1292⟩,⟨(R u112 Z2076 112),Z5727,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,Z6772,Z2959,Z2959⟩⟩,⟨⟨Z383,Z3987,Z383,Z383⟩,⟨(R (R Z1513 u77 77) u85 85),Z5147,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2230,Z5956,Z2230,Z2230⟩,⟨(R (R Z3127 u53 53) u57 57),Z7139,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4299,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1657 96),Z5345,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R Z6172 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3333,Z7702,Z3333,Z3333⟩⟩,⟨⟨(R u82 Z1016 82),Z4671,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1860,Z5548,Z1860,Z1860⟩,⟨Z2628,Z6528,Z2628,Z2628⟩,Z3555⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3813,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1374,Z5046,Z1374,Z1374⟩,⟨(R Z2130 u97 97),Z5757,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2995,Z6891,Z2995,Z2995⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4055,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),Z5217,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z6008,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3166,(R Z7251 u74 74),Z3166,Z3166⟩⟩,⟨⟨(R Z771 u77 77),Z4387,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1756,Z5404,Z1756,Z1756⟩,⟨(R u112 Z2434 112),(R Z6224 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,Z7757,Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1104 21),Z4733,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5580,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2672,Z6558,Z2672,Z2672⟩,Z3620⟩⟩,⟨⟨⟨Z297,Z3849,Z297,Z297⟩,⟨Z1407,Z5072,Z1407,Z1407⟩,⟨Z2165,Z5815,Z2165,Z2165⟩,⟨Z3034,(R Z6996 u118 118),Z3034,Z3034⟩⟩,⟨⟨Z554,Z4151,Z554,Z554⟩,⟨(R u32 Z1579 32),Z5264,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u13 Z2311 13),Z6058,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R u55 Z3225 55),Z7356,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u82 Z922 82),Z4499,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1797,Z5455,Z1797,Z1797⟩,⟨(R u112 Z2476 112),Z6282,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3443,(R Z7789 u118 118),Z3443,Z3443⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4812,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1959 101),Z5659,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6590,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨Z160,Z3719,Z160,Z160⟩,⟨(R u96 Z1242 96),Z4910,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z5706,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z6682 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z3876,Z353,Z353⟩,⟨(R u96 Z1452 96),Z5126,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2210,Z5861,Z2210,Z2210⟩,⟨Z3078,Z7098,Z3078,Z3078⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4235,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1645 96),Z5305,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6142,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,(R Z7613 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z980,Z4603,Z980,Z980⟩,⟨Z1846,Z5530,Z1846,Z1846⟩,⟨(R u113 Z2551 113),Z6494,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3512⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3767,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1305 u81 81),Z4992,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5733,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2978,Z6841,Z2978,Z2978⟩⟩,⟨⟨Z403,Z4007,Z403,Z403⟩,⟨(R (R Z1517 u77 77) u85 85),Z5173,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2235,(R Z5964 u74 74),Z2235,Z2235⟩,⟨Z3138,Z7144,Z3138,Z3138⟩⟩,⟨⟨(R u13 Z735 13),Z4327,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5360,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2406 48),(R Z6192 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3341,Z7734,Z3341,Z3341⟩⟩,⟨⟨Z1025,Z4687,Z1025,Z1025⟩,⟨Z1869,Z5560,Z1869,Z1869⟩,⟨Z2648,Z6534,Z2648,Z2648⟩,Z3561⟩⟩,⟨⟨⟨Z277,Z3820,Z277,Z277⟩,⟨Z1380,Z5059,Z1380,Z1380⟩,⟨(R Z2135 u97 97),Z5775,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2999,(R Z6908 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,⟨(R u96 Z1556 96),Z5224,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z6022,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,(R Z7258 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z775,Z4403,Z775,Z775⟩,⟨(R Z1760 u97 97),Z5413,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2453,(R Z6232 u74 74),Z2453,Z2453⟩,⟨Z3399,(R Z7762 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u82 Z1138 82),Z4757,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1924,Z5585,Z1924,Z1924⟩,⟨Z2676,Z6565,Z2676,Z2676⟩,Z3642⟩⟩,⟨⟨⟨Z308,Z3855,Z308,Z308⟩,⟨Z1411,Z5091,Z1411,Z1411⟩,⟨Z2176,Z5827,Z2176,Z2176⟩,⟨Z3041,Z7002,Z3041,Z3041⟩⟩,⟨⟨(R Z562 u67 67),Z4167,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1600 96),Z5269,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,Z6076,Z2327,Z2327⟩,⟨Z3234,Z7361,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z927 82),Z4515,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5462,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),Z6408,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3451,(R Z7818 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z4817,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z1999 u37 37),Z5668,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u55 Z2797 55),Z6600,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3699,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1215 32),Z4839,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z2018 101),Z5684,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6644,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3862,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z5104,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u74 74),Z5834,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3046,Z7008,Z3046,Z3046⟩⟩,⟨⟨Z590,Z4187,Z590,Z590⟩,⟨(R u96 Z1605 96),Z5284,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2344 u77 77),Z6096,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3261 u119 119),Z7369,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4535,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1821,Z5480,Z1821,Z1821⟩,⟨(R u112 Z2485 112),Z6422,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3462,(R Z7825 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z179,Z3735,Z179,Z179⟩,⟨Z1255,Z4929,Z1255,Z1255⟩,⟨(R u112 Z2064 112),Z5713,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),Z6708,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,Z3881,Z366,Z366⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5139,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2218,Z5869,Z2218,Z2218⟩,⟨Z3103,Z7130,Z3103,Z3103⟩⟩,⟨⟨(R u13 Z676 13),Z4255,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1650 96),Z5329,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),(R Z6152 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z7690,Z3322,Z3322⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4627,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1852,Z5538,Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z6508,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3793,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1333 u18 18),Z5005,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2115,Z5745,Z2115,Z2115⟩,⟨Z2988,Z6849,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z452 65),Z4027,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1522 32),Z5189,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨Z3153,Z7157,Z3153,Z3153⟩⟩,⟨⟨(R u13 Z740 13),Z4359,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5370,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6206 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,Z7740,Z3375,Z3375⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4707,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z1905 101),Z5569,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2661,Z6543,Z2661,Z2661⟩,Z3613⟩⟩,⟨⟨⟨Z289,Z3827,Z289,Z289⟩,⟨Z1395,Z5065,Z1395,Z1395⟩,⟨Z2146,Z5784,Z2146,Z2146⟩,⟨(R (R Z3020 u51 51) u57 57),Z6962,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,⟨(R u96 Z1561 96),Z5240,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),Z6032,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3205 u118 118),(R Z7264 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4427,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z5422,Z1770,Z1770⟩,⟨(R u48 Z2466 48),Z6260,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,(R Z7777 u118 118),Z3424,Z3424⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z4773,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R Z1946 u37 37),Z5603,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u113 (R u101 Z2724 101) 113),Z6574,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3706,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),Z4865,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z5694,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2852,(R Z6656 u118 118),Z2852,Z2852⟩⟩,⟨⟨Z340,Z3868,Z340,Z340⟩,⟨(R u32 Z1432 32),Z5111,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2201,Z5847,Z2201,Z2201⟩,⟨Z3050,Z7020,Z3050,Z3050⟩⟩,⟨⟨(R Z614 u74 74),Z4207,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1628 32),Z5292,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z6106,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7590,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4551,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1839,Z5505,Z1839,Z1839⟩,⟨(R u113 Z2507 113),(R Z6432 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩⟩,⟨⟨⟨Z183,Z3758,Z183,Z183⟩,⟨Z1281,Z4936,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z5720,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2939 113),Z6741,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z379,Z3975,Z379,Z379⟩,⟨(R u21 Z1484 21),Z5144,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2227,(R Z5887 u74 74),Z2227,Z2227⟩,⟨Z3109,Z7135,Z3109,Z3109⟩⟩,⟨⟨(R u13 Z680 13),Z4275,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1654 96),Z5336,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z6166,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,Z7696,Z3327,Z3327⟩⟩,⟨⟨(R Z1010 u18 18),Z4643,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1857,Z5543,Z1857,Z1857⟩,⟨(R u113 Z2616 113),(R Z6516 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3528⟩⟩,⟨⟨⟨Z263,Z3800,Z263,Z263⟩,⟨(R u82 Z1351 82),Z5035,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2122,Z5749,Z2122,Z2122⟩,⟨Z2992,Z6866,Z2992,Z2992⟩⟩,⟨⟨Z475,Z4043,Z475,Z475⟩,⟨(R u32 Z1533 32),Z5208,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),Z6002,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3157,(R Z7238 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z749,Z4375,Z749,Z749⟩,⟨Z1751,Z5380,Z1751,Z1751⟩,⟨(R u112 Z2431 112),(R (R Z6214 u74 74) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3384,Z7752,Z3384,Z3384⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4723,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1912 101),Z5576,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2668,(R Z6549 u118 118),Z2668,Z2668⟩,Z3617⟩⟩,⟨⟨⟨Z294,Z3832,Z294,Z294⟩,⟨Z1402,Z5069,Z1402,Z1402⟩,⟨Z2158,Z5794,Z2158,Z2158⟩,⟨Z3028,Z6991,Z3028,Z3028⟩⟩,⟨⟨Z548,Z4139,Z548,Z548⟩,⟨(R u32 Z1576 32),Z5254,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z6040,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3210 u118 118),Z7343,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4483,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5429,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2473 112),Z6272,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3436,(R Z7782 u118 118),Z3436,Z3436⟩⟩,⟨⟨Z1180,Z4796,Z1180,Z1180⟩,⟨(R u101 Z1954 101),Z5649,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2754,Z6580,Z2754,Z2754⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨(R u96 Z1236 96),Z4903,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z5702,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6670,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R Z349 u67 67),Z3873,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1446 96),Z5117,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2205,Z5857,Z2205,Z2205⟩,⟨Z3074,Z7058,Z3074,Z3074⟩⟩,⟨⟨(R u13 Z622 13),Z4223,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1642 32),Z5302,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z6130,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7596,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z967,Z4583,Z967,Z967⟩,⟨Z1843,Z5524,Z1843,Z1843⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩⟩,⟨⟨⟨Z187,Z3762,Z187,Z187⟩,⟨Z1293,Z4973,Z1293,Z1293⟩,⟨Z2083,Z5728,Z2083,Z2083⟩,⟨Z2962,Z6811,Z2962,Z2962⟩⟩,⟨⟨Z392,Z3991,Z392,Z392⟩,⟨(R Z1514 u85 85),Z5152,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2231,Z5958,Z2231,Z2231⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7140 u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z721 u77 77),Z4303,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1658 96),Z5352,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z6182 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3335,Z7704,Z3335,Z3335⟩⟩,⟨⟨(R u82 Z1017 82),Z4675,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1864,Z5550,Z1864,Z1864⟩,⟨Z2645,Z6530,Z2645,Z2645⟩,Z3557⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3816,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1375,Z5053,Z1375,Z1375⟩,⟨(R Z2131 u97 97),Z5760,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2996,Z6892,Z2996,Z2996⟩⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,⟨(R u96 Z1547 96),Z5218,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),(R Z6012 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3175,(R (R Z7252 u74 74) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z772 u77 77),Z4391,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1757,Z5405,Z1757,Z1757⟩,⟨(R u112 Z2435 112),(R Z6226 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,Z7758,Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1105 21),Z4751,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 (R Z1920 u97 97) 101),Z5581,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2673,Z6560,Z2673,Z2673⟩,Z3632⟩⟩,⟨⟨⟨Z298,Z3852,Z298,Z298⟩,⟨Z1408,Z5075,Z1408,Z1408⟩,⟨Z2167,Z5816,Z2167,Z2167⟩,⟨Z3035,Z6998,Z3035,Z3035⟩⟩,⟨⟨Z557,Z4155,Z557,Z557⟩,⟨(R u32 Z1580 32),Z5265,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u13 Z2314 13),Z6062,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u55 Z3226 55),(R Z7357 u118 118),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u82 Z923 82),Z4503,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1799,Z5456,Z1799,Z1799⟩,⟨(R u112 Z2477 112),Z6284,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3445,(R Z7790 u118 118),Z3445,Z3445⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4814,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z1976 u118 118),Z5660,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6592,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨Z161,Z3721,Z161,Z161⟩,⟨(R u96 Z1244 96),Z4913,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z5707,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),(R Z6684 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z354,Z3877,Z354,Z354⟩,⟨(R u96 Z1456 96),Z5127,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2211,Z5862,Z2211,Z2211⟩,⟨Z3080,Z7100,Z3080,Z3080⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4239,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1646 96),Z5306,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z6144,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4607,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1847,Z5531,Z1847,Z1847⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6496,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3514⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3769,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1306 u81 81),Z4996,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5739,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2982,Z6842,Z2982,Z2982⟩⟩,⟨⟨Z404,Z4011,Z404,Z404⟩,⟨(R (R Z1518 u77 77) u85 85),Z5183,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨Z3141,Z7152,Z3141,Z3141⟩⟩,⟨⟨(R u13 Z736 13),Z4335,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1712,Z5362,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R Z6194 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,Z7735,Z3351,Z3351⟩⟩,⟨⟨(R u82 Z1028 82),Z4691,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1870,Z5562,Z1870,Z1870⟩,⟨(R (R Z2649 u50 50) u51 51),Z6535,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3564⟩⟩,⟨⟨⟨Z283,Z3821,Z283,Z283⟩,⟨Z1383,Z5060,Z1383,Z1383⟩,⟨Z2136,Z5776,Z2136,Z2136⟩,⟨Z3005,Z6922,Z3005,Z3005⟩⟩,⟨⟨Z531,Z4103,Z531,Z531⟩,⟨(R u96 Z1557 96),Z5225,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),Z6024,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,(R Z7259 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z777,Z4407,Z777,Z777⟩,⟨(R Z1761 u97 97),Z5414,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2457 48),Z6244,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,Z7766,Z3412,Z3412⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4760,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1936,Z5586,Z1936,Z1936⟩,⟨Z2677,Z6566,Z2677,Z2677⟩,Z3644⟩⟩,⟨⟨⟨Z309,Z3858,Z309,Z309⟩,⟨Z1412,Z5095,Z1412,Z1412⟩,⟨Z2179,Z5830,Z2179,Z2179⟩,⟨Z3042,Z7003,Z3042,Z3042⟩⟩,⟨⟨(R Z563 u67 67),Z4171,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1601 96),Z5272,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u101 Z2329 101),Z6080,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3250,Z7363,Z3250,Z3250⟩⟩,⟨⟨(R u82 Z929 82),Z4519,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5463,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),Z6410,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,Z7820,Z3452,Z3452⟩⟩,⟨⟨Z1201,Z4818,Z1201,Z1201⟩,⟨(R u101 Z2004 101),Z5669,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u55 Z2807 55),Z6630,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36564 ok36564)
