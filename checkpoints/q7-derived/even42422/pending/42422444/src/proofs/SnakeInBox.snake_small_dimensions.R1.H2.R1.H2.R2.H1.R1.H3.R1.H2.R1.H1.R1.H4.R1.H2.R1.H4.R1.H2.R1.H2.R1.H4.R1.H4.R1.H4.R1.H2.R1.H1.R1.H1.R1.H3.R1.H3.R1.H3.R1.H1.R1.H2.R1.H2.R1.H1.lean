import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s34933 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3514795) (lf 9224416950041839468558) (lf 1138821)) (node (lf 11879686289) (lf 8043537106642709839900) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556239) (lf 8043735278220454035508) (lf 61028197556239) (lf 61028197556239)) (node (lf 136355079848104) (lf 137449758998578) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 113811198697611) (lf 981891933633462330) (lf 1098968476816801818) (lf 113811198697611)) (node (lf 1531963) (lf 7600833264370896437278) (lf 1531963) (lf 1531963)) (node (lf 64327135158341) (lf 9372080998813587701818) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 78067070517256) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 8043618164838932889616) (lf 9076689887159191650340) (lf 1253401)) (node (lf 516153) (lf 7822320299542938452008) (lf 516153) (lf 516153)) (node (lf 8120901657) (lf 81366075211784) (lf 8120901657) (lf 8120901657)) (node (lf 140204578857179) (lf 1098989367538040840) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 98967322140804) (lf 9297969744653746339864) (lf 8781596043866528170054) (lf 98967322140804)) (node (lf 57729259970569) (lf 9298122878036193493036) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376087583) (lf 882794047583322132) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 666610811921399822) (lf 3522833) (lf 3522833)))) (node (node (node (lf 581647) (lf 3375485) (lf 7231862348601457147924) (lf 581647)) (node (lf 64324987412501) (lf 6862999529118679597084) (lf 64324987412501) (lf 64324987412501)) (node (lf 131406606491847) (lf 8043618185729653817398) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 945864778902454305) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907429036952849072140) (lf 1144046259834699888) (lf 1071964470836232218) (lf 82209907429036952849072140)) (node (lf 137451705696443) (lf 7379535385880762466334) (lf 137451705696443) (lf 137451705696443)) (node (lf 134704738771141) (lf 9371927886321861476428) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672243) (lf 891794094777597960) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1286173) (lf 5829873772398985314328) (lf 1098986069003108402) (lf 1286173)) (node (lf 1548449) (lf 9371909852132142661672) (lf 1548449) (lf 1548449)) (node (lf 52232909905947) (lf 130852689133576) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980599029) (lf 7453124193896525578252) (lf 16980599029) (lf 16980599029))) (node (node (lf 12416524453) (lf 9297996766251510611992) (lf 9003056054142271029322) (lf 12416524453)) (node (lf 1044953874766045382) (lf 9371783754641110941742) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 17114587295) (lf 1125988427461771284) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 909805195020681230) (lf 3473695) (lf 3473695)))) (node (node (node (lf 24740957921293) (lf 981891930814890000) (lf 7748515297854340235284) (lf 24740957921293)) (node (lf 1098981675319459988) (lf 7600896313666168111132) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5436448785) (lf 9371900852629469298742) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132323209296) (lf 1157559258209747018) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321931657363) (lf 9371648630159615164432) (lf 1126010965704917018) (lf 86321931657363)) (node (lf 12685107357) (lf 8855419026968287068190) (lf 12685107357) (lf 12685107357)) (node (lf 65427317907527) (lf 9372026969911710318676) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440393833) (lf 134148203429896) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8117414157133615890572) (lf 7379409281792660979736) (lf 1044950569250865202) (lf 8117414157133615890572)) (node (lf 5100863557) (lf 9297969755648862617644) (lf 5100863557) (lf 5100863557)) (node (lf 138003676356811) (lf 88520081686540) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 1098955282677186572) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11879686309) (lf 9298113859841822457880) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 9298140893534214635566) (lf 1679437) (lf 1679437)) (node (lf 1827025) (lf 115459526115354) (lf 1827025) (lf 1827025)) (node (lf 3522875) (lf 909805195020877838) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7526974222789667537028) (lf 900827139132686376) (lf 9076707892761608142868) (lf 7526974222789667537028)) (node (lf 3825639465) (lf 8043735265026314502172) (lf 3825639465) (lf 3825639465)) (node (lf 5772050515) (lf 9298086856935755857978) (lf 5772050515) (lf 5772050515)) (node (lf 2007157) (lf 1157562559160598638) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309060) (lf 9150359758868735950864) (lf 909817289648783396) (lf 7822230220957885309060)) (node (lf 8523341879) (lf 9150368779262130241576) (lf 8523341879) (lf 8523341879)) (node (lf 16577650899) (lf 10805583880) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302812229816) (lf 130849266089992) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270353) (lf 7822194189957278826520) (lf 7748542345840383574084) (lf 270353)) (node (lf 47284235075655) (lf 7896107278036934131756) (lf 47284235075655) (lf 47284235075655)) (node (lf 8389369933) (lf 1157532865903755278) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 7453376395475658784780) (lf 1056881) (lf 1056881))) (node (node (lf 16040452239) (lf 7526983236581629083676) (lf 16040452239) (lf 16040452239)) (node (lf 13758980237) (lf 9150422829054728552500) (lf 13758980237) (lf 13758980237)) (node (lf 66528037642313) (lf 945846087204503585) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457359) (lf 8560181040999756775438) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3441009) (lf 738671705165348884) (lf 1597579)) (node (lf 16174686353) (lf 7379472334386467536924) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 8043744285419708792884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980517037) (lf 1157533969039278148) (lf 16980517037) (lf 16980517037))) (node (node (lf 927837190414786698) (lf 1080973874818842696) (lf 108856349179930) (lf 927837190414786698)) (node (lf 4228341811) (lf 7822203200455068467230) (lf 4228341811) (lf 4228341811)) (node (lf 102762974726248130400632900) (lf 7896161336625625464904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004367540) (lf 891790796242665480) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10330573028833030774792) (lf 7822320286348798918672) (lf 9076707901557701165092) (lf 10330573028833030774792)) (node (lf 466993) (lf 7600977385056530694184) (lf 466993) (lf 466993)) (node (lf 14564384921) (lf 10804740104) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034555501002938) (lf 1071972167417741320) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1425576) (lf 7527091320773662916632) (lf 8781695123058330501190) (lf 1425576)) (node (lf 99135754527527676485861384) (lf 9371927868729675431980) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523604047) (lf 909815645347594260) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 7305577264003856629774) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2751668233) (lf 3473789) (lf 9002749779680795328532) (lf 2751668233)) (node (lf 93091568025198314593337380) (lf 7896017197248293535772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191291231262545068174) (lf 7896107283534492270646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 1157552660871446598) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936845490254913678) (lf 5829855753602429288464) (lf 909835981346619418) (lf 936845490254913678)) (node (lf 4094124085) (lf 7896044219945569435678) (lf 4094124085) (lf 4094124085)) (node (lf 121510330671253) (lf 9298140911126400680014) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672183) (lf 1071938082556772360) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025421) (lf 6862891440528599253016) (lf 945864778902454322) (lf 33537051025421)) (node (lf 2105529) (lf 6641611587432091074604) (lf 2105529) (lf 2105529)) (node (lf 67626072694859) (lf 135250735710216) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598973) (lf 7305577262904345001996) (lf 16980598973) (lf 16980598973))) (node (node (lf 128105521160357) (lf 7896107267041817853976) (lf 9224416987425234813010) (lf 128105521160357)) (node (lf 5235114059) (lf 9371846805035894243374) (lf 5235114059) (lf 5235114059)) (node (lf 1056863) (lf 90168610816026) (lf 1056863) (lf 1056863)) (node (lf 3506473) (lf 1107963581577773070) (lf 3506473) (lf 3506473)))) (node (node (node (lf 95117487743115) (lf 918841536836894748) (lf 9224254823753788719124) (lf 95117487743115)) (node (lf 1396180759832100919) (lf 9150422815860589019164) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027448525) (lf 9371927874227233570870) (lf 14027448525) (lf 14027448525)) (node (lf 16175194345) (lf 1157555960211685458) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516339658901) (lf 8043492064049366286352) (lf 1108000964973576218) (lf 99516339658901)) (node (lf 16980091061) (lf 9372026940224896368670) (lf 16980091061) (lf 16980091061)) (node (lf 12618104422856315822150) (lf 9372026971011221946454) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445950943288) (lf 882795691481792520) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52231030431771) (lf 6346436649659320827928) (lf 1126015363751493682) (lf 52231030431771)) (node (lf 117111478853765) (lf 7822239236948668891180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1126021967399051474) (lf 1098966829160628236) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889951) (lf 882782497342373900) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 11611185293) (lf 9371909843336049639448) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493458500) (lf 9372080992216517935150) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1810641) (lf 141302814277658) (lf 1810641) (lf 1810641)) (node (lf 3473729) (lf 1098956382189010958) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171471) (lf 900827139401121836) (lf 9002956945263654748180) (lf 1171471)) (node (lf 8120639529) (lf 8855419025868775440412) (lf 8120639529) (lf 8120639529)) (node (lf 133605092925651) (lf 9298113878533520130106) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329169461) (lf 1157562559563251828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224793) (lf 9150368766067990708240) (lf 1098968476816916516) (lf 12282224793)) (node (lf 12819325111) (lf 7896017203845363302440) (lf 12819325111) (lf 12819325111)) (node (lf 16577650887) (lf 141302814277665) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979483) (lf 891820483057057800) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319057) (lf 7379481339386699038744) (lf 9224281871739832057924) (lf 1319057)) (node (lf 117661167575234) (lf 9371846803936382615596) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832853197) (lf 1157540562485264398) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 9076689873965052117004) (lf 2105585) (lf 2105585))) (node (node (lf 3288719377) (lf 8043492070646436053020) (lf 3288719377) (lf 3288719377)) (node (lf 14832738501) (lf 7896107282434980642868) (lf 14832738501) (lf 14832738501)) (node (lf 65978214719560) (lf 1157559255659610148) (lf 65978214719560) (lf 65978214719560)) (node (lf 3473749) (lf 9224263827654508593166) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 11074117765) (lf 3539313) (lf 909808493555564564) (lf 11074117765)) (node (lf 3892740147) (lf 8043555121041219354652) (lf 3892740147) (lf 3892740147)) (node (lf 114912858300559) (lf 9371927873127721943092) (lf 114912858300559) (lf 114912858300559)) (node (lf 16913399980) (lf 1157552660737228868) (lf 16913399980) (lf 16913399980))) (node (node (lf 9346855575561) (lf 981896882039767116) (lf 130849266090010) (lf 9346855575561)) (node (lf 3959840795) (lf 9297942726354516951070) (lf 3959840795) (lf 3959840795)) (node (lf 119311307530437) (lf 9372026963314640552008) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 1071934784021839880) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 972878685320454292) (lf 9150512881256066826256) (lf 9224317882944665042980) (lf 972878685320454292)) (node (lf 96718788214909369626001440) (lf 9371864816135868874792) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711885001) (lf 107762944606216) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 1108013059601661960) (lf 2072701) (lf 2072701))) (node (node (lf 57727649128485) (lf 8043600154838469885976) (lf 9224471024023693590598) (lf 57727649128485)) (node (lf 128107132035271) (lf 9372080991117006307372) (lf 128107132035271) (lf 128107132035271)) (node (lf 14967070927) (lf 945837294265974804) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 8781316789903305113614) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 945837291111596052) (lf 40133852274697)) (node (lf 134702591025317) (lf 6863008536317934354460) (lf 134702591025317) (lf 134702591025317)) (node (lf 8781650092016033906830) (lf 7600977392753112088630) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654084813006) (lf 1157560357452955718) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 1728659) (lf 7600743184681767469072) (lf 1098987168514752538) (lf 1728659)) (node (lf 4094074925) (lf 9297996769550045495326) (lf 4094074925) (lf 4094074925)) (node (lf 8117540287063797563540) (lf 9372026966613175435342) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805995245751) (lf 90162369609736) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663781805736280084) (lf 7822122132363240767512) (lf 1107994367903711282) (lf 85837127663781805736280084)) (node (lf 9445588753034933305504) (lf 7379508371979579588652) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 104575551798932480008470554) (lf 725157614727577612) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664395965) (lf 9002677717688710758412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 475180) (lf 7600977376260437671960) (lf 9224471046013926146158) (lf 475180)) (node (lf 113813212455051) (lf 9298086850338686091310) (lf 113813212455051) (lf 113813212455051)) (node (lf 761889) (lf 141300398063642) (lf 761889) (lf 761889)) (node (lf 3506477) (lf 7305649321597894688782) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112711552835723) (lf 878304192522305566) (lf 8781541973183208931348) (lf 112711552835723)) (node (lf 16577454263) (lf 9371846795140289593372) (lf 16577454263) (lf 16577454263)) (node (lf 14027432137) (lf 7896107285733515526202) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464106941382832) (lf 1126015366369067090) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117110136316053) (lf 9371657637358869921808) (lf 1126027458379579418) (lf 117110136316053)) (node (lf 9298010295745849426076) (lf 6715389554328785485864) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804250415303) (lf 9298239996915272777818) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 1044925280483049480) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12819095695) (lf 7527028270378879615000) (lf 1126035154961088562) (lf 12819095695)) (node (lf 918844288368394372) (lf 7379535393577343860780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1810525) (lf 1157506477624295438) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 1044912086343630860) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7449485359) (lf 9372062965723380514840) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 7600878312461798129716) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105561) (lf 135250735710234) (lf 2105561) (lf 2105561)) (node (lf 3424585) (lf 7453367389375915655182) (lf 3424585) (lf 3424585)))) (node (node (node (lf 43433863553039) (lf 900827139937992756) (lf 9224416953340374351892) (lf 43433863553039)) (node (lf 12416639129) (lf 9372026939125384740892) (lf 12416639129) (lf 12416639129)) (node (lf 133605361344659) (lf 8855419042361449857082) (lf 133605361344659) (lf 133605361344659)) (node (lf 68177573347380) (lf 76967558873096) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 14429708435) (lf 7822230214356251344912) (lf 7748515306650433257508) (lf 14429708435)) (node (lf 12819292335) (lf 7379517376979811090472) (lf 12819292335) (lf 12819292335)) (node (lf 5973401673) (lf 137449759055994) (lf 5973401673) (lf 5973401673)) (node (lf 69277555056698) (lf 1107993268392067080) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 3489988645) (lf 9297942723055982067736) (lf 9224317900536851087428) (lf 3489988645)) (node (lf 48933166964805) (lf 9371864818334892130348) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980353237) (lf 1098966829294845966) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 9002920912068589207564) (lf 3514795) (lf 3514795))) (node (node (lf 3288670225) (lf 9371657643955939688476) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 7822338320538517733428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 540493534982635560) (lf 141300800766002) (lf 540493534982635560) (lf 540493534982635560)) (node (lf 3424599) (lf 9076707889463073259534) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 13221798021) (lf 3449251) (lf 1098959680723697684) (lf 13221798021)) (node (lf 33538661834789) (lf 7379481341585722294300) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717255) (lf 7379535399074901999670) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 1157559257807093828) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 981901280086278228) (lf 891820483057057818) (lf 44531361898505)) (node (lf 94905178124558541550665754) (lf 8043591150937750011934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330785941) (lf 8043735291414593568844) (lf 121510330785941) (lf 121510330785941)) (node (lf 69277286588502) (lf 81365605449736) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 50031738740763) (lf 9371927853336512643088) (lf 909834881834975282) (lf 50031738740763)) (node (lf 1564833) (lf 7896161319033439420456) (lf 1564833) (lf 1564833)) (node (lf 1794139) (lf 111061479538696) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619388) (lf 1126030756914511880) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10920724719606218129416) (lf 7527109335172172431384) (lf 9002956974950468698186) (lf 10920724719606218129416)) (node (lf 8560262142083443769540) (lf 9297969756748374245422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114587351) (lf 1098959680723755028) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 738668406630465550) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624254603) (lf 3506559) (lf 1107966880112853012) (lf 13624254603)) (node (lf 846777897163456660) (lf 8043600157037493141532) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7583965263) (lf 9371864823832450269238) (lf 7583965263) (lf 7583965263)) (node (lf 139654017433774) (lf 1157540566511796298) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 46732801155093) (lf 6862891436130552741904) (lf 1044946171204288538) (lf 46732801155093)) (node (lf 8389107757) (lf 8043708244528061857822) (lf 8389107757) (lf 8389107757)) (node (lf 9003002018649834291348) (lf 9298122900026426048596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1117028513516011702) (lf 111055640674312) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 121508719730837) (lf 9371648634557661675544) (lf 1071967769371164722) (lf 121508719730837)) (node (lf 1728707) (lf 7896017206044386557996) (lf 1728707) (lf 1728707)) (node (lf 138003542139091) (lf 88520081489932) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 891789696731136012) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3020201997) (lf 9298086838244058185752) (lf 3020201997) (lf 3020201997)) (node (lf 8043708269824413548682) (lf 9298113871936450363438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 663585) (lf 111061479538714) (lf 663585) (lf 663585)) (node (lf 3424565) (lf 9076536752677232869390) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112710479093893) (lf 954870333990141982) (lf 7748542319452104507412) (lf 112710479093893)) (node (lf 3825655861) (lf 9371864809538799108124) (lf 3825655861) (lf 3825655861)) (node (lf 14027399313) (lf 8043699252721969889338) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 1157560359734657128) (lf 16846348531) (lf 16846348531))) (node (node (lf 7822122132367603810436) (lf 7379472327789397770256) (lf 1126034055449444378) (lf 7822122132367603810436)) (node (lf 4228341791) (lf 9371720700947792756776) (lf 4228341791) (lf 4228341791)) (node (lf 135804653068499) (lf 9372081016405773746266) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238745) (lf 108856349179912) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1318945) (lf 6641602569237720039448) (lf 8781541999571487998020) (lf 1318945)) (node (lf 47834058006599) (lf 8855274919476792344620) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241869853) (lf 738678859104550926) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 1125976880844259340) (lf 2105473) (lf 2105473))) (node (node (lf 11879702671) (lf 6420178592157042720796) (lf 11879702671) (lf 11879702671)) (node (lf 13758980293) (lf 7379535397975390371892) (lf 13758980293) (lf 13758980293)) (node (lf 9445732885817342951584) (lf 90163309215777) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457357) (lf 9076680867865308987406) (lf 3457357) (lf 3457357)))) (node (node (node (lf 113810124972175) (lf 918841538581725238) (lf 909817289648668698) (lf 113810124972175)) (node (lf 16711622837) (lf 8043537107742221467678) (lf 16711622837) (lf 16711622837)) (node (lf 8929206032956583854226) (lf 9298239979323086733370) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576181) (lf 1098955282677071880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117658348617874) (lf 9371765723749927010320) (lf 7453376408669798318116) (lf 117658348617874)) (node (lf 17114325167) (lf 9371765736944066543656) (lf 17114325167) (lf 17114325167)) (node (lf 8120901717) (lf 78067540279304) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140443) (lf 1098987168514752520) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 99517145063557) (lf 7527082313574408159256) (lf 8560199086184591867974) (lf 99517145063557)) (node (lf 48933166964745) (lf 8043735273822407524396) (lf 48933166964745) (lf 48933166964745)) (node (lf 1826911) (lf 88520618360852) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 8781596011980690964492) (lf 3408145) (lf 3408145))) (node (node (lf 11879702697) (lf 7379454319987958022172) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534087) (lf 8855364995867386429492) (lf 52232104534087) (lf 52232104534087)) (node (lf 136904835670185) (lf 134151224066098) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408225) (lf 9076743918260092289038) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1204357) (lf 3539297) (lf 9076870019049658892302) (lf 1204357)) (node (lf 16174686381) (lf 6641602571436743295004) (lf 16174686381) (lf 16174686381)) (node (lf 61028197523471) (lf 9150539922645040398388) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117024664621220008) (lf 141304022384690) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113811198828687) (lf 918844288233209928) (lf 1107975676205760538) (lf 113811198828687)) (node (lf 4094124083) (lf 8043555122140730982430) (lf 4094124083) (lf 4094124083)) (node (lf 46734814781461) (lf 8855365006862502707272) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 738668406630367240) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330428900450345582600) (lf 8855274904083629555728) (lf 9224263839749136498724) (lf 10330428900450345582600)) (node (lf 516145) (lf 7896107275837910876200) (lf 516145) (lf 516145)) (node (lf 14564384981) (lf 88520618311688) (lf 14564384981) (lf 14564384981)) (node (lf 140204578660539) (lf 1107996566926999560) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 98967590576260) (lf 9371756720948718764056) (lf 9002956972751445442630) (lf 98967590576260)) (node (lf 99135754527527676485877828) (lf 9371909854331165917228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6376054863) (lf 891794094777704468) (lf 6376054863) (lf 6376054863)) (node (lf 3375385) (lf 6051198666989325418510) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677860873) (lf 3391869) (lf 7305649324896429572116) (lf 1677860873)) (node (lf 33538661720085) (lf 7379508363183486566428) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439662223) (lf 9371783759039157452854) (lf 122609439662223) (lf 122609439662223)) (node (lf 69276749652014) (lf 945864784204152902) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 82209907429036952849072136) (lf 1144050657881211000) (lf 1098986069003108378) (lf 82209907429036952849072136)) (node (lf 16778756283) (lf 7527109338470707314718) (lf 16778756283) (lf 16778756283)) (node (lf 119311307415701) (lf 9372081008709192351820) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775538391) (lf 909808493555515400) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15944730714125) (lf 6198808653873847435288) (lf 1107993268392067122) (lf 15944730714125)) (node (lf 2105533) (lf 9371927866530652176424) (lf 2105533) (lf 2105533)) (node (lf 67626341195851) (lf 141303216979976) (lf 67626341195851) (lf 67626341195851)) (node (lf 139105067245789) (lf 9002650696090946486284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15637749925) (lf 9371783742546483036184) (lf 9224444004624952574026) (lf 15637749925)) (node (lf 1044953874766045380) (lf 7600959373956556062766) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 778333) (lf 1157562553120800788) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 945833992576516110) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42333143965709) (lf 878288799225069596) (lf 8560172037099036901396) (lf 42333143965709)) (node (lf 9002857885867424645268) (lf 7822257242551085383708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965257) (lf 8043744286519220420662) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132323012656) (lf 1157562556744679498) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 99516071190675) (lf 6862900443329807499280) (lf 1044950569250865178) (lf 99516071190675)) (node (lf 16980091067) (lf 9150566932148176764958) (lf 16980091067) (lf 16980091067)) (node (lf 103367511432038939215151174) (lf 9372062998708729348180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306077785) (lf 135247849275400) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1302559) (lf 7600770210677578252312) (lf 1071972167417741362) (lf 1302559)) (node (lf 5637734469) (lf 9371756731943835041836) (lf 5637734469) (lf 5637734469)) (node (lf 138003407855819) (lf 882782501436162060) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186097745982) (lf 1107962482066145292) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11879686285) (lf 9371900836136794882072) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921925) (lf 9371927869829187059758) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105567) (lf 115457378631706) (lf 2105567) (lf 2105567)) (node (lf 3375425) (lf 945833992576712718) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7527046286980976582794) (lf 918841537642201128) (lf 9224281845351552991252) (lf 7527046286980976582794)) (node (lf 3825639449) (lf 9298113862040845713436) (lf 3825639449) (lf 3825639449)) (node (lf 6040485971) (lf 9371873833230728282170) (lf 6040485971) (lf 6040485971)) (node (lf 68727597867093) (lf 1108019656671526945) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671562899) (lf 9371720687753653223440) (lf 945846087204618276) (lf 10671562899)) (node (lf 4228243487) (lf 7379508369780556333096) (lf 4228243487) (lf 4228243487)) (node (lf 135804653068487) (lf 88520082333708) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302006923448) (lf 134148203626504) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319071) (lf 7895981166252251250712) (lf 8781560013969997512772) (lf 1319071)) (node (lf 118211393167559) (lf 8043681230626878980140) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241755165) (lf 1157533965415399438) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 7748524300655548481548) (lf 2105599) (lf 2105599))) (node (node (lf 1071961176731410574) (lf 7600770212876601507868) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432133) (lf 9297996781644673400884) (lf 14027432133) (lf 14027432133)) (node (lf 66528037642281) (lf 1157552658589745188) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375445) (lf 8781541969884674048014) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 81367216111636) (lf 1597587)) (node (lf 32439284441139) (lf 7527046286976412385308) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 9298122882434240004148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16174915757) (lf 1157536168062566468) (lf 16174915757) (lf 16174915757))) (node (node (lf 927837191354318991) (lf 1135017070347386952) (lf 111055640870938) (lf 927837191354318991)) (node (lf 4228341787) (lf 8043564129339985739806) (lf 4228341787) (lf 4228341787)) (node (lf 102762089264516544363790356) (lf 9371900862525073948744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513849524) (lf 909805195020582920) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252200188107194376) (lf 8043681215233716191248) (lf 9224281854147646013476) (lf 84628054252200188107194376)) (node (lf 466977) (lf 7822338313941447966760) (lf 466977) (lf 466977)) (node (lf 14564368585) (lf 17247191048) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663316666) (lf 1098993765584617480) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1491112) (lf 7600878297068635340824) (lf 9003056051943247773766) (lf 1491112)) (node (lf 114912455614661) (lf 9150666019036560490540) (lf 114912455614661) (lf 114912455614661)) (node (lf 6375989279) (lf 1157536164841340948) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 7453151216593801478158) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899151881) (lf 3506557) (lf 882786895388885012) (lf 4899151881)) (node (lf 93091568025198314593337364) (lf 8043591149838238384156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781587041621250719886) (lf 8043681236124437119030) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735727) (lf 1157555959406379078) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 936845490254913676) (lf 6420151563962208682000) (lf 945864778902454298) (lf 936845490254913676)) (node (lf 4094124077) (lf 8043618172535514284062) (lf 4094124077) (lf 4094124077)) (node (lf 134705007206549) (lf 9371927887421373104206) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775308983) (lf 1098959680723648520) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069837) (lf 7379400274593406222360) (lf 1044943972181000242) (lf 51129237069837)) (node (lf 1450145) (lf 7600842279266732589100) (lf 1450145) (lf 1450145)) (node (lf 50033349713947) (lf 141303753916424) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067049149) (lf 7453151215494289850380) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1044936280432255140) (lf 8043681219631762702360) (lf 9224444009022999085138) (lf 1044936280432255140)) (node (lf 6040420427) (lf 8043699246124900122670) (lf 6040420427) (lf 6040420427)) (node (lf 761945) (lf 10804936730) (lf 761945) (lf 761945)) (node (lf 3522857) (lf 1125977980355690510) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112709673787531) (lf 927848736091652124) (lf 7453376399873705295892) (lf 112709673787531)) (node (lf 1515703) (lf 9297996768450533867548) (lf 1515703) (lf 1515703)) (node (lf 14027448521) (lf 9372026953419035902006) (lf 14027448521) (lf 14027448521)) (node (lf 16175194321) (lf 1098993765584617505) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525703317) (lf 8855148803294062952464) (lf 1126015363751493658) (lf 117108525703317)) (node (lf 12684992669) (lf 9372062969021915398174) (lf 12684992669) (lf 12684992669)) (node (lf 119311441748167) (lf 9372062999808240975958) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 891802890870751240) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10551960982613844549658) (lf 6641584554839210524696) (lf 1099005860212703282) (lf 10551960982613844549658)) (node (lf 117111747289221) (lf 7896026213243641315372) (lf 117111747289221) (lf 117111747289221)) (node (lf 1126021967399051466) (lf 1157559254048997388) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204578693311) (lf 891789696731332620) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 12684992653) (lf 9298140881439586730008) (lf 12684992653) (lf 12684992653)) (node (lf 100344237589254090412032012) (lf 6863008549512073887796) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2105565) (lf 130852689133594) (lf 2105565) (lf 2105565)) (node (lf 3506497) (lf 1107963581577969678) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2080514063) (lf 918841537910636588) (lf 9076743921558627172372) (lf 2080514063)) (node (lf 8120639513) (lf 9150566931048665137180) (lf 8120639513) (lf 8120639513)) (node (lf 133605361361107) (lf 9371900854828492554298) (lf 133605361361107) (lf 133605361361107)) (node (lf 68177774944340) (lf 1126035157578367094) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 14429708441) (lf 9297942718657935556624) (lf 1107975676205875236) (lf 14429708441)) (node (lf 12819325103) (lf 8043591156435308150824) (lf 12819325103) (lf 12819325103)) (node (lf 9076798002144061571270) (lf 141303216980001) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979451) (lf 1044942872669356040) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1351717) (lf 7600842268271616311320) (lf 8560235113882099269700) (lf 1351717)) (node (lf 117661570228418) (lf 7822338316140471222316) (lf 117661570228418) (lf 117661570228418)) (node (lf 16980353243) (lf 1044923633766301710) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 9224263826554996965388) (lf 3416479) (lf 3416479))) (node (node (lf 7583703087) (lf 8855148809891132719132) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 8043681235024925491252) (lf 121509793800333) (lf 121509793800333)) (node (lf 65978214719528) (lf 1107975676205760545) (lf 65978214719528) (lf 65978214719528)) (node (lf 3490133) (lf 7748542316153569624078) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 13221601413) (lf 3375481) (lf 945837291111399444) (lf 13221601413)) (node (lf 3892756531) (lf 9297933718055750565916) (lf 3892756531) (lf 3892756531)) (node (lf 131405666967751) (lf 9372026952319524274228) (lf 131405666967751) (lf 131405666967751)) (node (lf 16107798700) (lf 1157555959272161348) (lf 16107798700) (lf 16107798700))) (node (node (lf 26939175854093) (lf 1135019269370642508) (lf 134148203626522) (lf 26939175854093)) (node (lf 8254873651) (lf 6862999530218191224862) (lf 8254873651) (lf 8254873651)) (node (lf 134704738771155) (lf 9372062992111659581512) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511223) (lf 1098956382188716040) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673631771) (lf 9371873810140984098832) (lf 9224443983734231646244) (lf 32437673631771)) (node (lf 1564861) (lf 8855364989270316662824) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 141300398063624) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084797) (lf 1126027458379579400) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727112224777) (lf 9297978751853001097240) (lf 9224480031222948347974) (lf 57727112224777)) (node (lf 128107668906183) (lf 7379508373079091216430) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114587355) (lf 1157540562887917588) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 9002677718788222386190) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 1044916484390141972) (lf 40134926016521)) (node (lf 103915996881045) (lf 7379517370382741323804) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 7822338321638029361206) (lf 1712209) (lf 1712209)) (node (lf 139654084812974) (lf 1126008767151816774) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 1220629) (lf 7895891089861657165840) (lf 1107994367903711258) (lf 1220629)) (node (lf 4094074909) (lf 9371783745845017919518) (lf 4094074909) (lf 4094074909)) (node (lf 9003002018649834406036) (lf 9372062995410194464846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310192311) (lf 3355656200) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280076) (lf 7895909108658213191704) (lf 1126008766681628722) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 104576584825608357357961242) (lf 1157503178955145228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980353213) (lf 9224038646573628030988) (lf 16980353213) (lf 16980353213))) (node (node (lf 475182) (lf 7822338305145354944536) (lf 475182) (lf 475182)) (node (lf 120410282221707) (lf 9371873826633658515502) (lf 120410282221707) (lf 120410282221707)) (node (lf 729169) (lf 108862456250394) (lf 729169) (lf 729169)) (node (lf 3359023) (lf 7453223274187839537166) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112709673787525) (lf 900827138461597726) (lf 9002902902068126203924) (lf 112709673787525)) (node (lf 16577454263) (lf 7822338307344378200092) (lf 16577454263) (lf 16577454263)) (node (lf 16174948557) (lf 8043681238323460374586) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 1157562557281550418) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 7379454313390888255504) (lf 1099009158747635738) (lf 117110136348821)) (node (lf 1564735) (lf 7527046293573482151976) (lf 1564735) (lf 1564735)) (node (lf 14564384967) (lf 9372026973210245202010) (lf 14564384967) (lf 14564384967)) (node (lf 136905775554777) (lf 1098968476816801800) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14966579343) (lf 7822176175558769311768) (lf 7453376426261984362564) (lf 14966579343)) (node (lf 954873085387358340) (lf 7527109346167288709164) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6241869909) (lf 88520215707662) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 1071933684510507020) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7449600047) (lf 9372080980121890029592) (lf 7449600047) (lf 7449600047)) (node (lf 14027432139) (lf 7822239241346715402292) (lf 14027432139) (lf 14027432139)) (node (lf 1777825) (lf 141303753916442) (lf 1777825) (lf 1777825)) (node (lf 3490121) (lf 7748515294555805351950) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43433863667727) (lf 918841538447507508) (lf 90163309215770) (lf 43433863667727)) (node (lf 16711622839) (lf 9372062967922403770396) (lf 16711622839) (lf 16711622839)) (node (lf 8929206034056162730178) (lf 9150566947541339553850) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028083) (lf 76969169485832) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905043) (lf 8043591143241168617488) (lf 8781532974780047196196) (lf 14429905043)) (node (lf 12819292319) (lf 7527091329569755938856) (lf 12819292319) (lf 12819292319)) (node (lf 8120901719) (lf 88520081375240) (lf 8120901719) (lf 8120901719)) (node (lf 68177976049722) (lf 1126007667169984520) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3490021413) (lf 6715425574329711493144) (lf 9224471022924181962820) (lf 3490021413)) (node (lf 57729259987013) (lf 8043708252224643252268) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980353229) (lf 1157559254183215118) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 9076707888363561631756) (lf 3547567) (lf 3547567))) (node (node (lf 7583703081) (lf 6346436651858344083484) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 7896125296833490157620) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 115459526115378) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359067) (lf 9224281842053018107918) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 882795696851353733) (lf 3473785) (lf 1107966880112656404) (lf 882795696851353733)) (node (lf 64325524299827) (lf 8043564128240474112028) (lf 64325524299827) (lf 64325524299827)) (node (lf 113813078204559) (lf 7527109351664846848054) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 1107993268392067105) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175837705) (lf 1135023667417153620) (lf 909834881834975258) (lf 26939175837705)) (node (lf 12752224443) (lf 6863008537417445982238) (lf 12752224443) (lf 12752224443)) (node (lf 134704470319301) (lf 9371900864724097204300) (lf 134704470319301) (lf 134704470319301)) (node (lf 69277286588470) (lf 738671705165299720) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 31887850700827) (lf 9372026932528314974224) (lf 945863679390810162) (lf 31887850700827)) (node (lf 2105535) (lf 8043735271623384268840) (lf 2105535) (lf 2105535)) (node (lf 51133398278219) (lf 141300800765960) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 1108019656671526920) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10920940896786848227336) (lf 7822257240352062128152) (lf 9076743951245441122378) (lf 10920940896786848227336)) (node (lf 972891882211819716) (lf 9150404811357684154414) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 14967038111) (lf 1157559254585868308) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 78068681228302) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624270987) (lf 3539327) (lf 1125981278890770452) (lf 13624270987)) (node (lf 1098981675520925860) (lf 9371765730346996776988) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436465169) (lf 8855364996966898057270) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 1044946175029739594) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 7379400270195359711248) (lf 1071967769371164698) (lf 46732801187861)) (node (lf 8389107741) (lf 8043735266125826129950) (lf 8389107741) (lf 8389107741)) (node (lf 1761367) (lf 9371909876321398472788) (lf 1761367) (lf 1761367)) (node (lf 1144050661371592886) (lf 115454224056328) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 990879889489035404) (lf 6420178589958019465240) (lf 1098989367538040882) (lf 990879889489035404)) (node (lf 1613893) (lf 8043591158634331406380) (lf 1613893) (lf 1613893)) (node (lf 138003542139083) (lf 141296639623180) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243728991) (lf 909804095509053452) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 4094009357) (lf 9371873814539030609944) (lf 4094009357) (lf 4094009357)) (node (lf 927853687049044106) (lf 9371900848231422787630) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 106390194915959185433296928) (lf 111059332055066) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359031) (lf 9224110705267177717774) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552835717) (lf 981891931754414110) (lf 8560199058696801173524) (lf 112711552835717)) (node (lf 3825655849) (lf 8043708243428550230044) (lf 3825655849) (lf 3825655849)) (node (lf 16174948497) (lf 9371864826031473524794) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 1157562558757945448) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309074) (lf 7895981161854204739600) (lf 1126035154961088538) (lf 7822230220957885309074)) (node (lf 8523341883) (lf 7379481348182792060968) (lf 8523341883) (lf 8523341883)) (node (lf 14967038163) (lf 9372063014101892137072) (lf 14967038163) (lf 14967038163)) (node (lf 136905641107641) (lf 111055640870920) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270367) (lf 6715389545532692463640) (lf 9002902928456405270596) (lf 270367)) (node (lf 5302198343) (lf 9297996777246626889772) (lf 5302198343) (lf 5302198343)) (node (lf 6241820749) (lf 738668412871671822) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 7305793435686459179020) (lf 1056895) (lf 1056895))) (node (node (lf 16040468655) (lf 6641539521041959993372) (lf 16040468655) (lf 16040468655)) (node (lf 112713566560397) (lf 7822257255745224917044) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990851) (lf 90170758414372) (lf 1990851) (lf 1990851)) (node (lf 3490125) (lf 9224254820455253835790) (lf 3490125) (lf 3490125)))) (node (node (node (lf 113811198713999) (lf 1144021519950659638) (lf 945846087204503578) (lf 113811198713999)) (node (lf 12416524441) (lf 6420241643651337650206) (lf 12416524441) (lf 12416524441)) (node (lf 8929206034056095482002) (lf 9372026955618059157562) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134706483601589) (lf 1107962482066030600) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117659959230610) (lf 7379535378184181071888) (lf 7748524313849688014884) (lf 117659959230610)) (node (lf 17114325151) (lf 7379535391378320605224) (lf 17114325151) (lf 17114325151)) (node (lf 5973385241) (lf 88520215609352) (lf 5973385241) (lf 5973385241)) (node (lf 139105067229403) (lf 1126008766681628680) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 99517413499013) (lf 7822230218754297856024) (lf 8781560015069509140550) (lf 99517413499013)) (node (lf 57729259986953) (lf 9298113870836938735660) (lf 57729259986953) (lf 57729259986953)) (node (lf 6376087639) (lf 81372517711892) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 9002956940865608237068) (lf 3440913) (lf 3440913))) (node (node (lf 11879702673) (lf 7527028272577902870556) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556295) (lf 9298086853637220974644) (lf 61028197556295) (lf 61028197556295)) (node (lf 136355549880520) (lf 141303619682354) (lf 136355549880520) (lf 136355549880520)) (node (lf 3440993) (lf 9224317870850037137422) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1597573) (lf 3375473) (lf 9224470993237368012814) (lf 1597573)) (node (lf 11879653521) (lf 6715389547731715719196) (lf 11879653521) (lf 11879653521)) (node (lf 61029271330831) (lf 9298113875234985246772) (lf 61029271330831) (lf 61029271330831)) (node (lf 1117024664621220008) (lf 891820483057057825) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 783713206245908618) (lf 927851487487967304) (lf 1125990074983677978) (lf 783713206245908618)) (node (lf 8254890043) (lf 6862972508620426952734) (lf 8254890043) (lf 8254890043)) (node (lf 64327135158293) (lf 9150512912042392404040) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863572) (lf 78068681129992) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10330573015638421438472) (lf 9297996761853464100880) (lf 7748542328248197529636) (lf 10330573015638421438472)) (node (lf 499769) (lf 8043681228427855724584) (lf 499769) (lf 499769)) (node (lf 14564384969) (lf 81372517662728) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513306) (lf 1126010965704917000) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12282355881) (lf 6863008534118911098904) (lf 9076743949046417866822) (lf 12282355881)) (node (lf 99135164195684672269221896) (lf 8855419034664868462636) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523604055) (lf 891801246838079508) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 666610813532012558) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2751602697) (lf 3416479) (lf 7453223277486374420500) (lf 2751602697)) (node (lf 64324987297813) (lf 7527082315773431414812) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532684431) (lf 7527172402059630149686) (lf 131405532684431) (lf 131405532684431)) (node (lf 61580100878382) (lf 1157540566243360838) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 82209907429036952849055752) (lf 1144052856904466556) (lf 1107993268392067098) (lf 82209907429036952849055752)) (node (lf 16778772667) (lf 7600896314765679738910) (lf 16778772667) (lf 16778772667)) (node (lf 134704738771093) (lf 8855401038958056620110) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775538359) (lf 945837291111350280) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 33537051025429) (lf 6346382606463792283672) (lf 1126007667169984562) (lf 33537051025429)) (node (lf 1515697) (lf 9372026945722454507560) (lf 1515697) (lf 1515697)) (node (lf 52232909840411) (lf 134151224066056) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245757) (lf 9224011624975863758860) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15637815465) (lf 7527172385566955733016) (lf 9224471026222716846154) (lf 15637815465)) (node (lf 1663051) (lf 8855337970971087274030) (lf 1663051) (lf 1663051)) (node (lf 778329) (lf 90162369667098) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 1044913185855062030) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217707533) (lf 878304192388087836) (lf 8781532965983954173972) (lf 42334217707533)) (node (lf 1499191) (lf 8043618171436002656284) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 9371909859828724056118) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991730552880) (lf 1044950569250865185) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99516339626131) (lf 7379409277394614468624) (lf 1071972167417741338) (lf 99516339626131)) (node (lf 12685058221) (lf 9298140884738121613342) (lf 12685058221) (lf 12685058221)) (node (lf 12617996333166656897094) (lf 9372081013107238862932) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 66528306077753) (lf 137447140966408) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 34636696870927) (lf 7822131139562495524888) (lf 1098993765584617522) (lf 34636696870927)) (node (lf 5637767237) (lf 7379517379178834346028) (lf 5637767237) (lf 5637767237)) (node (lf 9224371956933029675210) (lf 1157552656979132428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711701987074490430) (lf 1125976880844062732) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 103915460010125) (lf 8043744270026546003992) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688581) (lf 9150666020136072118318) (lf 51132458688581) (lf 51132458688581)) (node (lf 1826977) (lf 141301337702426) (lf 1826977) (lf 1826977)) (node (lf 3408193) (lf 1044913185855258638) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7527046286980775231620) (lf 954870334661230632) (lf 8560235087493820203028) (lf 7527046286980775231620)) (node (lf 8120639541) (lf 9371900838335818137628) (lf 8120639541) (lf 8120639541)) (node (lf 6040502355) (lf 7896161328929044070458) (lf 6040502355) (lf 6040502355)) (node (lf 68727597867061) (lf 1108019659557224564) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282175635) (lf 7600842263873569800208) (lf 1044925280483164196) (lf 12282175635)) (node (lf 8523341871) (lf 7527082322370501181480) (lf 8523341871) (lf 8523341871)) (node (lf 14967038151) (lf 141296773898254) (lf 14967038151) (lf 14967038151)) (node (lf 9445854496202495295672) (lf 135247849472008) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319069) (lf 8043555118842196099096) (lf 9002920942854914785348) (lf 1319069)) (node (lf 963883583378350274) (lf 8855337969871575646252) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8389369885) (lf 1157536164438687758) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 8560181039900245147660) (lf 2105597) (lf 2105597))) (node (node (lf 3288719405) (lf 7822131141761518780444) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 9371783757939645825076) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129453998121) (lf 1157555957124677668) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391829) (lf 9002902898769591320590) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 106662426919044) (lf 3482023) (lf 882786895388688404) (lf 106662426919044)) (node (lf 31889461510195) (lf 7822194192156302082076) (lf 31889461510195) (lf 31889461510195)) (node (lf 100949364644900102929432590) (lf 9371909858729212428340) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980222125) (lf 945863679390810145) (lf 16980222125) (lf 16980222125))) (node (node (lf 927837191354310794) (lf 1144024269602144328) (lf 115454224252954) (lf 927837191354310794)) (node (lf 8254906427) (lf 8855220868584682405918) (lf 8254906427) (lf 8254906427)) (node (lf 102762974726248130400632852) (lf 9298122893429356281928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982617780) (lf 945833992576417800) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12416393365) (lf 9371846788543219826704) (lf 9002956954059747770404) (lf 12416393365)) (node (lf 1056825) (lf 7896125290236420390952) (lf 1056825) (lf 1056825)) (node (lf 16711885013) (lf 90170758299656) (lf 16711885013) (lf 16711885013)) (node (lf 1135045111048782010) (lf 1108000964973576200) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1491118) (lf 7822239225953552613400) (lf 9224416980828165046342) (lf 1491118)) (node (lf 119310502125765) (lf 9372026947921477763116) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523603999) (lf 945837291111456788) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 7748299121773691174926) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4899282953) (lf 3539325) (lf 891794094777843732) (lf 4899282953)) (node (lf 93091568025198314593222676) (lf 9297969746852769595420) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092566125297806) (lf 9298059833138968330294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 1098987171535028294) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1220755) (lf 6862873421732043227152) (lf 1044943972181000218) (lf 1220755)) (node (lf 4094124061) (lf 8855274911780210950174) (lf 4094124061) (lf 4094124061)) (node (lf 134704470204565) (lf 9150666037728258162766) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421719) (lf 1107966880112607240) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 85835946946058649289785356) (lf 7526974227183351070744) (lf 1071965570347876402) (lf 85835946946058649289785356)) (node (lf 2105521) (lf 6715425585324827770924) (lf 2105521) (lf 2105521)) (node (lf 67626072694811) (lf 137449758998536) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980549853) (lf 7748299120674179547148) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959808045) (lf 9298059816646293913624) (lf 9076897078030818508882) (lf 3959808045)) (node (lf 6040436811) (lf 8855364992568851546158) (lf 6040436811) (lf 6040436811)) (node (lf 761937) (lf 17247387674) (lf 761937) (lf 761937)) (node (lf 3391789) (lf 738668407570071566) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95118293049483) (lf 954870333855924252) (lf 7748524305053594992660) (lf 95118293049483)) (node (lf 16577405111) (lf 9371783744745506291740) (lf 16577405111) (lf 16577405111)) (node (lf 16174948559) (lf 9372062982216054931510) (lf 16174948559) (lf 16174948559)) (node (lf 16175194289) (lf 1098993768604794962) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516071190661) (lf 9150296708473952649232) (lf 1099005860212703258) (lf 99516071190661)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 135804250415315) (lf 9372081014206750490710) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 909817289648668680) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550798350) (lf 6715371531134182948888) (lf 1126027458379579442) (lf 86441664369572614550798350)) (node (lf 954875284611965122) (lf 8043600165833586163756) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1126020867820241098) (lf 1125988426924900364) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 140204310388959) (lf 909804095509250060) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 846773498580074636) (lf 9371927857734559154200) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12249052440094493458444) (lf 7379517383576880857140) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1810593) (lf 141303216979994) (lf 1810593) (lf 1810593)) (node (lf 3522881) (lf 1125977980355887118) (lf 3522881) (lf 3522881)))) (node (node (node (lf 25840603766799) (lf 954870334929666092) (lf 9224317874148572020756) (lf 25840603766799)) (node (lf 12416639157) (lf 9298140883638609985564) (lf 12416639157) (lf 12416639157)) (node (lf 120410819158163) (lf 8043744288718243676218) (lf 120410819158163) (lf 120410819158163)) (node (lf 68177774944308) (lf 639588113840177160) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 14429905049) (lf 6862999522521609830416) (lf 1125990074983792676) (lf 14429905049)) (node (lf 12819325087) (lf 9371756729744811786280) (lf 12819325087) (lf 12819325087)) (node (lf 1777753) (lf 141303619682337) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 1071964470836232200) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29140078370853) (lf 7895990173451506008088) (lf 9002956971651933814852) (lf 29140078370853)) (node (lf 1646665) (lf 7896125292435443646508) (lf 1646665) (lf 1646665)) (node (lf 14832853149) (lf 1157552657113350158) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 7748542315054057996300) (lf 3449251) (lf 3449251))) (node (node (lf 3288703017) (lf 9150296715071022415900) (lf 3288703017) (lf 3288703017)) (node (lf 13758931085) (lf 9298059832039456702516) (lf 13758931085) (lf 13758931085)) (node (lf 61579698176040) (lf 107762944606258) (lf 61579698176040) (lf 61579698176040)) (node (lf 3539285) (lf 8560199055398266290190) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 11074183301) (lf 3408249) (lf 1044916484389945364) (lf 11074183301)) (node (lf 1482805) (lf 9371720694350722990108) (lf 1482805) (lf 1482805)) (node (lf 114912858267791) (lf 9372062981116543303732) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554572898476) (lf 1098986069003108385) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 44531361898509) (lf 981897981551394894) (lf 135247849472026) (lf 44531361898509)) (node (lf 67623924949019) (lf 7379508364282998194206) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311307530389) (lf 9372081006510169096264) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528440148023) (lf 1107963581577674760) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859676187) (lf 9371900831738748370960) (lf 9224480012531250675748) (lf 50029859676187)) (node (lf 1564857) (lf 9150512894450206359592) (lf 1564857) (lf 1564857)) (node (lf 16711884953) (lf 108862456250376) (lf 16711884953) (lf 16711884953)) (node (lf 68727731888189) (lf 1099009158747635720) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 57727649128457) (lf 9371765728147973521432) (lf 8560235117180634153034) (lf 57727649128457)) (node (lf 128107132035269) (lf 7896017207143898185774) (lf 128107132035269) (lf 128107132035269)) (node (lf 14967070879) (lf 1157552657516003348) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 9076464695083194810382) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 1071938082557018132) (lf 40134926082057)) (node (lf 134702859460773) (lf 7527091322972686172188) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465229) (lf 7896125297933001785398) (lf 5436465229) (lf 5436465229)) (node (lf 131957436039342) (lf 1157562556476244038) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 29139004497941) (lf 5829873768000938803216) (lf 1126008766681628698) (lf 29139004497941)) (node (lf 8389107765) (lf 8043681222930297585694) (lf 8389107765) (lf 8389107765)) (node (lf 9002984002601856041108) (lf 9372081009808703979598) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050661371822294) (lf 107756703137800) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 85837127663781805736230924) (lf 8043483061248158040088) (lf 945866977925742642) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 7600869300864496861228) (lf 1630403) (lf 1630403)) (node (lf 104576584825608357357895706) (lf 725160913262510092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 738667307118837772) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1417261) (lf 9371864807339775852568) (lf 1417261) (lf 1417261)) (node (lf 120410416439435) (lf 7896161322331974303790) (lf 120410416439435) (lf 120410416439435)) (node (lf 1056857) (lf 108860308766746) (lf 1056857) (lf 1056857)) (node (lf 3457327) (lf 8560027918612425900046) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112711552868493) (lf 918841536971112478) (lf 9076689878363098628116) (lf 112711552868493)) (node (lf 2023607) (lf 7896125283639350624284) (lf 2023607) (lf 2023607)) (node (lf 14027432081) (lf 9371846811632964010042) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 1157555961688080488) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283269) (lf 6641602564839673528336) (lf 1126030756914511898) (lf 117110136283269)) (node (lf 4228341815) (lf 7822194198753371848744) (lf 4228341815) (lf 4228341815)) (node (lf 16577667287) (lf 9298276025712291807322) (lf 16577667287) (lf 16577667287)) (node (lf 136905775456473) (lf 1125990074983677960) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966841503) (lf 7895963151853741735960) (lf 7748524331441874059332) (lf 14966841503)) (node (lf 954875284410613892) (lf 7896044227642150830124) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6241869901) (lf 141296773840910) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 1098955282677383180) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7449468943) (lf 6198817663272125448220) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082829) (lf 9297978767246163886132) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105553) (lf 137449758998554) (lf 2105553) (lf 2105553)) (node (lf 3539273) (lf 8560172033800502018062) (lf 3539273) (lf 3539273)))) (node (node (node (lf 87420906365067) (lf 954870335466537012) (lf 882795691481792538) (lf 87420906365067)) (node (lf 12416622761) (lf 9372080982320913285148) (lf 12416622761) (lf 12416622761)) (node (lf 8043744303020015894674) (lf 9298140900131284402234) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320629) (lf 891789696731021320) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429905055) (lf 7527091316375616405520) (lf 9002893903664964468772) (lf 14429905055)) (node (lf 17114325175) (lf 7822239234749645635624) (lf 17114325175) (lf 17114325175)) (node (lf 5973401625) (lf 76974471086088) (lf 5973401625) (lf 5973401625)) (node (lf 69277487677498) (lf 909835981346619400) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 99517413531813) (lf 6862999526919656341528) (lf 9224480030123436720196) (lf 99517413531813)) (node (lf 40136939708425) (lf 9371873825534146887724) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832738461) (lf 1107963581577830414) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 9224281840953506480140) (lf 3383707) (lf 3383707))) (node (node (lf 7583703057) (lf 6641584557038233780252) (lf 7583703057) (lf 7583703057)) (node (lf 61028331806795) (lf 9371864822732938641460) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905372803241) (lf 141302814277682) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391835) (lf 8560235084195285319694) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 122889) (lf 3506553) (lf 1125981278890573844) (lf 122889)) (node (lf 29140480991253) (lf 9371729701549977747484) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609439694991) (lf 7822257256844736544822) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574767) (lf 909835987185123398) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361882121) (lf 1135026965952036954) (lf 945863679390810138) (lf 44531361882121)) (node (lf 137451705696443) (lf 7527091324072197799966) (lf 137451705696443) (lf 137451705696443)) (node (lf 117112149942421) (lf 8043744298613848326220) (lf 117112149942421) (lf 117112149942421)) (node (lf 65978684325942) (lf 81367216062472) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 49481915793435) (lf 9372062961325334003728) (lf 1044942872669356082) (lf 49481915793435)) (node (lf 1548473) (lf 9371900844932887904296) (lf 1548473) (lf 1548473)) (node (lf 67626206978123) (lf 115459526115336) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227422780) (lf 1126034055449444360) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 89464347826477860678565896) (lf 7896044216647034552344) (lf 9224317903835385970762) (lf 89464347826477860678565896)) (node (lf 1044949476249747652) (lf 8043618181331607306286) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 17114587343) (lf 1107974028952256532) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 882783596853805070) (lf 3408159) (lf 3408159)))) (node (node (node (lf 111060205011083) (lf 900827137522073616) (lf 7305793440084505690132) (lf 111060205011083)) (node (lf 1098981675520925844) (lf 7379535384781250838556) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5436448841) (lf 9298086854736732602422) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 1157552661139882058) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46181367611413) (lf 7822122127965194256400) (lf 1098989367538040858) (lf 46181367611413)) (node (lf 12685107381) (lf 9371900839435329765406) (lf 12685107381) (lf 12685107381)) (node (lf 65426915254355) (lf 9298140914424935563348) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050111280234678) (lf 127550328356872) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 990895282853224596) (lf 6641539518842936737816) (lf 1107996566926999602) (lf 990895282853224596)) (node (lf 46734412161093) (lf 8855247897879028072492) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066955) (lf 738678858970333196) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243663455) (lf 945832893064888332) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11068316686594672459788) (lf 7896161310237346398232) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 981896882577490058) (lf 9298122879135705120814) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1827037) (lf 141300800765978) (lf 1827037) (lf 1827037)) (node (lf 3424567) (lf 882783596854001678) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112711552966797) (lf 1135014319085289502) (lf 8781559987581718446100) (lf 112711552966797)) (node (lf 3825655833) (lf 9371873816738053865500) (lf 3825655833) (lf 3825655833)) (node (lf 1728595) (lf 8043708259921224646714) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1157559260625666158) (lf 16846315731) (lf 16846315731))) (node (node (lf 7822230218758660702340) (lf 8043555114444149587984) (lf 882795691481907236) (lf 7822230218758660702340)) (node (lf 4228309039) (lf 7527055300772736909352) (lf 4228309039) (lf 4228309039)) (node (lf 135804116164807) (lf 9372081028500401651824) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 115454224252936) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270365) (lf 7379472332187444281368) (lf 9076689904751377694788) (lf 270365)) (node (lf 5839069255) (lf 9371783753541599313964) (lf 5839069255) (lf 5839069255)) (node (lf 8389369941) (lf 88520215904270) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 7748515293456293724172) (lf 1056893) (lf 1056893))) (node (node (lf 12819226767) (lf 6862900449926877265948) (lf 12819226767) (lf 12819226767)) (node (lf 14832738507) (lf 7896044232040197341236) (lf 14832738507) (lf 14832738507)) (node (lf 1982658) (lf 90168610930724) (lf 1982658) (lf 1982658)) (node (lf 3539277) (lf 7453376396575170412558) (lf 3539277) (lf 3539277)))) (node (node (node (lf 96217938911371) (lf 900827140340645946) (lf 1044925280483049498) (lf 96217938911371)) (node (lf 16711622825) (lf 6641602572536254922782) (lf 16711622825) (lf 16711622825)) (node (lf 1744981) (lf 9298276008120105762874) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 1125976880843948040) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959279768) (lf 7527109330774125920272) (lf 8781541981979301953572) (lf 117659959279768)) (node (lf 9371806279240076607646) (lf 8043618178033072422952) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8120901705) (lf 78073982730248) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229371) (lf 945866977925742600) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 98967590600869) (lf 7896017195049270280216) (lf 9224281872839343685702) (lf 98967590600869)) (node (lf 57729796874309) (lf 9371900847131911159852) (lf 57729796874309) (lf 57729796874309)) (node (lf 6376087631) (lf 88520618557460) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 9224317869750525509644) (lf 3457297) (lf 3457297))) (node (node (lf 16174686383) (lf 7822176177757792567324) (lf 16174686383) (lf 16174686383)) (node (lf 43435743043599) (lf 9371873829932193398836) (lf 43435743043599) (lf 43435743043599)) (node (lf 136355549880488) (lf 135247849472033) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473761) (lf 8781695092272004923406) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1204363) (lf 3408241) (lf 9224480000436622770190) (lf 1204363)) (node (lf 16174686377) (lf 6862963500321660567580) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465414) (lf 9371900851529957670964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517069) (lf 891820487016497220) (lf 16980517069) (lf 16980517069))) (node (node (lf 927828394321764490) (lf 954873085252239432) (lf 107756703334426) (lf 927828394321764490)) (node (lf 67624059232283) (lf 7600842271570151194654) (lf 67624059232283) (lf 67624059232283)) (node (lf 64327135043605) (lf 9371873840927309676616) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863540) (lf 882783596853706760) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330573028833030774804) (lf 9371783738148436525072) (lf 8781559996377811468324) (lf 10330573028833030774804)) (node (lf 499761) (lf 9371846801737359360040) (lf 499761) (lf 499761)) (node (lf 16711885015) (lf 141297176444936) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513274) (lf 1044950569250865160) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 12215238824) (lf 7379517368183718068248) (lf 9224317901636362715206) (lf 12215238824)) (node (lf 99135754527527676485877768) (lf 9298140892434703007788) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6376054815) (lf 891794098737430548) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 7231790287708884205582) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899086345) (lf 3441021) (lf 7748371182666264117268) (lf 4899086345)) (node (lf 93089501971846011145191444) (lf 7822230220953321111580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8781650092566125297862) (lf 7822320307239519846454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69276682272814) (lf 1044943976006484038) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 7674638256168252850316) (lf 5756068777307456864272) (lf 1126007667169984538) (lf 7674638256168252850316)) (node (lf 1548349) (lf 7822257243650597011486) (lf 1548349) (lf 1548349)) (node (lf 134705007206597) (lf 9298122896727891165262) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672215) (lf 1044916484389896200) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069845) (lf 6641530511643681980440) (lf 909835981346619442) (lf 51129237069845)) (node (lf 1515681) (lf 9372080988917983051816) (lf 1515681) (lf 1515681)) (node (lf 67626341195803) (lf 141303619682312) (lf 67626341195803) (lf 67626341195803)) (node (lf 16980599005) (lf 666609712409772044) (lf 16980599005) (lf 16980599005))) (node (node (lf 15637881001) (lf 7822320290746845429784) (lf 9003056058540317540434) (lf 15637881001)) (node (lf 50033081294923) (lf 9150485876150976970798) (lf 50033081294923) (lf 50033081294923)) (node (lf 778321) (lf 90170758299674) (lf 778321) (lf 778321)) (node (lf 3457321) (lf 1098956382188814350) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42334217805837) (lf 900827138327379996) (lf 9076680871163843870740) (lf 42334217805837)) (node (lf 11437512784544570728498) (lf 8855274910680699322396) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 7583965201) (lf 9298140897932261146678) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161131920359472) (lf 1157552661676752978) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 86321931657349) (lf 7600770206279531741200) (lf 1098993765584617498) (lf 86321931657349)) (node (lf 12685058205) (lf 9371927861033094037534) (lf 12685058205) (lf 12685058205)) (node (lf 12618104422856315822162) (lf 9298140915524447191126) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528305946681) (lf 90163309215752) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 52228882915343) (lf 8043492068447412797464) (lf 1108000964973576242) (lf 52228882915343)) (node (lf 117111747322053) (lf 7527091331768779194412) (lf 117111747322053) (lf 117111747322053)) (node (lf 999920078253867210) (lf 1157555955514064908) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204578889967) (lf 7305649320498383061004) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 12684992677) (lf 9298122867041077215256) (lf 12684992677) (lf 12684992677)) (node (lf 42336231399437) (lf 9372026949020989390894) (lf 42336231399437) (lf 42336231399437)) (node (lf 1810649) (lf 127554154201114) (lf 1810649) (lf 1810649)) (node (lf 3440961) (lf 1071934784022134798) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7527046286980976582788) (lf 878300894926897196) (lf 8781596016378737475604) (lf 7527046286980976582788)) (node (lf 3825541145) (lf 9371909845535072895004) (lf 3825541145) (lf 3825541145)) (node (lf 120410953392339) (lf 8043735281518988918842) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 1157560360539963508) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429659283) (lf 8855220860888101011472) (lf 1071946878650040356) (lf 14429659283)) (node (lf 8523341855) (lf 7822230227550390878248) (lf 8523341855) (lf 8523341855)) (node (lf 16577716439) (lf 10805583898) (lf 16577716439) (lf 16577716439)) (node (lf 2056315) (lf 137447141163016) (lf 2056315) (lf 2056315))) (node (node (lf 1319065) (lf 9297933715856727310360) (lf 9076707919149887209540) (lf 1319065)) (node (lf 113263121064130) (lf 9150485875051465343020) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832853205) (lf 945844441963970574) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 9002902897670079692812) (lf 2105593) (lf 2105593))) (node (node (lf 3288719401) (lf 7895918118056491204636) (lf 3288719401) (lf 3288719401)) (node (lf 14027432077) (lf 7822320306140008218676) (lf 14027432077) (lf 14027432077)) (node (lf 66527500509225) (lf 1098968479837356068) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424597) (lf 9076689875064563744782) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 10000375941) (lf 3506545) (lf 891794094777647124) (lf 10000375941)) (node (lf 3624304691) (lf 7895981168451274506268) (lf 3624304691) (lf 3624304691)) (node (lf 114912858300615) (lf 9298140896832749518900) (lf 114912858300615) (lf 114912858300615)) (node (lf 16913400012) (lf 945863682545041476) (lf 16913400012) (lf 16913400012))) (node (node (lf 1187857) (lf 954875284275494988) (lf 127550328553498) (lf 1187857)) (node (lf 67624193450011) (lf 9150368773764572102686) (lf 67624193450011) (lf 67624193450011)) (node (lf 102762974726248130400518164) (lf 9371909869724328706120) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 1044913185854963720) (lf 2023543) (lf 2023543))) (node (node (lf 14563877013) (lf 9371864802941729341456) (lf 9076743930354720194596) (lf 14563877013)) (node (lf 1056817) (lf 8043699242826365239336) (lf 1056817) (lf 1056817)) (node (lf 14564368537) (lf 10804936712) (lf 14564368537) (lf 14564368537)) (node (lf 1144052310303523002) (lf 1126015363751493640) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1384489) (lf 7896026202248525037592) (lf 9224444002425929318470) (lf 1384489)) (node (lf 128106595147973) (lf 9372062976718496792620) (lf 128106595147973) (lf 128106595147973)) (node (lf 14967070935) (lf 945844442366623764) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 8559955861018387841038) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 909808493555761172) (lf 22541666230281)) (node (lf 101716973625493) (lf 9371756723147742019612) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125265038) (lf 9371846809433940754486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 1157559257941311558) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161191059) (lf 7379382255796850196496) (lf 1071965570347876378) (lf 14161191059)) (node (lf 8389107771) (lf 9150422816960100646942) (lf 8389107771) (lf 8389107771)) (node (lf 9003002018649834406084) (lf 9298239990318203011150) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310421687) (lf 1125981278890524680) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 85837127537679366701088780) (lf 7600761203478323494936) (lf 1098987168514752562) (lf 85837127537679366701088780)) (node (lf 2105505) (lf 6862999537914772619308) (lf 2105505) (lf 2105505)) (node (lf 67626072629275) (lf 141304022384648) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980549821) (lf 8559955859918876213260) (lf 16980549821) (lf 16980549821))) (node (node (lf 376876) (lf 9371846792941266337816) (lf 9224471042715391262824) (lf 376876)) (node (lf 120410416455883) (lf 9150512897748741242926) (lf 120410416455883) (lf 120410416455883)) (node (lf 1056861) (lf 107762944606234) (lf 1056861) (lf 1056861)) (node (lf 3457325) (lf 7231862345302922264590) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112710479093899) (lf 981891931620196380) (lf 8560181044298291658772) (lf 112710479093899)) (node (lf 1564855) (lf 8043681221830785957916) (lf 1564855) (lf 1564855)) (node (lf 14027448465) (lf 9372080996614564446262) (lf 14027448465) (lf 14027448465)) (node (lf 16175145137) (lf 1126015363751493665) (lf 16175145137) (lf 16175145137))) (node (node (lf 117108257235077) (lf 9297870661063897497616) (lf 1108013059601661978) (lf 117108257235077)) (node (lf 16980091037) (lf 6641602578033813061672) (lf 16980091037) (lf 16980091037)) (node (lf 14564384979) (lf 9150666044325327929434) (lf 14564384979) (lf 14564384979)) (node (lf 113643749955257345633878072) (lf 945846087204503560) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10551960982613844549646) (lf 7379454317788934766616) (lf 1126030756914511922) (lf 10551960982613844549646)) (node (lf 7822338331541218279556) (lf 9371765739143089799212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1126021967331868874) (lf 725160913396727822) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140203773386943) (lf 945832893065084940) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433647) (lf 9372026936926361485336) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493409292) (lf 7527091336166825705524) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1777873) (lf 134151224066074) (lf 1777873) (lf 1777873)) (node (lf 3547567) (lf 7305793436785970806798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43432789811215) (lf 981891932828155950) (lf 9003056024455457079316) (lf 43432789811215)) (node (lf 12416639145) (lf 9371927859933582409756) (lf 12416639145) (lf 12416639145)) (node (lf 133605361377491) (lf 9371909862027747311674) (lf 133605361377491) (lf 133605361377491)) (node (lf 65978550091828) (lf 666609712007053320) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 12282224787) (lf 7379508356586416799760) (lf 7305793448880598712356) (lf 12282224787)) (node (lf 17114325179) (lf 6863008542915004121128) (lf 17114325179) (lf 17114325179)) (node (lf 5973401685) (lf 134151224172660) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 1098986069003108360) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 2953117733) (lf 8043564126041450856472) (lf 9076743947946906239044) (lf 2953117733)) (node (lf 44535120453701) (lf 8043699245025388494892) (lf 44535120453701) (lf 44535120453701)) (node (lf 14832804045) (lf 1157555955648282638) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 8781559983183671934988) (lf 3482023) (lf 3482023))) (node (node (lf 3288702993) (lf 9297870667660967264284) (lf 3288702993) (lf 3288702993)) (node (lf 14832738445) (lf 9371846808334429126708) (lf 14832738445) (lf 14832738445)) (node (lf 65977744687144) (lf 108862456250418) (lf 65977744687144) (lf 65977744687144)) (node (lf 3359063) (lf 9002920913168100835342) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 13221666949) (lf 3424633) (lf 1071938082556821524) (lf 13221666949)) (node (lf 31339638579237) (lf 6862972507520915324956) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439695047) (lf 9372080995515052818484) (lf 122609439695047) (lf 122609439695047)) (node (lf 16913105068) (lf 1098986072023400516) (lf 16913105068) (lf 16913105068))) (node (node (lf 26939175854089) (lf 1135020368882270286) (lf 137447141163034) (lf 26939175854089)) (node (lf 8254873627) (lf 7822230222052832739358) (lf 8254873627) (lf 8254873627)) (node (lf 121510330785989) (lf 7896161338824648720460) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 1125977980355592200) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738724379) (lf 9298140877041540218896) (lf 891820483057057842) (lf 50031738724379)) (node (lf 1564849) (lf 9371873823335123632168) (lf 1564849) (lf 1564849)) (node (lf 9150562459341049888920) (lf 141300532297736) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14020102025499227619420) (lf 1108016358136594440) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 57728185999369) (lf 7379535382582227583000) (lf 8781596046065551425610) (lf 57728185999369)) (node (lf 128107668906181) (lf 8043591159733843034158) (lf 128107668906181) (lf 128107668906181)) (node (lf 14967038159) (lf 1157555956050935828) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 9224038647673139658766) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597722763) (lf 3473791) (lf 1098959680723894292) (lf 9597722763)) (node (lf 134702322458773) (lf 7822239228152575868956) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465225) (lf 8043699250522946633782) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788145326) (lf 945866983227408458) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 46731190542357) (lf 6641530507245635469328) (lf 945866977925742618) (lf 46731190542357)) (node (lf 4094009373) (lf 8043699237328807100446) (lf 4094009373) (lf 4094009373)) (node (lf 9003002017000365523092) (lf 8043744303011894837332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050661371822262) (lf 108856348983304) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 121506572181645) (lf 9297861658262689251352) (lf 1044946171204288562) (lf 121506572181645)) (node (lf 1663171) (lf 7822230229749414133804) (lf 1663171) (lf 1663171)) (node (lf 121510733439179) (lf 1157506477490077708) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 76969169600524) (lf 2089087) (lf 2089087))) (node (node (lf 4094009381) (lf 7896134288639582126104) (lf 4094009381) (lf 4094009381)) (node (lf 981897982156300482) (lf 8043735274921919152174) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1056849) (lf 141300532297754) (lf 1056849) (lf 1056849)) (node (lf 3391797) (lf 9002749776382260445198) (lf 3391797) (lf 3391797)))) (node (node (node (lf 95118293049477) (lf 927848736225869854) (lf 9224263830953043476500) (lf 95118293049477)) (node (lf 1515577) (lf 8043699236229295472668) (lf 1515577) (lf 1515577)) (node (lf 16174948553) (lf 7896125300132025040954) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 1157559260223012968) (lf 16443662547) (lf 16443662547))) (node (node (lf 6641530511650192507012) (lf 6862963493724590800912) (lf 1108019656671526938) (lf 6641530511650192507012)) (node (lf 4228341807) (lf 7895981175048344272936) (lf 4228341807) (lf 4228341807)) (node (lf 122609976631495) (lf 9372063002007264231514) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775325369) (lf 107756703334408) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 999903581619609742) (lf 9371702677753190219800) (lf 8560181070686570725444) (lf 999903581619609742)) (node (lf 1630279) (lf 8043618180232095678508) (lf 1630279) (lf 1630279)) (node (lf 8389369947) (lf 738668406630522894) (lf 8389369947) (lf 8389369947)) (node (lf 9445881518900173848766) (lf 1107962482066341900) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11142328850567662002190) (lf 6346391615862070296604) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 121509793849541) (lf 9371765743541136310324) (lf 121509793849541) (lf 121509793849541)) (node (lf 1712289) (lf 141304022384666) (lf 1712289) (lf 1712289)) (node (lf 3391821) (lf 8781532962685419290638) (lf 3391821) (lf 3391821)))) (node (node (node (lf 96217938927759) (lf 900827140072210486) (lf 891802890870751258) (lf 96217938927759)) (node (lf 12416622745) (lf 6862945487022662680606) (lf 12416622745) (lf 12416622745)) (node (lf 8929188018558074372242) (lf 9371927876426256826426) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 945832893064773640) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100066162573458) (lf 9150404794865009737744) (lf 9224254832549881741348) (lf 100066162573458)) (node (lf 12819226783) (lf 7896026211044618059816) (lf 12819226783) (lf 12819226783)) (node (lf 5973385289) (lf 141296639508488) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140467) (lf 945864778902454280) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 95119098552453) (lf 7379508360984463310872) (lf 7748542346939895201862) (lf 95119098552453)) (node (lf 57729796874311) (lf 7896161321232462676012) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980353181) (lf 1157560353694859278) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 8560235083095773691916) (lf 3375377) (lf 3375377))) (node (node (lf 11879702701) (lf 6862945485923151052828) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139599) (lf 7896134304032744914996) (lf 44535523139599) (lf 44535523139599)) (node (lf 132506789159081) (lf 141303216980018) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375457) (lf 9002956941965119864846) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 581641) (lf 3539321) (lf 738671706104954900) (lf 581641)) (node (lf 64324987412517) (lf 6715425576528734748700) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532717199) (lf 7896044233139708969014) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856700463) (lf 1157536168196784198) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907356971112272592904) (lf 1144034165206794330) (lf 1044942872669356058) (lf 82209907356971112272592904)) (node (lf 137451705696443) (lf 8043600158137004769310) (lf 137451705696443) (lf 137451705696443)) (node (lf 134704470319253) (lf 9371909871923351961676) (lf 134704470319253) (lf 134704470319253)) (node (lf 69277219209270) (lf 882786895388639240) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 49481915809819) (lf 9372080975723843518480) (lf 1071964470836232242) (lf 49481915809819)) (node (lf 1548465) (lf 8043744278822639026216) (lf 1548465) (lf 1548465)) (node (lf 52232909905995) (lf 141302814277640) (lf 52232909905995) (lf 52232909905995)) (node (lf 14020102025498824769596) (lf 639588116256112652) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 11879653541) (lf 8043618169236979400728) (lf 8781695125257353756746) (lf 11879653541)) (node (lf 1044953874296258756) (lf 9297996778346138517550) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 14966972575) (lf 1157560354097512468) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 891790796242763790) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155085) (lf 927848735286345744) (lf 7453367392674450538516) (lf 1155085)) (node (lf 1098979476296204436) (lf 7527109337371195686940) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7583965261) (lf 7896161326730020814902) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 1157555959674814538) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46182978256917) (lf 8043483056850111528976) (lf 1107996566926999578) (lf 46182978256917)) (node (lf 12685107373) (lf 8043744273325080887326) (lf 12685107373) (lf 12685107373)) (node (lf 65426781003847) (lf 9371927890719907987540) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 130849265893384) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224588) (lf 6862900447727854010392) (lf 1126010965704917042) (lf 990895282853224588)) (node (lf 46184589230149) (lf 9150395803058917769260) (lf 46184589230149) (lf 46184589230149)) (node (lf 138003676356819) (lf 1157515273583230988) (lf 138003676356819) (lf 138003676356819)) (node (lf 69826975227999) (lf 1044912086343434252) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 97318390243469) (lf 8043735262827291246616) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982089117834) (lf 9150566940944269787182) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1827033) (lf 115454224113690) (lf 1827033) (lf 1827033)) (node (lf 3522871) (lf 891790796242960398) (lf 3522871) (lf 3522871)))) (node (node (node (lf 6346382602072256233604) (lf 878300894658461736) (lf 9002920916466635718676) (lf 6346382602072256233604)) (node (lf 8120639543) (lf 7896161312436369653788) (lf 8120639543) (lf 8120639543)) (node (lf 50033618231379) (lf 8855364999165921312826) (lf 50033618231379) (lf 50033618231379)) (node (lf 1126035163149394130) (lf 1157560360137310318) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 7822230220957683957892) (lf 8855211853688846254096) (lf 891802890870865956) (lf 7822230220957683957892)) (node (lf 4228309023) (lf 8855220874082240544808) (lf 4228309023) (lf 4228309023)) (node (lf 14430134471) (lf 9372081032898448162936) (lf 14430134471) (lf 14430134471)) (node (lf 9445854497302812360888) (lf 127550328553480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270361) (lf 7527046284777389129752) (lf 9224263857341322543172) (lf 270361)) (node (lf 5839118407) (lf 7822320301741961707564) (lf 5839118407) (lf 5839118407)) (node (lf 6241820701) (lf 882794047180668942) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 9224254819355742208012) (lf 1056889) (lf 1056889))) (node (node (lf 16040583343) (lf 7379409283991684235292) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849485) (lf 8043618184630142189620) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 891802896977936420) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 7748524301755060109326) (lf 3359055) (lf 3359055)))) (node (node (node (lf 113810124955787) (lf 918841538850160698) (lf 1071946878649925658) (lf 113810124955787)) (node (lf 16711622809) (lf 6862963501421172195358) (lf 16711622809) (lf 16711622809)) (node (lf 48933972369477) (lf 9372062984415078187066) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 666610811518697480) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959279762) (lf 7822257235954015617040) (lf 9002902910864219226148) (lf 117659959279762)) (node (lf 516157) (lf 7600959370658021179432) (lf 516157) (lf 516157)) (node (lf 5973286937) (lf 141296773742600) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 1044946171204288520) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 94569275629700) (lf 8043591147639215128600) (lf 8560235114981610897478) (lf 94569275629700)) (node (lf 44535120437257) (lf 8043744281021662281772) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523604059) (lf 882786895388745748) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 9003056020057410568204) (lf 3490065) (lf 3490065))) (node (node (lf 11879686313) (lf 7895963154052764991516) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534031) (lf 7896161325630509187124) (lf 52232104534031) (lf 52232104534031)) (node (lf 131957033337000) (lf 141303753916466) (lf 131957033337000) (lf 131957033337000)) (node (lf 3490145) (lf 9076842997451894620174) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p34933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc3c0529f805e347a94ec32d065206aa94dc7670eca17442e586870d1a195c25852998baa0cbc196806700ca00dc05452978baa4a56197832d01554a4e3b48767034617f2948c791104a1e12944c76f101549fe68b8d1306e6347a626c0b9016e28ba302c7690ece05d43024c4b816612e23d5c7730f55308e3b487670bf523e601c800c83e749fc3b18767189a1da46258765189e1d642e885cb0c22183c0f98c230b5616cc27c84fd0a0231046178995068e12bc2588661019628ec15d871f10461dac945880711f207d43234c2383e61da43b2860f0ec61d9c6268c4f0eb217442e585c3184602cc94486610cc619946208bd7095e034406983d9132a28ec0af856505764a443b58791104604c438e8547189214b42978e38a5231d8c3b38c4d04d6057c3c28106a513308c059927f0ec61d9c626876918961d9462787590baa0cbc1969289147605742b282bb15f21c7c184882310561dac3b888070f2e191c09a8447007e02ac47c528998461da43b2860f0c2249fc3b18767189a312c3ac92890d9e205c3b68809251623e4947c1f5088e191a946c2b50e3d4a261358265132a03245eb4c2383e61da43b2860f0c221d8c2e5832f0646308c9448a3b00ba0502944d27f0ec61d9c6268765189e1d642e8832f06522be4135928c98471d8c3b38c4d0eca313c2e885cb0cc2198c2598c4095f30aec2b286cf0e3e21ee40a8269904a208a0f9d28910f602cc3b18c2315f21d9c626826924fe1d642e8832f065207cc3678501251b04444ca528990f602cc3b287630ece3134627832906461984332823d17ad21ee3b18767189a308c57c826908ba1da43b2860f0c2249fc62787590ba20cbc1949289188207cc43d86cf0cca2f5c946928b11f200bc4ca80d102214a2e2ea832f065a4a2a946c7690ece17f468f487b8eb21d943b18c4f0ece313493f845d18462be41349289188221ec2798c4508d217720f9c7630ed2312c0f987650c1e184493f87590baa0cbc19688170eda2024323844711f24a2e02a80aaa513198c27c855d0d9e123491788149bf71d9c3b485fc98471da43b286110ec61d9c6268c4f10f60ca4191831b250e177432e921117ae19946fd8c22a50f195c2ee52859032209a941c7730f1949fe93f87630ed2312c3b38c4d0bc230bc2f18af90eca313c3ac85cb065e0ca419186110c1e48445eb8665056a4a0c19d83ed068e310427c855d0e3e209c3b687e7091e02cc05d814114754a062ea9280a4ff49fc941c7630ece31343b48c4b0bc230bc2ea85df250317441d1527f8ed21d9430786110ec6312c3b38c4d0bc230bc2f18af90bbe0cb4194834724921a326cfcd9f0d823652611c29d184539a608b86ed1bad37ee73482931bf537a66f48d9b043a37ea93ec7970ee220ac38f527b878e0eaa93cc4df24c949de1128172a4eb06d40d752738ed21d9430752718ec616742ec526f8bea1b92936c5590af6498a509d26d055e0aac509526d940e0ae4525526b8ebe13cc2bd85baa4d313cc3af825f05ba1a54933c3110d9a48ec3e35265866a0daa92bc45124ad498e91c8134a487170c3b19242a4c30c6c2e18156a46316ec918848ea4bb1d6c2a986ef0b7649743a0525f8b7647f492ed2270fed03161638165018a04f2417c82f10622082160c16505820ba4198525ba49e151a49dc07100de24ea92cc6550bb9495e1a3839aa4ab142c25952478666112c2c8896b248e17641d7850b06a9494e1a3856f07e125ae2b3856906a9250e4a1806d12d549463e28310a48f112c92385d8a49f11d423b924d8cba152a925c33306a548a69148310a49305d40d55247871a10a2922c3350019490e319842ea483489c3c7523f89e648e291ec773100548ee3b68816a47316ec3c888250ff148ce2a99232825b482c0965237904a1eb2919c57b2465089e16a8226a46b05942ba805d027d48ce277845f0b76122c918c7f9245f20943f247ff8ee21ffc2dd47db85721f6a916c5bf08511f6e2b081bd079e1ec440087daa457096434b831123fa48a63e19227906220ba912c3af0a8d487e888852b2215089e154825904160c4490f8226a44720943db5221845a0c4490fc7b7104a1f1290ec5110dc5486e256823aa43317e43724d3f83fe0b140ba8d3d9a7e34f4198521783fe0b140ba81cca42b20643dc52138cb21772908c175058a08ea907c2c503fe0cc2906c3470745482e3cb83110ee21f2a904c2e9053508be1179207834206028fdc2bb23f5481619b83be8e8b1d6c2c28744a4071d1c35e4365866a0d92900c7d9101a1e528ffc75b0b121d128fec75b0e8947ee3ae8565062204d43e291f9904a1e428fbc7610c8a47d6188880b101a1f223f7c8310fdd47ce41887dea3e308dc0c151ef8ed21d943b18cb50c3a32ba8f6c5d5065e0cb402a80a6a3d70fcc1d651e989be03fa8f3c01500194796058800ca3c71da43b291cea3c30cdc00983db06a9477e3b4876507b6183a8eec48108c5476e00b800ca3b3048c08e4c3b8c42187461d51d7897611928eac6650421474e1c785faa3a302b400651cf87b2183a8e6c0b91b35472e00a80dea393048c05f51c7843e08428e2c2210421470e01b8088a3830fec1d651bf86460c6c14d51bd802646e28ddc7670ec6137435a51b9806e00328dbc4df08f546d622181f30bca19128d9c3630731) (ReplayFast.packedGroup 6 0x39041fd926b1c5d39063b487650ec63904935c66517de05d43084d138ec61da464884390eb239747158e3f0c86199436183f910162fbc3b780d30ffa29442b285ba99871da43b185e11236330c1bd8b171a45330e3b487631c5e345c3328031182603444e74b1786f60fec68d49159c5238f41fd8e548fcb1da43b18c871962244c2f08d1f1cae00c433289bb01a22ff2363c5d50ba20e843b18ced1c52347c71e8e5507f6321c58b80331225180e3b487670bf6030c3b487670eca1d8c2e886030fca330a301c5df01861da43b187590baa1744197832d0c0649cc1f692570156330465d891502c2111c0fa8647100e2024405876b0eda1dbc4118787102e1f246478c071a261b1c935826b04be270c07681f2a4d702cc3b18759020e49aa363c7630eb21404363926b9386032407580ed14ca2af40f982bb05be0c42689c7630eb2323c603926b0e3e0c1415d86cf14ca1404689526b8ec61d642d585650d9e29941358d138192270a647c66504ca1edc2d586ce8c0b0aec09a460381860b5c30285df0ed21d942e886030fcb495c307460389760ccc3b487630eb217542e585c3065e0cb466092c707b20fb4055891502c2111c0fa864710161dbc3fe8603197e151c364c0af08ed18162ef87690ece1d943b187590ba217f4307861124ae4a2c6608915088e07d4323880710121dac3b68823102e1b243028cba8d931d8c3ac85d10b860ca43f284eb0d1e1ac490881f3180e097c33286c88fcb1d8c3ac832908de32fc9088557180e1ede332928c8c0b1d8c3ac832909e64844603866504ca1b3a301c55724d50b5e06187690ece1d943b187590baa17442e585c3065e0cb493982d70666005c25683d907da0d4c6608cc30d0a02ac1d086530caa195c48a85df09d615140b0844703ea191c65d8cbf1016155c3b787fd24d50b5e3b387630baa17441cd92a5067e0b5c649433fa552344a16bd2a50ba217541cd92730cc2030c05987690ec61d64196832906460c6c648833f035605ac00a82372576060c5f786552516099415a822d053a24343db8c5502c207d43b582270f8a07cc188818505ae2ea219fc5d10baa0e6c9529273078233b419f8e1081871d9c3b287630baa17442e1847d24e61f9406186630736180c3468685254a36c43298657199613ac6768e291c22347c72c8e4706ea12fc64746038ba217541cd87690ec60cb41948d271c3238bc1ba8c91015a18143018b07254a06aa301c7690ece063c2f186031cad18163b48765002a49fc30881750c0a33b472b527f8646037c91a81829b631da43b2861099db1da43b18ced0bc24ada676c7690ec64ad46484ccb865a0ca492440c78bc64a7a061c7e50186031a565cb8f0fed228e2dd80cd8f0e20643fd40c78ec61d9c4e885d50ba20cbc196839b1926031c055891d00624a9493f40c78ece1d8c4519273001e031c02791d0818f11f496640c399961d9c3b188a30fca49cc2ae80b30baa172c19780c714e60aec6768669182a030c066800d25662b2c6d883f1259300dc930477d8ede1df2959c7630ece1da466d87590baa17442e585c30736324c27b84431b620fc401f803724c610a42c58cb29b631d9c3b185d10baa0e6c64992b31b6236dc1ba8d0a99db1d9c3b192730fca031c53982bb1996228c2ae847d01661d642ea85cb0e3e20ac3b88797026a04c401f83f119da030c066800d25671d9c3b1832f076600ec66b9261022a2b2a676c7670eca1d8c2ea85d10d1a3864717839b1a4e0dd464940c78ece1d8c45185cb065e0c8c06080c7001a013c09f4ccb8ece1d8c0ae815f14e6274495980c919da19a460a47e5a4e61d9c3b185d5065e0cb41f692c90fca0584055891c8fcb1d8c96487670fca13bc66584fb13a216cc2d28017066611f41a9927307da0f642e585c3065e0c8c09f8a732596151c23785dca5971d9c3b18cd70ec61d9c3b48cdb0eb217542e8832f065a03b407580ab074207cc565891d0bbe0b7c08a81f50c8e052c4028b8f90621e6a3f2c7670ec64b243b48cdb24e60f6419d855d0eb217542e18b8f0fca4b3c96585baa59f49cc19d801707b24b245c783ed0b960cbc19185a7027e157405987670ec61d642e585c3259e335c2a3854b08ba1b9c245871d250b4a143f352cf88fa02cc3b387630eb248cc2c08ccb159603ac966c0ad01b14b2e21c844719662474213842900f618ca3f2c55d01661d9c3b187590b96170c3fc876b0fca208c245871d08ba1b9c2a28cd70a5a14a46de4b8f8ece1d8c19182bb057229cc91a8b8ea593005c199847d06a60cec2ae80b30eb217542e8866309f2123c3f287e70ed61db440a88270e3e0c1436785df0741382619992c69a273824708837b1a254b1e00b8354a58b042c9488134a5870cbc0c680f700fa4982960c32f24ca03e403f9260a57f0a5410952bd8976118295dc7670eca08dc343435d86ba0d0a954d27f07024aa295cc0ab12354ade2f38b24a56b178c58352b38ece1d9406580c90d194aae2ea85d107461da43b38763139e274495589aea56300cc68f52af8eca1d8c3b38cdf0ed233742ea85d1074632542f080311a3d4ab63b387650ec6337c34a8ccca557178493f8e1125530dd471452a78ed21d9c301876319b6273c5928c910bce00d468f52a58ed21d9c2ea85d1073617ea8e6c66523994a8e12a86baa543)) (q (ReplayFast.packedGroup 6 0xcbc1968329015a02ac48d92730d8e32446768445035616ec0b5801523960034116876f0f7212743b68793104e04c438d852719611b1e2ea85d10746005c1a380de818309940ae8501016a041a024c7650ec61da466e876719b600fc06089cf02be140413580491826330c2e5832f064604f43b18769123a22843f291d08333057c2b280b50c09013e6cf8d9a80931da43b3804f0bfa1da43b1804f0baa1b1c2e883a10312062c3d68b25009205ac3b187670ed2336c06089cf04d614040af88a10f76246c01781f1021206643c4880d0f4d1eee2ea832f065a02a468b91bd01e64992024c7630ed2013c59283290646012411c47ad809e4a04363478782be4b12363c0c1254d0126059891d0ec61da43dd8ac90ece336c06089cf04d614040af876519ba22843ac8323063602b4083800d0f0e1db414d87c718f60abc16c831103e207b448d80491719013e3b187690f762b243b38cdb0182273c135850102be1d9466e875906521eb4059804f24222e3415c80ad020e03dc3c381850eda2f1c3e382e303ca0c42027c7ad24e61984059891d0ec61d9c3b48cdb0182273c135850102be1d9466e88a1015a041c0068785009e1dac538856505761b1a3d6c91d0ec61da43dd8ac9018200fc2e5832f06520c8c11c823d02d64a4c0ba8661171a1eb46e981f301ee001c09e8a7100ca0f6c60a4de98ece1d9424d86570d09374e3b1876906460c6c0c28bc7035a29ca3d6c7650ec61da466e8b8d05721eec564876719b603044e7826b02be00fc45087590baa17441d18c91067e0d9c6e98185178e0b8c0f283110f8a1dac3d681bc9ba71d943b1876919ba0ae43dd8ac90ece336c06089cf04d614040af875903e6063416f8d17123607bc0188db7862204243e38d4b90321e1a68bc5d5065e0cb403d80a8923b1d8c3b480c1139e0ca41918011001e004c48e8d1384724a6a48ec7650ec61da466e876719b617442e58329064624723ddcc4d0ed21d8c3b28cdd11421d9c66d832906461eec077800d0022003c00982391826199494d8de881ab035471747bb83e631343b187670ed2336c06089cf04d614040af803f0eca337445085cb065e0ca419187bb001a00440078239182604f4661ca710aca02d43029291020d322e3e383108f771d8c3b3876919b61eec34a80f11991313619792c88f771d8c3b3876919b603044e7826b0a021d9466e87590b960cbc191831b015a313409e866114e21b2c2b282bb102620543ba876b0f76208c124871b05aa322a658c6e70a92334a626c7650ec61da466e876719b617442e5832f06520c8c05680b1047a12cc09e8c13198231343328d9a962f0ca4191823a923b12e41218cc1239a304a446c7690ec618ca3f5c7690ec6175492186368f37057c08580a50ee31e1c40c877a81cf12343b887ea818300fc060888d0ed21d8c3b28cdd11421d64006879b0fca02cc538815d0aca0aec30287970ee220ac38f80e58eca1d8c3b48cdd0ece336c33186651982034460940c18ed21d8c3b28cdd0ece336c3ac80e30182039c0728ac914e233240f986bb09e61a5412f82df1ba637fc08991d50d96207c12487bf8ee61efa3cdc88d007e1da43b188a1065e0c8c18d800d006e00e43f2926114e22b2448e8c1503e603b46648587162e1d943b1876919ba0aec2b2815d0eb20c8c18d81330f1e1e5c3ba87710f3620ac0a5871b05b2322e37382a118f530563b287630ed2337415d856502ba1d642e585c305be3054099878f0f2e1dd43b8879b1056052c38d85810dce152c6694c158ec61da4191831b162f044c539c29b18f5274641887ba923b1d8c3b4876519ba1d9c66d832906461984332823d182522362e8832f0652003c08840c18b960cbc19180c102791f963b28769009e013430a478b82ba04542c0923902651dbe3b487630baa172c197832d06460fc41d9803b0762334c053813f24c232c448d8a71159201bc08a8d548d8f1d64411871e86f3207416bc8010f15032e0f5864681871da43b385d50ba2032c1cd85fb0185035669383751c31030e2e885d501960e6c16b80c30ed21d9c3b185cb065e0cb419f888d1922324c64584af015e0de472b866517de034406a92ab0d8e2c1c063890d015646e405446c781960cfc2e885d507361d8c3b38c9305ae0de472b866517de1da43b28ccb0c210de62e580cb05ae17443b180c30baa0e6c19f8c8b095e02bc3b38c93111a1da43b2832d065233b40d5801506f2183c308928b199607244868bef07e219946a580911ae6180e01d800c86f31d9c3b18c9319da1da43b2926b1a4d032e3b487670ec617542e885c30666005c30183a106a20d4c1ec83ed093a1b1c64980cb06f2345c3b78d230fca10a4318476f8ece1d8c2ea85c30c322c5c2138cb286f31d9c3b185cb0b860dec7128e1f0a8e36dc2958cd681970cb43b387630ed2336c2ea85d10742324c19780ab123a07d40b0844301661d642e585c31c52347c723864706f200c4403880b13a21dac3b780d101961e443fe8c1514e60ad42b281310a8e16ec2908cd6922b179495846c7802e0ccc2ea85d10c060e841a883d90b861b1c21484270fcb1da43b181e10c651b1e3b487630c620b5c30185d50ba20e8400b833306a60cb4197835107da02ac3f283d90ed21d943b183290d8e06ac48a8cc3192224340b081f51a26) (ReplayFast.packedGroup 6 0x1d943b18a750ed60cbc2e88329114204444e948a18ece1d9410a876b25361a343b18cdf009202d46ca85e1013232523efcd951c22120c72347c7807247423b5cdb10f8e49cc3b28763114a17542e5876b095a0fc445091d10eca1d8c3e392730baa172c3b584ad07e2228404980cf0fbd22863b28763065e172c2e18323063600ec1d9829b02ae04fc640870b11c629d23b5c7c70ece1d9419683230ed61a323efc9d30fbe4a2c48f47df8eca1d8c45291d1002e4a9495747c7a4e6014400787c58eca1d8c45291d08f7701243b287630baa1744196832903560e8459387b9922a32523d2c5e303562c9a3cbc15d05761dd62b2927d0c091c2626f80f886f3057c1358501020e0de436746cb905610e64008796877f194c2ee4093a37e024a0bdc17b14de293408c89f082f71f14559811518ed024e2e586cb066a1d9c3b285c3077e10e42a4865701261a1c342846d001a05ec6d844398eca1d8c32a870681270c8c1968092877f0efc3b287630caa1c221dfc5cb06460cbc09f87630baa0cb43d2879118ee0efc0539261120e2acc08a87c6877f1d8c3c88c770b960c8c197813f0f4a1b2c21c8dd7077e36f429487a71b890efe19a83be887301a43b1876519020aec2b28c770cc20d5c02487590f4e1ee4729871b0a5614844108e430eea106c3ef8c63087210223dcc3350a5e14b471c83bf88360efa3d3c3350162195c8db479191820a5c3c847a58eca1d8c53a8a6f149a1bb446087918522380a365c6610ec6172c1978323063604fc3dc803b0d960a6c48d891d0f4a1e9c3c8807d0f7629bc52689f1023223023ddc32306360a6c48d891d11c622846f487ba8f4f0c8c18d829b0b960cbc09f80490ed21d8c0e786370f4e2874631861f1a8e273c6e64a1d8b960c8c197813f06360a6c3d387690ec6073c31b80491182045c655861f1a8e273e0918d968f4f1da43b181cf0c6e01243b28a7514ba29bc526861f0f4d1e96191831b053600ec48d891d00d21d943b1807f01021e443d28a7513e229bc52686ed0232375a48ec7650ec61c2a48dc7650ec6172c2e1854b0a8e197438347a586460c6c14d87650ec61e9438588e28f4b05743b287630eb2320463b8ab30aca0aec38f858105c60454416814d0ee71dcc3d248e38ec61f14460cdd7052636b2450c76318ee2acc08a8dbd1b8a14a46eb47b98f7236c2411d1f50c8d1f1e69d8d550122342a3e2c11702262b1a3ddc5d50b960fc493947b9866a1da43b285d50ba20cb4191803d039a478c30783b125260e8c1b347918ec61e4450e47ad852e06c23d3c6ed1cc11e463b2876317922f0c7348ba08edf1dbc460804711c51dbe021804514291db619a85dc8d971d9c3b285d50b960cb4191927307e212b4365868c8ed708dc0e646cb846e024e0e68db080931d8c3b4832f0092172c1918093027e29c2363c15d02164a4409841f3839a1842072c46709610306191832d039a02563b487650c29024e3b287630ed233742b280930ed602543ac876719b6208c3db8c1305761c7c3308b16812b024c3b587910eca1d8c3b48cdd0aca0574024876719b61754197832d0156246c0608cc103e619843328c13012a18140208b8d02ea1b1c64892a701a20392363c7630ed21754049876b24e6030466085d12526483204ac7690ec6030466087910ba2172c0598095013212e20f9c7690ec6024c3b588230eca337415d85650eb21c7a04ac7630ed20cbc19485d1016604444e780b51826175419680490156246c64892a7012a05d40208b8c81cb1d8c3b485d5065a0cbc02480ab1236174419481111a0e00c44e740c18ec61da4411876519ba0aec2b2876719b61d64331871e812b1d8c3b485d5065a0cbc02480ab12361d9466e82bb0aca05742e88329026a33dc05980310222273a049c7630ed20574024876719b61d642ea85d10b960cbc1968785102a024c4e7850104d6042408380b3016e02ac660891b0062324404c83a3012a12e204cc34724e5025633085df0d9d024e02487630ed21754197832d25721d8c3b3876919b61db466484f30ff21e743b28cdd0aca0574024875901260c0412f81f301d22b242c385bb029e026404a8cf6812720543b187690126304c3b38cdb0eda332427986c70f8a1d9466e82bb02ba1d64191831b0622030407286cb0d2a07cc0748ac905b229ca363c7690ec617441978329061207c40f78b25171a04443b187670ed2336c3ac80e50d8e1b3a3b6c7630ed2024c60988150f8a1d9466e82bb02ba01243b38cdb0eb21754197832d01d603b456481f304be0b7c18880c101ca03440558cc1123613e40f881ef0d9e2c945c686c78bbe332a060c5d1065e0ca408840938f8a1e743c287650ec61da466e82bb02ba01243b38cdb0eb21754197832d04ca03044e786c70b4a13cc66480eb01da2b240f982df0622053c03480a712361db43b487630606024c0a780eb15911db63b187690ece336c36384f3199216943c280c1139e09943e2879d0eca337415d815d00921d6407580ed159207cc16f8311029e025c67b46c78ec61da43b38cdb0f0a03044e785d1065e0ca436380b302211b1e3b187670ed2336c132876519ba19943ac88150d9e1e1406089cf0ff2174419783290222177c3b187670ed2336c132876519ba199410a82bb0aca0574090804911421d642ea85cb0b86))) (q (q (ReplayFast.packedGroup 6 0x2541c787eb015a03fc0368bc9030a37ea3f5c0990eca1d8c19785d10b960ca419182430222230425c8c1713a6366c05c8cc48f731d943b1876719be01243dc85e3164e025494e47b9812a18de04c8e571bc61d943b18329064608ec6fa821f182d031e3b1876500921d9c66f8c950bc2031c6118d1e818f1d943b18c95012a1d9c3b4832f0baa0cb419480a9123e00cc59385fb035502563b287630ece337c4528049065e17542e585c3065a025400a80a9123e1ee4056800d0c6e325461185e11ada02446a280c70072205c72346378baa0cbc02b85d10b860c6c94983a30fd60d8c0ab92930c6e1d943b188a5012a0054056800d0f721754196832f0152247c04c876719be012456680ff04aa1fa4048806d17920614593818102fe178c0688d4500a20d523f5d29300ae18dc3b187650baa0cb419780a9123e02643b38cdf114a32d41b580eb09d22b3403787e99ae635b43608d768c6f1d943b188a5012a0054056800d0f721754196832f0152247c02b89d3006200bc64a8b270fd20d8c31b818525851fa605692c08f73015c94987b88f7712bc2408cc48f73026469387650ec61d9c66f8d1f0d8234ac27492a2818f015c3b28763114a0da426f8056812b1d943b1832f0baa0cb404a80c18152247a04ac05701321d943b1876719be17442e583290646025401f8011018232540638d9b009e0e3c25c8781998a1dae333823d182d013e04c8d9b0eca1d8c3b38cdf0ba2172c1948323009e08f460b8667198a12cc06ac65b2375031e3b28763007e030464a832f0652174408889d3011e015c04c876719be01242e58a1d14ea02dc66284b9071e27c406340c18ec61d9419783290ba204444e980990ece337c02480310f02349c3b58d06812b1d8c3b2832f0652174408889d302d6026402485cb0646050406a8a75016e02d46628c170972025402080431722328c0ba8347164e37ec3dc409586761d943b1876719be0124194831b19ee1e040178c95164e0d1c69f809480af1d943b1832f0baa17442e5832d06520c8c054891f00ae0304088814113a629d406a80b7198a297492b927281831d8c3b285d5065a0cbc054891f0ed21d9c53887bb0fd203042fd47e9865a0c6c3b187650baa0cbc054891f0b8610bc0f1863681831da43b187650baa0cb419780a9123e29c43dd89150ece17f42ef80b30676015c024844703ea058466f87590ba2170c30c87eb0c8a06144058c4f101a097c060881b0f121fa492b8cc509f21b34367868f255a199c2758c1708ba041c24589d30abe032453a4a718baa174452e92930741297602b87630eca1754196832f0152247c3b38cdf009232542f08c231ada347c0488d44922b1d8c3b285d50f8f1da43b385d1073632542fd833e81ab34dc68380911aa1015e3b28763065e170c18d805702ae2b3202bc7650ec6229402b800f0f8e1d943b185d5065a0cbc054891f0ed2170c2148cb500de35946b183fb0c6235ba02cc3db0072018202bc7650ec6015c53a803f0baa0cb419780a9123e1d9c66f80490ba2170c194811113a6016406a833b0f02325448a802f164e27c46a8806f196a477c21449158ec61d942ea832d065e02a448f805714ea03542e880490ece337c01f83290222274c19d8781192a0e8402c87691a0e27c42fe47818a02111c0fa81610bc200c405283890f021f963e787d481ab1d8c3b2832f0652174408889d3013217542e5839b097232546628031016e341a02cc0990eca1d8c2ea85d1002600441cd88c101aa325202bc7650ec6229452e87e5001a016402b891517212976056832f0b960c8c09e4a1d865e172c19180b3027927c605980990eca1d8c194832314ea02dc05a8cc5182e0d1c121817500cd273e53a80b5182d24563b28769036a1852471c0b70abe1e1a3b5c0990eca1d8c2e885cb0676121c3b548c181321d943b1876719be17442e583290646090c25c88a1982e199c662476b8972331231bc7650ec632d40248bc90c3e1d943b18cb50ed22f2431b80711add1486407837990021dfa0bcc1f5088e028204cc1790bbe1dac33087650ec61d9c66f8759065e17542e88329064604444e9852106f2026494d839b01262284008823891431d8c3b289d3114a0cbc2e885cb064604f453a80b7198a12c405884df001a313407c40998a4202643b287630eb219840bc85df065e0ca43b585d10222274c3b38cdf06f2172c1918cc50fbf02dc09e8a748a431d9c0bc87690bf505e63b5832f0b960c8c09e8178818f031c59341798ec61d944508c170ed61d9c66f88a500920cbc2ea85d1065a0ca429081110746274c64a92af0bc20cfc48f87df1a3e024c0548035006e2c9c0d580b102f200323efc7650ec617442e584b10fbe3312290c7630eca228460b876b1bd2148464a80490eca1d8c3b38cdf0bc2391c19785d50ba2172c2e1832d0652044468f89d3006a00c4593891f0356332c055817925320f6c40bce3d0a8e37242958cd88a4337a419d87630eca228460b8a7502ba1dac330876719be01243ac832f0baa17442e585c3065204441d089d3012609ac280803f002623046519299087e158c6658b270bc6391c3678815102e209440c87d70ff60f2c2dd8dc9074a14842a38cd8918337a43b587670eca1d8c2e585c3068e0f6c6628685016e19546c98da31b1615142948cd89143) (ReplayFast.packedGroup 6 0xc42651c3332379052e0ad814a829b056c0a640a382c2028a0a7c15b029d1fa63b187e88f8b1d943e24c918ece48723f5c1690fd50166009805886a700641a940cd856a0332643c01523e105e60b081788eff15643bf4c858ec24a3a364c3390d9125ae199896a9907142c92b4c7b88a2494a117c015045d318e31091ee815705a405540a982d202a209ec16502790d461998350814f05a4053413b82ca04ea09fc165027d0eee19b83ba8ca31da4328434f86660d3a1aac33306a911de19c847688eb0ce423a4473867211ca3abc76123690d36199834c86d30cd41b44367866a0d9a23cc33908f111ee19c847a876f0cdc1db411182ce04421dcc33707710ef619b83bc8dcb1d9c37247558ec61d5a371c7670dc51b863b386e08dbf1d9c36f46dd8ece1b720abc16302ad1d4e3b187548ea31d8c3a947358ec61d422b6c7650e6903162b680c498c30b2c91a47cd862216ec91e87cc8f871f0c1884c5f86221f3c3e6436b866a10941b54a75842629d423244318a520eb2215c4310b8210aa3d9c8310f65313600f8d229017111c2dd87fd101a202c9474c238672177260ac0ef25160212609c339162b19742ee4ae18a320eb2539c7670ec6012465985e1190d29c630d8c7693e327c45398a70951f01243b48765151d29c63b2876314e12a3e62f86eb195d179e547806f11d11796360869c8bc71da457085e50bce178c64145e58ed21d9c65685e51909033e00680cf01f12bfe60a8e5e95b71d9c56d4ae18ed21d9c57f4adf9846304c7154adb95be2c5457085e115b5308e20084031c3d305671584bf1c91304e1fe8e3e978f172c2e1854a978b1ce45d3c52d18ed2e8e28c84648fcb1da43b187e497231ce437a4b8d8a5e0eb2593c52d08c92b7e3b4876715bd2c960dc81b0962f073c0d94b158bc617945d34adf978a2b7c2f38ba4962709141094aff96262c542f08afe8c4f1ce43134acb8ed21d9c5d78bad0bc22e8a564c1b50c2129d634b86f494e71bbc376804e94e327c465586eb1951297614b81b2943b49d430849f18eca1d8c62e8c630dd231824e7c37306811886310861f009124766e6852f1cc1246e03780711515245629783aa91830fb430747e59746321c30e8c828f1b042c1c387e50f19228601881ef00821e6a40bc6770bb91fae10080a68fd3164c3ab46238b3213aa1cfc6230bc61a6a1cec39d0b9e0e7a3efc4510ad21762322c7610c891f1e0f586428f8b1a0c2b887348f771d9413c867f0dc105060b2814081c30aec38e40db81c2000c06d47b98a0a165c22585d88f4b0cf421e83ce8f2316ec565814e8f030464376820b212d1dfe0ae82ad022e04c23b5c60d258d18de27a8106876700540c0434982c2010c2b18134865f057415b8041026903363ae855d0cd21c7a060c21f044a40b204cc657067202bc24f8478812b09ac28080578b760334083404f812a013c0608057006e1f12027c09906520c8c3b187650ba2013c2e584b9198a1d9c66f876b0ec61d9419783290ba204444e98099009e172c25c8cc506461f7c6cd40c1809e004400787ea812b1d943b4860f0baa0cb402780570eca1d8c45287690ba2172c19183f1012a106c1b383a3252607ca04ac7630eca17543e3804f80ae01a43b2876300921d6419785d50ba2172c19683290646013c2ef83b30692030401b813f14ea0574055891f03ea111c947880f10021dfc05181790086328c04a86370222274c01880b7192a495c66240958ec61d942e5805706920304191832f006e04fc53a85d5065a1d9c3b4804f0156247c024815d00d21d642ef928f101e20043bf817900822e440218ca3000e0ecc2e880950bfa495c90b80de8c6f015c1a480c1006e34dc04c8d9b0eca1d8c2e58323065e04fc53a804f07661d9c66f85d50ba20cb419480ab0222341c48f89d3005e00c40218041164e32546518b9124ae485c450434981321d943b1876719be0cbc2ea85d10b960cb419483230026006400b81410156090c0888a75123e305c4e980b51b36341c3338031198a0d2464a40c18eca1d8c452800d015a18dc04c87650ec61d9c66f83290646366c06087808c6f1d943b1832f0ba20ca4059811113a6030466280b7143a29d2060c0990ba2172c05884b2812b308c027c04f0eca1d8c3b38cdf009217542e880c10bc20e8464a404f80ae1d943b188a506460c6c04a8019009e003401d829b19021e44063c91b1239013e05680990eca1d8c19785d10b960ca41918111009e04f411e89cf13a503066fa87650ec60c8c18d829b1b920a4464040958eca1d8c3b38cdf00920cb419481ab164e178c31b40578eca1d8c3b38cdf00920cb41948057012a031c06083b30f4a35b21d9c7690ece474a060c0c700ae02643b287630ece337c19785d5065a1ee406a87e90182031c67280490eb2177c3dd8817076600fc0bc8521251d205e23e8095018e358404c8d7311821d943b180cf19fe274c01883428f7702640638d73012a1d943b1876719be0ca41918cc50cce08ec60b47b9818e358404c8d730eca1d8c2e885cb0f7635a21d9c7650ec602640638d73012a23043dc8acd114a47440638d330eca1d8c19785d50b960c8c09f8d5514ea04540218cd919460ecc1f847b9865e4982063c32f0b860c6c0ab87650ec62b3406380570baa0cb419787b90152247c0378cb506c6)) (q (ReplayFast.packedGroup 6 0xd8c2fd81ab039205dc1f8924b08d239246b68dcc8fcb01243b487650c22183c932818d25160cfe07a808a83e714a423240498ed201243b2832d06464a4c0f9876900921d9446092a480932b6c2ea888d0b86109c0248e3f1c3e38f42ea85d11a360e841bd87e4818706e46934049818622340248001067e175456d85d106460c6c1d0835107820a6c063891d075520263e385e3a51220da061c88d00920cfc56d85e31ade2b7c2ea85c3084e0c8c18d80c31cc22f1c14e89f08bc70cfc2ea85d10bc6004c1f683a106a1178e2ea888d0b862b6c21392950111030e19987690eca1d8c30885dd036a197432c8e4915fe11940d8851905021c2a024cadb0baa22342e184270ba201241d087e48093287456483fb067e175444685c315b6109c63185e30312030c0248acb14e5030e0e881d319d2318c3b387630eb2174419484430c3a032c6598811100e2024134923b10322ff40618ccb02222dd44dd82b904d6317a539ce5b06460c6c54745e38baa22342e18adb084e318c56483fb06da0cfc2f1837b14e618745658d2f0dd20eb2565c7670ed232b419987650ba2170c30786111a3e17741f6865d0cb2485c2758bf9194a19943488e6695930db419f83330baa22342e18adb084e1da43b38e2915922b2c539861d195a2ea468f85dd1c5e19643608e3097530c8c18d8e35151f0a745474ac98c4228763b4876514390cfe56485d10baa0e6444685c315b6109c19f87e495932b6c4468e131c7e38ac72a8373159237941a087690eca0f041e386150392351a564cd690ed21d94564816e974b00e41f083ba95b74b3460a91e3111a2e922f1cadb0c42178a5d2c5d10baa0e6419f8c4d0fcb1da43b187e50c422e9430d8ba8a59b478c95252cb837205ba626cc4d1c55305619b83230ed21d94308832d0c1e0f840e685c30baa2234217803b031205dc0068c1503194b261498212a58f09cc37152c582c21fec3fc877d1a96028c184810aa587171c2df850f0a12496a960c5670a954aee04192b4a57300641a852b783c607e40c552b585ee055a6b0c27b0221357e6af8d610bb14ace36085eaa563023404381fb83f602aa957c01f1d694ab60bf81b503614aae1b68368a553142408852a784d24942951c24503154a7e0d1818aa53b007c7485299a25a4a3e00f8ee09a0f341c0d8528d858a07dc19852819e5a121c7bd4dc59b8a3704198527f8d8217ba93ec4eb01f149ce25780d8a4df3ef41ba8e84a4db0dd475e526b889a0d9a931c1a30311498691487429aef14ac6bb525d802246e292bc46124a70db425d8368a49f2c4c0c6406789be49e41b4844b00cd14e60108e8280cf0da48fa83930a71018e033800100c5490e20991baa47b0bc40f147e98e1a1c1c17a87e8a47309cc370523588260e441b3522b803e3b3a90ec01f1db9486600f8f0aa423137c1b44cc986da332229fd1fb08f114e629c853f0bb1483e0578478a41b004c1a85207893611dc8fdc00306a947d632e847aa3e3069c8f7c24b0315477e1fd83a8a39b076c8dfc1a5031146f613587cca3770e2c1b351b7871e0d9a1a7c017069d46d60ea81ae9cd311241a84e5787f60d82729c7a30621391e3f087fa9c870e3c1b44e418a0e1b8271cc3330bb938961b6847d2495386667687429c230064701c52b1bff0eac23183c108fa0d526fdd0b100423e9a6fac245031e062a6f4c3811d6d378e360866e9baf059c0b180f89ba711f42304dc98462481a6d6c221041d368e11981829b3f1bdc2ee4d9b83b6365e0cf81889b2b0fac1aa4cc999920d9a6c9c2450319362e0c4818f02dd35de6588d73875a337625d8cdc9adb14ac8f583669ad3063c0c44d6583c206226b1c42506cd355624284609aa306346a2c1cf035d34fe1228d3b8366073c0c64d3786da0fcc1b347238caa1c8c3864d33843e083a695c2910425349e0b781af031e348e0e781889a3f0ccc92c4d178522342e10881b1042a341e0da818299ff0cd492c4cf789021182676c7ff1071339600c835499bb0fcc9324cdb8d8212143374cc987e60ea2661c0190305330629583ac996314ac2324caf8c864a243fd4cab83f602a2654c4ad1c11323e170922a819f02b4067478d89fe1e3257cc15d24c504b60ae812c92870574936493b85b64972450c445114102560af80948eeb05743ba48e38eba2be23c5c5590f1520c619c924e904b13ec47148198ebe323a406c93b1285200e0ae91fa8f8f1d843e3476b86661daa31bc15f0c6d1e962ad87a481c31d7407047b78ebe1eda065c761019518160ae86048187030c02748018ece49ba3fec275241d1f3e3b392188d9f1d7c36746cd8ebe1b32099c15d026504c60ae8130825f0574097413582ba04d23a0c75b0e811d0e3ad8742813f058404f47198eba1c62052c161014902860b080a08c831d8432046478ec2191a085c15f021504160af8104820f057c083410382be040a084c15f02111c6e3ae871a8e3f1d7438f47178eba1c5a38ec75d0e39190e3b086428f831f3c3e047998f9e1e623e9c8010fa51e8e40087a28fc320343f047d9901a1f623dac80d0f691ebe40687ae8fe320643f847e790321f9a3e8c8190fa11ef640c87bc8feb20943fa47d7904a1f5a3f9c8310fe516ee40185ba8ff71ff42dd47f98ff616ea3fbc7f90b751f2e3fb85ba86231f2c18847c98f92) (q (ReplayFast.packedGroup 6 0x60c13a817e9bcb0e041a04dcd88ae19426dec1e1031936c68958375223935be2b783309adb05fc16281809abf13a407d4d47889210b26a2c6b70d7a141c3724d2f8b3a1d4a693c27b01ed346e1b983429a270b341524ceb8a0a1f7a5d8cbb1258d33a61eb838d066133562cf842b085a112c07a836899a3167c2d08638999f07fc15f82a49997121c1a14cb383461802656c4af190e12c2652c0190592181c3e2835498c7184430982c90ae615b2626c44d0c5a07f43284c158a06300e2cb833097f3091407d4bc78a860ef25dfc03b07792ece91c8bb18d4a17725d7c6ab24712eb628386e2975302c4270865b08ed1f3e13e87ce974302d431b4b9f8aca09a48fc871d052e04ca5bac6cb0e392bfe2cc82f50d661d4256fc3d907752b6e28a827f02212b2e10480aa9593141428980fa95234a440834a8f8a2a1b92546c94b15ce02dc4fa4a8787da483253fc6490c6929ce2b4856f08f128b63248612943b069c126818a8093012494640678092019a3efc0490fbd1ee602487b88ffb012492345d980921ff2160c04905810cc602485d8854b012419842a385260a5c805424185460c4c152423f84820c7411f49f1897e0d82460c8c1158927666028981016e28b24ebccbd181e02e44e5491d822a292a48ccb9f17421ba45ce491785260842489c51923ad2446242846291d712141108c0291d30b9c3a148e7a44e1d0a472ca57156e044c62c48d193ae2a0c08b8a7e919f05e43be8794919b073c927469d8bde37d434e48cb84d61404366864510374a2440d48c7803205fa460cc75022629b2458c18501ed22ae0c78170915314ac231488da4761fe240cc4810685203601d808c901307540d947e58dd22aca3e3c03907b60eea3b4c3a306d11d9e25f84608ecb1a3c3a04763802e0d423accb8f02951c560a587730b75188639c86988bcf0a4c0d945e3844a05c22eac1b924ed174632b8c228b9714641d545c38caa1a1a234d2a3041d0ffe66a86eb18e50fde2f1864287631b0434c432d89be11ea024c0491b620ca60da8d44818f0cdc2ee407384d21fda027c3c108fa3392024c049066a17740278a1d0eca1da4307807307b2063412286210782031c31083a91a5636f2063c3a91be101ce0278a1d0c4201cc3b487650c1e0f0406383a91c15031e0248a1d00e6013c3b487650c1e17542e885cb0b860f8406381d51abd0c8e19f926486370ebc2a240d589d24992049c4e906d101ce02480730eca1da430783e103120cec30883350baa17441968323031a07340bb929307460da41b380f30125031e01d841b252e0222039c88d00920cec3b287690c1e17542e583f10c22015402d8051066a003403987670ec617542e184e90d764994077832880e7012419d87650ed2183c2ea85cb07e2184402d805101aa01cc191831b0cbe0a6c06340d5866a4792039c33b0ed21d94308860f00920cd42ea85cb00e60fc40e4805b00a2474406a4329810a10b2039c7650ed2183c1f08611065a0c8c03981cc81ab0ca41918d1280e71d943b4860f07c2194c32a804f0c220124039833b0bbe0cd42ea85d1031205dc0ba83a325360d9c056809387620032039d2930126396c39c8e58809f223402487650ed2183c0278e3f23c6384c6c98df707821d9c3b280731cba0d1423e868d0123085410740738782017472492790162137c1d7847508fa0d1202ec4810689013e6c983a5009222343b487670b96170c02e868f01aa19643298e491cc215146fb8e5d0a5202441fb804f05ca0ffc0398465199e1614223880923f90ffe172868f0ed21d946238cd10d62111c66387c70b0a201491391fc809f1d9c3b1804f19ae199410743f7911a012402e80d51c92196473085290b960e942e185450ed21d94308860f0ec60fdc945891887ef01243b287690c1e18441d2805d111a035472486591cc214a41fb8df70dd6084a1fbc5cb01aa170c32c85450eca4a2c48b40918ece1d943b18bc3177e2f04039c6eb23a901761d2888d19d61da43b286110c1e01243b387590baa170c72f8469085a35bc8f6818d03120d9c93284bb24f203b407a8e4900ba01cc47288eb11d222ac47383f707fe140404886410bbe1b043f28e5d18f6332c3464091901e1ffc2ab846480e722343b287690c1e18442ea83a50b8611a42168d6f23da01240c6926501da03d402e8ceb0ece1d8c3ac85e707ee0ffc03988a91196234446688cf05ca09ac28080908bcf22343b287690c1e18442ea83a50b8611a42168d6f23da01240c6926501da03d402e92791c9212ec3b38763118e2444458891304d614042f38783003a04222f3c2e70b1a489c5c78743029614bc232409183d61f1c402880f1022489c38a405d8782203402e80710751017667587690ece1d943ac881907ee0ffc2f3806f04d614045468a9103ea190c40782d70ffe04242b2809113b201746a348198ed21d9c3b287630eb22ecc5d68bb1175e111c0fa8643100a203c4089227150e09ac280858d05ce1c5662f87ff0e2a1d0a3f2c7690eca183c2ea85d107da0e8a234c7e5009206240c6888d1cbe1da43b286110c1e0cd49458469103200dc02d808501de003240cc04906d20db40c783a50ed21d94308860f111a1d9c2ea85cb07e231ec7218e5519961a3493f8e5c88d301241d287690eca1844307888d0ece17542e5832d0652) (ReplayFast.packedGroup 6 0x111c15685d3064e05643dd86e324724b9c562870b0bbe1984735871b105220ac94487ff0e7e4a52981c5d30b8a0c6435492db24714c062e2831925ff1d543a992fd8cb21c3297dc71b15894be6018844525ef042c97ac123014924ae01781f11256042a979c36307414bc63408a6093a3274412352ef8ff21fc426352ed82c6059408c81170dda27ba975c16902c6230c0fa8aaca5d3058c0b28aaf022a29223e3c16302ca1f1a536c16902c6230c223843b155a18a4552492982c605940b38929022a24fa535c1790246041a147c16902b205940b38a4514da29ac45f893514d20a1c147875d04d607d42238c5f1022190a561ca6b02262b0a973c1130aca2b124a3c16302ca059c4a38113126922363af826b0a02223436652e584ba4b8e729814ea5c3058c0b286ef0dd6230248ec16302ca1ba43e3c91d15610f6e1ed80130f8e0ef48e887fd06a14b7e25f8d54a1eb492c1b68e56a0534a2c19847238ad21c8a810d0212052120c87a50218902121481047699a1a1da2068c27701a24b7628781109bfb07543124deb9bfa087c6f552dba4b21d4294dc4f10b0616ea8fac2790d021b92100c2010155365625084a7066134f61ec83bc9a2309546de4d0d86d2112c9324cf3858a08e20fbc2cd03ee0732652c6590e1d30561de844924092e4e32a87210e192dd60e492a507da2a563098ca50c2d29ce24e8e08943316843a849f9802636524cbc38d249525a6224865d14e619748fa8c1508f1253e248924a9283120c231435386660d4a486cadf0b220ef2484c38f0bfd23ee0d185fe918b073c31348bb897603e2458c25501ed22be0b48163010d1c260b481630e07106c043402986ea00a2302c21d04210a860b1816701621c22072c13102962e3c3c7402982d2058c0b28167000634f4014800f054222ec45788c50c0a02dc4848dd701ca242c08a92d91b5d18160b481630542059c4578165117600a40078d3d0006340c6eb860501ca24242af84fb01ee0bfc4588d7902d2058c462816511760c6408988fb0e0624342c6801d029d24ae6a58c8a91631e743cf91f91a9604d418281068e071acc38142ff85fe0c0437fca91026918160b48163118a059445d890b022a35e2150c029001e22c468180230052003c69e800302c605940b3892b128227e408a89ab12d2157c014800f116234f46c089f902ce058c4a08165125604540898997143226ac0088a9505421bfc4a789ad105610e430242a182ce05944958163128227e4089899706420c641504a95864e0c842e681670cc212041218d8f12ee150c334856d135928660b389ab02ca24ac2e285cd0a961b9c37f89ad0c0a0aec5ba49f98052003c4588d7892d3059c0b189a701ca03e24a7c6e70dfe26b4469c2bb0e3522c60148d3d1162059c0b1894102ca24ac001800102d2234c4cb81131a120094035894f1aa64b7407b48d380060044007816702c625040b2892b11a626ac08a800102d2058c190806b1aa64a6c04248d382ce0594495832702c60c8407c80e5134e02ec11c8976916334f445880231a2122c696c8001000600a4008800f116200bc469832702ca0c844b48d0e9163058c0b2816725b227e4458816502c6277c469832702d20c840428a1900da35744b4c239043a288a469c16902c605940b38d0d005e03dc46989df13f2061404289691431234e0b381631a1a03dc0178169016a234c5718a95030a02145c9896980da3562469c327064208e2014c969000600040b4816302ce03dc96d8cf3003a00a469888d325bb061404252db92d2008c67952d5805e33ca4b4c16902c6059c457894125b64b544c38969030a253c0128cf2a5b7000c0b1816725ad4b6605b8342a5ab00040b4816325a903962e985cd01c94b5e12280f6a5ab073c03680851a6134f6001800102d2058c0b28167002633cc69e88bb13be24ac01789f901ee061404292d7143134f60098cf31a7a063c96a4d3d8026005c69a801900060004193816902c60c840b38d3d016a03dc11c88ef152a2b8c0c2808517264b5e0368d309a7b004c00b80191a794b560098019002e4b5496b8d3d9a6a0c641958327064234f40b382391a8208744bb52d79a6a0c9c0b48321016a00bc11c88eea5ab34d4193832102ce253c05a823915c534561c083731a294b4e13a826d03154b4616282c90c2d4b3e24392cd87020d0a952c0110392060a94dc1dd053519d62fe82790cea08f294bc26d03014a560fa84470c894a4e19a83370c521134213477184d61404084877101450f161e183c50ff14a362968462a517142c2818368a49f15342a58591248f135c932520d8d7a1adc26886e4a3db16f42e4842ca3cb071c0e082a4837f06fc0e282a4a3c70e341b451d580320cd41ec92b906aa17743078613071a0e2c2b88677038e0cc42b684170df60eda8e8c03b08360eea717c33506c638bc95c856f06a544766e6926b0ca1399e1b392650a0a0e8a730c1fd189a37341b3476b8ed61a3272fc41f07753976127818c9cb7062c178826d0091396617d85a102ad3956138818a9c93068c71fc27303151c0e2c987030ea138f6288850d06a538d62ce8e3185ea1d42717c7b90b2e0d4c28183309c5700641aa83bd2572142c2c8856708960cc2714c36724ca33ae2c78cea9c3f02b48f34e13878e0d02705c59b256937de29484629be3))))) (q (q (q (ReplayFast.packedGroup 6 0xfc419983ff0cba19646e28dd10dc219dc3b78dd32496005c6aa8d788edf175c2e683f106da210233bcdab0bae17341f88dcf064e058c1908167097612fc6d980f91c860da40568dc718f635e411e86c111d510fe0b1861d1b72022c5c98dcf0ba60c9c19085cd06560c640b386770bba19746e2843f0ede118425d80f9000602b4259835490831a746e3838f24ce36ca34ec6c10d391dbe23e84851c1235e221fc08b172618746dc8dcf1b5e0f1c21f46779b9e174c2e68333067236bc25783c7050a223a30ec08b172618741de83b70002001c33b80c68e27087c0dc81728cef197432c831906420c9c1958dc51b9e174c2e2816302ca17340b380f9097613ac1b18d5506a249cc6bc461d81162e4c6e783c107b236bc21fc28506890ffe3868d9f0e1d0a16193832106560c6423e8481090e37146bc865d241d04be32d84e108f5022e2e2831911fe0a1421f808b0eb219da045c8ff050a022c6ea85d30b8a0c9c19085cd063215b46e7812f1ba21d44370828d1b8e1b041ff8cd6887f05a40b1800910b621bc42080850c3904be045868f1b9e0c842e6856d050a375447f861919ce174c193843f11fa04bc31981e90c921b943b7816302b2059c555899f18ea31dc63982e70b1a1c4c8fe826b245123f639b8dab05261bd221fc76f17390a1619085cd087e15b4142443f9baa23f42e28319087e1d661df8750850b058c6ea88fd0b8a0c640b38285025e1d443ac85dc850b022c47f8dd50b8a0c641428751120623f42ee490382c6059c3ac461d80da354a142c6190c3a373c67385d3064e241c14286e5051b1924319428583d2058c0ac8167120a0a3414286ed13a62b3466f858100da240c0a6490583d2058c0ac81671566268c6408c7f0b0201b4171814d0e26240e1358e528c3b058c6e785d3064e1cdc377857f0dd2246455882e500da05343d1883923fa1a3c3708902811723fc6ea85c50642173418c8753025e19dc2b6861d120a022c48c86ef120d022e6e585c5064e05a40b183210bae0cac18c81d51aa6022c9868db9084e021429480071b8a196c26e847a920b372c6e88739120a241e48c86ed179124160b18dcb0b8a0c9c0b483210bae0cac18c81d51aa6022c9868db9084e14a41508dc48c3b372c30e8dd10e722f0c97b81d5075a354c9868db88c3b373c6e58ce70ba60c9c0ac85d70656059c3478dab052624644cf8c7518ee0b940f4861d0e2631c432885df03122b1c4008c72920705946e58ce702b2059c63a8a4b134231f42ac86c10a02371c476864918f123fe6ea8dab05262c5a3acc6ad0d5e03f233bc12f02c63754330843f11fe194c6d58dd105262aac63b867705ce163439c8c71088e1b2c3ac88048d9707d4321467782ca291433b8b570c12182c63a8c590aca0aec02186ca8cef05945228677056e01043038c750aca1b2e38f86cb026523fe21f88ff0ede375247fc8810bb910fe21f8daa91fb0c9c190832b06320cdc19c930e91db07d42238cae915b14048de47c58e721a7a21fcdd5087e1ebe14981b08e0700e41f083bc887f3754149812f064e0c841958319036a07bc33b843f1a720f846dc851d0a52371404c8d790e060adc09987950f5e18140de470382ca35e46ea8327064229343748a4b123e369c11c821d144110fe0b2843f008221142ee4677836a05a40b280631a7201140208a3e887f0c9c190832b0632194c32b8dab1b8a14a46dc831902c60a4c2e985c502d2059c21f92052592091407e818d09d61c0c20c92b6887f058c0b3800725ae084a097cdd5121e04bc6d5816902c605940b38293118622b445c890711da16042ac82e7016a0acc072412f864217340b181651baa05a448789050ada19dc67381590656059c3e28dab0526230c46b88ad117223fc2c0860d0c12156427d80b711fa240c6bc843f046e1fdc0e691f9007e04ba487cdd502d224043b7c2931b5519de0da81651baa0c9c0b483210b9a0cac18c89050ada19dc6d381b91a72018c1f08db90a52371404c8d791b5608e4149821d11d919de19085cd02ca37540b489050ada06d448f8d390cee23f4023876f0dde22e247ec8fd0dde243a33bcc871af205a4482832706420cac18c93171b720f646d780c70cee195c6d58dc50526120c47f5317864e0c8419583190a5217446e2491f864217342b681651baa0c9c0b4832b0632018c952801107c21f1433c805f1b72001c29484791b89241648286ed0dd2241a482c9050dde247a98ac03116a14c4e0358d52a61b00ec0b48163261924ae133892aa62314a41d55267803e3422563c26b0a02499a3f2c7e50dda1bac56347e58fca2aaa987cdc50a5236e297bc1cf02d2058c1f9808b25ed4c360e78084a5ef01c46a94e3ba5064a8497b4a6b82c60d8c20c8aa10bc238ea474c58d11d1049e535844703ea1f34188812705ae041a535c1f514d54c2e0fa850104d60aec9858a6b8292051c188837905ae29aa985c2bb0aca111c0fa850104d61f342dd8145254205e40918094a61322040b18aab02ca0b9c16f817b26063082983c2d706f213fc97c53058ba6058c133826314f22a6434087cea5f7174c1938163107620b43a0868f0dc2198433e92faa5eb174c2e2832706321a9c96dd2db0dc139ae981817a8e7f099c0f8802f062224ac1bc92f48e37058c0b2811310b64c0c0bd81691192) (ReplayFast.packedGroup 6 0x18ac0ccc75324261d52039c167133e0c1433b85010ebe0bfc0a4812502d224040ac81650bae0cac1e685df0ca201cc62f8199105a2d5c0208d4900c6181c44781298aca1c7a039c167133e0c1433b85010ebe052409281691202058c555808b02b205940f781e916ae2e74094860b0c56223c62c817b0aca1c7c220858d00e50f363af88e30d9e31d440f860918be07bc5ab430585fe052409281691202059c4cf808b0ba60c9c0ac9309060a33bc37285df104631c44008afd005e3492182c08b26120bfc0a4812502d224040b3899f02c62aac440815902ca2e4c3ac817b0eb60c1463881f5024e317c2d584fb105a319c38f867d18e90c160b18165011622045c9875911fa05ea17fc149024a05a44808167133e058c5558881011605640b2830d04ba09ac13183ff0cee2f7c981817b0b1a0bfc33f8681111e319c2b284fb016e1c7c3ba882b0082010c3ff8b5711ca111c3058c7085ff059c4cf826b0cee09741ff88810ba62eca0a4c167133e22042e986610292097413583ff176619da0a4c3210b9a19840a48c750ada059c4cf88810ba60bfc05980b718ce2c5425942ff82d224041e68b5703de04940b3899f0116056417f85b50b561404197867708724c2418842ff86421734330814918ea15b40b48901079a2d5c0b3899f1102022c2e9816302ca228462982ff0ac6157c4728c67068e2c5425742ff82d224040b3899f079a2d5c548832e829305a448083cd16ae01040f78167133e159418286770a0209ac0a480b305fe200a0a4c3050cee198c633866517be059c4cf826b029205a448083cd16ae01040f78661024a022c2e983270642173412184b902d60d1c0de8c53260e1ec2182c66102d224041e68b5703de0c14638875d024a059c4cf808b0ba60c9c0ac86e5261220042f98afd18a6099c9838310829319840b48901079a2d5c0f7830518e201040b3899f0ba60c9c0b28c5900c6052433b880125aa2bf20a4c169120211041e68b57008207bc330812502ce267c0b18aab0116174c19383210b9a1994331850104d62f7c63381490166090c25c816b06761f6a0a4c5650eba200c0a48af8879b198409281691202059c4cf85d3064e0c84094888f0aca066418481f103ea2bf463888010c1619dc62c86650a02010c5ef8175048602cc37f41998252223c2b281691202058c55585c50bae0c14638860b18b2110402181990efa1f6405083cd00d201b403783a5173a31743cdc62d085906660b489010252223c1828c710c163164021812502ce267c19383210f2a0d240cc80b3047a2f7a182c5650eba04940b4890102ce267c0b18aab1102022c2e9832702b2059498584470cee1b9498485df190a203c408928906f2317c47f825d15fa0ffc3e7930318a605ec27f858d0ff504a609281691202059c4cf86090c1a31c462c80430ac604a43ca813501660c1405a8bde860b0c9c190823c825305a4480844703ea17142eb877d0fb24a240bc83cd0c8601a420083a50c3210b462e412581160c1418382b702520acc09282bb16ae2f7c63a860918e2292c0b48901088e059c4cf85d3014a1e6c1bc84fb0a02203c63386770c8e177c8fa4a4b82d224040b38023133d247e38f844100e5208e0fa8447104524660b28169117e291404581ef03ea28443048902921f181c48e47d78882010c3fb87d70799242e0b1816501162e4c48388eb022a21443ac817b0afe1d6c0b488c30ab224a4330815902ce19f433f80db154e2a4c27d80b704c6242a475c08b120e24a45c9866102d2058c0ac816502ce211445c89dd0eb216040bd875b11d619f433f80db148628842a984fb04c602e4485cda10a5e14b46c4848d0e061fb49178d3525061fdc04e810a91d7058c0b289dd05ce16040b488b91252174c19387c7123a155c38b88211052489c94487410e861a3c30c86e30bbe321452385f511d627da483cb930cc2022c2e9832702d2058c0b28167022e046445a884312421d640bd86ef0afe0b6c48389ef055e1c644108829244e4a243a087430d1e186437185df190a27ac2fa88eb13a9241e0b1816702ca248433e867f01b627944ed80b91b4124160b1816501162e4c427875902f627a416c89470cc2056414392e1052a19f433f8a611456098c05c9251244608aa481c16302ca29a40898ac09183058c0b2808b0b8a0c643a8817b0ba60c9c371894702d219242fa85f31206230401780351215240e0b181651402044c53c48fd877e23f247fc02f04ce02940948c5e91fb174c19386e302d224040b3899f0c9217d457e88eb805e23066968d290e7234823acc5c506321d6233bc08b0cee31ca447c08b02c60594460486f85b61d02420c5d3064e0c842e680b3016e02d411e84b317b51dbe0898a2a8cef058c0b28ac287ff022c0b1816518422a6c08a8a30850b10bc1db408b87fe34e404582850cb21c34909816902ca00240028676850b022c60982848cef017c3068060850b0a140b1816507fe34e40458b931b9e05a40b380fd048a187433b805f0392369c6998daa8cef001c6eb461d82c6059c00180f8850b174c2e284eb06320c84193832b1b8a022c5c98dcf07fe34e46e8861d1b5e0a1495e461d82d205941f68a8700c60db41c781c91a12371c6d3843f8d82064c2f743ff81162e4c6e785d3064e0c842eb85cd06560c6401f861d087e)) (q (ReplayFast.packedGroup 6 0xc440783790fa6028c0108386828f058c0b292e9023227b204bc06d0ba60c9c47586e080e701b42e9832702ca01cc52488eb100101ce036808b0ba60c9c0b18165023227b4483880080db022c2e9832702d20594039884f148a22fc03681f103ea280448180970cee20042fa812b877e1b8a04bc07300da022c0b28a4502d222fc0fa8903012e0c240b389350a020424039806d1232223c0b28169117e07bc508808b148a07d4481860b14ae15842208307061e058c4f481590f0a352c13487f90e3a162c0958a5a8137051c4518108812f05940b488bf03e228040f48a1b03de28440b38935064e175c19580310136025c52785f7035619440e481e11a610a1e280826b1b6d05262e283190c5e049e6cf875280db05940b48073117e058c4f4806b00da05940398a450116058c4f482d902ce24d442781590642173409386e7050e15b43ac817b0eb6163448283cc824f05940398167126a05a445f802300da05240b28073148a058c4f482d902d222fc2e9832702b2028c1bc812705fe19dc370828f0f762e4c5158cf105520c4217fc16502d201cc45f814902ce1dc449a412782ca05a403988bf0292028c1bc8167126a049c3b88676824f01b40b28073148a058c4f482d9109e056414782ff06220aa45158305024d0bfe0b28073109e022c0b1875b0cc633c2147c16702ca01cc49a884f04ba098c51c8a2b2606049a036c14902ca01cc522808b02c627a416c8169117e0a3c2d182ff065e05ec036840501461ddc1fb92270ec910160b38165126a05a401188be87ef0bfc0b28073148a223c157875d02c627a416c8167126a174c19381590ef20de413483110e3209ac33086e10ced01b60b1816500e627a40b488bf06560c64034806d1436078c039816502c627a40b488bf00de296c0368a1b01160cbc0bd82ff0292291430c862d11d20fdc481432f82ca058c03989e902d222fc1978a5b080a01b450d862f260110160398165111e0a3c0b185a3148a0abc3ae89e905b2059c49a884f02b24b9451c9303079b19dc13592e2865f0594039888f051e157453081630116158447285a3148a0abc3ae814913d20b640b3893502d222fc427815900de4b9451c93030cee09ac3e4877d0fc2028c0508031007e293c63d8c83074a0d5c20442ff82ca01cc522829701150a3e0b28073148a223c157875d0292058c4f482d902ce24d40b488bf109e022c0ac82ff0dd605ec0958a5b00de162c97288ad14724c0c33b412b8dce171418c816302ca022c4478073148a1bac0bd87510ea61864427812b051e0c1635085dc85ff05940398a45055e1d740a4816313d20b640b38935109e022c2e9832702b21c74410882b105a489c62f825d04d6098c51c867714564c0c0bd858d0e821ffc34784fb25e21b820a4c16500e629140b189e905b2059c49a8169117e213c04585d302b216dc2d68441088e10ec472890314b6182c303888f142604ac38e882d18be099c12e826b140228e433b85f5176104ae04585c502c6059418c86e70dd604960bd86290ea501ce0458073025605241458124829305a40b1808b00e6044c46481650ec21d744818ac50c0e182455b80630086338a095c16902c6022c0398113119217140b2831903de07a40fa88d11516240c304812b0c564bfa095c16902c6022c0398113119207d4481816503de2344304888f0e161f941488e00824b058c04580730226216c156894702b2059419085cd024a16942d584f509f6140427f8abf157619dc55a92f5260a05ec62f92fb0dce4b8433e856c824b058c04580730226216c4a38165024a09741358263153e19dc54c930302f6049c44792e70e164b84070882b1042489c0958585157e1aac460871b120504ae0b48163011601cc08988c902b21ffc223874112061a3c46041278ba60c842e687bb0cfe32942b6412582d2058c04580730226232415689470ba605640b285d70f92317c92883110fb24a2441691f9260e2ad4092873f024e04ac3e692e70ac6157c4728abb0c0e0d1c48183a30bbe208a095c08b00e6044c0b18a79156a05a446482ad0bae0cac2d1812b0c86240c2fb86510292223c38e87e50c5218ac48d8ab8829305a40b1808b00e6044c464894702ca182430388d1156e010419792d9079d04ae0348163011601cc089885b0b8a05942eb83190c32101455c842f06c62afc2c2817b0ea61d5432c8d9f0e19049e0ac8073055a49440928c5f105a1f24944877d02d2058c0458113119217140b28319025602842d1804100862344472860d0c16223c481871d0d961b9c3f286190ea504960b48163011601cc08988c9055a0594220844711ca240c303860b111e23440208b9e80e7022c0b4816302b205942eb832b02ce2204555899f120204940a482ff060a19dc3af850100e62e4c3ac817b05ce049c63883cd0bbe194430c868118ba31345ce81e900da1f243da81d68d0305640458163155605a44808167133e0c1433b875f0a020bfc092816500e622045c9875902f60b9c0938c710b1a052421d806f025607bc5ab8609111e15943ff882b0e3d04ae3e487cd0efa04ac050407382ce267c18286770a021d7c17f812502d224040b18aab1102022c0ac8165064217340398c712616049c63a82e70ada198e6cf817a80e7058c5558881011617140b2831900e60b9c171817b173a) (q (ReplayFast.packedGroup 6 0x28fc2a98a4302d222e40178a4700e624a4035809a824b05940b480231171026e0b481651172111c0fa826b0a02174c2e680a30ef60de46a5880f0216321405985e109720d1c51e404582d20594036808b00e2045445c802f148e111c0fa858100e624a413585010ebe05642dd92a10046026c051402f82d20594036808b00e2045445c858100e624a413585010ebe17140b181590632066401789f7024a16ec3fd87ff25424a0c3ec882b0292281c0f78045147e181c0a387c714261b9c37487cd02f60b8c3a9862b142d05260cc816902ca22e4494826b0a020c9c190832b0c121f1c3db8a2102ea090c059810b006206ac2fb8a3c808b05a40b288b90ba6175c0f78045014a0f3c018833b147a17dc1d1414783320594305860714261c743e3412580da022c038811502ca00bc4fb8169117201cc494826b0ebe058c220843b088a28fc5208a3d0c1617dc503814703de05ec173819d012d00be045806d022a06640b4816511721604039892904d614043af85c502c6056418c8149088210ec51f8a410c0e1f1c01786e70dd20492017c11502ca05a445c8159125216040cc8149088228fc30387c70c16284c017871d104e066e6a58108833305942ab85550f8e181c51f4149805e07c4070c09b0b764a84051409782d2059445c81590b5a110451f860b0c0e284c3e38c5f105a1c72038c073011601b4494826b0a02174c0b4816302ca173446189dd0ab201c453b802f012e05ec070819d0882111c5518aad0c16181c468870b056e01046a688250f0e0fb46258aa6812f058c0388a7702d2230c039806d0116171418c80970882111c5368aa3155a1d543a9860725f9025e494816302d2230c01781f102ca27742ac885104d614043af81590642173471d882d0b76149c04b407182c621440b488c3011605942eb832b00e24bac0f781e911a22a143058aa3088203840a4862b0ca101c6036816302ca27742ac8169118601cc045892904d614043af815900e205ec2bf819b154206640ce80e10882111c21d8aa3155a2a943058607189a23443e38a85056e1c7417292a681c3022c036816302ca05ec0ce857f13ba156403989290a021d7c0ac83210b9a1ffc41580e10f8e15b4387865d108202520cec3210b9a1b9c2b6891c8333058c0b488c302b2177c2fb8198833700c422281039c7616ea038c06d02c605944ee855910a205a44618073011624a413585010ebe056408180710bbe05240ccc80b155905262e283190c920662038c16310a205944ee81691186174c0ac85d7065605245568651028e1864536862b154a1f2c2dd8a8523e64a849418071081a4be41ab819a829317140ac831911da18640cc410382c62144045806d125201cc2e283190b4e14942be857b154a2aa40818147155a06743aa87530d5a1acc3868149031906760b1816513ba05a4461826b0ba6175c30c8a6b0d96203c983819b87422a820a3c5d7065618a4328410382c615ec55485a710a2171418c85df0206191c55686490eaa051635685dc8207058c293816513ba156442883210b9a201c134809781c21f1c6cf856c80e701b404585d3064e05a40b1815902ca059c03981150ab2045c461893f10a22abc08181450f9e1b944008aa10bbe025c55692eb09fe1d84642880f260e1ffc12e857f1cd60ffa0a2c10300da022c039811502c6045c55788510ab205942eb832b0cc22e4c3ac890b02f61f1c2bf891d05761c7c4109227028a0c0c97587430bea186432841458cc201cc045806d022e04540b18aaf12161f1c15d85590e3e20a49448821244e05945c988510eb205ec48e857f020605a446185d3064e051418087410d1e1b8c2ef85f5012e191c55641458cc201cc045806d022e04540b18aaf12161f1c15d85590e3e20b44158165172621443ac817b0eb6040c0ac8c5f028a0b841ff414582c621440b3893f02d2230c2e99307154217e45d8410380da022c039811502c6045c557885102ce24fc0b488c302ca29dc017810317261d64485817b123a34b2081c08b00da01cc08b816702c6045455788510ba60c9c37085dd0d4a1a8c07e4097888e111455685f3154101ce036808b0ba60c9c0b48165028e23ac04b86e500e6066c49488b9020605142238445148e17cc51e414582d2059445c89f7005e07c417f80a2820705a40b288b913ee00bc0f8826702c6277419385d30dca177c0ac832100d201bc0a28a41065e291c3b08c851046203c40882d70f56040c0ce80b302d6088c1218a20865f17142eb85f30c92024c21742ff82d2059445c89f7005e07c4133816313ba160419385d30dca177c0ac85cd0ef60de49508d4b0fa2203c3238a470be628f467084ff071216ec085833b0aa602cc25c8a4283370c9c2e9806d11d61b942ef808b02d2058c0b28167023222d449089d504ce07c401782ff13d617cc32489df1a420cbc3d4819a865f05940b48163116a11140b3892109fe17142eb83790fa6028c1c3806906ae100c21789e285ff058c0b38165011601b408c892102d222d401781f104ce321440887ab03350a3e377886e80e7022c0368147064e174c47586e50bbe01cc3e7828f02d2058c0b28929117227745238a3d03ea111c6428031101e0de403580a2851f0c9c2e9806d11d61b942ef808b02d2058c0b28167023222d449089eb13be07d42238c8509fe) (ReplayFast.packedGroup 6 0x24160588edc920702c48a1490189061204056903691ff007c74748fd803e3a1a476c255031523ae1ba8cca91cb16f42e4842691c7121c1a240bf8006001c11280be91a71204241905291930f044e748c38a0612c2460c3ef066122fe2c892c0917333241a043d580720f54198840f077522d620b83d4915b05940b4805e9143076c0c3488f8a5632c41af83ac818b0314032488d803e3a32437c25110a3077c0c6484585f21ada1efc2e905490f561ea83de8d07105c923467b8cf61a0a175c2e905d51dbe422876f13b6045c54c476f82321dba422ca2117be04545494843839e35a40b8410d8b9247b473340ed821a03b40c58841831a07e40d548298522208e69f8212903f0a448e34811a40a3054601480b8496349c0c54807a4120a6c175c2eb0319200e2de85bf097120062e485cf09711f963a387048fb71b045f04137815e003c24c813701bd1f5e209864b0c69035e0b3816501ad1ed63da8f93043a3f223e9c4cb07260da23e7c2f90ea51f260e581c305491f1e10f84688f770dd41b98e8e8f6b087c1128f848f570a4410847a98a560eaa234c171031e11a23c6c7390d351e1626583688ef70dd41a1477987261dde26983688eeb159c2b783bc8ee310649324765883249e23acc4cf08ed12de95e84b68e7f38a4902471b8a862f1c4b492048e33087c0b844b7a5560d0a25ac4b70b8e12d2333c1710cce17ba387c24504191c2614991c68ddb1bb433843df87be0cc237ec549005d1b2e14a82108d671064355c36724ca0eec67592048d073e342438ff68d0316fc2a4467b8902120c7c9467788c6198e1a2851907820ef205fc0bf24ee0484321c1b500c916de04b86148b4f1d6c64745658ec2202a2b0c15f158d153e0b0892a8a9b057c3c645278afe24ea292c15f11190f6e01c83da8a4310dc94d4441871633a2206ce2b0775101627f88a0812b1d7c04a4149889205220a3c657028d02860fa80a087ff09bc94b43f787b224321e7c2631741038633f80e0811709f404540418a0201021e6c56511a50e2600b84ad24950de61cb894e865b02c4196432f8cb2480a181c27d10010c0601d870885ff1674949428b85f62862143c5110f9d090e13f8a8e84470ccc71e41ef8a0e2eba0f4c45b159506762898d608333113c053417b8c9217f20acc23502f905262258350828f126c23b80032495028622380a10a421b2a093c54f0b7a1532092c2550319040e27e85e10d9903861648279013715b42e386e4812f15ac2b6408b8a1a2002039c2c30dfa15b2038c011039205fa036c1eb0c8901167f08ffd07f63fb2020c26b0d9900be2e2816302ca0c64045806d005e045c08c804502f601cc02085a30b4e15f44f1807113de0abc38e882925124bfc0b2816902c622d430c86290d9627aa038c16302ca022c022817b00da00bc08c81171086367c19085cd00e101ce0b18165022e046442183210b9a1b9c97680718eb215b2020c08b005e0a2c0b18165011601140bd807300da00bc08b8167023224842808169116a210c3af85c5063201c4408809711a20aac0f780410b5a155c2aa89ef13c2181c4f5809b0c850106416816302b205942dd871d008227ba04bc16502d2058c45a8159012e16ec220844713c2182c4f5409782c60594070407180e6022c036802f022e058c0b38165023224841358169116a1d7c0ac809711a201c4070c5570aaa27bc30689e080e3022c0b2816300da00bc08c815900e61d7c08b8169116a059c490826b012e2344022817b0a02210c2e2831900e227bc30489eb11da026e30c8126812f0aac0f78c5e80e301cc045806d005e045c0b1816702ca0464490826b0a0205a445a875f02b20abc38e8c5f105607d40f787ff13d62344220860b13c10116039808b00da00bc08b816302ce059408c892104d614040b488b50ebe0564377857f05b601144f78557055e1c74415882d0ffe317c220844703de27844f5860b11a1011601782db00da15fc37780730116045c0b1816702ca0464490826b02d222d43af85d302b2175c02285550aa627844f286070c1a27ac46881f50556208c62f85df0bc220ec4ef87430e820d1c30d86910732278c1b189e6808b022c036802f022e0464020857f00e6058c0b38165124209ac280875f02b216ec941816302ce05944908169116a008c084404182ca05a40b188b50882111c4f0860713d500be036816302ca022c0178b93008a0454428875902f615fc0b488c30ab201cc49485010ebe056402087d70a5e14ac9438e50808301b40458045022a058c0b2802f172621443ac817b0afe05a4461855900e624a413585010ebe2a8c03880970c16234415b80410f0e02d454988250bba19ec553409782c605a44618159155a4bac223810280e3058c0b4802311850116045806d125205a40b288b90046058c0b2808b005e2e4c422875902f601b44ee858102d222e43308073125209ac280875f02b201140388a47012e0c1c0f78a070c16182451f891f0f8d025e0b28159125205a445c816313ba16040388a4705ce03842208097121e28fa038c1f5088e0382022c16302ca2774045802f172621143ac817b05ce01b40b488b9125201cc3af81590aae15542a981990f8e28fc5218a470c1a1a0c0fa8a0714420ac4143402f80da022c038811512520494045806d008a01c408a81650aaa)))) (q (q (ReplayFast.packedGroup 6 0x120c0598db9180622a400589010bba27dc4a78d38920338f424180b31b72300c48088a9175e002c0018e5113ee37d46dc8c031152420c83f84bf1c5539463b390be9c7b36e460188a9175e002c5e384bf24b233dc48f4e2b87f6118472b833d0751300e454890f180638ac8568de9148d38ae48788a91c5641dc0018db3162938ee164823c9c57243c45489f7180538a65d78c8f0ece4252700c01f1d2935ce00e8eb69a731d9c8414c818c9217ea480cc811152243c6b98c02915334e448088291152120c4478a78915320a469c8901175e002c45492130ece44f269cc90f105234e424189011152449a062c003000e031254dcfbf003a3b62480cbaf10522a6c48d89009beb2c540d191f10642060492c823c9baf1c843084a6b8caa29aa6eac52b1281374625f8cf69b8f1c446e34677890219da6e5c0ad2045371e0da86169b8b02b48254db98016484c5d74d078e42185a5d7cbaf1a0e243c6d7d0b51aab007c7624d07975e341c6aa8db71902422a683cdaf052635545d780031b6e084410a821d1a0e41e26dbc4831bed36be6408d549b4f140c35c4da18302060c0d081be9b1309446bcc1dd03191ade0c686b70d7216643e74d559aaa2ebc6b9c01f176535564878baf180702b48074baf9aaa300c4148baf1ad3120c1ae4d61897e44526aac90f180602b482b9133123234248814d358a321c0a601cd35105214b44a0852d0016118c5938901097e0efc6014d538f3a09a438f4d4da48247f269ac90f1a6a20a469c4d3f8ca61b443424d39815a40b269ac52d128134ce2e4865086bb0d742304d318a5a14ac8be4d2d87f63302678c52d22f9243e22e890e98b31cbc30a4c4b8392321a062c70307c2072406292a4973b08140544ac78b321cd2487c8b5158e2e7454f8a7900161774547890f15352e7654f88b51aee2a3a563ca9f116a2a3c6258d7714f12b1632485fe94d71c8462c4a418a32476248cc21d0f5522d667889f7105224640018a6b173a24640018ebb19e229141c08ac7158a067c1a092cf223a0f04863891b0c2606d40e48d2d148222d400e8fa29a5b0f1c0d882931ef92b1e48c80031d760e04562801d031e3e8c2f6863b158d349e1f0861699e3246441489e8990b0bec3aa4c598d161a1c3ba8c8498a73eec00e8ed492571cbc346491b8016496248cca9f123633c44148c4b0016001c49589190f8e1cfc48f85dd18b219540ea85e718a5312e0038419240a14646254cf19236335c6938829001617744958a1b0f8e247c32a8cf118a534a60da86129a4f2f246bb8bc695971c845658b9299df1c84345491b92362a7c45a8cee9a4312049664d098006345a57ec01d1f41246e54f891a93db151c017491b815a2bf44f6891a95fb000c57e49ed9052002c5d98a1b259a337c240901d24b2406248dc91b1aee27b2678c2930a5229d2677c8291766007462c4bc39a7e4b224a7c0030c922f0a49fc5d30b9a12bc49f4689842a253c3444ce9890212da673c18f00e1338e243919899c31fbc2644cdf8a5235cc0f946fd86321734190829f0df9335e0568ab4999308843654caf98c6060a652c2931045323e0059212990b14342584c8189062a6a63ec01d1db9243e48789010ca619546018baf18f714b4489c29717210ee648983b898f3432c057901c98eb106c9324c73816202b48354c59815a3e02462c3f31189314e056901c9897475c9324425884a359419f8ac70bee0d9a601c0ad20712f86941883a97bf02b482e4bc9815a41825e3c0ad20352f0e58a81a3064219d40c04bb3815a3a625d0c65317412ebe056903a97431b443444b9f803a3b3a5cecdc1162b498c0d181811cb605fa57ec1a315892b362288e6680934b4c0244acb8e0a0bbc3aa4ac7884a078431a4abb8d161a1413c8bac956b2ad40928abb01aa167c95a4ac583022a840c54ac3816242aa560c22121fd2afe00e8eda9577035455a808302492ae617c862f1a5d2ade3ec8788956b095427480930316067407e4ab3857a08f2558d0771052437a460c3e711812abe211841506612ab62718aab884649924fbc21d13ed2aa67d3801d1d812a9e20083ac954b1084932493f82ce0c840b283270476036a45ac0070e7d0f5645a85410a760f5219fc36b084a07846de8d65127e0cfa551c38117cd22d690288b507792a8612280908e7f0c0439f4a9f8906495c5234a9b800e19da54cd20b06911cfe8e8841b0e7d2a4e056902a951f02b48054a8b81624512542c01f1db529e6056902e94ef09cc3724a6d816242324f5c0b113d529ae058907a94d31f643fd49f793ee083a52dc0b12139293e056903e94971d843af85ea94930dcc523c4830685291605890c2948302c485b4a3f815a417a51cc35f1961286e0569010943302c48634a178fce1232509c4811151281e056902493ef37d44ea49ef86ea3bfa4f6c0ad20b527a605889e893d702b481849e9815a404a2bac0b11e9d04ee2ba813a93cf09546a849e38906120483749e18906120479849df8902346a331c6631281277611087aa93b7121c75249d5843a05c24b4c26d0471253e35f85ee928f429c1489124927f081448348c991920ef249dc291036124ae0569008923f02b480c491d849a063248dc0ad202924660569016921f02b481a490d86e63b7a485c3731da1241e0c4818d049606aa333c1930ccd) (ReplayFast.packedGroup 6 0x35e0118d41054217142e68549107a058c06b8def02cf0c046ae801d1a1d058e0da81b91bb600641ec818319ca185c10a847d0e221c843388df881af008c06b8ddb003220f41ec8ce51ab2008c2e985cd096602b4301816281af008c6a08321064e0594195816702d6073437e80ad002e035c90d80d88dfb05ac0118dab064e05941908d7d0472048c50182251ab237e230eca03124a02e4506434b83721eb2150c023054237bc00f8d0e80530e6c014416380423572011c34b00460a84058816302ce03dc1228d2b1b650d2e0118e37069618742378c22869738dc01180b1069633ec2e285cd0c06152a1a5cc1300450c661ec835082330d2c23c405b89021dea011c023005f1f9437e402380b6008c1ab85d30b8a058c2e6816709d6187407e824500d602b4259811907e60c64454802f1cca385c25f924b06da0d82017c5cd0ba612cc2e282131b5a0a046c0802f244a0d5218cc321064e08f42e685d3096639345108d8e8233008c1ab816300d6001c0b480870632008c1ab806b015a001c02d8807240a146408c480780460d5c457806a863300846b3411988ca118c25f8e65090a367202dc6fd00460d5c02d806b0dfa016c0b181671161016e54788ae8047008c02d891b0df9016e02d83370046496437e406b8ba617140b1816724f9016e035805b02c6059c45d8e1d196236ca035cd6b0047016c0b28167004602b449f801701b211f40b18167257a03e2011c0231b0a340c00e8d8b1a9d008e1908327047a17342e984b300b605a40b180231b66373c110848511e22a5c41e83012625008e2e685d30966016c0b183210632059c01182211c5a01ac05a80bb128a044c14d899a80d7088410e8de70b9a174c259832106320464035851925c101ae0b2816313ca05a445e85c50b9a29842a3830100d635c208cc5cd0ba612cc2e2816902c605940b384830172385c453892119ca046449a8547075e0c04497806f1ae104660b3816502c624841908119100e24a2011c321064e08f42e685d3096605a40b2816717b6120c2428e171a4a24f44938023116d24f62e2816902c605942e68167016e048c49e8d49022a01642a3897e97b7058c0b28a27152e044c108405b80b6388a510c2211b820594190831902ce0a6c148897517b602dc510405b80b6362e180883c927f174c2e684af02ca059c06c8015127d35ae67f86fc9ab3347c37ec5c50df9347632d85dc8fcb1f949094d19880234560ea862699f7008400f8cfa93db00242ee48af816220f62e283210b9a0c6441e4889800a177241ec29b13d91f962e985c502c6059c19a800b067203dc07c825509d511c600e8d5c814319643f2405b9a3a00746b3405180a2016c05083c107c23462050c33b036a0f042eb85cd074a0fc40e4860b00b6014423880a11bbe20f46ac83fd075120f62e2816902c6175c042808703c2109a050c471007e05a40b1924d115e02840f08084814318642eb833b0ba60e6c1d285c502d2058c21486351b1617fc68a8853107a2224442806f0141345668a83a91ad60ff47134d8b830a3542457c3a50b8a175c1958319084e22bc0f18d8aa49b17741d285c50b9a38dc92685c50b9a151a71bc32106324b82238c3350eda00344548471116a37ca238c321063211c268cc3210632346419a876d001a22a471b847188e24b8614d802e9a33346470e837506814b6625189f9132e0cc2251c4a309520cc20a0c5770281046e0a1811aa5af15bc2594d13803247440c1819f1a254b5611186e2a59f07e40c682f705494a6e288923883f3062c0fc818ca52f14242878476a527142407f43b383460eca8d9c505236549ce10280aaa4d705d4345526788964bca92bc297052641ca923c5030ae20cc2920c0390a9548be17980faa4530b242b650258892392e1f885730c2133c672590a919e245da725ce15230e14bc8554e158a5614a485a4e0d874e15543fb87f50a69170e39085c29b33117c299487b816211d2367c87b0d9d363622d90249aff35fc7068d8d090e392a6bfcd991afe121470a4d998902120c6cc43df84da0f7a6cbc1d91b2d488e24291c8a43f1c845c987070b26159c2a3520f83be3972905c5670b260cc2903d207241614ac2969168a41745c42979160a40f429c84e85292135480e8fa908520f614a483c51f5a43e14bc2969104a3af33542cf92b5031940a6814842ea3a300640c048118eea20428dec569075e152a88ac5690a9541ae841873920fd1a062b38681096540fe13b80f684c30aa413047c388b6194209fc577027d1efe3df883a84c309843e150258412029a80bc65708f13ff617881fd05493fde28886dc9f27134c08880f69f031924798c6130c1e3b4616685710ad93b3e32b849b08ed204628188109d43159c281858f0661394e729924a9cd709cc07d4e5b88ae183a4b4c2bd12d1394e1aa8ceb08f139466e386709c7b165c2164d6fa4960d442818d6e87230e4493585fa9c530a4c7624df5846e06022d3c5850b4d36860088da08acb05842b24db9866e484a3cbc75d0f2d34e632b920698070cd48dc42bf857e0a6a382c7210e092ebe75080151d952a3e19b9258929f0914695490f800a2c52301c3370c05240620d83668e7f00ec39f48a9915224045478483121e38a48444901980638f424187671c7a22a46018db91202292486749019c7a)) (q (ReplayFast.packedGroup 6 0x35bc46a4da185920b342648b3905862cbc16c82cf1406044c18e82a70ae2140c46084db1b41132616682c305922cbc16c82cf1406044c3af815d054e0c7c279814b0f3a2e3c8fc84c902661f2c01f843b1b6702ac46a44c985920b341678a0305862cbc08982d902961e7c3f884f30626157c2ac8b3716761e8c2df850b16620d64264868f0d222d0c37c87508f470b3416482cf1406156459d8551064e0b3416182c9165e0b641678a030226163c2c98b39168613cc3488db323fe20e43d1814a9b670b3416182c9059e280c3af815d0c362cf43038b330ac610d46d8c7cb171e36026d0c14b171e1d7c0ae80e5016612c46d087cb0a0236ae08889589b4310dc21a8b31068e2cca6cec67d0dc1365616682c305922cbc16c814b0f3a47e43b98b8f0b9e10cc2e482cf14060574153856301ca04cc059804311aa116c22c844f167a2cc459a87610a421f2c59c84fd09fe2cfc4ac867d1ab2363e27084b29b17044c08b8a7d167616540ab4d85854e1e748fc8133007e0b34164847d193202cc18e831f0222173c0554d81965e0b64089814a9afb10f43fb91f9026600fc02180a711a9326652b8959016e2cda52bc0bb016a2582529cc991afa294c2a98a569afb15542ad8a609933157c2b18559193135be0ad843b00de35ba6bdc45f0af64bba6b8c111064e09c42cb80fe9adf162c3c84d6b864e1f7c58a4d6788a20c9a6aec56f19060d1c228832709ae230a02ac45500a9356628a827f0dc1353e34b87409a93057c28087fe9a83159c23385489a4b0d642644d138b0e03922a6c6a70a0e166496d4447888e1532367c2630d9d343e2fc82870dc6194c34544d98cb6136423d45578aae1c7a334c21108c619a43794d03803206240c591d119f705fc024c2f1009133ae3248630999f2b7c69e84710631319e248832697b7113c9394b8b982a137c359841b082e11d43ba88ac970b1bd40d98737039e18e25b9c4e324c92d9e2288e5a96cb13941934b599dae0dcc76c490b9d96242c764490d96ae3b5c4868ed896af36c4595c37b0702445a156c2ad0226039258ac4e524c92ae615682b705662cba541cb190ab62c32209c413064d2a061f6835494f7117c7079232942f48bc0ab429d85860a724a1d02121e24434243902691c3406410e90928f6f1edc10e822522951ede837821f20651b3e05c810a84cb09943db86650d9d102e21a83a70815237e324860e91bb23747ac82911e89237614b82931e6d236618884390261235e2bd845f09de285c3fc48d18afa10d470644c189ea1fda186c0a900f70c3403c807b14f50c3654080771655040627685cf02be12ec08080b5016e2cec5978b37167a15ec08b850d0ec216ec59f8799250609ac099803f11b20422080c4ed0b9e13041868101170a237c3b080a9015600fc57c85870b062a0c03c8b72820313b42e7815f0af604044a185bb007e1e64055877f262a235a080c1010ec22d645c581170a1a036c6bd430d89da057c468857b11ba16ec3b0830d16b21b1e08b86c691bb1e64941877f0216098c59748d189da16fc0af8b5716762d8c5c282630ec21b1c08581130f124a0c468877d0a42055c5b9806900f223742a6c1f501451306276815f0ebe09ac470810b05ae352c40e87f90af62d8c5c285e1020613042a648e18ebe1afc25d84ed0b9e236401f8af91286161c2c18a8311be2dcc03c80a891b302ac55c88d911be15642bd88e1012a02d4598803111a923865b3803111c1237e5b1803111b9236646f8b65088e236246fc0310886237a55ccb610062236a557c31f064a08f254bc0af002e12740114a218b2249924f2c5910ace12443ef832708e239a208cc0f901fe143c08c48bfa4f2137c03388be928b0954274926506d206340c589450ed217e40148ab90d7525162df851100521aec31787ce827b15dc167813c927f24f47638ed304423a6a49ec93d1dc6089474e493d843e08747554935889224be1ca8350917f11dc45f847a9253195c24d8022924f432c149908c8047008c23b4921800e0222441c8830bb9008e0118e528093008c024490f804635ba251c023094523c60118d129183008c92348bb80463ff245bc02325b1204601188109163008c90548af80463a821efc02307bd22b60119028914f008c967483d8046243a403c0231b411ff601188c08fcb008c58a46ab80461aaa3efc023155d0f5601183d48e37008c38d46b380461aca3e4c0230f911ee60118d9487b7008c1ed41bf804606fa3bdc02323c91bf60118cea8bb3008c71745d7804647522e9c023199d11060118440881b008c20640678046019a2e6c0230fbd171601187b888e3008c3fe4331804649c2195c0230bb10c9e0118330854b008c15243018046105c20c83310ae20c02190c02307b20d541a68001071e0e341c583f70d6634f4198856b0603183c30b82a184063732100c41b15bd05a63ad82e11915015602a820082cf32f465f86eb18cd059601d83f682c703e408cc2710221035e1ec8adf00020d42035c3fb17190186001811880b306d468340518076397a017c1b9127500a632c86b8804738dc011816902ca0a8441e802f007e00e402c8ded00a2343c0148def060211c2014c5d30bae0d5c014405182d20594456805100c100be01182a101ae37b40b180231be622a4017806a82c7008c15081671079) (q (ReplayFast.packedGroup 6 0x28e02b80650146320405185df0b8e1a3c16682c305922cbc16d80651662015c59f84fd00de05341678a0302ba219c39486071666177421e865b05320b6459c85850f961fec29292270fb225643a0850f0dde2cdc59d833d0a8a0e941e442d9859a0b240328b31166610f403782cf140623042848b37069a256464c80db067a149439e904885330b34164806516622ccc21e82c3165e0b6c037814d059e280c0ae925f0b0a02a659c88c10a122cdc1a68c9901b60cf482240a38d1e0b3416182c9165e0b6c0328b3100ae2cfc27e806f029a0b3c501815d063e194430c8607166610f492f8585012b135459c405780de053416682c900ca2cc41678a0302ba219c18e809501461cbc3038b430dca090c36f8b3309da1434283895919321774352843d16722cb42c2825d00ad025616682c910ce177416682c910ce01bc04a8b430bea2b3c0a6806516620b3c501815d05862cbc33980a90d1e1b543518327167215cc2b8856b09e2099e5998b37167610f429340a9859a0b0c1648b2f05b60b3c501831d054e1b846ac84ed0a1a256464c8b37006a099c2a7882511aa00fc0f44095862602a404a414d85920b3443383130eb61d7c5a18b3f012a028c054c6d51b3e1d42051c31d0e5e177435086de812b0c4c193872b060a1d42037c2cd0592019459882cf14060b0c59782a7063e16f42df84c900de2ccc05180950eb62d0c1988593166a2cec1d383b71b75028e2df82cd05920c7427b84fd09e22cdc59f8b3909ce367204ac43d099215e40ae8d7d0b7601a43b98c8314fa16542d0859f16762d0c59a86ef1c1901be16482cd05862cbc1678a03099215e40328b3102ba0a9c03788d5012a29f416c80a3107602a40a685bb088604220a6c2c9059a0b0c59782cf140613242df85bd16621d6c5a183310b322cd459c835906ca36d2054c5bf0af20b3416182c9165e0c7427b84fd09e22cdc59f8b391b3a163c2cc868f16762d0c377874081470a9c18f87990ee604cc641803f00d2029a04ac4c90af205742ca85a10b3e166c59d8b43166a2ce4377875b05b610dc29084f10ffe1f0441c82991a9e083a037c3c105920b341618b2f059e280c264857900ca2cc40ae831d054e111404a80a902620d1c4ac84ff016e01bc53e85a10b3e166c5a18b3516721d6c1ac87f90fa20d141c2406f8b7e15e42de82d9014601bc59a833116861d6c38a40a3829a1e845c7877d0f960c3c0514347854e0b3c16682c914060b0c597806516620c7404a84450af205741d78a7d1b020d1c22387a0875f15e42ca85a10b3603a459d8b4316722cb4377875b05b613c46768d4e868f11142df85790b7a05740378d81166a2e3c198859716862ce43ad84f10f9502a62228b2f140613242df85790b7a05743c78799075e489c3f9843b14fa01bc59a83310b2e2d0c59c875b09e216ea04acb2f140613242df85790062256408880b3015204c2032c2cf059a0b2450182c3165e0c74153873300ca235404a8327099212f409881330166010c599811119320d1c3978802897b2cbc5018327099215e4054c78f244e2e3c3f983af087602a453e443b8af216542d0859f16762d0c59a82db0a050ebe3c787f3171e489c3cc8b2f140613242bc815d1aba2ce46418a7d0b2a16842cf8b3b16862cd43ad82db0dde1d0421d8533097a16ea04ac2c9059a019446a82cf14060b0c59782a7062613b42888513075e2cfc4ac826b0c6e01a404a87870216010c3c48b33088f1df422381088c6f362c04eca910261025616482cd0a2625642888b3f04d6141459c82cf14060ebc2df82c3165e0a9c3b78043013a2ccc31b877f167602542c18585166a2d0c37c91bc8edf144c4ac8511167e09ac1d784ed0dfd019616782cd0592280c43382a7063e35bc4ac80650a2214141d78b3f167209ac055803f026a18de3c98d4b0c6d019618f806501551326089811714fa165459d40a985b2052a032c733064e0b2416688671ade0b3c161831d054e0c7c05484c900ca01a41938a0319460e6c555859b0b1e135c6ae876f09621e748fc85aa80cb1ccc19384c9006e01a401f82c9059a0b3c50182c3054e000c0328aad193204d43c78b8f1aba0fb4555caab073535762bc8b2f0b36163c53e876f19070b640a64aad9aba2aac64144c9806e15e416682c9059e0c7406d800f00ca320c55684231b3a2cd49328b3f0992166c53e4d6f863a0c7c28980ab022202a43d1c0ad0f3f003c8dc45ab826211b6059811119310ebe2858513193104263038b3c80970b3416485cd09922cd41618b2f05b20b3c501811310ce0c7c2a885ab0abe158c2ac8b3716662cec2c883af064e143c2858959166209ac0a5879f1a96042401888d50156014c025800d08da1ca42a245cd859a0b0c1648b2f05b20b3c5018113062617042e787a30ac615645998b3b0b9a115422984491662235459e8b350bc201bc0a687a125124a5430c861b16861be43a947a388660b3416182c9165e0b3c50181130ebe057429a8d81171e1f2c27e8b3108a2365459945358ebe057459b84f91b61132616682c305922cbc16c82cf1406044c18f84c91ade1e3c5c7814d00d201bc05488d48a071bbc3a184010a69132616482cd09922ce41678a030abe1e8c2818b369adf0b2416682c3165e0b641678a0302261d7c15381311b422cdc27c8d811b0a) (ReplayFast.packedGroup 6 0x29f2036c2cd00cb18ec30940578c76010416482cd10ce015c30985c10b920f4c2a2846b0bb9015e18e80410b9e367416682c910ce484a025c4491669010616482cd059e280c1618b2f063a01042a885a30b5a157c2b18559166e2ccc59d806516860b6c0258b3f0a1a19f41938d9d0dca164434785df166a181c59e861b23fa015c41b404b859a0b0c164806516860b3c50180410ab22cec2af8b37115e158c59985af0b461544153831f0626012c53e8595064e142c2878959021209ac5988b390d222cbc16d85e10206158440981f503d6489c46a8b2923fa01dc30c81e280cb0b3416482cf140601042ac8b3b0ac62ccc2af8b371162142c286850f16622cfc4ac810904d60c4c16682c9059e280c2ac8b3b0b261be43a987510d1e18642d685e10196040a02bd2890c81010616782cd0592280c1618b2f063a0a9c1898065166201bc0a68057167a02a403d8b4300820c9c39585710e6215ac3a986e51676186459f85e100da028c59a4041859a0b2403d8b4300ca2cc402b8b3d088601bc1678a0305862cbc153831f062613b408280410a0e145459c89591932040437c87530ea21aa4596825d1b7a18da020c2cd0592041459b84ed00f62d0c05480651662015c59e844300de05341678a0302ba0c4c59f85e1012a1ffc2dd87cb103a203c3cc87f300822ce407487530ea21864347864506121b32074c2cf059a0b2450182c3165e1b9c37c8b3b022e3662020c2cf059a0b2450182c3165e0a9c189850912b2326406d877f00821be459d4095859a0b2403d8b4300de0c4c07486190ea61d5437c809481d30b3416480651662015c59e8b3f0bc2041403d8b43015201bc0a682cf14060b0c59782a7063e0c4c0748b390a12256464c80db00821be459d857d066101063a890710d1e010440a903323f20a5409840e9859a0b245988b3f0bc20b3c501815d054e0c4c25d857b0b06161c28b8b3b166a29f437c87530c5e2ca40f5926901d22cb2082c2cd059201ec5a180651662015c59e844300de0c4c460850d060a143c59c8b3f0df225642f087530ea2186434788cb0a4a07ac2c18b290c5e2cd203dc2cd0592015c59e806f00ca2cc414c832700f6143459f85e1068d01ee0378299064e13b405482cd059201945988057167a110c0a682cf14060b0c153831f020a2cfc2f0872900f6161459c850912b2326406d90710e761cf402080cb9036190203dc15d063e0c4c3ff85350aca203c46a86410196186430d8b2900f6078a082c4ed02ba141c28a8b3912b232642c287f915f2352c01f8105006236ca054c2cd059201945988057167a110c037814d059e280c1618b2f054e0c7c18985df01521ca43998753064e2d0c2fd850d09da05742838515167232642c287ff0b762be42b2880f0f3200fc46a8641019604c4053861b022601ea14cc06f029a0b34164806516620b3c50182c3165e0a9c18f85730ae215ac5998b37167613dc14c4095967615ec04a4347859a0b240328b3100ae2cf4221806f0ae223041938b390a1e1614348852512b102a616682c900ca015c59e806f029a02a42b5832709da18642ef82cd05922cc422182cf1406057418987291902190436a8507101e1d4459c87ff0b0a2d0a054c0a907e618642ef805700de053403282cd05920b0c167831f167601b418283310a2a3202036c619059a0b240328b3100ae2cf4221806f029a0b3c50182c3165e0c74153831f064e15cc2b88b33166e13dc14c8b430c5e2ca4036880f087211b43bf433189da2cbc5018b3b16622cf4221815d19321dfc3ca91f925121fdc94a806d0b020c3446a4305859a0b240328b3100ae2cf4221806f059e280c16182a7063e0c4c460830481530b34164806500de219c05443059672143c080895881530c4c3948ceb0bba3204350875081472cdc27b844302ba045c2be87ff0b76203c3cc8757252a04cc56788d5007e49ca02bc06f059a0b2403280a3168602a43148057059a0b2459b8b3516620b0c597886706261ca4303875116660d342ee833d0d5a2ce41b28359222e0b66149915e80af0b3416480651662028c5a1806f015218a459a843700ae2cfc27e814d059e280c0ae831311822ce42c187290ff21d443f8868f1a4902a618987290ea5028e16682c90146181c59940a380de1ccc19380a3059a0b2402b8b3f00ca2cc41678a03078202a42c6858514fa2ce44608509166e326406d833d01ea2cb4349834d208d02a616682c900ca2cc421e806f05862cbc16d8057167e13f40a682cf140605743e59227015218648fe86910d262ce459688c10a6a03d453e40a9860a0b3c16682c914060574037814d00ca2cc402b8b3f09fa10f43e5922707821ccc19382c3165e0b6c18f86510bbe0b648fe869101510b6616682c305922cbc37382cf14060574037814d00ca2cc427e843d0ff61f643fc87d1063e0a9c14c83c10e72149416c89591672143c59b833d07060f241ac83ac860b0b3c16682c914060574037814d00ca2cc402b8b3f09fa10f43e5922707821ccc19382c3165e0b6c3a08691167223042848729166e326406d834d067a412214cc43d02ba045c37788d10afe35f459a85bb00d21e643b98c83026629f4021807911a9099e2bf8e1881470b3416480651662015c59f84fd00de0b3c501815d05862cbc34780a3064e15cc2b8856b04cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3c18e8a030082173c019846d059a0b24020803111aa11645988033166e1154599833d08b62cf43b0844f06260a9c18e82c3165e0b3c50180570abe170421985c902ba012c2dd87f90f321f9c098877f0916044c6c58b3b08ba29f403a83bb0a8d012e16682c9008200c446a844f166a1164598845b167a0b3c5018033166e157c2e0843302ba0b0c5978867063a0a9c18985890b0615f42c58b4316722cec53e86f90a9a2bfc3a98751167e2cb430c868f04be178416a810323ee20540f591f9165204c403b8d8a806300cc02082c9059a0b3c50182c3165e219c18e82a7062601b401885a900962cc4228844b08ae2ccc59a8b3d00860d242c485830afa07d43ca8b4316722cec3be86f90a9a05e457f8b3f00d22cb412f8d8b05aa04b2025c313054e0c7416782c9059a0b0c5978041006601b40188a03166e157c0258d8b02621e4c3ca923b0fb201ec59e808f166a1124037408f8082170416482cd10ce0c7418985890b0615f42c58b4316722cec53e86f90a9a03d43a88b3f165a1a3c12f810280f70a9c16782cd0592280c0198b370abe0b0c020806d06262cbc0258d8b02621e543ec845300df2ccc02187a480970c4c153831d059e0b2416682c3165e0104019806d0062170421985c914060574433806900962cd42c485830afa2d0c59c8b3b0df2153457f8753167e2cb430c825f05aa01bc59e845300a2152a037c1f50bc247da025c449089a2ccc59e8043119e0d22018ca0300ae2cdc2af85c1086617240ae88670062036c0378b3d0ec22be43e585bb008647cc3cc8b3302621dfc22881131b162cec5988a7d00d2038c075925b16720e940258359081101be0478a03166e157c219845708a62cc45998063067a010c57c834f1a8500c65018057166e157c2e7811112b201bc3b08d05167a00c422b8b3080df173c219815d15f216ec0218799166604c42288d8b166201a404a92c480db0c7450185cf08d9015e59b855f0b9e219c2d284f709f213ec2778b31167e256459c844b08b2115c2a68b3511aa2cf45a182db0c36015c2d5811300dd015e3c78795244e4a248fe92950d1e177c371403380820b3c16682c9140605741618b2f063a0a9c02b8b3d08ae116c2298b3111aa2ccc01985b509fa13c427f8b3f1672256433e81ef01164b745968acf01660b540f8825b153100ce16782cd0592280c0208057167a114c5998563089a2cd422d88d508ae2cc42e0843302ba0a9c03680b306921e543cc877d006616ec29085890afa2ce45a18b3b0df23502019c2cf059a0b24501804100ae2cf42298b3308b623540218457166210cc3af830f167e029433e808b00662b3a036c2cf059a0b24501804100ae2cf42298b330ac6116c46a8043089a2cd403184571662173c219815d05862cbc18e82a70626025403687dd00f61f5419d838507960fe467a85ba80f70c4c15382c9059a0b0c59782cf140601042198057167a116c46a84531666010c2b1831d0b9e115c598809500da113459a85c902ba2004258867d167e1d7c2dd85210afa2ce42338b3a80db1e649508133013e01a46c540578082173c21982cf059a0b24501815d05862cbc18e876100ae2cec2ac806d08aa114422488d516622cd42be807b1672148427883590f321fe43bf87d1016602541c2838706761784400867d167d02560188daa80f70b341648057167601040368449166a15f42288b3108aa23541618b2f059e280c08b85590ec2173c2e084330b920574189807b0efe02cc0518b3f09fa17843ff87cb101e1fcc94a86190c362d0c3a986e70e4a025429940a3859a0b0c1648b2f059e280c02b8b3b00f61dfc05980410b9e172418e867d1b1e367203dc2cd0592015c59d804100da112459a857d08a22cc41678a030ab21d842e7843302ba0b0c5978867063a0c4c3c791f9244e1fdc27e8b3f1b3a1534347828f168501b616682c305922cbc1678a0300ae2cec08b8559008210cc1538b3300da15ec2be858116722cd453e844f08962354598804303ea04cc3ca877d01d60294018895880db0b341648b3305862cbc1678a0300ae2cec08b85590ec20104219815d054e01b459f85cd14fa01ec46a8043014604cc91f8b3880f70b2416682c3165e0b3c50180410866173c3b080571676173453e807b022e15642e4815d10ce11642278b31166a13f41d387cb0fe614c422e88170965028e3b0815d008604cc8fc87f701d614044ac407b8ab20574059877f23f21fdc279850100f501b616682c900da2d0c1618b2f059e280c02b8b3b022e15643b080410b9e10cc2e4815d10ce0c7415383130cfa36742a686a90dca1a8459c8b2d05aa028c059877f1a2647e453e87f709e213d45988959072a038c23d84ae8147173c2e484b3097211ec1ca800306a101b616682c305922cbc1678a0300ae2cec08b85590082173c2e4831d05b61bbc2bf806d167e19f46ce868f0e8220cc8fc87f50efe14cc059809588ba12ca036c57f059a0b0c1648b2f0dde0b6c1678a030ab21d84020843302ba173453e806d10721ffc6a484f300f725640758b3880db1d04348869300da2ce202bc72900ad01b607a8b2c80af0b341648057167e01042e084330b920c4c036845508a2112446a8b31166a07d427e85e107a6191c2a2880508ba119c3f78b3906b2160c261868f0d221d445a1406f81d6) (ReplayFast.packedGroup 6 0x29544968a35056214fa0a0c15d056e05045f98bcf17e225e40b484ef016e352c0984141856e05743ad816d028230d464b8c9d05c202ec8fa88d8828305742d38c37186604f605d845f204d042e5868ae515e627ec158815d0b4d026e06d830703da2c345728b0f161627ec4a880bb09de117c04e90590a5e41b2039c31f064a026a01ac0350dbe19cc2ee4035864a0c7412b827f04f209f413986510c0e182430c85dd02fa19cc7fb86dd0b8e13b4283850d0ada01cc1a686e70dee197437d810b006a050409e8be515da2fbc5fa8c1117ae301c60682ab05aa07b421e8555067a15ec22f8e0f0f9904f6113813d185e30e46248c41132a066c622422796222c8c58e8b071642255c0cdc43d067a02e453d413d83da05b40cd813d18d6315463b8c6f18b6117c19e90f0827b082c6ee90dd21d2089c24380b3016a04f4532419b935e26d44d189c304160cf486e414182be26544c18957134605b41058dd8806b050413380350336098434b8deb1cc509860af894d131a26440b6845f1bc1066e15885850eb6066c0f685a704c2308460d8c1d130a10f419e80b9246509863ad82db11ce09820cdc75b03361d0c41c883b18be07942b085650aaa156c58d4565961e154c58545618eb61ffc036843d1612313456e419b85b60b8457740358b0a1d6c2ac87431072066c01a8aeb15ca155421e87fe8337057c2d885b912e625e44bd833d0ac100d60f685850ab21d0c41d875b18be0aac4ba80350335156616d82e11795066e2c28743033620d2133c75b04ce07b42ac8c0917e625f45ee857f0aaa10f40af82db05561f32133c75b15ee2c345418955163e0b8421e815f04cd156615881ed02da156460f8c43131e0b6c2bf815f020115663ad82e10ab231b462b899d0afe155421e815f0f99156610590dd21d233dc87141418eb605046148be9191226a46288b0302be02e40f6816d044d05063ad858502822f345ec8ae312ee0b8415581ed02be49820a0c14115f62bc458085651609050615881ed02da15640a08c270a7e269a2accc2b135614fe0af85a68283161422f910f1bc21a5c60c82db0201042e2d2814114a614fc2ac8c9915720574085896315ae2dfc5aa80350d8d042e3ad85850b0210f42d187f912c22b546a58035021516965a78b4317122e0c5b88b5d16d22df4105845f067a446a0a0c1410ab32d145af8b3116c22d442b28b6282831d6c0a0896316ee2b5c5b68b7f1672057c01a855b087a15fc45186ce82831d6c2c28581087a050405985590b4710f43ad833d0ab615844ad8b4d02be48ca2b0c5850eb60b8434b8e1b24bd05060a0803f0ac116065b58b6f168e2d4c599856588be1a5c10591468ac316143ad843d0a9a15665a4896116f20b8434b815f0aaa497a2a6c43d1afe1e942ad8a688a7f28145058a0901b628545298a0f141a0b8421e8d7f0eb6161434b925e8a6b00643f245338a0a141c640453187160f8c1a643d187a20c9a293c3731995149610389068a47195467745218e5e4b4434645178caa1c12284c3b7115e4992266c0d509d2196c2048ba9065a279426645038936405a280c40f237513fe0b2803b0f72104456f44fd80761c6a27cc4d7092e0c9a278c485044a19c2011c0b10045139e2258459010d135620883ba87070da41b389350705133694587691a1a49e405888bf065a1dc463a86830a6e22b2030c49b0cae0d34030924a899303ec56d86b88827108420944c58ade0c9a261c94f031513060c5818119f6062225ecd8903f20a92245c1dd1cb9116e117845a88db163c2a5446b866a479a22dc807089f08cc152444780c604f430b44438b9e48b221dc59508661524093803b010615a41dd44338b2a4ad2204c00307f3137423d83df88ee499468685910ace4a2c19343d58a26143c2e785c724960fc2098c25d020d045608a8130879b057c26043cb80720f521e4c2bd07bd0ebe2c184f502be10dc1ac87cb0fde13121d3c59108920c9a1c3c7350b26166423a43858a221b821c1c597121d0d9641e85dc869f00e438d43498a1a369a1a3c14923750cc672191b7071e0c3e2cb826e8403000c0038201199d0c2632d847908ee14dc2668326860b00546fa42bb86ce49941c68b6485330f64028428f8fe220d2137c01706a2492c22484a284d70d9c1b484490bb1097e968818284b714ec380832708ae18c20fbc255024a4ad407f41098c26185c397810883eb15e43a885230e7631da042c08517b602320f8ce5d049e0bdc07b41eb83d60dcc93641eb9bd242b2076c0ed01ba036496982c7047505e625d869c829b0dcc1c08ef68297150c23c412d8b6616b437f4129a52204d2084c20704de0a9204ec0b70abe0272082c7470c65039615d814b01ca1e740598269096a19841e641038a0a499a080c75b05521bbc93040eb86260c7c0f140e98b2210b2071c6570a7d032e17c8750815308741109080814b125c1a680a519ca17242e3836313f20d5429f80950002197432d83bd11ca02a4316860f03ee184a054c5c906c616f44728429015207a40558633062e1d42054c08505160a32052d1fb08e9028e8e9890904fa3904721409f8e5a237a04ac3a10699023e4f686b280f7141419340758cae127c364406f857604a2036c58900af10dc3ff404b840e17dc6e6404189ee0cf491840338be63242018c2cd0592)) (q (ReplayFast.packedGroup 6 0x22ec0c4403181c206f4018872d064d00c607081bd0cc200c419986070672064409681170c1204a404d800503060cd409e819b048a079c11381691215089e2bc8333044e084c1488eb4844f0ccc19a819306f6219442f88631c0a381c10e804083cf3bac00f9156837b038408b8e3f0dc9064633e8571095d04b607081171c7e1b9409680e10e5a0c9c390872f0ca200c404d8129022e18240c8800503060ce419b86e30e9a066c45d86390b22480c448833d1131066e070818b022f09f410383030dc6045432881df022e06320c8c191033605b443a833d10e5066e436833d10d50646432833d10c505a6199833506f60e04877413d86660cd4486412981c204a409e8303031504f60188335066603841cc809b10e221f4094887704160aa433e8887027a09f4103811510a2194209ec661066a0ccc1cc887110ee096419c85db000a0cdc0c088610c0e1824396888310d20c9c0b6857921ba376411490e321c2377423f9215078904a60708273258e1b9408b8129025b07f40c4412984e604a208bc273040e04a2070c0e100621454283813d022e1b6c096413d81c21b6c04d8031000a081c3048135830606aa096c18903fa0bc408a4117801603ea070c0e10062002c28a85071cd61b7a070c0310016145428386d30dae045c2ed82551a89026e0188005059209e4070867f01361b942838609025a05fc11d412d840e19441528253065d04a61298114822f1aa407d41158e5e0a92085c75b0b1216ea05bc4fb0d9d010621e855b008102763ad9260813709e433f86de80e7145413f86e2808f05fc0be8015155d00d610f866c806300d490980350d1e03842ee86530cb61a8c35086a50486181c30480730ca2186404d82a7063a0b0c16787330dca16fc276850d0a22036c1a6809d0062011c05b80bb017224ca05bc0b5016e082c628810b18ad02de61a810b185102d68189037090240aa023cd7f016a02ec05b804702170cf482183691d3e0dec81e40478abe042c5b489af185e011c09481308217157c2c2810b168a306402382db1a9a04d2085c55f028220cc41a91f91a9604d408a804712b902de05d810b016e269409e8c24821726d461c8c5b04c604c416a820b13a21e0a05bc55f01761d6c2c280b7168e262460d826305b610148fe925f055a23d44198437153a47e46188079026a00fc6c640b78eb6157c05d81410b4e20cc41a883923f2352c03681151362257c4cc8c4d0a9207943bf8baa816b02dc05a8a59125a28d405c813c816f29445198117147902d62ad843d067a02d449c8a3b149a02e4105902a816b1d6c2c2925f05b60b8451840319afe0b3c16182a7006202d4085812d17ea260c5eb8bef008e045455b87a4816b2fcc514897d17d2156c02380b70f4a480409a409d81b6186405a809d17fd02d630c80b5146e297c5328a43022f09640a082e1041620d43de8246816b18640b4819b016a064408b419b82ba269c4e189b3133610f43ad85850ac60b6c92f41918c3202d40c88c9b027a30ca0c8c0b50ac6011c09a87931a960f3a0b4cb77192e26f46448c3f18ca158c0238263016a082c3c39033070240aa085ca2f144a288c3ad85850ab2042a096c55f0eb616142ac91fd106620d48fc8d4b025a02dc08a8135008e2f3a096c97912ee011c2a64115816e04c204ec97b17e2289c5e98c0717ce057c2b182e10eb6161404e410b8ab6027621e925e813701cc32886190c12181c12180e10d1e15b404b85510b8e15c42bb83030dca036c0be831504ae026c0858169013a24944ac896312c2259464c8190813b057c04e8b83141e2ce45bb8b7f16961d6c17082b3193213ec2bf91fd24be153c419883b086a236c8fc8c5f022a079c186409d89ea02745a18a03165a050464c812c813b036c04e8a0d142218740c8c45f0265027627a82b3193204cc04e8117969204f45be409d813a117c5a6409d89ea04c404e8783244e0a7c0a08b89022e2d720b4cacf15b22b4456b89f312922b5452b84ef027b0504096cbe10261042e3038609012e15b42a885710aee026c12b817d01b61a3c085812d15da27d45748ae7151a252c3ad82b7008e1614277813c825b04b450089ff13fa248c22f80b90267409c834821f206104b61588619008e04b405d81350f1e1e4c9138d4b026625344aa895702830b843a2413389f6041a096c15d16362bd458c8b1d12a615fc17084f50eb602d4096925e8217181c30480970ada15442b885770136095c0be80db0c3207b4085875b02660ac40b6814102ba011c0de87b1246e10e4928813505c202ec05a898c828305b415881ed0c3205044a18a37126214fc52f414186aa000c07d41338d1e04cc5158a29144e287c2bf84ef08be0b848fe828f098d04ce3ad8257062a1a3c0ae82b7008e05040998135053e15640b48c5f016e20ec600857f23f905a64bf811712e905063ad8257062a10e4188829d0ab1042e06d810b1822301c6068a2f130613bc22f857b056e011c05b8d91027b04b457c410b83da05b40858a6f14ca299c49c845f0172409a085c2b1008e06f43d88439026a02ec05a89c2813705f406d809b193e2c4452c8bf516e2328464d816d0279026e12b817d0c32042c04d83b7189a2472085c0db1666282c5b58b6f15a6295c5b68b4702ba0acc22f85a7204e0644832409b81b6026c0858141144a) (ReplayFast.packedGroup 6 0x2ee39086550176164c38382bd241102ee2df851717261d241e492c70c9e06942ff40b98b2214ec20783268127100c68a4029812603542748255024a23b407f85f905ee1aec3178028816f094412682a4814f0f6418c850b06a902761ec8adf07ee0272050c4f11b8e49da04ece090ec6112c251403980720044062800c80ab0154939845906a100a606a84e9005234bc35d409b882e103c00b84a304de11041aa4079803a39ca037c38f070501b639083511a0e0a84307405786723472021c007000224a2018c2070ca2010c08985bf0a0e14540188057030a077c0f0815701f9015e13e81250dbd00c610386510086044c28885150a1a141c27685bf0136186413e80310cc21b4c34585230c2e195c08b806f00ae027403c897d1352271c066855d104220ac913806d189a04d44b680a7138901b63ad8639136e07840368161195622ca03cc2070cc2027430b84ed0b7e171c30c80a11702302c64680b900f2329c05b85530a92331a05bc43704c6057c080810a80f3098c05c82b102be1d6c2768c4d026a2ef4663807905ca07942a98c5f06221f343f682d7091e0dfc05b40a182be1d6c27682070aba028459c8be9057204b4410882b244e01b45fb8c4d026a2e5460480a785ca15fc3748742813b333460680a11391015e018827d0086026c10386510226141c28685150a221b4c03785bf0a461a2c08b83690cae198427685c70c321afc31d809d189a06140ef82a5054e029c06d80bb020e015c64a8cd9182e32d42a280b90b060e94094813080af057c3ae855d025a0284073882b17fa160c02b410797ae028462740bb854a0a9c2c280bb025604f45ea8c3d188e02e41318545020e0e94094c78323e604a209ec75b02be157409680a1105601b45e8412b985a02845e640bb8d2e0b8412e80bb0f7e092206dc0db0256261c4d680bb105e04b2095c585025620840968993139602ec2a28837074a1f8409489b8825b157438f412b8b0a489c8f980bb131626441ac84370a8a0e9420340db939a274c07389bb0a8a157438f858306b210dc1d2882123e6101a05dc6970281029e15282a70aa6117c05380bb0eb6036c4d6899313721a5c1ac918481b704ac5f683af17f502ee60b812b13a5029e2bd845f0aa6063c3ae8557104e20ac13487e70912036c073812d0ffe0f3471083591375027630b84ed0c32063c31c818d026a02742a9845f0af6029c05d875d0aae209c41587e70912036c073812d0ffe0534722412d86de0df48bf40e797de02844d740db8eba15ec3748e4f230e46a43ff83770be102ee22f855301762fb460b89810eb6057c07382c101b627640ae40e797322d040d68be2817704b4053845f0aa604ac4e989ad12e21d6c073830b01760b0409e40bb88be154c06d89370176057646b906506ee4132073c553025625c40f282e50eb6059c160893702ba02ec073831082cf25c409ec1ad134104b622f855312ce04ae05c8263091a1fb4080d283020d029e15382a505d2029c08082b105522d6a080c0a716820aac5f140a785720ad41578b2e813b027405382b9056a2cea053cb870562303a04ec245013a275c5e089cb19b22e1c60782e503ca057c131875b1916485411581ad04250276276875d0aba1c7c4108269244e1ecc04e8beb12fe2e5c6088b3b02be0b940f285850fee075c222806911e6110c1f080a6813b02844b789cd05ca16143a186eb0482267a037c2070ca216fc291868b022e195c30b86610c3204ac0c28639026a04f4096810116f226fc65e8c01197e2edc0af875d04c6161417281e518be0274416816700de0b04530412d825a2dec1588c04825b0ae415a8b36820304b40af8100825b270c0b489c0820319840808b7d198a301c5dd875d0aae098c0f2882d18be0b8c0968abc820315ec10386510c321d6c0b48b7b180a2ee413182e503ca0c4408082d718d20b041e78a6282d315ec10386610ca2186437485571042489c474874305ca04b4544413d99722ddc5ff8cbb137a2ed465b82b902be098c17281e50afe1ba404e41358b7e171c18d412d840e0bcc32886390c2e16fc2e381ab19864a941f8841f02ad04ae10386511b7a063495a80fc82530d6421b8406822f18ac718818c822709f4095830281cb0bb407e40a18172098c06682b5104e48540d5816b0459026e103827d0ca205a490782a4811715241db40798afe16146634077a1364264853909d1f3a0ff42184043840e194413e80310bb6010c34586df0322095404d404384fa14343718255040e194408b827d0a1a1b8c0c8808b025a12ac2de800b0086044407b80790c720bdc03b87c90fd501e619a833700f210a2021c12d04fa143437182070ca2045c0c880310ace02842de8551025221bc305847d06720ccc19a8337040e0a942e982a7031a36f40ab8c4d026a03949038cf106860dc41b7835b112e20fc42588570eba010c3c540e586720ccc44e8881109e227c44a885b027a1bac2c4811301c90646354862b031904b613e82070ca2045c28686e3064e081c13e812d02d3071c0d5413d91020b6c44f412d840e0a940ef812c826b21cc4498855112221fc3c08878825b1d342ed86390b2e094435e4129859621bc1524117800a081c13e813481c3211c3cb888a8137176c6a286de806300c4161809b04fa081c17582a4813700c4161818b04e6))) (q (q (ReplayFast.packedGroup 6 0x11602283d1233e0ff48c443d1880610048bc407b8b1e01ea1e7c2911c510f362ce87348793165c19343c5a166464c2969184875f42cc1d3c01f1d850e6e26783268733285c07c40cb8b3a032a1c9d1b707e610c21c1c6b514ee1af2167c4df0162058a138c11104e20e0a09fc2cf027d0c3627480fe8613196c184853d08f1035e226845701ad0b8624d8d390b8a0d3204bd1cf1a7a025c30942678822099a166d2b919ca14d428583a0812f0b3404b4153861a0b8208cc0b109b6054c08c4383816247a21bfc5bd0b7e12ca1bec537014a0eda173c497011e0c9c1de82e7000e11ea1bbc0b10232167c93c430d89220e341a642e18a020c34047841705c1058e0b180fe86e30fb47b0436f8656127405785690b22496a1b1c73922cd0d660588118867f15bc633433d8ad215bc23a4053840a115402980aa865f0cbc148829722650cbe844829321690cae24e80af08e90c9624d865708e50c6e23d84750cae200a187ccc31be22aca185c30b09ae132c17d840f06c613e41a6430ba376135c26582fb06150c36280830b811e0eda071c657157615cc2b580e2860f0f9495c43038b92173c259853085ff0e3c03042fb87ae0f4217ad1250e72447a175c29310110ba619083d90a0222bc69e83b700020d8c18c42e78b1e165c1db42e580761352170c0a5064d0b5e8db87790fbd0b561c5838d064e1f7c2728153010e03e2165c65d1c710b061f1892e8457196c54b40cb8d5e38c2045c7650115023e29e822a8117023c20c82c1076e0d9c3b885050b1e022c2e4856701960c841d142c587ba0f4c19342c3928e096e14b8293210d051600e8eb4811f10641b387710a0a023c12d8145076d096e20c83670ee214142a0825a83b7076c40582a48583106493284d3028b0f74095c36724ca13946b340cb883229fc675864902560514065808f0dee183c1e983dd06ce0e4c1934145883233ac19b81450ee104ae0958770857b067c0d082a48573067c0d08807046a0a9215bc33f071e358a139c03b07b2029c69e835512d613fc25941ef83de09cc1c28368856b49fc92985e48477173c2e0823a8567195439286868563492c96b8350855f0e0433392cc855b139451042ab803e39ca039c0730d190aa625f8b26854f2bfc71a9264854312041ae429f8cde19ac15a871c853b0f1c45c429b803a3bda147cef7003a3f7a13fc33711f109e6360869a84eb0d9c187836884df1ca43084269982a0ef41ee832684cf10741934263852e2022130c01d1f5909761c6878484af09ec72a4251849a45242979134849b14ac296913e849303ac4834247862a06aa121c01d1dd108ee3fe86148473007476b422d890a2a4a115c537064d05e6932836d02f108a610f81fa844f3e4c07f4209800e03ea101c7530cb21d520ffc25501fd07f600b849d249507ee0c9817081cf13bc07341e781622e2a0ebd21f0011042e330810a839b2cac5ac41bd801e22da0d2ca951985066e05888be83230cdc1df411385ce044a01fc275007d00e619b80388053335c0144135826a057a018c5f50061038e24d80e2829719740a54169889646ca0b3c5912379019e058806682c3196c204415f8ad20e9a0aec6551595050654383ed039201c40258612827b1774339860e826311645ce412d9cc2062206cc33323b50236001806e810f000c003808d010e04b406c81fa825b001c27392b08257165c2cc86308253113431c41178e8e3512089c58d029d042e05a8485090e446a06dc4830ecd03262be80da8183032489780c121bd041e00f8f1681cf154c6bd40e184121f0a06dc40b0aaa391a06cc45506a10326064821d043e414a064cac1204502ee67087ca8013002492c40418e1a164c383403f83fe4922004c52300121954390868504f20cdc19a8333067202ec020803f019103362e385cf07e1032638687070b26151c2e385c90ad21b8c3078747018b080c328404196ce039a01fc009007e0bb415f403f8caa1c842918685001200fc020860f04060f2456d800b01ed010613c80410672002c1998337018a145c177877b12d22b6c07b40c58ad2151c2e083f080830b140e48238807f02ec32a87210a461a14004833900160cd400282c50cc21b9c11b829b24120c5c17781cd007e010463083e701b2041c35e8072808302cc00580cd02b603dc06480e1018a226c45288930eb6163402040c58f2e21340628848819b216442e885510a6031627b833d019902ee32a87210d0a02ec32486d91a7e0ce40058335018a1c3438387e90b26188c64280fe818b002405d87210a460b1432a868504f2080c15286d91a7e0ce4005833705de0bb41e48517018a036c2a340c58672002c19a85bd09d603fa05dc7210caa1a1436c80090a46183c05d85ff0656485c3fe82eb0e961c1a05dc333066a11441cd40098caa1c846839259066e0ce405d80c50b42002438687230a8d002605d8d0724b20cdc19c80c505f61684390861105fe195434280090a4609e415e82a503fa08240448156818b145c2b485950a8d02ee32a87210d0a341c308845324b20cd419c81070016148c22987210caa03fc07c851501761c1c15e83c90c9e193406240bb84f20bd43548033258e02ec3248754820f141c08085170d4e188a080c5690b1e0c9a073c5110731036e2c780fe819b157424792850e2d031632883170535) (ReplayFast.packedGroup 6 0x421c12d81b3039e06240c789d502e2403410f90a30cae127c10c4035813e304c0fa8439016200d2065c21d13d100d609b84c50196195c10b82650d82087c01a817302e21c440da818f0c2e062c1e08245139e0cbc1064265a162273c14985e7078206c40e781b5031214943094217a1b20abc76240cb809a04dc6d7826501961f1c6fd40cb842e11f423c84770a3212ec0658dbd054f091496440cb819642c48e090d284cb086423e849f1a36403c1978604843311dc26d8404826f0ce484790d10526179c0d881cf0372062479f818f13aa05c480a8215043e003c09b90cd001a026403a84db2481085e1a18d1b1bd107d6842907324ae2f0a0e9c0211f3506b63e39086834f42c40b7c01f1d81032e0f5869c813f027c27883e7034e032c19c908705864a1c26540cb813e0f9c0d383af009a36bc19c816f035a09140e99287019617720e9d2c9212106b66d7816f031a35440e781b5035a36f451683c103660ea4197829307fa49bc1a041ad8bce42420b7c5df0e72074c0e7818d031209140c787c50d3605c40b784f3035a2e44378851d04c9074e2f3862707f642220e8c01f1d7d027e1f381a7009a102484e81272192432c84689271a760a9c12284f9043e431c10b82190482370c6df8779049e07d40e890c50c9218c41f9841307520f0404f41d18e721f145c881b3117214740e881d307861a6c27987cc89f7104c09544f985261c3c455818a88130f9c0d384390812428c84382c3238d10e622c804c819710e40c280ca89ef425c68c8f9a89eb15ac92743e787ce304c278d0ab09db007c75d44e99ae63e7a1f3c1a7009a33fc033909d218e423410f88b902e605c41e081b5031e184c30b818b031247c439488ba834f41ec27484c7034e41fc21283e688a700747cc4391a39a19248f8920f0162137c152833d0e66183a0d3c04d0fa6420c609908508a6069c3708d1907223e643e980b109be48446b592570bee0cf469481b089d341ec20484c689cf12046fb44dd8cb238e226bc3ed1c1113566518f408997471c85144c787e241da02cc00908fa0d141e0805903610dbe1c7921085ff29cc19984df06de49e20a3c0b101c5018624d8061028e0d342c7911482cf0e3c24d82ff236e059c1a6446d87f610c2071c49b1d9e140c071846c898b4224246c01f1d6510f61bd927e82bf10f40af448994fe38d41464473897e07ca22cd27909be0fcc1b483ad06da1464208c34308fa0f42203c4df08310f7e205800885af0cd492c82d6865b1974192c4df065a02c41ef42d799d24202135c36d24fd07de19a921281970a340658a7e833711f400440dd81ee382c07d405b8ef6318c661404d864a037412a804d00b6037419980190103063466b80d509d20c3400680810b3e07da06ec325217e013402d8d03031e068c85c80dd217a49fc1b6813d84d64ae206ec04d00b6340c0d1908b03424b5406e8245049e0af411a82b3080d0376845818d039e33fc2f390c080e708dc64384ad0ed5013684d807300b6066c02690bd090223b40d1813c809b0c94039805b0ca6066c45484b708fa120c808846b060a08dc64391cb24d6013409f4073833642fc03990bd090203743b390a881bb066c03990bd0902016c06e813da1724b3475c40dda53e07bc40c836d196501ce192805b033622a475c813d21720e041a1847d0906404400a846b046e321c8e580dd009a04fc039413d80b64a7c12581a3253e498c178908b048a1dec06fc09102f9016e845907900b61f1c85e405b864a016c09e90b920f2016c75c819302e20854845821d202209d400b84ad06da0d542f783ed0d7e1a3409f80ad01bd04f68db838f1c860ccc16b90bb0c923204299813d07d2104a16bd1b71c86165c25d838f03361864230847d0a620d3421683e905ad016e83c909b0822016c84d4455816e0a94422818c80b7066c22c90bd08aa42a402d8eb888b3115c854865311da063c22c90b906e6119e1a1847d0d1205c222cc457215223b40c78eb906ea0d0c23e8171042a2e8222bc6530ed91156674819a8823104475c44538312062c0e782450c4e33743e24411a0f2104400f90a9033622a400e8fa1096e120c80892cb1e7611160078c0288732b1494d817a8823066c85f8411217a12041a1836d1d7242f40c790bf0336064c6e890b9215247c430087790dc110462088eb8873f063c0c4818b039e09141cf4411882243040c784392176359457e4439833610e425d84bf21520624462926488734a8c3e24411833633fc00490a9081711f43b344058cae2aec23c800908090c96854801f1d71066e75c819b003e42a20cdd0b7033642e421c909b08160da40af836d211642f419290791a06063c93f8410864b08a475c415f864a34e412e815f24c910f626e84d70996126c0718531064d10e60cd90b70676102c1b487690b8e16fc2858437816220c220cc65701620f7c3d3440b89be42da0cdd08b081641e485b84df03361de403392650cb6195c86083f3217e068c94f92632472073c2fe86270c5a42ea205d0b709be42dc2058411899a42fa205d0b708163ae410f926507e61db432e90c1081e42ec1b58afc881f210c313440ba16e42f4204c6570335101e96490c0880b15ac2a543f98cb60fe2201c4bf0bc90fc600f8eb087cf3e6400e8eb087cb112426243d388ce230a1e8c4df10f5)) (q (ReplayFast.packedGroup 6 0x37fa05dc4ef0175080e0cd913a83fb4b2c7a541f59aee00a20f9d04d116a41020edc00b103e49648c140b5816a042c241914483af15bc25841d39e9a175489d41ab802601ba0d3c4bf196104a69098e94820b1d1c0948104832b120c82d41798caa075a0afc4830902417a0a3c0b109f904de17d84410eed03b618a815681cf007c73b40e389a6478a06cc00f04fd027601d809d04e5032e3bc83ca815312b4004407b80262a0203bc6b704fa06aa019c653006501d600f8e8080c300747cf40338da21ada014c033005201340928057039e00d426e806100ea01dc00f8ec508620fec1fe8ebf1a223a0203bc5e7216901d649381b280c3137401a908d212e4224218846d07fa42446888f9a806b049412a8cd701aa0c342cf92ba806700d41d780350066018403b807508ba41cc842908124ae480c334407780c200cc01a804d0052131c03b807b098e131405490cb0e12431a054c0ad002e127470480ed0782172c1954077805200cc01a8061098e01dc03dc1a703e61c24536900b2112175479b8ca303a501de019803500c2131c0ed8029002e013424e81fd06f238241ca83c10756146419584db07d20c9a030c033006a0134014807700c201ec26289f7201e11cc80e407b99520f049888dae80c301dc01980350052018403d8147211a249c302901280f702b407184f080c301dc01480350152018484689f7202501860148035015247c401480330cae02c4767849b00c2405c1ca807b0dfa15ac342868b0be633cc30a40a9815a036402184f080ef131c01ac033005200d484a90db0526420c761801d01963ea40d8821d0372065201ac04d006600a4054803502be01dc0f98393026d01de0598331015a039c2188d3700ed057e019815e806b02a4019804d005200d40bc8cdf03e740744fb909682f302cc19884ad015a38241e0931101cf3b1486881932596085c1324035805200cc054845d024e0904026908524063ac492b8035056e114a054c0330052039c054817903b7249c84691c7218d05e602684df01620bfc93c825d1a1a058c1f9859f064e125c0b3cae107a102a6014803301ce090483d9073210a420426f921105fe495c7218ff7047e402483e80a90fb5039e07381f482bf11740268029210a480c840815f20fa2444218900907e605e413a415f8662244480440e782ce057a019c0290066039a0cacf43178e328a073c33324b2131c03ac4c50f8e069a019c03300e9032e234908280eb42548418cff0f8e435a019c02919fe00cc22e86e7009a01d4065830301ce04de09b819503b6089466d41dba01608a474c4195a11e1edc2344137a1263b04866901903262752073ccff1c72390c3bc91f1071e02342728e410222320419381f10e4e0fa41018617069a0afc2b3870a819700a419880ad04ea0db403bc0cb0f8e01da065cec1219a00740c98fa72596135203bceb3087e423a03ad08120e601d480480a9090a01dc6f1907c80ef420424292bd1c8501d67588da91b4a005c198827520fa0db4360927f1bfe063c0cb81950d3a146c22f818b0cde0a7c122821b105a09e410982db18bd00ce0148333059601d2014c0cb006600a409b80e7214e426422e804d04aa01dc2188dbd07f64282073c033019600a483a845d0cb2421c09281cf036611a4140821f03ae428a065c04d0052032c01980e7003e008474040e79a220b5c0e840cb805200cc07380cb08ba049c02689451c2a0904844832f1102471c1df90b0826f251401940e7805211740658033128a039a019c02908ba00cc0f990a5097e04dc9038464826f00a401981db03e64294843876708fa002409b41f3809a0abc1f790db009a14a41d6835f03e50fbe2398d5487cf07648df42af855e0e9a16bc3fb1c560d7422f83ac855f12fc00f876719ee11f40048ec083b70fc4019c029009a032c019909903b642d470a90b3065e2e4421890af04330fcc5c241db88ba039e8448469043e42c402cc65503ae0a0402c40338052013401980e719be429a0d6c3ef09f504de3e390a281cf33fc0d690a2806700a409b804d11520b5c10c8265055e039c90788a9262210c41e083f306ce49941b684e506861d440ab847d0c6218e440580330a42076a1e1c48325990b5e84a90db09f214a493d821d1e86406c0078c031f52007476142af855e424465290d4855f13dc65282659f56096e00e8ec4843322a445c83c7096e120c66f82179e8a111480e41378052013467f80e799d222e41e388a921263d0423488e1001e300c55440cb805241d483b88a908ba013416b9085240649ec4a08f352012003c60183ad1f320fcc200907f24ae2e1201ad08520d60eb463b83f3158e4992014c0350196427401490c3009a04dc855868f04aa0dcc6e18dbf1a36273c1e180211f4636f486283fb1cae039c1d64137a0f60cd409b90cb211a13e410f83bf218d04de19a807580ea41ea014c02909e1032e02b8034813f032c2344035813e00d484e907b218604dc0fad0cb211a249c5e14137826e42ac8468d1b08d211f410f8009218d04de19a8075a4b2431c3e3908c806b027c6098035210642948678075009a42cc86d8339139e0f1c0108f431f5200dc84a85e7039e02c40c4800d031e003c4ea901a80eb420c84a8469043e087486b901b0cae127c04c807509ea2aea01acc13013e07d401a90a714b6) (q (ReplayFast.packedGroup 6 0x14b414a841123b23d1a208c3cb220643ec83b91e108fa4a32207c0b709a21aea192c3251f6509861308ec685d30ba47214409803a3b2a203cca521bd101628686b487e3010c1f844018b7e165c2cf816287fb000c70143f98a5237fa1f8cadf07ee025c06b842e87df14b41ebc29517210f4e32b84930eb104be2708125025e10cc0ff43d1902211ea1e6c8291f310f2e00f8ec7077720a475843af86ea291a03bc65b04aa138426440338ca600cc092825511da076403b43778076099c902403384aa00ca1b7c29323890dae00f853885c3000c003809d199d010e1ec804305960b8204ac3d91a7a0fdc2a485c70b921dd404a4359892a0c22170c2e115bd0cf601d8267058a0eea12bc25719ae09546af425784ae095442088ec865b1a54337402d805a00944774083822a020a185c29305ff14a45c842cf843e3bba15bc6491c9628b2156c3a5050320a4014425d80ce0cd478592591e1d08360338b9e82cf12140b341ad8a5249ea0b3c2211bc5054e3e39198814b4a9401e40838f9206b430b406789be019c63a80a5009a02c419a808304ba059c041c0a50162137c0a98ecf1c860bfc04190e1227644dc76d902f0326178a041c2ff056e02c403384df194602941969265010608340c682951625054e03380b107f20cb415680a509be0dac19a828124f20fcc0a9913f227a438489d9139081e0e4411287a3205d054e156832d00ce137c05291f10ef202c419a82cf0f4604445fc8152859f329410642b78162137c19a80f9059e0d6496183d0814b11641d280b1066a029415b825d8032003417f84df00ce499412e807f059d0ade05283a502cd0ab619680b109be195c3d38477055a4b020b3c4df00ce499414087e50ef2498c00a8083059d0296052806709be0dac05883f9065a0e941b7877900520adc8f88166856f449488f82732245059e93c83f300ce1f7c0b3832d09be02c408882c3162603ea052c3a50502019c05884df24ca09741f987df067a2b8405242818162137c03392650ed2108c2e3928b10610836885802f1ee9079e34d86650419058656383cd24c903b61408822819f0f1c48a406781da033c03340e9803a3b92033c0ed00ce137c05880e91a1a49e490887e50746105c1bb40ed81da019c0b081e684cb121c33541e7856e137c05883691a1a2a941d185c70a1620c20a9d2c9234a36b4831406780ce033c0768066819f0c2c0a9836924ca105c220406780ce033c04581e721c2133489e84df06d2101c132836d227644dc93f81931db50de658b815683cf019c067808b03ce3ecc2038392864b0074766431b803a3c120f3cca5019e022c033801d065a3c12067c37901d2000c00084df066a033a074c0030002137c686921124f2105c0f38377011d033e1928d0d24f203a421683d10b3e033c18d40e988de499468680e8873f0874365437986f20cb41cf83af21da3eb4873925710110ebe22e83af120609fc0618f52876b0e142fe43af81620cd413f800d04520ebc90883b524f10ebe1618808873f0cb41cf83af194a3eea1d7c39f06f20cb4058827f194a030c792439f86f20cd41d7839f21e602c49089279001a0ed61b683b508210e7e1d7832d05d60e7c84243af865a0ebc65290d5080e0a448e391b0875f0de419680b104fe32941cf80c31e890e7e1488808872b06e43d743938f8e3fba1c8c0c31e990de60588029065a137c9328d0d01d211d423e806709be0da41b683070686458c1319168860f3f046528ff2848f07e40c58247256d09c61c5830681db09c426f8aa501d909c605884df1a1a49e4076825d23da167c17f8d7101f1028e32480a281db02c426f825d07320bfc13880ed0221092618f824886bf113c0c1432b83260e042334157831a0624122818f0569019e19684cd00ce0d7c0ab840706f20e941c8832b08b23ef21c8c3791f963f347e4837d1f8e0e9401482198a5e2e3414b821886fb1b0439c8621073e12ec955927e86f30de41d2837d065611647ed437d874a137c0588d0d24220cac1d182a715910de62038ca51f761f1c802415780ce055c1d284df0162484419587690b7e0dde289839886bf0e9400e837706be0cac22c8ed686bf007493c83f3074a0d7c7734377803a0e9422c837706563294779432ba4f2484405884df04ba0064681847103420bfc1e8811106560e621bbc01d194a101c76a87c71e390d7e5c680288047195c24d802280cf0e94033816183461f4c94f81890fca00540b091f124f2101c16786e119aa18b42fe40678bbe019c0ab42e789220b9a064c435019102d619d80b481030cd4040432b89be0dda04bc3d9012d079e0f39278861b11343cd43018ace0f4a16dc3d90c2d0b2e1eb837c857f112c180427d84fa343a0adc15b0f210ade26f82b724c909ce297891282af0e9413984df24ca0fcc01484c3171a314c0c784df0832055c38c91ae82af02c426f83f906d217dc15f920f154a055c3a891e9030a18ca15fc4df052202c493291d7162647a2132c4df04ca499215bc4df1a1a10b4157c5bf0ed109ce26f83a5005209cc93283f3055e45341318fc4855f137c7218b8d08b24492139d27907e609cc5c6914c84e7137c93c8e4304e6116488f427389be1f4c1f980b1154a483c209839902ae09c40b3c49902cd09963e98391082508a60618f1e843710548dd42178006) (ReplayFast.packedGroup 6 0x6c263814f05c607fc01482970286137c2708b251e9513861a5806b1ea5137e14b84d5964a3d32247d13d172244e20a1cb27052e14b408f84bb02860a9c07f41ff8036131c0a781ff1b7a00a41228d111a5644cc89f81a722a10b8e1208127006e328c007800d0586481c44041ff80520a04899913f1a5a453a0a7c0b30c06005c02884d50586137c0a7852d023e2c9c0a184bb03fd053e296806909c2047c08e8b27251a471c2af84ef0b0e123c3f18b8f029e0b8c52e44e18a5a4a645c8912289bf3ad400f909889ab457c265c01f1de5131e00d84c70996049c9018241084a00a4266c4cd24ae00d4268c4cd02c231dc6bb91090e72441a266cd772215132e3018c75002e12ec83a8b2721ed131e00d84c7079641dc87780170c0643e46fb847d06aa0f0448a44c985524b2487544c78796440a262c0510c05130e1ca8f6c88331064871449fa43a44a224ec441230d12561e590fa89273d6414e913e88f7030c7ba44798372279a151d12508da4462126c0c31ecd02ee1e5847a812b2a14893404b8a5e0a5c39c8b8d03660fcc30f81cf06ce334c02581888037006c21280bb012a041e8a182ad020d025600d803500f6006c05d873f00520254156914904e6451a083c73f232d02ee00d80350482041c093801b005202ec2128161049a0c2c81a9039205e40ec15182fe86170ab4830905d20c60a445e2424d848200a4212830b049a05846bb8477a27244f489f8739052e31da185c029153e0ab449d81b9073e45a46518f74820f1cfc00d40bb8036109403d9113194a439a00dc10708f2006c083830b08ee1a3c0148cf1065e125424990571b0e360c658811d023e2e3448a8df70ac6162c21a80ba892712741a5839f1e96328c249449d923244ca24ad17d20960e7c89344939b6e445a185c107061611e687d9187209a11e4894430b820e006c014830b1b7a091424a8d2b20590c2e00d8107092612548289055205a0c2c82544958926006c0838477005233c41a5846309060e7c88b8ca31e95124e083847720ae27dc8994477a20611ec6de8245083b4b2486f410780361074083802924563444238847720b201ac8334477873e4872238d06d13ee4522233ca391719107600d83cb00520f9c447841d194a40ba20ec39f15090f9e447913f13ee418a083c10724560f9c00f8ea487cf007c4fb8edc836f24648a441078036041c6de8029048a223c695913d055244fa08ac88f0051041e08a8029034e34b40834115809a045400f8f02822b12fc5938052812b467482c84792269014e00f8f048037180c0288053003611ec04a91290322044e3e39182812b006c08a832f104640b489990890a5a025423b401b8226006c029809507960cdc1df81b6878b27dc4149012836f11c4233401b80a6044c0db86031b120f9c50e801b054906de3018051079600ec65181b72356450c1ca8f78836f064469e83d915be025c340834d07e618ec2fb8d230c49044e08a83cb00d20f146528095083a14b414b928d0f5a1bd408e811f0de6042c0db81130abe354a20ed08f2016292484343c588ea27dc414901c822b014c6c48a1d07ce0a9430181150037006c3818ba50f92349c20e87330a91045601d8d3d07b2064404b8681069a17dc47640538c06014408a805308f60f148c390ab230a460439c82970dea14643d681b90e063d8a1e2c60300a20f148c79051215e14b404a8463090645621e2c493078a415404a846309064572249c03b012a124c63d900f08764262249d05722be10ee241866280a7180c02880530876113e00f8f088877014c21d801f1e1910ee21d811500a60f2c01d844109261c0c5d2851907e62e4414b844f2139124e22c82970f5a2e440dc85191eee23247ae445981863cf2220c01f1e1d014e21d811500a6007c7788ead09061162029c4bf00a62e8c381443b822a025601d8094822b10ec24591f10c06014c1f081148877328c01d8d3d07ee0f642a484410ad6159c21d91cf069a17dc0c4447b80f643f21dac3b50bfd11e6149860480a7006c30140518076107c0f0805300a111de4a0911688eb007c77341158f92185c30988890c9e045432f447193ee04cc234446f8b92173c2594467a282446c05a8d1a88bb007c772445986861d9c1b98f1088a70dcc4f74089846a1a2a029c08900a60622226c77b0c251106220844d0a91113e0f5801f13e23aea17ec24f03ba0bf2226c03b0b82107495844418b7a171c2758162810f106c1ed8086882b14b48ec4077816201da03dc415182601ea21cc3c1177d10ce1ec806c882b10542198260880f007420342079f5e33fc6748fb6825b04b4103911c88633e0c7db8fb502ce3ee2192c41500f60c9454784311d623a6c4ee8ed2886710541dd8431803a0f3220ac3e500f61054871873f00524384295901f122233fc874441587ca104639f8280880f3b2467f8ce91da50f961e58ab080f70f2c03d8067080e440a06ad28b07c901ee03d826100f63294629407b80f6104420a90e301aa438492b82ff006a43aa06ad0e320e614b420d9257172203548754419855a441220acca508234444842807b1aee1cfc885407b879643ec83b9103204614b403d894121dd01ee1e590df2046440c87d9077082243e46fb847d082a01ec7a344158796440c87d852d052a4762208c3cb21be408c88190fb20ee))))) (q (q (q (ReplayFast.packedGroup 6 0xcc00440ed801211f4231851901da2e4a073c04b0501031625f869e8097012c24f804b018a006c24a8a8f02250316025849500360cdc062879f01cd041e00484a509560cf42a0837681cf2a3c08381730372039a083c21f01863dea062c01f13ee3a92050c2db018a473a035c00908fa1dd425884630b7e14640ae404b87ca180c00d8337009601ac0618f4b001e40b41f09259014244ba035c603066e01ac0079259018211a2035c3370f8e4964126404b8096006c035833701e20a8492c805081e3007c76b406b90520f94025806b010e180c0078eb3210e0ebc805408781863cda035c01b07ca1f1c19b925902dd014600f8ee28097006c3018051007638e469e83d907ee1bec28c853b05ca0b6c8e7833d018a0e5c1a6803388fa118a00dc01b0066012c03584250e7e0e440439143226a03c466b914681e309cc5364087855a22d48b0406b80d636f4122801b006603c40439187259244a2043c0871b7a0914964921c810f35940c7914913aa20a463c406b8066125400d81070052021c03588292251021e0568086820f006c0198495020e049c8469143052e06dc58b8124836f451c5c88519164a1c0c2ba4127803600cc24a8ca5020f02b42384087836e41b2025c01b015a00cc0fe801b010e0e4420c84250052049c0838cd702c20f14025913483fb00cc00d81fd2252007c48241fd85520a02035c1fd00d6113a0fec01f1df903c624a803381e200cc212801b03fe22a490381270586090466b88a902c231dc0fe8217055a0d8c8b1421785ea448a0ffc73f006507f68b482ad224903ce03d90f281e3006c019808703ea03cc078801b0066021c2128cd702c2049c01482410a5a11dc0fe891917bd07f6296829518ee07f40598739179107f61cf830a81e7006c0198cd701e2006c0198087084a03cc294812704820b5a079d0e1220e0c940598a0681e3006c01981fd010f31d40788086806707fc00d88a900d200cc11680f322be381c88b82d922a614a40148d2b251a047c08e83ab075a32c40adc58705be157c21a815a81e7006c454802901e636f41228217223222a412a81a72245085e44792bf22d103ce45480f30546447a079c8a9111e45a41cf8a4e806707fc019822d0036000c0148d311bfe0d2c8be4033806636f40ff801b0052049c12082e304a20dc414b821704aa03cc89e84bf18d90dc6128801b042e44fa171c94f1b7900ce01982e303fe08b400d83bf0697000c946847d06aa0f0448a834b06e100ce171801b077e32940568467052e14b40ff902f091e2444019913a877f07fc01442e383fe01a4171918f226638cc8be90b51a620a44695811f023a330423284630b0e0b7c2af83f502b713bc0ad42e383fe08b400d8029015a0f9a116c22d1b7a0914171841d03fe11e411642e3a1da34ac842422d8176006a0ffc01b029e22a400581ff05520b0c6529087223e14b45c89123077e4484116846283ff0b8c0ff801b1152002c154912522be0b0c8e391730e0614641df8465097e45d2171c1ff003622a417182a9194a137c84342e383fe006c45482a905862c947af42a98036000c04e41ff803602ec0a7c1e11b7a107c077880c817702ec1e580b31b95006e00d814f03fe111421282a905c600a4093803502c20e4422c82ad2286012e025914688b3130c89a4391a33a0ab48a442e3829e1064154c73f03ff0aa40a781ff0052006c093824105c611cc3cf8459072111ce6b2818f1b7a11cc12282972596084c7a74473a5963df2171c24105c61e7c1c8812708b30a5c4408ca504a10e46414914885c712741719129005e3d8a171c34b1eda01ac7bc42a9829e12520ffc14f0036125419b879f093a116414b81ff164a3d8a0ffc0c301cd053e0a782e303fe0aa4093801b088a00a41208391006a14b4212816108e60ab40d68f5300963d5a239c161194a11da1c8c493055a11ea171c1ff084a0aa40149203024e090426642d78052495c26842a98e7e07fe0ff8127029e006c16b8dbd048200a412284c7055233c419788810f3e0b8c1c892bf1e950aa626381ff05ae00a46b2818f1b7a0914120812700361324688852d05521e7c14b888085530aa423992c906963d5a154c2a925963dca264c1ff05ae00a46de8245111e34ac89f44c785ae36f412284c7083a440a263c1ff05ae11e66de8245005211e468884c9005111e68858cb11a22358216bc1ff024e053c00d824107ca0b5c6788029065e2204171879f072220a47a54391872a49ec89342e3a2fa49ec3d18f6a85af0f940ff8241024e006c16b80290a5a0a5c440879f05c60d2c4478f6e85c711b4652839085af053c0ff802905c60b5c414913e85c7223c8d141ff8c06014400d800f07ca07fc1718603001e131c14b84d508f23d2c8e381911ecd13560618ca50555131e0618f3711ba471c0c88f4085c7180c02881ff08f23d6446e882283ff07fc171852d052e131c26a9131005e3da226acb9114ea44b2263c29705522c9400f8e7a85c70b8c1978b251e710b8e00f8eb3072a39c20ffcdaf03fe0cbc5928f6a83ff007c773802f1cf9053e00d84c7029e1cfc0ff8029088a0b8c26a44df86963d2226ac2971aee1352171c143005107fe0a7873f03fb00a44148d77227d053e0ff801b098e053c17184df029e00a46b2818f1b7a091495f81fd069634441548f5689bf) (ReplayFast.packedGroup 6 0x46d40da83e10c250196009806a805b003c0098017803a3b9a009cca50026003c4148faa8027003c0098ca5055a0c6a009c00f002e32940458012802f0bac414825a8027007478c400f8026003c13040138026003c54d401399fe003c03280171f92004c7de806719d23f0a009c3a51d0a3f2404a811f066201bc1c791b7239a3e143da823f0026066401685e2812b095c7428fc503263f2c93f80c306da2a1c78f4017801e005c03cc06718f9005e00b894509ba005e007801700ca0e9400780790146047a046c413057501e60358013150e0fb41aa836d08fa03a400e8edf1dc6055c93f8de3039e05b40d7406b818601e2032c067001e01ac89a80671f86022c8a191b5036a06e47a78ba507c20fcc0328dfc80d7003c0358fc91f8202e46748fbc80d7003c55f800f0172005e11c8ce90181003e140800f002e3ec43e38a8f1fc9005e0078409151e003c00e87c71df1003e007801700d6019c20c81f5105241e2035c017055a27dc4148a1a802f019c45a8201002e00be4148f9c802f019c100808b116a02fc0338201116a005c67f808b0196041c122820f003a0b3a00bc01d0119003e033802f001e005c1568fea802f027c741820719fe3ecc19a8017023e484c05140179f6e355c6ad86e71f6a13742188fb9002e09d41bc81570d820db414482831bfe073c34e927f0a3606bc22f81ed032e4a9c14f400f805e0f340178cff00d609fc00787b508d101ae3e380c31e4500be033802f01ce0254156806a812b00bc203802f012a039e073820d01ce33fc03387c7003a3c2a073c407003a023413f800f19fe24fc234408d951e1f1c0618e78805f019c04682ad00d6019c1ed80e700ce007475d802f1ced0236089808d003a049a099c18f04d5049e0fa8ecc811b00741568d1f0119047e03383311c8646dc1818e3c8227022c1748107048a347c1ed8113003a0eea089c01d04260a4476087131ce1041e123818c81e73f0c4548fbc81c73b744548ed6818b00747df40c1803a3b8a05fc0ad01e502e61748501017200041ec83190642029c15f850881731aac20b8137077a038c05c409f99fe0ab41c9409599fe0074156808d8f8e3c02043c00908fa472203dcef5003a3f72035c01d1df9016600580570051014668880298016304c00580b100f6002c0338059005244ac76c800b00ce437c19c819303f64b2c7a5879f1946030488b8657065500a602c806b079635940f08907040a01441d2802900f611d42978297036206e415591eb23850166028807b0016021c02c8067225a019c898913304e64222043c05900d701441d2807b00d600a429791c1251d01ae03d847480b336f40f0848880a3002c028806b00b101ee028828080d70144034c829009901460058147001602c402880690016019c03d806b08ba44c2035c067006a023419c8087225a0cbc061806b1721021e04f8225010e0a5c59280950f3e0aaa04fc171031e06240e78a5d09190256330801f1279021e805879f010d023623a913280f701a43e38051801602c4028406b8a321c0c7a540518016019c03585d100a244ba035c0690016174419c882913ee4064061879f1e8101a601a800b00ce0f2c08990fd220201ec05784fd220601ac03487390526179c37881cf1b26079a035c5d1001501a61e590fe80b3019c04a4035829e131200dd19b23320ad48ca400b801600d400d800b0e7e01a420c8cff00d60ab48a38edd228a030c7a7808d00b222e41e0809f016627ac222409fa28a02d481882251ca249da046cca3150e02341b6843f228101ae0a9913480d3006c0058069013e01ac39f8cff017e33a489d40bf91521f1c54f905f088a030c7b8409f813e01ac005409f80d2006c005873f19fe027c26e80c52231027e005806900361cfc67f809f227a446476d913b017e40bc1988275226e0db421f40bfa276074c2428ca307da02fa062c7c722c9027e208800a80d3002c034806b8e7e07d2034c00b0e7e0a048704059a2c20ab488d404b82ba4462005c00b093e002c025849500b2006c0ed8ac280b3016403480290522181410880ad026501a648d801a80b30164062809e80b32a3c00d400b8096000c00d88a900d2053c083800b0176445a005c00b2426246c02c806b111e35940c7891b029e44ec2f18a7880b336f412281e100b1041e02580691b7a0914695806b829e00a2034c069009622a4001806b222e027405dd1271bfe14ac844406b80d2012c454801b00d602ec88c815d005102ee00d806b005201ac005921307fa44f453c8767090a080a035c00b242622a417091230ece11f4549800925be4482034c04b115201a405d806b020e049c703915300520a442958d2b023a047c3d48cc11962056c231412780520ff414886051b89041e035804b0176006c005921300520a4444791c7042208745e483df147d010632a80090e4201043dc406b809602ec00d812705c2002c9098007020e01aa093c9f710521f1c48f40e7905241ea05bc1b50386072c05b8d508097012c073849e822b05348bf40c5903e486202cd0e921d6100c872828d0e6e0312025c0e70096044c093811500b244bc0b99117142600a20b9cca31e96175481680171c0600a202cc0e7022a012c00d817300b2445a0b9cd1f00350456093804b02290576696911e824f039c025809482270f2c86f40338a56)) (q (ReplayFast.packedGroup 6 0x1b605484b6808b021c60980450082003c10e861900da01cc13a82771fb1021e007821d242636e4002886f1b36098c969877b054a05fc11a8117020901ce609804500823a1c054819280db007c7438e8f19f233f406440559f7a3f1474280a9259901160208099004e003c0208045063a0932022cd1f04da003c199821d0dce011400f8128808b003c00c88ff001e007c0b3815d1cfd01060078027043a3f7c7df8fe100820ccc00c8d1f03da09b40b38f89045e0572013c00f008a3f7c0139213066620f4020cfcf015209aa013c045001e3f7c0438fcf00f200647f38e8901a6010410a8cc323a2098c0da8055031e068496a8fbf0b863f8413686c124fe06c4013820b049e23da020c0451fbe3efc0438fcf01a6083c7f0800f00323f9c1228153031e068405792d504da01cc103800900da01040ff92dd09420f8c08080e482a7091400788c70652061a043cfe7001e0cec054826b107a49647df826d19ee021c196820e810f003c10a822107663e22022c045010e22340a9827706ea3a5213bc0a90685054e3b380a988fa120413b4087911a380400780870a6a23f2043c8fd253a003c00c807902a609b410386550e4201b46e480a9086607fc1e092d50a321a1c1d582151e423e2c043804c82a7003c25f840b003233941a983d906da054c87a8fec82a71b041b083b10c3617a2022c00f242636e441e929d06660e7421580451d0e3f4413a83fb11090116199839d08561eec44283fb008a3a2c966847d02a609de004826c84eb0dd41bd8fd481a714d4007407980f24a940388a8707da072406984d684e7078c32785fc84db3e9c4148fc884d73a247e792cd1fc109a67d288291f89098e0c08183038e0af2130c48319c5097e033813d0015096e12681c704bd053e1cb814e84af105c58a41f381ee03fc954827703e509366cd920f054a092c1264251800e4a4c07b422d849608b2126d20f057a062a087c10f09a60e62028c051001d010603683e300810926136903e822f003c0d0811682db00446e482b902d9091e1ec8491069908fe0d091ee847302c41e9415182a202120b8c1a302e1035e04580d6843b0d9432c821c84630ffc116c24f0ef508a615e877b1b450896117801502bb366c907815c843f483c00c8d03011a06841f487270ef6185a10ec365034619540b8c17b1c9205c210bc0150981083600887e4840f00646e4877b118e330c11a82bc809f14a402740c986e612fc230802108fe11941b080c9068102be6f18e2524fd023e057830906b21264193808f09b108167c78d691fe9080e4f09280840300ec19e853704d107fe28b82ef172507f684688a9210d06a611881a902f907ee05890168047006401141f58dda08420f9c27b02f901e603881c907da01e454341eda4263f9a0ebc1b5198504a60948e96834b0a4c685414982923c1a0b6c01102d905268d381d720c904460a4842681a3034408883d506a902861ec80a106aa3b440d241e786a249541aa40d9803203641ec82c1013a0d541bf86810509076e5c88ea8829b121c1a1814d1e0e075e8bf88eb22d507561f1877b0349074e18084050971072e4548ac280cb02741ec80a706320d54259837f0b9225ac39383a1076e01948e740d780320f6405380d90632035c1aa41c587d2129c1aa41c38caa22220dcc3d9081906de06681d6835706d40ccc21502f9065e742801f1f7d064e3dd834282e7005411981c5030505c6562838502f505b60df817e822f061432c8116820b1d1c32c81050c72110c2148597070505763bd835e82b7072430941539fd612047e840d381a604c4031414f8142373418f856c8297166c93240d79e62035c1d040e9895a321c1c48305195208dc039860d01d10236921808d2516265a09bcd171f55013e1d5804f1bed04be1fc8fc0824f088c372411f80320c3a089c15105f9020612a808080b3016400740298052003a083c0671169002e005800e81d3144413e40e787d212a470440d987b219247c0809700020d52065c06700860fc41ec800106aa3cc406b82e6818729c463840c18c26192c3168e66817f0e0493f40b788da3a2a050d1cf01ae0282009c0b1025d003e009836b001d028e47e82a1111901d62b6860e802701d400780130133007c7424075801e004c03a8013001e026405185d1003e3a344478e8a8133004c00780b7017e026400f8083072a02c473680d9073e39fa04cc5430132007c73f80b1043a052c1a7847d239239b205fc0b70026003c547801f01063a3459384bf03223a5205bc013001e028e00f8291238e3a4a04fc01f1d15025629791d881070084016c01f1d2d004e010800f80260984652800f18a6004e0098a9b0026003c0168ca51fd101e6098844680df195c1e8901680d707cc454903c80cb1924217402d801e004c00bcca5003a3bea009c013002e003c0168fcd1f82019c66f8fc2805b019c7e1822907b603cc7de80d91f0a120c03384b71f85005e0098079003a003c009801700ca00b40d582391dce3b6c29484e71dc61de48f88aa71dc247349078082802f003c0098017003a022c77082631d6500b6009806718fa003c009802d00ca01ac00e8cdf1db501ae033808b025a01ac8a181d504920f845d2870307e6189c8a380b7032216da035c08b025a01ac45480d9003a3a742418d3508c501ae1ed808b223e) (q (ReplayFast.packedGroup 6 0x6a445d86750ed9009e01380551ff632947e14055801e00640138047002a0154039cf97153e3f6a02ac00f002a01546528f8480ab003c00c80551f7a3f141e18e8480ab01541498031008e011400780191fae04b40138001128a05847ec873905fe0c1c355861304823e7409a8ba680ab2a7c023c00f004e005400c802d1fbe3f3c7c48fbf1fd2120c135800f00830a9c94f4027802609b40188cff004d00b61ab8031004e2234009826d005a0644018801f010602dc748402d86ae00c40138099003e020c7488e8d1d2a0fbc7404013805a304c3308055008e3a3c74b80311d2201041ab801301623a5439c86c104f21a6412284bb01fe03ec039828b1ab20e7474387bb192501ce00780790032028419c80b1007a003202ac02d0cc200c400781a300260152016c04106ae00c4013800f00e614d433080190142027c44683f9005901ce051804080ab06248f8929f01d622ec1da4047803e0102022c00f038205dc0c4923d031501060208047018e011402a866100ce02a2023c66100aa00c40208047025a011400780c900ea043406984c1031e02e40c180d500e63f2c7428fc5017e3ef206ac22d001d011e00781a3008d034e00780150192015402080671d0a3f147de810b2599032600780c9002a015402080450cc200c4023819f034605dc88e8075021a18542b680eb031a09144a28dad1f223e5c7c7837d1f29032602a8041008a003c33080310fca04b403a810d008e02e40c18263036a03061278d50817348a401f8614808f011c0c540758192351c2cb82ae80e7003c0c581a103f206340f182f90316483403986a3050e0da2039c1f9031a078c17c80eb025a01cc35d836709c647b46a3807480e704b40c680eb03c60be435d840f02d20e8c06485c900e901560208045001e198401880190a6a028402a800f00f200f2036c8a7044d01560228031001e006429a86610142019c02a90011fea013c7f64055801e011401880190a6a19840508d03031e04f41b6806724fe01547e6812f1f85015619a800f0032003466b81a5200d011619a921300621984022806700e601b406080b900a90306330800f1ff23a347e98381259a49fc33d818f042d02e60188661066a003c909804500e601b40968ce91fb2055c0b381cf1f0e0334056824f05ee030493a861280db019c7fa806d1fa901ce0188661066a484c0228269001e198419a8067242600c4022812d1a0602cc169818f027a0db400c80b9149601cc2f685ef200635d47fc8fcb1fe218f431f86c30d8a208c1418dff0622146c28f87fe818303fc272800f08d6094406082c51a8e17240738e66818303fc12884e502560b146a340b383420af43bd826e808f003c0c482f103c607040234045801e068c94f926303de0bc413940418cc2003c0228f89045e00543f28fe101663f9c36f86c11f7e02cc7f38031001e03347f180ad049e01046098fe90c421ce425d80ff1cb20bb47cf829518fd01067ef80411fd2050c7cf40b39f7e004c038cca500823fa2022c661016601c402280771fbe01047df848512223fa411081f480e300c400781a324c64a7c075822d23e208f40be40459fce3efc7f0822102ce3f7c60989171fd100c603880c10062035413680451f1206341228dad1f7d011601881251c020354022800f01a6068c13680310342063c06080e51d1e39fc93f92b306da1eec31d92df1d0e016c31986351d1a00641a883530e9e112419f40e581ca035413680d3031e10f400780d501a6068c13680c11f1e23ac7ea8019241e098a072c0d5008a003c06981a304da063c01f8c630c764acc47f40d5801e0354907820681ab003c06985d10346030403880e501aa23fa072cfdf1f123f3c241826a81ab23f401880d3001e0934907818d139e071c1e081088063003c06981a10182077c0c282bd0ef6035466181830006222407286570e5e185c308864b006224ac96e856f118603ea072c00f01a606840ef877b01aa068c0388cc3073a073c0c780c1008a09b40728057096a04047f082051fa904060808fdf1f7e3a247c48fcf090a088455141018202149c7de85e71fb504067c389df1f1903963bd8cc304da039408092b324fe1b0431d844d0c220f04388866d039a08847c389cf1f1104067f08e8f1faa23ac7c740e59fce3e547ff85271fb10356060800f01a6077c15e823504da0114038819701aa3fa47c48cc91f3d035600f8ca51d2d034e0078d030316003c060824501a6071c0ac817d04da085496883c1041e3ef44718f8481a7093400740cd802a08bc3bd822902fd0306112800e80e3003c043876d00ce011403880a9928a197a038c00f00e2483c0b64071801e01c4045876d00ce0cd402280a9031206343eb8e670842034c06080cd01aa2ec43b486b1049a197c11a892a81a705dc11840c1815201140c6876d0312185c06083690d62034c907810881a7019c32f40c181521f5c00780710eda01141d185c70182060c33c92288183003c03880a90fae399c21083a30a2605a400183988153003c03880a90182022c064862d2049032656683668153003c046c1c7049901c604581a30a6a48d4931817b00e20adc0ef8e490ef5021e00c808d07d2096a022cc13008a3f0c4148fa280e704f40998d02808b003c022821f008a33fc136800f03ee087402a806d1fb23f540b382251f0d) (ReplayFast.packedGroup 6 0x7c0a5414f80ce44cc52e908882973acc52e8ee6828703dc00c8015006a051c0a1811d223e0b0c8918b912249050e033913322620cbc5c8912c823b007c7718edf0a4e3a72089c0350226051c033832f1045044e0a3824101ee037c02b87350286044c1e580cd0032007c08e82c31dda3bc45c88ef2823b04740a28291238a3abc0ed8eac828b3af42938e98823b3c5478d8ec107ae3c72082c17f1ada06041168187027a01f408e405b80460d4c0828dcd0226016a08cc4970922046439a8327022607520a1c16b00b1037e02c929f048a068c11680de828306947b5413d83b2077415241378cb6031a09ac53d040104ce0c7927e825f3b5c77380cf1ce504a6003868c8243092c12782a4823f136c077406d803e3a9a006c33300320032001c00300d9043e001810e823b000c124411780061002088c00303e5042e001814280df000c03740dd80060372083c00302c5041600183868203000c23540ff800607c207ec003252d03ee001925c81f3000c60140f78006180a079c003159103be00180fa8197000c07c40c3800603da058c00301fd02b600191ca801b000c00640a1803e3aaa043c3c71c260d6c1d440818032028203dc0671d7501460ae805080e7096c028406b802a08a2018c0cb053200c2022c3150089014e12680508037019c00d40498006328a023c003248900be00e8012804f345c855400782ea062c02481888007014c01380030162004c14d8003002602c401782e10016014c0138d731c2201ea001c02f0162002c056800316ea07241f68072800702c40058003098202c401782e1004e014c00580030fca02b4003819f020a081c07985c70b9e079c93983c100d6194402380b322ee33c41d5406b800e07846de80ef0109011e058800b00061f940178027040e03cc2e382e10b7e151c2e780ad03421dec08f819f00a6194408581110166248419787cf19e2030c62e4027805e02c400580030fca02b412f8d03033a06840138087025a011c24581410ef60b541f48612808f02c400580030fca021c681819f031e02041708047002603f40f1818d048a00740358107056a3b047088f0081fb000c058800b1a060684056825f033a0e341a3824f008a03f425d84e5064e0fa46e98354810f02c4043800a804f045c00180b100161f9401388292281009e0138117000602040588101235a451c4ee8c72820302c4013800b022e00bc681818f04be0db493f8d091515009e058800b00061f94040802f1a06068401380ad04be06740238d030342040412f41178162002c0178d03031e02b412f819d06da000c04087e5148a432493f8087143205040e282d5008d040624582bd02da08d416a88f10201042e029802f0162002c8578e1122f5041e7818d771d8501ae0358ebc820b07740a84101894e1a32079c0ad0162000c15880f30b9211440f340f3815a02c400183a10561039e84487a9224d01ae6bb8efe80a700bc05882e100a5015600f8f1280a701540298d550162014c026802f0016013c276405380a602c490e8053005e02c4005801f1c223b6a029c0b10016000c0178055034a02c422080b1001638440294055805e02c4035805505c2013202ac0b10016342402a406b80aa02c4005800300d6007c68b8eba81c7007c783406b991e00bc03583fd074d01ae0178055000602c400587e512360ff400f8bb31d7a059c7604055805e02c4001801f00aa3acc7018edc80ab007c76d802f01620b82017c06b016200bc0fe80552236445c0718d7722321cfc00e80f280ab01ac058802f0016000c3f280ad11524504894808101c613049668de5034211f405a83c1004e0074290805509160af2035c0b1005e007c071402f805e041c45480b101ce13b40e5402f905200bc058800b020201ac056800301021f9484e900d213e42940b390a31b9205147ce8d9709160a9411a826280d702b40588003000e4264035915522a614ac14891d9023a1ea47ad81210782190c49d402f820202c40058003005e345c84c402f8e7e00bc058800b1a120512080d2af01cf02c4684800a81cb08d415940d58b3e052a069c1b51aa103260108242817f3d2c6748f54816f008400940a9a2563d2c88b9127039a384a051c48b019901b6033800b038e08b40c581a100d9027e00a87e4813308b494f4097a59a39d2039cd0700224a9430b8df10e5208f2038c46f0599011618982f3114d010e24183448047008c24d8ba9005100c602183d9059600ec1728165012e0c9c0a78246805b084488b4027975a32441b44013804e004c0168fbf004e004c01680708027004c2e8826c804f004c136806719fe009c04c8ffa804f004c1368067004e011c0078045015200c4189816c808b019c013801304da003c67f80a3026e3f32018c067004e004c136800f006201140968cff008e13040cf8dc9015202dc95281c9189608ec039809f0cf219fc22a40b7821a399c21685bf07921da2023c00f098204f40748207038a0d1c1c6819d008e0c9a054c01304da33fc0548f251fb60a747f940a98152329478f40a98152329414e8fc0815302640188fbd1fae3f44149894505fe3f62051c01304da064404fc099006232947e38f9b18f63f2a04ccca500ab019c7e1404782aa139412780fc808b003c3f28027802609b4018800f002a011c01381a3253e498c02280eb02fa)))) (q (q (ReplayFast.packedGroup 6 0x10e00b8043004e4552021c017078e010c8bf8de51ded010e00b883d24b201048c34033804e015c021805d0066195484c8365078e3794856405d80c2009c02e83c722b6426429582911a16244400a903c80bb0184013805700ba1ea484c405d9bca01748c590b103460a446ea92ad002a414a021c061004e015c0218065078e379402e918b00824642032c2d922be456c29486688087010c01383c722be01842f38027078e018416c88cc8087009c021931122bd010e03080571bca019403c80410086415a03cc1ad2319019611b83b326224632030c0270056449c88b83c7002e00ac0739128804f005c0158019004e02ec89440278056009c030804d0032345a013c0170032009a030c0571c22013c03283c125720db485a80191c220ccc9098061216642c400e8535001a004c85681330209019600c8e110666015c032921300c242cc85883a91a1600741f98535001a004c856810502ce1b040c781a1201e17ac057812700a2033431d820b215e07741278b9b187609e2032c04f1c2242d2030c017003200ac07482071b9205e400492dd06260bb490480c280af005c0158ef51dee015c7748e111d6d015e0158ef5002e0f1c77b805d1df24c441a2819b1df5014e00b805300ae01241474057802e014c147801700a645541068d970916116c0b6904d029a460a029c06100a608340088057209e40b40e4802d207a379496681a50782234c683905680af018402b802d041a00446258d17213242b469090b080af08340158c4b005a033402b8d891535014e02980619db2004468b8eb680a70834029802d222e2d5c5234053805a08344148083213100b60248078805700ac0168081222d00b6015802d1db201840328483259a44ac0d1801d1f7e365c029929e805700b4547802a8107120c0f583428057329401590b480c300ac75b900f002a03dc0304065802e0192016c017005a019601590aa805b00ac01681b9216219dc84c402d807613a2015c017005644a41488d170362084c00a8011036a0914826808d1ec500ae0158019010500ae01c806500563ba488b8d17002a00740168fce805705ac0158ed91cea0a4468b81b1042600545d781b5048a0236091811b022100ae0158015003a03dc68b8fbe8057005c032801d005640b47c48291042200ec10a810b14d6415a015c0650906291c231802b0a5a02f40918a8f1ed501960468065002e20a48948ed923ba007428c805d08723efa046c01700ca0cdc8c18ef9225e0a4400e81b304da073c01d92631c3e462c1e1905280cb019477c915b00ee0074136408380ee345c54d40819db201dc062406580ca005404080f70192004a040c01507b20c640538ce508fa02042318519076e112c29a83a08103005c00a809d051d019600b808322aa006403280808107020c046801700320192046c829222d020e040903d090a4a348af4081802e0364040402d802e00ec81e808314d6085484c82910059020e00b8f5b22aa457c16c8415213101ce76c80731db6020c77281a71d65020e00b8edc80ef005c005801901ed01ce00b803b001603dc0068edd002e002c00a816b00e62ebc21d8ee880e73b9476b80db1d3901be0d781ab041d01ae00b800b034623b2033c017013e002a007c1df001d016e25182fb19c901160b98d0304e20af40de804509ca093c058400f9b7a003c15e88a1054900d67708ee50f1a3b9a014c2451b59008e3bd82bd02fd005e02c802900ce005c01a80391e964224609832f0046445c76c801d0026028c01d902d23b214641de806f0782238c897402980ce005c01a833900523d2c07d8a9a8053019c00b8035224e422460991330046033c88b4017806a008c6098067002e0cbc0148011194a3bec8be915f1ed60f1c6f2918d00ab2c4c94f4029982600d4033832f1a15005e01a8c1300ce00a400b8012805300ec02d80351826019c197803b00520ef490283dd04ce133c43d850f162603ba01ac023182600d402c80550042004c05184cb0ba2007c777836f1d3d015602c8055014602da02ac03500b2329419c8c1300aa03ec041405580d6304c02a83730686007c23e8e7d1d5e332c7098f1d1e0a08e409a81fa80ab037c609805480b708e402d406b9826020a01ac073251e024c61186570cb601dc03580590046304c0b8808d006a005408e403580b205fc657818f0c7602a40478035016d02a6097821906ea17b48a640938672016407d80b6811f114c2f6913680ef016403580731846195c8488eb3212623ac90780cd201501ce609801f1dce01cc76d83fb171a3aca039cc13003e3b9c0358059026e3b940498739002603dc01d80151d660a5c52e86f5039e1464931806f023901ae01180f080b704d40374053845a05640904023804608ac03b402380b2014c609802300321f94040800d16ea0334245803c80a7304c011805900321f94040800d00a62dd4120803d020a06840cf811900b5014e609802300321f94040800d16ea014c039920f063a35b41f183e900d6098c068808f030a02a40658cd1067e10da054caff09b6243c0818638811f082408f839a8103035c0404057a26244ac89780a9039a339c93f4031803e3ad44ee8e9e805300d402b80290a6e14f409a84cf0b9e051c32d8ba9011e00c407e80ef04a61d4c0e9405780ae146429e8113028e050c93181cf029e) (ReplayFast.packedGroup 6 0x1c7464009802e1eec1ba806b1d1a39fc06d8e94800b005c02c80310002001400d80090026007473b8edd0022345c03d401b802a00240178017048a3a9400d8ccb04ba4b2476e401b802e3a94746836d06d20d9c2cb802524c6006c18688fa804b005c1b6836707e609147838025025a3c2440491b5036a37f42f0861100521c441324029802e3c2c12e8dd708ae0a4c01a4025802e022c14e8efc8013004c00a80088037068c93182f100c9002654f801d007d00160008031000a0162003ca471cfd00160c581a3002a004c00e8036800301640188005047e00040c6813d0316063c00a800900360e040148007096e01046f2829d08fa0f040af80250bdd001e014800900360e04000818d03ba062c6de929f025a001c00a8041148e3cac66f80b31e6500a600b801b001208fc000818d027a07746de929f025a001c00a8029259a37943bd820307823162014c18d027a062c0c7873f002e0e049668de5053a11f41e090590bde0984012c6bf0a41006e00b8007003639dc14e873f1df9006e0038015096e01042418ea3053a39ba004c01700024a7c0048f07002a2a7c753400980024a7c00380150012006c000929f0012005414e8041032a010a00dca9f1e5d002600b8001253e001c7bb829d0e7e4652002c01700b200c4000929f000e00540138005003600940718027003e005c0138373068611f44e783c100e639dc752808700123bf4787803b077a0a4c5208eba804b00c402c8015000e000494f800500361984013802506e60d0c523847d003e01cc6828e6f1a02019c0048eae804b009c014848300d9006e013801b004a278c014c3430ece0dd4788402586e6291c40c80a08037005c013814906e60d0c00f89db1e150016000823f097a365c0138dbd253e001c00a8005002e000494f801f00360d0c1ae83731e0d006e00b801500024a7c05a8829028a00cc8634005802e194c0e3872f018e02240db83490c2a34cc65640018002001411a8d970241001600b801b000208541228007002a009401480b5000a005c05a92cd20664724847402995420002012c0170406083c7a892cd1ce5006e00b8001047e498c09e8235002a001c10a82c7096a006c0d1824504aa0ed40f48029004a083c00b80b500864232012c0171a5602d401280432061009609189fd004a22f2014c017005234ac7a7801f017d00a67a08f3700523c9a00dc215048a083c00b80b5000b3b8c02e8edc800300040d1809902f900066cb8121049e08b40038015000205640c180050e5e496412082d102760422000c039031e09541168245000e005400080f5003600de01f8017006e3aec4148edc806f016c75e88291dbd006e00b801b008602d424184811052406200dc017003e009c39f836900360db401b8ccb1e59010e1a184b700f100fe74e88291d3100e6116817c800305f40c181850002021200dc29d0036057c25b4037802e080c73c92cd1efd008e00f8072800f001c2458806800f001c00887e5006e08fc0118dbd031a04f416482c70c22038402f4023802e00440038039047e005407c80270fca093c011816d0592185c1e089cf02920a8486687a92341005600a8c87036a03040664015819a093c6bc8055002601840218017007200543f2822f00a2033418b84c1223a095c08782c50c26183c01f813f0e4e12bc05640618026033400a87e5045e014418b80430202447403a815b0079015600b80550146004c32f80150fca08bc0288043019a0c5c00a84c1020244740638075014a043405c4055819a25146c4804b816e009a019c2a102dd00c60188033004e007c02540338066012e76b88291d6900ce0308069223100c602c8033002e427488d80311a2d00ce02c80310fca0164018804b0066009c68b92ae806701540258cdf1aee3ad4853909f214a33fc01990a3019a055c00e81dd0025015604681f719be35dc853404b9dae00ac4a29087224614ac1d6846507e612ec25f9265004d00c600280150102484c018804b038600cc89090870a562444815403380aa35dc0194055a01a427c85281672145012e0d19263253e073c122806f0102001492c821d034600c40088015074a3d24843902b00964484013922300060662018c017213a446c1488055002e427400280150102446c148921322de070c8b5916d00620de40134081802a004404082c30106337c046c027003e223c75a4083802e427482080951eb9020600b9171214e3bcc6bb802a80bb0a8402e407986ea009a033c293122e4b242f381b104b2079416e81bb24410196063873f0116078c075864f038219d40be40618e7e00ba02ec4b7004d016e2418a47096e0dcc013402980524a7a02bc01925aa088c6e486dc80a7340c12f80e9033a06841c58ab501fe4b5415e8235198623c409487b901aa1394065404f84be0e2c1c6809b16e6016a021c021004d010601d841b12020db41a083c1077231d2019c88f004d00ae00f8027802e002c00b802b00a6009c7b08f6300663d9c79c852b1c2247747ad403380a6009c0198f29002a3d2c02181408067005c02980271ec63d2c0158f6100663d9c0218f6b009e01047ad8f650906025a021c01700a6009c7a580ed1ec500ce02980271e9608843d58f38804f0184013802b006601a2013c017005645dc0219183004e45541e383450682121c82680670229)) (q (ReplayFast.packedGroup 4 0x3c41481d1004220a400f801300ee3a02009c01700160034002803d009a477c1fd83c125720db472b84bb1d7627c40588ec300fa0492007c017001608bc002818d039e003c004c1af0466075a001c003002e001400580490012062c0c680dd0023067496e83528013005c00580050342061c00b800b00320ca46f84003802e002c00c87e5000a0024001801107c60fa4009835301e60e82009c017000a002c00c837f24aa12cc487850f01dd004600b800b00e23392004c017001600646618df11c76005c00580050222003416d803d00fa0632002c255002e002c00485350022014c0138023002e093c00580110a6a015c1228013000a0af407283cf0425001600b800b048a0012009c0170022002c29a8053005500460088027002e097c00580090a6a340c0c28d97066603ec10d80ab0646040c006807f071a1f7c2118121020e08cc09c84a3015900460048357004609141098017001614d41228291003e005c7608ebb1d86100c75e4009802e002c0258d03033e097c098824f0242002400b800b1a06068412f838b071a011440381bf058e018c1f58327022e04aa004c0170016012c681819f0242093c00c8047045a098c16482db0079001e76f8ee324fe3b92002c09123a1000602c80310002001401380150042009c004801f002e) (q (ReplayFast.packedGroup 2 0x5c00180e90015000e00b80070016000c1178005031a073c004813c800f012c00b800d0016000c29a80050316097c00a818f06da00bc003400d802e002c0068535000608bc0028013004e063402281cf001e06bc09681b5198608cc09e85d70079005600b800b008a0034027803c8027005c005802d0006) (ReplayFast.packedGroup 1 0x1640b58001002e002c00288c70006330c11a82bd000e00646e4801101fd001600280d2800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34933 : (runProg 6 (evenMask 217) (s34933,get4 s34933 0) p34933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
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
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h68 h75 h77 h83 h85 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34933 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7162,(R u65 Z20 65)⟩,⟨(R u96 Z1241 96),Z5083,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1993,Z5633,Z1993,Z1993⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6530 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z342,Z4536,(R Z7408 u77 77),Z342⟩,⟨Z1466,Z5214,Z1466,Z1466⟩,⟨Z2144,Z5752,Z2144,Z2144⟩,⟨Z2988,(R (R Z6733 u68 68) u77 77),Z2988,Z2988⟩⟩,⟨⟨Z565,Z4854,Z7537,Z565⟩,⟨(R u32 Z1628 32),Z5375,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2261 48),(R Z5961 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3143,(R Z6860 u68 68),Z3143,Z3143⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4989,Z7778,(R (R Z933 u81 81) u114 114)⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨(R u48 Z2405 48),Z6194,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R Z7038 u77 77),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3873,Z7205,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1317,Z5116,Z1317,Z1317⟩,⟨Z2020,Z5658,Z2020,Z2020⟩,⟨Z2807,Z6573,Z2807,Z2807⟩⟩,⟨⟨Z377,Z4720,(R Z7449 u77 77),Z377⟩,⟨(R (R Z1516 u77 77) u85 85),Z5258,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2176,Z5810,Z2176,Z2176⟩,⟨Z3026,(R Z6755 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z671,Z4904,(R Z7694 u89 89),Z671⟩,⟨(R u96 Z1650 96),Z5407,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2308,(R Z6014 u68 68),Z2308,Z2308⟩,⟨(R u118 Z3189 118),Z6893,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u83 Z1017 83),Z5010,Z7805,(R u83 Z1017 83)⟩,⟨(R Z1869 u68 68),Z5541,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2437 112),Z6230,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3464,(R Z7074 u77 77),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z261,Z4032,Z7250,Z261⟩,⟨(R Z1358 u89 89),Z5140,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u48 Z2045 48),Z5692,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2861 u54 54),Z6620,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z486,Z4767,(R Z7467 u77 77),Z486⟩,⟨(R u96 Z1548 96),Z5303,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2206,Z5849,Z2206,Z2206⟩,⟨Z3054,(R (R Z6790 u68 68) u77 77),Z3054,Z3054⟩⟩,⟨⟨Z723,Z4927,(R Z7712 u89 89),Z723⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5441,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2335,(R Z6058 u89 89),Z2335,Z2335⟩,⟨Z3234,(R Z6943 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R u118 Z1134 118),Z5040,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u112 Z2474 112),(R Z6322 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3596,(R Z7120 u89 89),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z295,Z4276,Z7270,Z295⟩,⟨(R u32 Z1424 32),Z5173,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5730,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2946,Z6700,Z2946,Z2946⟩⟩,⟨⟨Z511,Z4810,(R Z7514 u89 89),Z511⟩,⟨(R u32 Z1579 32),Z5337,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u75 Z2231 75),(R Z5875 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3101,(R (R Z6835 u68 68) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4959,Z7741,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5467,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2362 48),Z6132,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7001,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u83 Z1193 83),Z5064,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u118 Z1960 118),Z5605,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2645,Z6373,Z2645,Z2645⟩,⟨Z3684,Z7139,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3828,(R Z7188 u77 77),(R u65 Z30 65)⟩,⟨(R u96 Z1247 96),Z5092,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1999,Z5638,Z1999,Z1999⟩,⟨(R u118 Z2775 118),Z6536,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z349 u67 67),Z4576,(R (R Z7435 u77 77) u89 89),(R Z349 u67 67)⟩,⟨(R u21 Z1477 21),Z5228,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2157,Z5768,Z2157,Z2157⟩,⟨(R Z2996 u114 114),(R Z6739 u68 68),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z590 u11 11),Z4861,Z7544,(R Z590 u11 11)⟩,⟨(R u32 Z1636 32),Z5382,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2275 112),(R (R Z5970 u68 68) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3154,(R Z6865 u68 68),Z3154,Z3154⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4993,Z7783,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1844,Z5502,Z1844,Z1844⟩,⟨(R u48 Z2409 48),Z6202,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,Z7044,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3877,Z7212,(R u3 Z149 3)⟩,⟨Z1329,Z5121,Z1329,Z1329⟩,⟨Z2025,Z5666,Z2025,Z2025⟩,⟨Z2821,Z6580,Z2821,Z2821⟩⟩,⟨⟨(R Z404 u68 68),Z4734,(R Z7453 u77 77),(R Z404 u68 68)⟩,⟨(R u32 Z1520 32),Z5262,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2180,Z5830,Z2180,Z2180⟩,⟨Z3032,(R Z6760 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z679,Z4910,(R Z7698 u89 89),Z679⟩,⟨(R u96 Z1654 96),Z5418,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2312,(R Z6022 u68 68),Z2312,Z2312⟩,⟨(R u118 Z3193 118),Z6908,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z1030,Z5015,Z7822,Z1030⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5550,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2459 48),(R Z6295 u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3514,(R Z7080 u77 77),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z276,Z4156,Z7256,Z276⟩,⟨(R (R Z1385 u11 11) u19 19),Z5145,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨(R u112 Z2058 112),Z5701,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 Z2867 118),Z6640,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z497,Z4779,(R Z7472 u77 77),Z497⟩,⟨(R u96 Z1558 96),Z5309,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2214 u11 11),Z5859,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3074,(R Z6796 u68 68),Z3074,Z3074⟩⟩,⟨⟨Z740,Z4937,(R Z7717 u89 89),Z740⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨(R Z2344 u77 77),Z6090,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3249,(R Z6982 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u118 Z1140 118),Z5046,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1945 u54 54),Z5586,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u112 Z2478 112),(R Z6328 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3617,(R Z7125 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z300,Z4332,Z7275,Z300⟩,⟨(R u32 Z1431 32),Z5183,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2112,Z5736,Z2112,Z2112⟩,⟨Z2965,Z6708,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z544 75),Z4823,(R Z7519 u89 89),(R u75 Z544 75)⟩,⟨(R u96 Z1599 96),Z5346,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u75 Z2235 75),Z5930,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3108,(R Z6839 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4969,Z7747,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5472,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2376 112),Z6144,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7007,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u32 Z1209 32),Z5068,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1967 118),Z5611,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6392,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3712,Z7144,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3832,(R Z7194 u77 77),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5097,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2007,Z5646,Z2007,Z2007⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6548,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z354,Z4604,(R (R Z7440 u77 77) u89 89),Z354⟩,⟨(R u21 Z1483 21),Z5233,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2164,Z5785,Z2164,Z2164⟩,⟨Z3005,(R Z6744 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R Z617 u68 68),Z4880,Z7551,(R Z617 u68 68)⟩,⟨(R u32 Z1642 32),Z5389,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2285 112),(R Z5990 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R Z6872 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z1002,Z4997,Z7795,Z1002⟩,⟨Z1850,Z5508,Z1850,Z1850⟩,⟨(R u112 Z2429 112),Z6207,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,Z7049,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3881,(R Z7241 u89 89),Z159⟩,⟨Z1348,Z5127,Z1348,Z1348⟩,⟨Z2029,Z5672,Z2029,Z2029⟩,⟨(R (R Z2834 u115 115) u117 117),Z6596,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4743,(R Z7458 u77 77),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1530 32),Z5266,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2184,Z5834,Z2184,Z2184⟩,⟨Z3041,(R (R Z6779 u68 68) u77 77),Z3041,Z3041⟩⟩,⟨⟨Z694,Z4914,(R Z7703 u89 89),Z694⟩,⟨(R u96 Z1658 96),Z5433,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2317,Z6030,Z2317,Z2317⟩,⟨Z3203,Z6914,Z3203,Z3203⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5021,Z7850,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1901,Z5564,Z1901,Z1901⟩,⟨(R u48 Z2464 48),(R Z6312 u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3533,Z7086,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z283,Z4212,Z7261,Z283⟩,⟨(R u83 Z1404 83),Z5156,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u112 Z2067 112),Z5711,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2891,Z6650,Z2891,Z2891⟩⟩,⟨⟨Z501,Z4783,(R Z7478 u77 77),Z501⟩,⟨Z1570,Z5315,Z1570,Z1570⟩,⟨Z2223,Z5864,Z2223,Z2223⟩,⟨Z3080,(R Z6800 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u75 Z767 75),Z4943,(R Z7732 u89 89),(R u75 Z767 75)⟩,⟨(R Z1761 u114 114),Z5454,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2348,Z6104,Z2348,Z2348⟩,⟨Z3258,(R Z6986 u89 89),Z3258,Z3258⟩⟩,⟨⟨(R u21 Z1152 21),Z5055,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1951,Z5590,Z1951,Z1951⟩,⟨(R u112 Z2482 112),(R Z6342 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3654,Z7129,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z310,Z4432,Z7282,Z310⟩,⟨(R u96 Z1445 96),Z5189,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2128,Z5743,Z2128,Z2128⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z6716 u68 68) u77 77),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 Z551 75),Z4831,Z7524,(R u75 Z551 75)⟩,⟨(R u96 Z1603 96),Z5353,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2247 48),Z5951,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6846 u68 68),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z4977,Z7753,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1820,Z5480,Z1820,Z1820⟩,⟨(R u112 Z2386 112),Z6158,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,Z7013,Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1218 32),Z5072,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z5618,Z1972,Z1972⟩,⟨(R (R Z2653 u51 51) u180 180),(R Z6504 u89 89),(R (R Z2653 u51 51) u180 180),(R (R Z2653 u51 51) u180 180)⟩,⟨Z3719,Z7150,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7199 u77 77),(R u65 Z71 65)⟩,⟨Z1312,Z5105,Z1312,Z1312⟩,⟨Z2015,Z5653,Z2015,Z2015⟩,⟨Z2787,Z6560,Z2787,Z2787⟩⟩,⟨⟨Z360,Z4656,(R Z7444 u77 77),Z360⟩,⟨Z1489,Z5242,Z1489,Z1489⟩,⟨Z2169,Z5797,Z2169,Z2169⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z6749 u68 68) u77 77),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z634,Z4897,(R Z7689 u89 89),Z634⟩,⟨(R u96 Z1646 96),Z5397,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2295,(R Z5998 u68 68),Z2295,Z2295⟩,⟨(R Z3180 u54 54),(R Z6880 u68 68),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z1010 u19 19),Z5003,Z7800,(R Z1010 u19 19)⟩,⟨Z1865,Z5519,Z1865,Z1865⟩,⟨(R u112 Z2433 112),Z6221,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3458,(R Z7068 u77 77),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3885,(R Z7246 u89 89),(R u65 Z227 65)⟩,⟨(R Z1354 u89 89),Z5133,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2038 48),Z5679,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6604,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z475,Z4757,(R Z7462 u77 77),Z475⟩,⟨(R u32 Z1534 32),Z5287,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2188,Z5841,Z2188,Z2188⟩,⟨(R Z3049 u115 115),(R (R Z6785 u68 68) u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z716,Z4920,(R Z7708 u89 89),Z716⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5437,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2327,(R Z6042 u77 77),Z2327,Z2327⟩,⟨Z3222,(R Z6937 u77 77),Z3222,Z3222⟩⟩,⟨⟨(R u21 Z1101 21),Z5034,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1919,Z5570,Z1919,Z1919⟩,⟨(R u48 Z2469 48),(R Z6318 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3566,Z7093,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z291,Z4228,Z7265,Z291⟩,⟨(R u32 Z1414 32),Z5164,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2074 112),Z5720,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),Z6668,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z507,Z4803,(R Z7487 u77 77),Z507⟩,⟨(R u32 Z1575 32),Z5326,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2227,Z5868,Z2227,Z2227⟩,⟨Z3092,(R (R Z6830 u68 68) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z777,Z4953,Z7737,Z777⟩,⟨Z1770,Z5460,Z1770,Z1770⟩,⟨(R u48 Z2352 48),Z6114,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R Z6991 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u83 Z1180 83),Z5059,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u118 Z1956 118),Z5598,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u112 Z2487 112),(R Z6357 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3675,Z7135,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z335,Z4480,(R Z7403 u77 77),Z335⟩,⟨(R u96 Z1452 96),Z5203,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2134,Z5748,Z2134,Z2134⟩,⟨Z2979,(R Z6728 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4848,Z7531,(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1607 96),Z5362,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2254 48),(R Z5957 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3134,(R Z6853 u68 68),Z3134,Z3134⟩⟩,⟨⟨Z923,Z4982,Z7770,Z923⟩,⟨Z1827,Z5489,Z1827,Z1827⟩,⟨Z2401,(R Z6174 u77 77),Z2401,Z2401⟩,⟨Z3393,Z7018,Z3393,Z3393⟩⟩,⟨⟨(R u96 Z1232 96),Z5078,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1988,Z5628,Z1988,Z1988⟩,⟨Z2674,(R Z6522 u89 89),Z2674,Z2674⟩,⟨Z3759,Z7156,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3764,Z7168,(R u65 Z21 65)⟩,⟨(R u96 Z1242 96),Z5089,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1996,Z5635,Z1996,Z1996⟩,⟨(R Z2679 u115 115),(R Z6532 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z346,Z4556,(R Z7409 u77 77),Z346⟩,⟨(R u21 Z1471 21),Z5217,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2145,Z5764,Z2145,Z2145⟩,⟨Z2991,(R Z6734 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R Z586 u11 11),Z4855,Z7538,(R Z586 u11 11)⟩,⟨(R u32 Z1629 32),Z5376,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2269 112),(R Z5962 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3147,(R Z6861 u68 68),Z3147,Z3147⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4990,Z7779,(R (R Z934 u81 81) u114 114)⟩,⟨Z1839,Z5498,Z1839,Z1839⟩,⟨(R u48 Z2406 48),Z6197,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3432,Z7039,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3874,Z7206,(R u3 Z146 3)⟩,⟨Z1324,Z5117,Z1324,Z1324⟩,⟨Z2021,Z5662,Z2021,Z2021⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z6574,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z378,Z4728,(R Z7450 u77 77),Z378⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5259,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2177,Z5816,Z2177,Z2177⟩,⟨Z3028,(R Z6756 u68 68),Z3028,Z3028⟩⟩,⟨⟨Z676,Z4905,(R Z7695 u89 89),Z676⟩,⟨(R u96 Z1651 96),Z5411,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2309,(R Z6016 u68 68),Z2309,Z2309⟩,⟨Z3190,Z6898,Z3190,Z3190⟩⟩,⟨⟨(R u83 Z1019 83),Z5011,Z7814,(R u83 Z1019 83)⟩,⟨(R Z1870 u68 68),Z5543,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u48 Z2456 48),Z6232,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,(R Z7075 u77 77),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z262,Z4124,Z7251,Z262⟩,⟨Z1359,Z5141,Z1359,Z1359⟩,⟨(R u48 Z2047 48),Z5693,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2864 u54 54),Z6628,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z488,Z4773,(R Z7468 u77 77),Z488⟩,⟨(R u96 Z1549 96),Z5304,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2210,Z5851,Z2210,Z2210⟩,⟨Z3066,(R (R Z6791 u68 68) u77 77),Z3066,Z3066⟩⟩,⟨⟨Z724,Z4929,(R Z7714 u89 89),Z724⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5442,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2338,Z6063,Z2338,Z2338⟩,⟨Z3235,(R Z6944 u77 77),Z3235,Z3235⟩⟩,⟨⟨(R u118 Z1137 118),Z5041,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1925,Z5580,Z1925,Z1925⟩,⟨(R u112 Z2475 112),(R Z6323 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3614,(R Z7121 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z297,Z4280,Z7271,Z297⟩,⟨(R u32 Z1425 32),Z5176,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5731,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2958,Z6701,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z539 75),Z4812,(R Z7515 u89 89),(R u75 Z539 75)⟩,⟨(R u32 Z1580 32),Z5342,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2232,Z5879,Z2232,Z2232⟩,⟨Z3103,(R (R Z6836 u68 68) u89 89),Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4960,Z7744,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z5468,Z1796,Z1796⟩,⟨(R u48 Z2363 48),Z6136,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7002,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1198 u85 85),Z5065,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u118 Z1962 118),Z5606,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2646,Z6380,Z2646,Z2646⟩,⟨Z3707,Z7141,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R (R Z7191 u77 77) u89 89),(R u65 Z32 65)⟩,⟨Z1255,Z5093,Z1255,Z1255⟩,⟨Z2001,Z5641,Z2001,Z2001⟩,⟨(R u118 Z2776 118),Z6540,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z351 u67 67),Z4584,(R (R Z7436 u77 77) u89 89),(R Z351 u67 67)⟩,⟨(R u21 Z1480 21),Z5230,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2158,Z5773,Z2158,Z2158⟩,⟨(R Z2997 u114 114),(R Z6740 u68 68),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z591,Z4863,Z7545,Z591⟩,⟨(R u32 Z1637 32),Z5383,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2279 112),(R (R Z5972 u68 68) u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3155 u117 117),(R Z6866 u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4994,Z7784,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1845,Z5503,Z1845,Z1845⟩,⟨(R u48 Z2410 48),Z6204,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,Z7045,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3878,(R Z7238 u89 89),(R u3 Z150 3)⟩,⟨Z1330,Z5122,Z1330,Z1330⟩,⟨Z2026,Z5667,Z2026,Z2026⟩,⟨Z2822,Z6588,Z2822,Z2822⟩⟩,⟨⟨(R Z405 u68 68),Z4737,(R Z7454 u77 77),(R Z405 u68 68)⟩,⟨(R u32 Z1521 32),Z5263,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2181,Z5831,Z2181,Z2181⟩,⟨Z3035,(R Z6761 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z680,Z4911,(R Z7699 u89 89),Z680⟩,⟨(R u96 Z1655 96),Z5423,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2313,(R Z6024 u68 68),Z2313,Z2313⟩,⟨Z3194,Z6909,Z3194,Z3194⟩⟩,⟨⟨(R Z1041 u68 68),Z5016,Z7829,(R Z1041 u68 68)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5554,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2461 48),(R (R Z6306 u77 77) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3515,(R Z7081 u77 77),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z277,Z4160,Z7257,Z277⟩,⟨(R u83 (R u75 Z1394 75) 83),Z5146,(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨(R u112 Z2061 112),Z5704,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z2869 118),Z6641,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z498,Z4780,(R Z7473 u77 77),Z498⟩,⟨(R u96 Z1559 96),Z5311,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2217,Z5861,Z2217,Z2217⟩,⟨Z3075,(R Z6797 u68 68),Z3075,Z3075⟩⟩,⟨⟨(R Z747 u11 11),Z4939,(R Z7720 u89 89),(R Z747 u11 11)⟩,⟨Z1756,Z5448,Z1756,Z1756⟩,⟨(R Z2345 u77 77),Z6092,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3253,(R Z6983 u89 89),Z3253,Z3253⟩⟩,⟨⟨(R u118 Z1141 118),Z5049,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1946,Z5587,Z1946,Z1946⟩,⟨(R u112 Z2479 112),(R Z6334 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3618,(R Z7126 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4336,Z7276,(R u3 Z305 3)⟩,⟨(R u32 Z1432 32),Z5184,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2115,Z5737,Z2115,Z2115⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6710,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 Z545 75),Z4824,(R Z7520 u89 89),(R u75 Z545 75)⟩,⟨(R u96 Z1600 96),Z5347,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2236,Z5938,Z2236,Z2236⟩,⟨Z3109,(R Z6842 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z883,Z4971,Z7748,Z883⟩,⟨(R (R Z1817 u67 67) u115 115),Z5474,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2377 112),Z6146,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,Z7008,Z3331,Z3331⟩⟩,⟨⟨(R u32 Z1210 32),Z5069,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1968,Z5612,Z1968,Z1968⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6393,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3713,Z7145,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7195 u77 77),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5100,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2009,Z5649,Z2009,Z2009⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6556,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z356,Z4616,(R (R Z7441 u77 77) u89 89),Z356⟩,⟨(R u21 Z1484 21),Z5236,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2165,Z5787,Z2165,Z2165⟩,⟨Z3006,(R Z6745 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z621,Z4882,Z7563,Z621⟩,⟨(R u96 Z1643 96),Z5393,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2286 112),(R Z5992 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3165,(R Z6873 u68 68),Z3165,Z3165⟩⟩,⟨⟨Z1005,Z5000,Z7796,Z1005⟩,⟨Z1852,Z5511,Z1852,Z1852⟩,⟨(R u112 Z2430 112),Z6208,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,Z7050,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3882,(R Z7242 u89 89),Z160⟩,⟨Z1350,Z5128,Z1350,Z1350⟩,⟨Z2030,Z5673,Z2030,Z2030⟩,⟨(R (R Z2835 u115 115) u117 117),Z6599,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z459,Z4745,(R Z7459 u77 77),Z459⟩,⟨(R u32 Z1531 32),Z5267,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2185,Z5836,Z2185,Z2185⟩,⟨Z3044,(R (R (R Z6782 u68 68) u77 77) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z695,Z4915,(R Z7704 u89 89),Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2318,Z6032,Z2318,Z2318⟩,⟨(R u118 Z3204 118),Z6916,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5022,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1906,Z5565,Z1906,Z1906⟩,⟨(R u48 Z2465 48),(R Z6314 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3536,Z7087,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z286,Z4216,Z7262,Z286⟩,⟨(R u75 Z1405 75),Z5158,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2070 112),Z5712,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),Z6652,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,Z4789,(R Z7483 u77 77),Z504⟩,⟨Z1572,Z5318,Z1572,Z1572⟩,⟨(R u75 Z2224 75),Z5865,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3081,(R Z6803 u68 68),Z3081,Z3081⟩⟩,⟨⟨(R u75 Z768 75),Z4945,Z7733,(R u75 Z768 75)⟩,⟨(R Z1762 u114 114),Z5455,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2349 48),(R Z6110 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,(R Z6988 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1163 21),Z5056,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u118 Z1953 118),Z5591,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u112 Z2483 112),(R Z6344 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3658,Z7130,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z320,Z4436,(R (R Z7400 u77 77) u89 89),Z320⟩,⟨(R u96 Z1446 96),Z5191,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2130,Z5744,Z2130,Z2130⟩,⟨Z2973,(R (R Z6720 u68 68) u89 89),Z2973,Z2973⟩⟩,⟨⟨(R u75 Z554 75),Z4833,Z7527,(R u75 Z554 75)⟩,⟨(R u96 Z1604 96),Z5354,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2248 48),(R Z5954 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6847 u68 68),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z4979,Z7767,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1821,Z5483,Z1821,Z1821⟩,⟨(R u112 Z2388 112),Z6160,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,Z7014,Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1219 32),Z5073,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z5619,Z1977,Z1977⟩,⟨Z2671,(R Z6506 u89 89),Z2671,Z2671⟩,⟨Z3733,Z7151,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3862,(R Z7200 u77 77),(R Z87 u68 68)⟩,⟨Z1314,Z5110,Z1314,Z1314⟩,⟨Z2016,Z5654,Z2016,Z2016⟩,⟨Z2795,Z6561,Z2795,Z2795⟩⟩,⟨⟨Z365,Z4668,(R Z7445 u77 77),Z365⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5247,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2170,Z5801,Z2170,Z2170⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6750 u68 68),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4900,(R Z7690 u89 89),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1647 96),Z5398,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2300,(R Z6000 u68 68),Z2300,Z2300⟩,⟨Z3181,(R Z6881 u68 68),Z3181,Z3181⟩⟩,⟨⟨(R Z1014 u19 19),Z5005,Z7801,(R Z1014 u19 19)⟩,⟨(R Z1866 u68 68),Z5529,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2434 112),Z6224,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,(R (R Z7071 u77 77) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,(R Z7247 u89 89),(R u65 Z233 65)⟩,⟨(R Z1355 u89 89),Z5137,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2039 48),Z5683,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z6606,Z2840,Z2840⟩⟩,⟨⟨Z478,Z4758,(R Z7464 u77 77),Z478⟩,⟨(R u32 Z1535 32),Z5293,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2189,Z5842,Z2189,Z2189⟩,⟨(R Z3050 u115 115),(R (R Z6786 u68 68) u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z719 u77 77),Z4923,(R Z7709 u89 89),(R Z719 u77 77)⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨Z2329,(R Z6044 u77 77),Z2329,Z2329⟩,⟨Z3223,(R Z6938 u77 77),Z3223,Z3223⟩⟩,⟨⟨(R u21 Z1103 21),Z5035,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1920 u117 117),Z5571,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u48 Z2471 48),(R Z6319 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3572,Z7094,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z292,Z4236,Z7266,Z292⟩,⟨(R u32 Z1418 32),Z5167,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2076 112),Z5724,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),Z6672,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z508,Z4807,(R Z7488 u77 77),Z508⟩,⟨(R u32 Z1576 32),Z5330,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u75 Z2228 75),Z5870,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3094,(R (R Z6831 u68 68) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4954,Z7738,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1772 3),Z5462,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2359 48),Z6115,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6992,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u83 Z1181 83),Z5060,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1957,Z5601,Z1957,Z1957⟩,⟨(R u113 Z2518 113),(R Z6358 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3677,Z7136,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z336,Z4512,(R Z7404 u77 77),Z336⟩,⟨(R u96 Z1456 96),Z5208,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2135,Z5749,Z2135,Z2135⟩,⟨Z2982,(R Z6729 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4849,Z7532,(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1608 96),Z5363,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2255 48),(R Z5958 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3137,(R Z6855 u68 68),Z3137,Z3137⟩⟩,⟨⟨Z926,Z4984,Z7772,Z926⟩,⟨Z1828,Z5492,Z1828,Z1828⟩,⟨(R u48 Z2402 48),(R Z6175 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z7019,Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1235 96),Z5079,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1989,Z5630,Z1989,Z1989⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6524 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3760,Z7157,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3826,Z7171,(R u65 Z23 65)⟩,⟨(R u96 Z1244 96),Z5090,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1997,Z5636,Z1997,Z1997⟩,⟨(R Z2680 u114 114),Z6533,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4560,(R Z7410 u77 77),(R Z347 u67 67)⟩,⟨(R u21 Z1475 21),Z5224,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2146,Z5765,Z2146,Z2146⟩,⟨(R Z2993 u114 114),(R (R Z6737 u68 68) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z587 u11 11),Z4857,Z7539,(R Z587 u11 11)⟩,⟨(R u32 Z1632 32),Z5377,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2273 112),(R Z5963 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3152 u117 117),(R Z6862 u68 68),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u83 Z967 83),Z4991,Z7780,(R u83 Z967 83)⟩,⟨Z1840,Z5499,Z1840,Z1840⟩,⟨(R u48 Z2407 48),Z6198,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R Z7042 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3875,Z7207,(R u3 Z147 3)⟩,⟨Z1327,Z5118,Z1327,Z1327⟩,⟨Z2022,Z5663,Z2022,Z2022⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6576,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z379,Z4732,(R Z7451 u77 77),Z379⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5260,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2178,Z5824,Z2178,Z2178⟩,⟨Z3029,(R Z6757 u68 68),Z3029,Z3029⟩⟩,⟨⟨Z677,Z4906,(R Z7696 u89 89),Z677⟩,⟨(R u96 Z1652 96),Z5414,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2310,(R Z6018 u68 68),Z2310,Z2310⟩,⟨Z3191,Z6900,Z3191,Z3191⟩⟩,⟨⟨(R u83 Z1022 83),Z5012,Z7816,(R u83 Z1022 83)⟩,⟨Z1871,Z5547,Z1871,Z1871⟩,⟨(R u48 Z2457 48),(R Z6293 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,(R Z7076 u77 77),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z263,Z4148,Z7253,Z263⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨(R u48 Z2048 48),Z5697,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2865,Z6629,Z2865,Z2865⟩⟩,⟨⟨Z491,Z4774,(R Z7470 u77 77),Z491⟩,⟨(R u96 Z1556 96),Z5305,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2211 u11 11),Z5852,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3067,(R (R Z6792 u68 68) u77 77),Z3067,Z3067⟩⟩,⟨⟨Z738,Z4930,(R Z7715 u89 89),Z738⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5444,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨Z3236,(R Z6945 u77 77),Z3236,Z3236⟩⟩,⟨⟨Z1138,Z5042,Z1138,Z1138⟩,⟨Z1929,Z5581,Z1929,Z1929⟩,⟨(R u112 Z2476 112),(R Z6324 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3615,(R Z7122 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z298,Z4288,Z7272,Z298⟩,⟨(R u32 Z1426 32),Z5177,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5732,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2959,Z6702,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z541 75),Z4818,(R Z7516 u89 89),(R u75 Z541 75)⟩,⟨(R u32 Z1581 32),Z5343,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u75 Z2233 75),Z5882,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3104,(R (R Z6837 u68 68) u89 89),Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4961,Z7745,(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1812 u115 115),Z5469,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2364 48),Z6140,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7003,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u32 Z1203 32),Z5066,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1963,Z5607,Z1963,Z1963⟩,⟨Z2647,Z6388,Z2647,Z2647⟩,⟨Z3708,Z7142,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3830,(R Z7192 u77 77),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5095,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2002,Z5642,Z2002,Z2002⟩,⟨(R u118 Z2780 118),Z6541,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z352 u67 67),Z4588,(R (R Z7437 u77 77) u89 89),(R Z352 u67 67)⟩,⟨(R u21 Z1481 21),Z5231,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2159,Z5777,Z2159,Z2159⟩,⟨(R Z2998 u114 114),(R Z6741 u68 68),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 Z594 75),Z4867,Z7549,(R u75 Z594 75)⟩,⟨(R u32 Z1638 32),Z5384,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2280 112),(R Z5974 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3156 u117 117),(R Z6867 u68 68),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4995,Z7786,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1846,Z5505,Z1846,Z1846⟩,⟨(R u48 Z2411 48),Z6205,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3439,Z7046,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3879,(R Z7239 u89 89),(R u3 Z151 3)⟩,⟨Z1333,Z5125,Z1333,Z1333⟩,⟨Z2027,Z5670,Z2027,Z2027⟩,⟨Z2823,Z6590,Z2823,Z2823⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4740,(R Z7455 u77 77),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u32 Z1522 32),Z5264,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2182,Z5832,Z2182,Z2182⟩,⟨Z3037,(R Z6762 u68 68),Z3037,Z3037⟩⟩,⟨⟨Z692,Z4912,(R Z7701 u89 89),Z692⟩,⟨(R u96 Z1656 96),Z5431,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2314,(R Z6026 u68 68),Z2314,Z2314⟩,⟨(R u118 Z3201 118),Z6910,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u21 Z1044 21),Z5019,Z7830,(R u21 Z1044 21)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5562,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2462 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3528,(R Z7084 u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z281,Z4164,Z7258,Z281⟩,⟨(R u83 Z1395 83),Z5147,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u112 Z2064 112),Z5706,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z2870 118),Z6642,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z499,Z4781,(R Z7476 u77 77),Z499⟩,⟨(R u96 Z1560 96),Z5312,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2218,Z5862,Z2218,Z2218⟩,⟨Z3077,(R Z6798 u68 68),Z3077,Z3077⟩⟩,⟨⟨Z748,Z4940,(R Z7722 u89 89),Z748⟩,⟨(R Z1759 u114 114),Z5449,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2346 u77 77),Z6098,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3254,(R Z6984 u89 89),Z3254,Z3254⟩⟩,⟨⟨(R Z1142 u85 85),Z5050,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1948 u54 54),Z5588,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u112 Z2480 112),(R Z6336 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3619,(R Z7127 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z308,Z4344,Z7277,Z308⟩,⟨(R u96 Z1440 96),Z5185,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2116,Z5738,Z2116,Z2116⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6713 u68 68),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 Z548 75),Z4827,(R Z7521 u89 89),(R u75 Z548 75)⟩,⟨(R u96 Z1601 96),Z5351,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2242,Z5942,Z2242,Z2242⟩,⟨Z3115,(R Z6844 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z894,Z4973,Z7751,Z894⟩,⟨Z1818,Z5475,Z1818,Z1818⟩,⟨(R u112 Z2378 112),Z6148,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,Z7009,Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1212 32),Z5070,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1969 118),Z5615,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6494 u89 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3715,Z7146,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3859,(R Z7196 u77 77),(R u65 Z69 65)⟩,⟨Z1307,Z5101,Z1307,Z1307⟩,⟨Z2010,Z5651,Z2010,Z2010⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6557,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z357,Z4632,(R (R Z7442 u77 77) u89 89),Z357⟩,⟨Z1485,Z5237,Z1485,Z1485⟩,⟨Z2166,Z5788,Z2166,Z2166⟩,⟨Z3009,(R Z6746 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z622,Z4888,Z7566,Z622⟩,⟨(R u96 Z1644 96),Z5394,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2287 112),(R Z5994 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3168,(R Z6878 u68 68),Z3168,Z3168⟩⟩,⟨⟨Z1008,Z5001,Z7797,Z1008⟩,⟨Z1856,Z5515,Z1856,Z1856⟩,⟨(R u112 Z2431 112),Z6212,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,Z7051,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,Z3883,(R Z7244 u89 89),Z161⟩,⟨Z1351,Z5129,Z1351,Z1351⟩,⟨(R u48 Z2032 48),Z5674,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6600,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z471,Z4751,(R Z7460 u77 77),Z471⟩,⟨(R u32 Z1532 32),Z5272,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2186,Z5837,Z2186,Z2186⟩,⟨(R Z3046 u115 115),(R (R Z6783 u68 68) u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z697,Z4916,(R Z7705 u89 89),Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5435,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2319,Z6034,Z2319,Z2319⟩,⟨Z3207,(R Z6932 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z1095,Z5028,Z1095,Z1095⟩,⟨Z1912,Z5566,Z1912,Z1912⟩,⟨(R u48 Z2466 48),(R Z6315 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3540,Z7089,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z289,Z4220,Z7263,Z289⟩,⟨(R u83 (R u75 Z1406 75) 83),Z5159,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨(R u112 Z2071 112),Z5716,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),Z6660,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z505,Z4800,(R Z7485 u77 77),Z505⟩,⟨(R u32 Z1573 32),Z5320,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u75 Z2225 75),Z5866,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3086,(R Z6805 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u75 Z769 75),Z4946,Z7734,(R u75 Z769 75)⟩,⟨(R Z1763 u114 114),Z5458,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2350 48),(R Z6112 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,(R Z6989 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R u21 Z1164 21),Z5057,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1954,Z5596,Z1954,Z1954⟩,⟨(R u112 Z2484 112),(R Z6346 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3660,Z7131,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z328,Z4444,(R Z7401 u77 77),Z328⟩,⟨(R u96 Z1450 96),Z5192,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2131,Z5745,Z2131,Z2131⟩,⟨Z2976,(R Z6722 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u75 Z557 75),Z4840,Z7528,(R u75 Z557 75)⟩,⟨(R u96 Z1605 96),Z5356,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2249 48),(R Z5955 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6848 u68 68),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z920,Z4980,Z7768,Z920⟩,⟨Z1822,Z5487,Z1822,Z1822⟩,⟨(R u112 Z2389 112),Z6161,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z7015,Z3341,Z3341⟩⟩,⟨⟨(R u32 Z1221 32),Z5075,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1980,Z5624,Z1980,Z1980⟩,⟨Z2672,(R Z6512 u89 89),Z2672,Z2672⟩,⟨Z3735,Z7152,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3863,(R Z7201 u77 77),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1315,Z5114,Z1315,Z1315⟩,⟨Z2018,Z5656,Z2018,Z2018⟩,⟨Z2796,Z6570,Z2796,Z2796⟩⟩,⟨⟨Z366,Z4704,(R Z7446 u77 77),Z366⟩,⟨(R (R Z1514 u85 85) u89 89),Z5249,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z6753 u68 68) u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4902,(R Z7691 u89 89),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1648 96),Z5402,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2303,(R Z6002 u68 68),Z2303,Z2303⟩,⟨(R Z3182 u54 54),(R Z6882 u68 68),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1015,Z5006,Z7802,Z1015⟩,⟨(R Z1867 u68 68),Z5537,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u112 Z2435 112),Z6226,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,(R Z7072 u77 77),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4012,Z7248,(R (R Z244 u77 77) u85 85)⟩,⟨(R Z1356 u89 89),Z5138,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2041 48),Z5685,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2846,Z6608,Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4761,(R Z7465 u77 77),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1546 96),Z5297,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2192,Z5845,Z2192,Z2192⟩,⟨(R Z3051 u115 115),(R (R Z6787 u68 68) u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z720 u77 77),Z4924,(R Z7710 u89 89),(R Z720 u77 77)⟩,⟨Z1723,Z5439,Z1723,Z1723⟩,⟨Z2332,Z6046,Z2332,Z2332⟩,⟨Z3225,(R Z6939 u77 77),Z3225,Z3225⟩⟩,⟨⟨(R Z1121 u54 54),Z5036,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1922 u117 117),Z5575,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u112 Z2472 112),(R Z6320 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3575,(R Z7118 u89 89),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z293,Z4248,Z7268,Z293⟩,⟨(R u32 Z1419 32),Z5171,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2083,Z5727,Z2083,Z2083⟩,⟨(R u113 Z2936 113),Z6692,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z509,Z4808,(R Z7512 u89 89),Z509⟩,⟨(R u32 Z1577 32),Z5331,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2229,Z5871,Z2229,Z2229⟩,⟨Z3099,(R (R Z6832 u68 68) u89 89),Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4956,Z7739,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1774 3),Z5463,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2360 48),(R Z6126 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6994,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u83 Z1191 83),Z5062,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u118 Z1958 118),Z5602,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R Z6359 u89 89),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩,⟨Z3679,Z7137,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z340,Z4516,(R Z7405 u77 77),Z340⟩,⟨(R u96 Z1457 96),Z5209,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2136,Z5750,Z2136,Z2136⟩,⟨Z2984,(R Z6730 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4850,Z7535,(R u75 (R Z563 u67 67) 75)⟩,⟨Z1624,Z5368,Z1624,Z1624⟩,⟨(R u48 Z2259 48),(R Z5959 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3138,(R Z6856 u68 68),Z3138,Z3138⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4985,Z7775,(R (R Z931 u81 81) u114 114)⟩,⟨Z1830,Z5493,Z1830,Z1830⟩,⟨(R u48 Z2403 48),(R Z6190 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7021,Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1236 96),Z5081,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1990,Z5631,Z1990,Z1990⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6525 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3761,Z7159,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3827,Z7172,(R u65 Z28 65)⟩,⟨(R u96 Z1245 96),Z5091,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1998,Z5637,Z1998,Z1998⟩,⟨(R u118 Z2774 118),Z6535,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z348 u67 67),Z4564,(R (R Z7434 u77 77) u89 89),(R Z348 u67 67)⟩,⟨Z1476,Z5227,Z1476,Z1476⟩,⟨Z2156,Z5767,Z2156,Z2156⟩,⟨(R Z2994 u114 114),(R Z6738 u68 68),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z588 u11 11),Z4858,Z7542,(R Z588 u11 11)⟩,⟨(R u32 Z1633 32),Z5381,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2274 112),(R Z5964 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3153 u117 117),(R Z6863 u68 68),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4992,Z7781,(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1843,Z5501,Z1843,Z1843⟩,⟨(R u48 Z2408 48),Z6199,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,Z7043,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3876,Z7208,(R u3 Z148 3)⟩,⟨Z1328,Z5120,Z1328,Z1328⟩,⟨Z2024,Z5665,Z2024,Z2024⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6578,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z403,Z4733,(R Z7452 u77 77),Z403⟩,⟨Z1519,Z5261,Z1519,Z1519⟩,⟨Z2179,Z5826,Z2179,Z2179⟩,⟨Z3031,(R Z6758 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z678,Z4908,(R Z7697 u89 89),Z678⟩,⟨(R u96 Z1653 96),Z5417,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2311,(R Z6020 u68 68),Z2311,Z2311⟩,⟨(R u118 Z3192 118),(R Z6902 u77 77),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u83 Z1024 83),Z5014,Z7820,(R u83 Z1024 83)⟩,⟨Z1873,Z5548,Z1873,Z1873⟩,⟨(R u48 Z2458 48),(R Z6294 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3512,(R Z7079 u77 77),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z267,Z4152,Z7255,Z267⟩,⟨(R Z1383 u11 11),Z5144,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2050 48),Z5700,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2866 u54 54),Z6632,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z496,Z4776,(R Z7471 u77 77),Z496⟩,⟨(R u96 Z1557 96),Z5306,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2212 u11 11),Z5855,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3068,(R (R Z6795 u68 68) u89 89),Z3068,Z3068⟩⟩,⟨⟨Z739,Z4932,(R Z7716 u89 89),Z739⟩,⟨Z1749,Z5445,Z1749,Z1749⟩,⟨(R Z2343 u77 77),Z6088,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3248,Z6950,Z3248,Z3248⟩⟩,⟨⟨(R u118 Z1139 118),Z5045,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1931,Z5583,Z1931,Z1931⟩,⟨(R u112 Z2477 112),(R Z6326 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3616,(R Z7124 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z299,Z4320,Z7274,Z299⟩,⟨(R u32 Z1430 32),Z5182,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2110,Z5733,Z2110,Z2110⟩,⟨Z2962,Z6704,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z542 75),Z4822,(R Z7518 u89 89),(R u75 Z542 75)⟩,⟨(R u32 Z1582 32),Z5345,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u75 Z2234 75),(R Z5895 u77 77),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3105,(R (R Z6838 u68 68) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4964,Z7746,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5470,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2375 112),Z6142,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7006,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u32 Z1206 32),Z5067,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1966 118),Z5610,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2648,Z6390,Z2648,Z2648⟩,⟨Z3710,Z7143,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3831,(R Z7193 u77 77),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5096,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2004,Z5645,Z2004,Z2004⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6543,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z353,Z4596,(R (R Z7438 u77 77) u89 89),Z353⟩,⟨Z1482,Z5232,Z1482,Z1482⟩,⟨Z2162,Z5778,Z2162,Z2162⟩,⟨Z2999,(R Z6742 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z595 75),Z4875,Z7550,(R u75 Z595 75)⟩,⟨(R u32 Z1640 32),Z5385,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2281 112),(R (R Z5986 u68 68) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3157 u117 117),(R Z6868 u68 68),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z989,Z4996,Z7793,Z989⟩,⟨Z1847,Z5507,Z1847,Z1847⟩,⟨(R u112 Z2428 112),Z6206,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,Z7047,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3880,(R Z7240 u89 89),Z158⟩,⟨Z1347,Z5126,Z1347,Z1347⟩,⟨Z2028,Z5671,Z2028,Z2028⟩,⟨Z2833,Z6592,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z441 65),Z4741,(R Z7457 u77 77),(R u65 Z441 65)⟩,⟨(R u32 Z1523 32),Z5265,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2183,Z5833,Z2183,Z2183⟩,⟨Z3038,(R Z6763 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z693,Z4913,(R Z7702 u89 89),Z693⟩,⟨(R u96 Z1657 96),Z5432,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2315,(R Z6028 u68 68),Z2315,Z2315⟩,⟨(R u118 Z3202 118),Z6911,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5020,Z7841,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1899,Z5563,Z1899,Z1899⟩,⟨(R u48 Z2463 48),(R Z6310 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3531,Z7085,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z282,Z4172,Z7259,Z282⟩,⟨(R u83 (R u75 Z1403 75) 83),Z5152,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨(R u112 Z2065 112),Z5707,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z2879 118),Z6649,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z500,Z4782,(R Z7477 u77 77),Z500⟩,⟨(R u96 Z1561 96),Z5314,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2219 75),Z5863,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3078,(R Z6799 u68 68),Z3078,Z3078⟩⟩,⟨⟨(R Z749 u11 11),Z4942,(R Z7729 u89 89),(R Z749 u11 11)⟩,⟨Z1760,Z5453,Z1760,Z1760⟩,⟨(R Z2347 u77 77),Z6102,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3257,(R Z6985 u89 89),Z3257,Z3257⟩⟩,⟨⟨Z1148,Z5053,Z1148,Z1148⟩,⟨(R Z1950 u54 54),Z5589,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u112 Z2481 112),(R Z6338 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3620,Z7128,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z309,Z4404,Z7280,Z309⟩,⟨(R u96 Z1444 96),Z5186,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2121,Z5742,Z2121,Z2121⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6714 u68 68),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 Z550 75),Z4828,Z7522,(R u75 Z550 75)⟩,⟨(R u96 Z1602 96),Z5352,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2243 48),Z5943,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,(R Z6845 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z4974,Z7752,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1819,Z5476,Z1819,Z1819⟩,⟨(R u112 Z2385 112),Z6156,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,Z7012,Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1215 32),Z5071,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1970 118),Z5616,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6498 u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3716,Z7149,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7198 u77 77),(R u65 Z70 65)⟩,⟨Z1309,Z5104,Z1309,Z1309⟩,⟨Z2014,Z5652,Z2014,Z2014⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6558,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z359,Z4644,(R (R Z7443 u77 77) u89 89),Z359⟩,⟨(R u21 Z1486 21),Z5240,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2167,Z5796,Z2167,Z2167⟩,⟨Z3018,(R Z6747 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z628,Z4896,(R Z7688 u89 89),Z628⟩,⟨(R u96 Z1645 96),Z5396,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2292,(R Z5996 u68 68),Z2292,Z2292⟩,⟨(R Z3179 u54 54),(R Z6879 u68 68),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z1009,Z5002,Z7799,Z1009⟩,⟨Z1858,Z5516,Z1858,Z1858⟩,⟨(R u112 Z2432 112),Z6220,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,Z7052,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R Z7245 u89 89),(R u65 Z221 65)⟩,⟨Z1353,Z5131,Z1353,Z1353⟩,⟨(R u48 Z2035 48),Z5675,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2838 u115 115),Z6602,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z472,Z4755,(R Z7461 u77 77),Z472⟩,⟨(R u32 Z1533 32),Z5280,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2187,Z5838,Z2187,Z2187⟩,⟨(R Z3047 u115 115),(R (R Z6784 u68 68) u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z715,Z4919,(R Z7706 u89 89),Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2326,Z6036,Z2326,Z2326⟩,⟨Z3211,(R (R Z6935 u77 77) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R u21 Z1100 21),Z5030,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1918 u117 117),Z5567,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u48 Z2468 48),(R Z6316 u77 77),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3564,Z7092,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z290,Z4224,Z7264,Z290⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨(R u112 Z2073 112),Z5719,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),Z6664,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z506,Z4802,(R Z7486 u77 77),Z506⟩,⟨(R u32 Z1574 32),Z5321,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2226,Z5867,Z2226,Z2226⟩,⟨Z3088,(R (R Z6829 u68 68) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R Z774 u77 77),Z4951,Z7735,(R Z774 u77 77)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u48 Z2351 48),Z6113,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3262,(R Z6990 u89 89),Z3262,Z3262⟩⟩,⟨⟨(R Z1173 u19 19),Z5058,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1955,Z5597,Z1955,Z1955⟩,⟨(R u112 Z2485 112),(R Z6348 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3672,Z7133,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z334,Z4476,(R Z7402 u77 77),Z334⟩,⟨(R u96 Z1451 96),Z5197,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2133,Z5746,Z2133,Z2133⟩,⟨Z2978,(R Z6724 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4846,Z7530,(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1606 96),Z5357,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2253 48),(R Z5956 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3132,(R Z6849 u68 68),Z3132,Z3132⟩⟩,⟨⟨Z921,Z4981,Z7769,Z921⟩,⟨Z1824,Z5488,Z1824,Z1824⟩,⟨(R u112 Z2390 112),Z6164,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,Z7016,Z3392,Z3392⟩⟩,⟨⟨(R u96 Z1229 96),Z5077,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1981,Z5626,Z1981,Z1981⟩,⟨Z2673,(R Z6520 u89 89),Z2673,Z2673⟩,⟨Z3758,Z7155,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3864,(R Z7204 u89 89),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1316,Z5115,Z1316,Z1316⟩,⟨Z2019,Z5657,Z2019,Z2019⟩,⟨Z2797,Z6572,Z2797,Z2797⟩⟩,⟨⟨Z375,Z4708,(R Z7447 u77 77),Z375⟩,⟨(R (R Z1515 u77 77) u89 89),Z5253,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2172,Z5806,Z2172,Z2172⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6754 u68 68),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4903,(R Z7693 u89 89),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1649 96),Z5403,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2306,(R Z6008 u68 68),Z2306,Z2306⟩,⟨(R Z3184 u54 54),(R Z6890 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u83 Z1016 83),Z5007,Z7804,(R u83 Z1016 83)⟩,⟨(R Z1868 u68 68),Z5540,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u112 Z2436 112),Z6228,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,(R Z7073 u77 77),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z247,Z4020,Z7249,Z247⟩,⟨(R Z1357 u89 89),Z5139,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u48 Z2044 48),Z5687,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2847,Z6616,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4763,(R Z7466 u77 77),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1547 96),Z5298,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2203,Z5846,Z2203,Z2203⟩,⟨Z3052,(R (R Z6789 u68 68) u77 77),Z3052,Z3052⟩⟩,⟨⟨(R Z721 u77 77),Z4926,(R Z7711 u89 89),(R Z721 u77 77)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5440,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨Z2333,Z6048,Z2333,Z2333⟩,⟨Z3228,(R Z6940 u77 77),Z3228,Z3228⟩⟩,⟨⟨Z1133,Z5037,Z1133,Z1133⟩,⟨(R Z1923 u117 117),Z5578,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u112 Z2473 112),(R Z6321 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3579,(R Z7119 u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z294,Z4264,Z7269,Z294⟩,⟨(R u32 Z1420 32),Z5172,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2084,Z5728,Z2084,Z2084⟩,⟨(R Z2942 u89 89),Z6696,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z510,Z4809,(R Z7513 u89 89),Z510⟩,⟨(R u32 Z1578 32),Z5336,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u75 Z2230 75),Z5872,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3100,(R (R Z6833 u68 68) u89 89),Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4957,Z7740,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u3 Z1783 3),Z5466,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2361 48),Z6130,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7000,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u83 Z1192 83),Z5063,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1959,Z5603,Z1959,Z1959⟩,⟨Z2628,Z6366,Z2628,Z2628⟩,⟨Z3680,Z7138,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z341,Z4520,(R Z7407 u77 77),Z341⟩,⟨(R u96 Z1458 96),Z5211,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2138,Z5751,Z2138,Z2138⟩,⟨Z2985,(R Z6731 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4852,Z7536,(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1627 32),Z5374,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2260 48),(R Z5960 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R Z6857 u68 68),Z3141,Z3141⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4986,Z7776,(R (R Z932 u81 81) u114 114)⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R u48 Z2404 48),Z6193,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7024,Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1238 96),Z5082,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1992,Z5632,Z1992,Z1992⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6528 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3762,Z7161,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34933 ok34933)
