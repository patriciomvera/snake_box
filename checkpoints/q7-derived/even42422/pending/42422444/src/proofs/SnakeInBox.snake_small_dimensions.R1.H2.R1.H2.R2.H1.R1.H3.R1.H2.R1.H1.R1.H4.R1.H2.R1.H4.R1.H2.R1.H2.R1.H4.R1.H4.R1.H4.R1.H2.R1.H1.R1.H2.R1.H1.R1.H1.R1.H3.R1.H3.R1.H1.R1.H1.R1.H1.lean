import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s41384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 129751902421006) (lf 57349)) (node (lf 7315234829) (lf 9298059816646293913624) (lf 135253218738246) (lf 7315234829)) (node (lf 1486237360290627659) (lf 1080966173606936634) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1827025) (lf 1157562559026380908) (lf 1827025) (lf 1827025))) (node (node (lf 918828891648401546) (lf 3375473) (lf 9003074039953478221846) (lf 918828891648401546)) (node (lf 11363464596172608782372) (lf 918820094346887196) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609439662223) (lf 1157540562082611208) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443662515) (lf 738665112659066888) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558702772370) (lf 138551552360572) (lf 7305712384087305895972) (lf 116558702772370)) (node (lf 8254873627) (lf 9150566932148176764958) (lf 8254873627) (lf 8254873627)) (node (lf 14832804037) (lf 141297311350806) (lf 14832804037) (lf 14832804037)) (node (lf 68727731871803) (lf 6567716507153875517452) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696870927) (lf 6346436649659320827928) (lf 115460666966066) (lf 34636696870927)) (node (lf 1548465) (lf 8043618181331607306286) (lf 1548465) (lf 1548465)) (node (lf 104576584825608357357961242) (lf 1125997774183022642) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 1062926485121990668) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 7231862349700968775702) (lf 4764852231)) (node (lf 1433647) (lf 1080947481909264408) (lf 9224434997425697816650) (lf 1433647)) (node (lf 8634058123378647646346) (lf 9298140910026889052236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16242262210) (lf 630578721601978376) (lf 16242262210) (lf 16242262210))) (node (node (lf 96217938927759) (lf 3187075) (lf 1098968476816801818) (lf 96217938927759)) (node (lf 16443154597) (lf 7527028273677414498334) (lf 16443154597) (lf 16443154597)) (node (lf 7583965201) (lf 738678858970333196) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 7748515291257270468616) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10256777044239291965446) (lf 6420241635954756255760) (lf 891802893152731172) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 9150404808059149271080) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415303) (lf 115457378631706) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1098955282677186572) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 6862963498122637312024) (lf 7748524331441874059332) (lf 270365)) (node (lf 42336097181701) (lf 819754096684089396) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241869901) (lf 1126007669787672644) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 82472901722126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110512261177481) (lf 3342667) (lf 9076599807470062682134) (lf 110512261177481)) (node (lf 11879702701) (lf 711654511487467548) (lf 15838576744) (lf 11879702701)) (node (lf 100344827939109294114897932) (lf 1135024762298269782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 9002650693891923230728) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 3473791) (lf 1107993268392067098) (lf 44531361898505)) (node (lf 135801968418967) (lf 8043591150937750011934) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410953392339) (lf 1098966829160628236) (lf 120410953392339) (lf 120410953392339)) (node (lf 8523817079) (lf 8707773004689676255240) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573028833030774806) (lf 9150666003643397701648) (lf 11006705700) (lf 10330573028833030774806)) (node (lf 4228341815) (lf 918826691416653864) (lf 4228341815) (lf 4228341815)) (node (lf 9076798001593970114710) (lf 1157522971775352868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 7748434228663000907788) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11544101029) (lf 6715425574329711493144) (lf 9076743947946906239044) (lf 11544101029)) (node (lf 47834057990151) (lf 7822320307239519846454) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980353229) (lf 111061479784522) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 90169483231246) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217805837) (lf 3359063) (lf 909809595080851478) (lf 42334217805837)) (node (lf 133602945179827) (lf 6863008536317934354460) (lf 9224480056511715786868) (lf 133602945179827)) (node (lf 8707854109071898132676) (lf 141303619682337) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218401956012) (lf 801715503818293256) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1466515) (lf 963877533244899358) (lf 129749620686874) (lf 1466515)) (node (lf 12416639129) (lf 7600959365160463040542) (lf 12416639129) (lf 12416639129)) (node (lf 12544200349672429731908) (lf 1062938032275816462) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 135805928128694) (lf 129751499767816) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 33537051025421) (lf 6198817661073102192664) (lf 7453376416366379712562) (lf 33537051025421)) (node (lf 860289795624386718) (lf 837764097147093036) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16711885013) (lf 1098968479837356068) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 891789699013197836) (lf 3195139) (lf 3195139))) (node (node (lf 11879653513) (lf 7379535382582227583000) (lf 9076707920249398837318) (lf 11879653513)) (node (lf 99135754527527676485877768) (lf 9150485882748046737466) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967038159) (lf 1108000967859552338) (lf 14967038159) (lf 14967038159)) (node (lf 3162411) (lf 8707754993589701623822) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 9224470993237368012814) (lf 1597587)) (node (lf 130304007577765) (lf 7822347312344609701912) (lf 945866979402203210) (lf 130304007577765)) (node (lf 120410416455883) (lf 918844283602698312) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810641) (lf 16778535034) (lf 1810641) (lf 1810641))) (node (node (lf 43431850270727) (lf 3482023) (lf 135249997512726) (lf 43431850270727)) (node (lf 12416622771) (lf 8855419025868775440412) (lf 12416622771) (lf 12416622771)) (node (lf 999913480378728590) (lf 1157554855733985288) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846315731) (lf 7231925392399170682888) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 5829873768000938803216) (lf 8707664933691781955620) (lf 1237015)) (node (lf 104466222637234) (lf 9298239963929923944478) (lf 104466222637234) (lf 104466222637234)) (node (lf 48934106587159) (lf 1157559254720086038) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702429936633724986) (lf 675616916899020812) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 52228882882575) (lf 6862945483724127797272) (lf 1098976173398753330) (lf 52228882882575)) (node (lf 1515681) (lf 7822320302841473335342) (lf 1515681) (lf 1515681)) (node (lf 122610245066955) (lf 909834887673495620) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 1125976880844701708) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 8707601875600417259542) (lf 13745036271621)) (node (lf 12819226767) (lf 6198817663272125448220) (lf 9076897073632771997770) (lf 12819226767)) (node (lf 59928820162635) (lf 9298276018015710412876) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121098345) (lf 9076428662987640897544) (lf 8121098345) (lf 8121098345))) (node (node (lf 113810124955787) (lf 3309947) (lf 891810587452260378) (lf 113810124955787)) (node (lf 34638307680279) (lf 6862963501421172195358) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027448465) (lf 882794047046451212) (lf 14027448465) (lf 14027448465)) (node (lf 134706483601589) (lf 9002893888271801679880) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985504407) (lf 7379481334988652527632) (lf 7748542328248197529636) (lf 100615985504407)) (node (lf 8389107741) (lf 8043618178033072422952) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 129753177489434) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 7231862344203410636812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319069) (lf 6641611576436974796824) (lf 9002902928456405270596) (lf 1319069)) (node (lf 1459212463588810756) (lf 918833288486420532) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8389369941) (lf 945864784204152902) (lf 8389369941) (lf 8389369941)) (node (lf 3473689) (lf 891790796242763790) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109962438246537) (lf 3359055) (lf 882787997316579350) (lf 109962438246537)) (node (lf 11879686313) (lf 756690507761254428) (lf 16509747304) (lf 11879686313)) (node (lf 130305886871749) (lf 9298276025712291807322) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 6567716504954852261896) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072136) (lf 878294296514854936) (lf 108858631045146) (lf 82209907429036952849072136)) (node (lf 9076653869361651925142) (lf 819742002056183838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410953375891) (lf 1157507577135939598) (lf 120410953375891) (lf 120410953375891)) (node (lf 8523800663) (lf 9224281838754483224584) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 5829873772398985314328) (lf 134151425392676) (lf 14563877015)) (node (lf 4228309039) (lf 9150548923247225389096) (lf 4228309039) (lf 4228309039)) (node (lf 5973401625) (lf 909817295487451172) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577273406) (lf 9076599801972504543244) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12215238824) (lf 8043591147639215128600) (lf 1107993268392362052) (lf 12215238824)) (node (lf 963883583378350274) (lf 918834387998048310) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376087639) (lf 13557309514) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 7748434229762512535566) (lf 3408159) (lf 3408159)))) (node (node (node (lf 86321394720907) (lf 3375457) (lf 9076707893861119770646) (lf 86321394720907)) (node (lf 133602945163411) (lf 7527109337371195686940) (lf 133602945163411) (lf 133602945163411)) (node (lf 1695823) (lf 725156514947497992) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 945830694041632776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161436819) (lf 981891933633462330) (lf 137447141605402) (lf 14161436819)) (node (lf 16711622837) (lf 9150485867354883948574) (lf 16711622837) (lf 16711622837)) (node (lf 119311307530437) (lf 1098966829294845966) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528305946681) (lf 134149546344456) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478164998020239958042) (lf 6715326495137909162008) (lf 108863597101106) (lf 10478164998020239958042)) (node (lf 499769) (lf 927836089694666796) (lf 499769) (lf 499769)) (node (lf 16711884953) (lf 882803394304573490) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 9076689873965052117004) (lf 3260675) (lf 3260675))) (node (node (lf 163831125229612) (lf 7896044216647034552344) (lf 115462009143366) (lf 163831125229612)) (node (lf 110514274869385) (lf 9150503897146556252218) (lf 110514274869385) (lf 110514274869385)) (node (lf 778329) (lf 141303082745960) (lf 778329) (lf 778329)) (node (lf 3309867) (lf 909805197034340366) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 891795194289274902) (lf 4630585349)) (node (lf 130303739076749) (lf 9298086838244058185752) (lf 9224317903835385970762) (lf 130303739076749)) (node (lf 120410282221707) (lf 981894678385999944) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105561) (lf 5239505895649074839560) (lf 2105561) (lf 2105561))) (node (node (lf 25840603750407) (lf 3342709) (lf 9224480004834669281302) (lf 25840603750407)) (node (lf 134702859460787) (lf 1080949680932519964) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465225) (lf 1157560353292206088) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 801715507442368520) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 8043483056850111528976) (lf 7305793448880598712356) (lf 47832447000599)) (node (lf 137451571470514) (lf 6715425583125804515368) (lf 137451571470514) (lf 137451571470514)) (node (lf 47834326425623) (lf 97867339808794) (lf 47834326425623) (lf 47834326425623)) (node (lf 138005018534075) (lf 801717702841548812) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 86441664369572614550765582) (lf 7822176175558769311768) (lf 9076861031641613434930) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 918829989951537198) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675210) (lf 141300398358596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375377) (lf 135249326424076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 9224110709665224228886) (lf 40133852274697)) (node (lf 3288719377) (lf 7379409283991684235292) (lf 14093713490) (lf 3288719377)) (node (lf 59929625469003) (lf 9298276019115222040654) (lf 59929625469003) (lf 59929625469003)) (node (lf 7047028777) (lf 6567680476157833232392) (lf 7047028777) (lf 7047028777))) (node (node (lf 927837190414786698) (lf 3416479) (lf 11945787418) (lf 927837190414786698)) (node (lf 11437512784544570728470) (lf 8855211861385427648542) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16174948553) (lf 945844441829752844) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 7748524298456525225992) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145171) (lf 837748703984304144) (lf 9002920925262728740900) (lf 118209782145171)) (node (lf 16980091067) (lf 7527172394363048755240) (lf 16980091067) (lf 16980091067)) (node (lf 122609976533143) (lf 1056794) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658288700) (lf 738667311682322444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29140078370853) (lf 7527055291976643887128) (lf 909834883848290372) (lf 29140078370853)) (node (lf 112163609419970) (lf 981883683269722164) (lf 112163609419970) (lf 112163609419970)) (node (lf 8389369885) (lf 1062958372368515142) (lf 8389369885) (lf 8389369885)) (node (lf 3195163) (lf 1107963581577773070) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13624254603) (lf 3227987) (lf 9224254824853300346902) (lf 13624254603)) (node (lf 16174686377) (lf 9297933718055750565916) (lf 1126035154961088616) (lf 16174686377)) (node (lf 130305886871693) (lf 1117024657439916144) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 7748308125674411048968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97316510998665) (lf 963877532842246168) (lf 1126008766681628698) (lf 97316510998665)) (node (lf 8120639543) (lf 7822257243650597011486) (lf 8120639543) (lf 8120639543)) (node (lf 8043744303020015894674) (lf 801729253887852558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775538391) (lf 9002956938666584981512) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50029859676187) (lf 6641530511643681980440) (lf 7305793456577180106802) (lf 50029859676187)) (node (lf 8523341871) (lf 1134999473530830888) (lf 8523341871) (lf 8523341871)) (node (lf 8120901705) (lf 1157540563961659428) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 7748515293456293724172) (lf 1056893) (lf 1056893))) (node (node (lf 1491118) (lf 7527091320773662916632) (lf 134153572876356) (lf 1491118)) (node (lf 1646665) (lf 9298140897932261146678) (lf 1646665) (lf 1646665)) (node (lf 8523604055) (lf 1157562556744679498) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 9076599803072016171022) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112710479093899) (lf 3490145) (lf 115458787917846) (lf 112710479093899)) (node (lf 1089973376486105234) (lf 9150422815860589019164) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 52232104501263) (lf 738678858701897736) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225898279994892218925104) (lf 1098953083653931016) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12147990675) (lf 1135019269370642508) (lf 1126029657402867738) (lf 12147990675)) (node (lf 1531963) (lf 8043699237328807100446) (lf 1531963) (lf 1531963)) (node (lf 14832804051) (lf 1157562552718147598) (lf 14832804051) (lf 14832804051)) (node (lf 136905775554777) (lf 9224470989938833129480) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14832345229) (lf 7600770210677578252312) (lf 909824988243640370) (lf 14832345229)) (node (lf 1056825) (lf 8855419034664868462636) (lf 1056825) (lf 1056825)) (node (lf 67626206978075) (lf 945853789087875122) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326211) (lf 8707773006888699510796) (lf 3326211) (lf 3326211))) (node (node (lf 19998916654) (lf 837753102030815256) (lf 1062958370959196230) (lf 19998916654)) (node (lf 119310502109321) (lf 8043735281518988918842) (lf 119310502109321) (lf 119310502109321)) (node (lf 729169) (lf 2105448) (lf 729169) (lf 729169)) (node (lf 3457325) (lf 8707809036785230168078) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1006706695) (lf 3473729) (lf 10066542614) (lf 1006706695)) (node (lf 1062946280693858444) (lf 9150548914451132366872) (lf 1107996566927245386) (lf 1062946280693858444)) (node (lf 129206509461643) (lf 8043735291414593568844) (lf 129206509461643) (lf 129206509461643)) (node (lf 9445732885817342951584) (lf 7231754255613330292744) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 9961593105863934074886) (lf 3449251) (lf 909817289648668698) (lf 9961593105863934074886)) (node (lf 12416622757) (lf 6641584558137745408030) (lf 12416622757) (lf 12416622757)) (node (lf 7583965261) (lf 1157507577001721868) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 9076599799773481287688) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832446984199) (lf 7379409277394614468624) (lf 9076680879959936892964) (lf 47832446984199)) (node (lf 4094124077) (lf 7379517376979811090472) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215052822) (lf 108862456250394) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135045111048782010) (lf 945832893064888332) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 999903581619609742) (lf 9150341748868272947224) (lf 137450899849266) (lf 999903581619609742)) (node (lf 1663171) (lf 1080959576537169966) (lf 1663171) (lf 1663171)) (node (lf 1126020867820241098) (lf 13154656324) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3490065) (lf 6567716508253387145230) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 7748434234160559046678) (lf 79791760605864921497911300)) (node (lf 7583703085) (lf 8043492070646436053020) (lf 134154512400466) (lf 7583703085)) (node (lf 59929625468997) (lf 1135023662786642004) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846266603) (lf 7748272096877392019464) (lf 16846266603) (lf 16846266603))) (node (node (lf 9346855575561) (lf 3539325) (lf 909834881834975258) (lf 9346855575561)) (node (lf 16577405111) (lf 7379481342685233922078) (lf 16577405111) (lf 16577405111)) (node (lf 1522266157846528083) (lf 1157554856002420748) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1117027414004367540) (lf 9076689871766028861448) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 963870386017198226) (lf 963849493550907408) (lf 8707809048879858073636) (lf 963870386017198226)) (node (lf 12684992669) (lf 8043681228427855724584) (lf 12684992669) (lf 12684992669)) (node (lf 8191327264458147414166) (lf 141303753916442) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245789) (lf 9224110704167666089996) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1315079681179164676) (lf 8043564126041450856472) (lf 9076707919149887209540) (lf 1315079681179164676)) (node (lf 5839069255) (lf 8043618185729653817398) (lf 5839069255) (lf 5839069255)) (node (lf 14832853149) (lf 1157559257941311558) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 7305649321597894688782) (lf 3326235) (lf 3326235)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 108861718052886) (lf 24740957921293)) (node (lf 168228903354419) (lf 7600842270470639566876) (lf 9224480052113669275756) (lf 168228903354419)) (node (lf 130306960629957) (lf 10805583898) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 9002686722688942260232) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252850316) (lf 981891931620196380) (lf 1126010965704917018) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 9150422816960100646942) (lf 8120639529) (lf 8120639529)) (node (lf 1744981) (lf 945844441963970574) (lf 1744981) (lf 1744981)) (node (lf 136356019716310) (lf 9127657480) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 1270064574955225115) (lf 7526974227183351070744) (lf 8707746006181656166450) (lf 1270064574955225115)) (node (lf 12819325087) (lf 7527109346167288709164) (lf 12819325087) (lf 12819325087)) (node (lf 14564384969) (lf 1157554857613033508) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 9076680866765797359628) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678565896) (lf 8043600154838469885976) (lf 909835983359918150) (lf 89464347826477860678565896)) (node (lf 44535120437257) (lf 1135007170112225334) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523603999) (lf 1157554860700041298) (lf 8523603999) (lf 8523603999)) (node (lf 3408169) (lf 107761669537806) (lf 3408169) (lf 3408169)))) (node (node (node (lf 112711552868493) (lf 3244397) (lf 10067181590) (lf 112711552868493)) (node (lf 64325255864371) (lf 900805695837372444) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858267791) (lf 891801246032773128) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011597390000) (lf 7231862342004387381256) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14295474329) (lf 981902379597906006) (lf 1108019656671526938) (lf 14295474329)) (node (lf 4228341787) (lf 8043735266125826129950) (lf 4228341787) (lf 4228341787)) (node (lf 134704738771141) (lf 1157522970835828758) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153058410180837560) (lf 7305550241306580729868) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1302559) (lf 8855148807692109463576) (lf 9076707909254282559538) (lf 1302559)) (node (lf 1564849) (lf 9298276000423524368428) (lf 1564849) (lf 1564849)) (node (lf 50033349713947) (lf 17248436274) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 945832894541742092) (lf 3482023) (lf 3482023))) (node (node (lf 7315267629) (lf 7896107267041817853976) (lf 1126008766681907270) (lf 7315267629)) (node (lf 972891882211819656) (lf 9298140900131284402234) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 663585) (lf 15839010924) (lf 663585) (lf 663585)) (node (lf 3162419) (lf 1062927584633618446) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 17314136068) (lf 3326259) (lf 134149948997646) (lf 17314136068)) (node (lf 59926403915789) (lf 900803496814116888) (lf 137452242026566) (lf 59926403915789)) (node (lf 181424653697099) (lf 9298276008120105762874) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105567) (lf 17248977012) (lf 2105567) (lf 2105567))) (node (node (lf 918828892453707914) (lf 3408241) (lf 9076861016248450646038) (lf 918828892453707914)) (node (lf 11363716799950966136882) (lf 8043735265026314502172) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 999913480378728646) (lf 88519813693448) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16846348531) (lf 8707601867903835865096) (lf 16846348531) (lf 16846348531))) (node (node (lf 116560313385106) (lf 6346364587667236257808) (lf 7453286336677250744356) (lf 116560313385106)) (node (lf 94905178124558541550665754) (lf 9298140884738121613342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443416773) (lf 1157554856673509398) (lf 16443416773) (lf 16443416773)) (node (lf 69827243499579) (lf 7305586270103599759372) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882915343) (lf 6420223625954293252120) (lf 9224317890641246437426) (lf 52228882915343)) (node (lf 1548449) (lf 837765196658720814) (lf 1548449) (lf 1548449)) (node (lf 104576584825608357357895706) (lf 1157562555134066738) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 9396092940) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 7305649325995941199894) (lf 4764917767)) (node (lf 4228243471) (lf 9298275989428408090648) (lf 134153975529546) (lf 4228243471)) (node (lf 8634058124478159274122) (lf 981896877409255500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974953) (lf 8707493781512778776584) (lf 974953) (lf 974953))) (node (node (lf 113810124972175) (lf 3219847) (lf 1107975676205760538) (lf 113810124972175)) (node (lf 9002857885867424759972) (lf 7822176178857304195102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448525) (lf 1157515273583230988) (lf 14027448525) (lf 14027448525)) (node (lf 136905641320629) (lf 882780300735184904) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 87421443301523) (lf 7600833256674315042832) (lf 8707755005684329529380) (lf 87421443301523)) (node (lf 8389107765) (lf 819747499614322728) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 141301337702426) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732084845) (lf 1107962482066145292) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270361) (lf 7379472332187444281368) (lf 891820485338775620) (lf 270361)) (node (lf 46734412128261) (lf 8043618184630142189620) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389369947) (lf 1157562556342026308) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 9076473702282449567758) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261243017) (lf 3391821) (lf 7305793441184017317910) (lf 110512261243017)) (node (lf 11879702697) (lf 6862945485923151052828) (lf 1108015258624950376) (lf 11879702697)) (node (lf 114912724082885) (lf 9150666044325327929434) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 9076437670186895654920) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361882121) (lf 3506559) (lf 1126007667169984538) (lf 44531361882121)) (node (lf 12819292311) (lf 6863008537417445982238) (lf 12819292311) (lf 12819292311)) (node (lf 133605092925651) (lf 1157559254048997388) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511255) (lf 111059801817096) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210760) (lf 1080943083862753296) (lf 1107975676206317604) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 9150512894450206359592) (lf 4228341807) (lf 4228341807)) (node (lf 1777753) (lf 882795697723179044) (lf 1777753) (lf 1777753)) (node (lf 9445872510601273245884) (lf 801717706465624076) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12080971941) (lf 7379508360984463310872) (lf 9224317900536851087428) (lf 12080971941)) (node (lf 5839052807) (lf 7896107283534492270646) (lf 5839052807) (lf 5839052807)) (node (lf 14832738461) (lf 141300801011786) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 9002749776382260445198) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9887797112474236461060) (lf 3359067) (lf 8707773012386257649686) (lf 9887797112474236461060)) (node (lf 102816485367955) (lf 8043600157037493141532) (lf 102816485367955) (lf 102816485367955)) (node (lf 8117504253868195217548) (lf 141303753916449) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 882780298318921736) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1728659) (lf 1135014319085289502) (lf 851994) (lf 1728659)) (node (lf 16711622839) (lf 7822320294045380313118) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262711230546) (lf 1157554856136638478) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 9003074032256896827400) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 6346391613663047041048) (lf 7748524321546269409330) (lf 51129237069837)) (node (lf 516157) (lf 900814491930394668) (lf 516157) (lf 516157)) (node (lf 14564368537) (lf 1107975679092113444) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 8707754992490189996044) (lf 3219847) (lf 3219847))) (node (node (lf 12416524425) (lf 7527109335172172431384) (lf 9224281872839343685702) (lf 12416524425)) (node (lf 99135754527527676485861384) (lf 9298059835337991585850) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967038111) (lf 1157560358258262098) (lf 14967038111) (lf 14967038111)) (node (lf 3195179) (lf 108861181181966) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 13020315786) (lf 3506487) (lf 9224480000436622770190) (lf 13020315786)) (node (lf 130304007577741) (lf 7896134288639582126104) (lf 8707809069770579001418) (lf 130304007577741)) (node (lf 129206509478091) (lf 9150539933640156676168) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105565) (lf 17249026170) (lf 2105565) (lf 2105565))) (node (node (lf 25840603766799) (lf 3506545) (lf 137449020801046) (lf 25840603766799)) (node (lf 134702591025331) (lf 9150566931048665137180) (lf 134702591025331) (lf 134702591025331)) (node (lf 999913480378695822) (lf 10805641224) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846315699) (lf 7305712368694143107080) (lf 16846315699) (lf 16846315699))) (node (node (lf 17044108140551) (lf 6420169578360718196752) (lf 97867541135396) (lf 17044108140551)) (node (lf 1126004373065261234) (lf 1080950780444147742) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 48934106488855) (lf 1157560354231730198) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067229371) (lf 82472767504396) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52231030431767) (lf 7379454317788934766616) (lf 1125997771565629490) (lf 52231030431767)) (node (lf 2105529) (lf 7896107279136445759534) (lf 2105529) (lf 2105529)) (node (lf 138003676356819) (lf 945863684692525124) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211535) (lf 129751768203276) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541129293829) (lf 3342663) (lf 90170020102166) (lf 22541129293829)) (node (lf 104465417232526) (lf 6346391615862070296604) (lf 9224471026222716846154) (lf 104465417232526)) (node (lf 51132458688581) (lf 1117004866230616140) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584161865) (lf 9224002615577585745928) (lf 7584161865) (lf 7584161865))) (node (node (lf 113811198697611) (lf 3342715) (lf 945853783786012698) (lf 113811198697611)) (node (lf 65424633258007) (lf 7379472335485979164702) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432137) (lf 1157532865769537548) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 9076680864566774104072) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171548823) (lf 7527055287578597376016) (lf 909817291662245924) (lf 118208171548823)) (node (lf 12685107381) (lf 8855274917277769089064) (lf 12685107381) (lf 12685107381)) (node (lf 118211661586583) (lf 141303082745882) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 7305649320498383061004) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319065) (lf 6715398552731947221016) (lf 9076689904751377694788) (lf 1319065)) (node (lf 1459212463857246212) (lf 8855419039062914973748) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6241820701) (lf 108862456528966) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 78072305106958) (lf 3490073) (lf 3490073)))) (node (node (node (lf 109962438312073) (lf 3457359) (lf 8707745990788493377558) (lf 109962438312073)) (node (lf 11879686289) (lf 6862963500321660567580) (lf 16778215528) (lf 11879686289)) (node (lf 112713566560397) (lf 1117012562812010586) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639371844329504812) (lf 7231799291609604079624) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 82209907429036952849055752) (lf 878297595049787416) (lf 1062958370958917658) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 7379535385880762466334) (lf 1515577) (lf 1515577)) (node (lf 133605092909203) (lf 88520215707662) (lf 133605092909203) (lf 133605092909203)) (node (lf 8523800631) (lf 945830695518486536) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393353) (lf 6198808653873847435288) (lf 135250937036836) (lf 12416393353)) (node (lf 4228309023) (lf 9298140890235679752232) (lf 4228309023) (lf 4228309023)) (node (lf 5973385289) (lf 909817293339967524) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893308837950) (lf 9224173754562449391628) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 12215238824) (lf 9150395792063801491480) (lf 1126007667170279492) (lf 12215238824)) (node (lf 113263121064130) (lf 927841587252805686) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087631) (lf 17248632906) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 801718805977251854) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95117487743115) (lf 3408225) (lf 9224281846451064619030) (lf 95117487743115)) (node (lf 837769598330101906) (lf 7822257242551085383708) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 44535523139599) (lf 1157502079175065608) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129722499121) (lf 74773770223624) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537345171) (lf 963880284506996808) (lf 15838576666) (lf 10537345171)) (node (lf 12416524441) (lf 9298059819944828796958) (lf 12416524441) (lf 12416524441)) (node (lf 14564368595) (lf 1157559254183215118) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445950812216) (lf 135249057988616) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 6862900447727854010392) (lf 9002902918560800620594) (lf 85837127663781805736280076)) (node (lf 499761) (lf 8043735273822407524396) (lf 499761) (lf 499761)) (node (lf 1794139) (lf 1157532868319674418) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 9224263826554996965388) (lf 3285391) (lf 3285391))) (node (node (lf 163831125229612) (lf 8043618169236979400728) (lf 9002956972751445442630) (lf 163831125229612)) (node (lf 114912455614601) (lf 9298077849736501100602) (lf 114912455614601) (lf 114912455614601)) (node (lf 761945) (lf 852001) (lf 761945) (lf 761945)) (node (lf 3326251) (lf 111060204470286) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 2483134469) (lf 3375425) (lf 909809593067192342) (lf 2483134469)) (node (lf 130304812884109) (lf 927825094578389016) (lf 1062960569982451786) (lf 130304812884109)) (node (lf 129206375243915) (lf 1080973870188331080) (lf 129206375243915) (lf 129206375243915)) (node (lf 1777825) (lf 630578716367486984) (lf 1777825) (lf 1777825))) (node (node (lf 43432789794823) (lf 3252619) (lf 801730896981164058) (lf 43432789794823)) (node (lf 12148170917) (lf 1116978477951549468) (lf 12148170917) (lf 12148170917)) (node (lf 7583965263) (lf 1125988426656464904) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 8707664918298619166728) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650327047) (lf 702640715162943504) (lf 7453367401470543560740) (lf 30238650327047)) (node (lf 137451705688242) (lf 7379508369780556333096) (lf 137451705688242) (lf 137451705688242)) (node (lf 65426781003799) (lf 141299189956634) (lf 65426781003799) (lf 65426781003799)) (node (lf 138004481663163) (lf 882782497342177292) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 855771900802154638) (lf 7895963151853741735960) (lf 9224434984231558283314) (lf 855771900802154638)) (node (lf 9445588753034933305504) (lf 9150566940944269787182) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 999920078253867210) (lf 1062957275004371012) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408145) (lf 137448349712396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926016521) (lf 3490121) (lf 7231925400095752077334) (lf 40134926016521)) (node (lf 7583703087) (lf 7526983236581629083676) (lf 1126015363751673938) (lf 7583703087)) (node (lf 59928551710733) (lf 1135020364251758670) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642313) (lf 7231763262812585050120) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354318991) (lf 3441021) (lf 1107983372787269658) (lf 927837191354318991)) (node (lf 12416639155) (lf 9297933719155262193694) (lf 12416639155) (lf 12416639155)) (node (lf 14027399313) (lf 1157540562351046668) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982863572) (lf 891787499989942280) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118209782210711) (lf 7600959357463881646096) (lf 9076707901557701165092) (lf 118209782210711)) (node (lf 12685058221) (lf 7600959370658021179432) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068439) (lf 2105370) (lf 135804653068439) (lf 135804653068439)) (node (lf 114852675792889672121417788) (lf 8707601870102859120652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10773132750418941878276) (lf 7600842268271616311320) (lf 8707773037675025088580) (lf 10773132750418941878276)) (node (lf 116561655931074) (lf 1080962875072053300) (lf 116561655931074) (lf 116561655931074)) (node (lf 14832853205) (lf 1157554859894734918) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 1125977980355690510) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13624270987) (lf 3277139) (lf 7453376400973216923670) (lf 13624270987)) (node (lf 1466419) (lf 774704906270769180) (lf 134156257230956) (lf 1466419)) (node (lf 130306155323589) (lf 1135039055949430896) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 675614717875765256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 900827138327379996) (lf 1062960569982205978) (lf 114908697043081)) (node (lf 3825639449) (lf 7896044219945569435678) (lf 3825639449) (lf 3825639449)) (node (lf 8929188018558074372242) (lf 1157532865903755278) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775538359) (lf 9076743914961557405704) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50031738724379) (lf 6715317487938654404632) (lf 7453367409167124955186) (lf 50031738724379)) (node (lf 8523341855) (lf 7527055302971760164908) (lf 8523341855) (lf 8523341855)) (node (lf 5973286937) (lf 90170758856740) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 882782499758440460) (lf 1056889) (lf 1056889))) (node (node (lf 1384489) (lf 7600878297068635340824) (lf 135253084520516) (lf 1384489)) (node (lf 57729259987013) (lf 981884782781349942) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054815) (lf 115459526295634) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 7305793436785970806798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112711552835723) (lf 3514795) (lf 9076743922658138800150) (lf 112711552835723)) (node (lf 1089973376620322962) (lf 9297996768450533867548) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12322848423588720590862) (lf 801729253485199368) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140753663525072) (lf 1107960283042889736) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 14295474323) (lf 112163273293900) (lf 16375513114) (lf 14295474323)) (node (lf 4094124059) (lf 8855355976573503766558) (lf 4094124059) (lf 4094124059)) (node (lf 134704470319301) (lf 141297310711830) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315284664) (lf 9224479997138087886856) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832607389) (lf 7822131139562495524888) (lf 8707773027779420438578) (lf 14832607389)) (node (lf 96718788214909369626001440) (lf 9298140892434703007788) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 52232909840411) (lf 97867340251186) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 111060070252556) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 7527172385566955733016) (lf 13288407110) (lf 1417261)) (node (lf 972891882211819716) (lf 8043744288718243676218) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1056857) (lf 141303619682408) (lf 1056857) (lf 1056857)) (node (lf 3506477) (lf 115458251046926) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1543577607) (lf 3506497) (lf 1098960780235325462) (lf 1543577607)) (node (lf 1062952877965025420) (lf 963853891597418520) (lf 1126010965705162826) (lf 1062952877965025420)) (node (lf 8634058124478226456770) (lf 954875279644983372) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990891) (lf 7305541231908302716936) (lf 1990891) (lf 1990891))) (node (node (lf 9961593105864873598982) (lf 3473785) (lf 945846087204503578) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 6715371534432717832222) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 88520081489932) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 9224173752363426136072) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10256632915856673923078) (lf 7526983229984559317008) (lf 9224254832549881741348) (lf 10256632915856673923078)) (node (lf 4094124061) (lf 7600878305864728363048) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 111061479538714) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135045110511911098) (lf 76972793479180) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 8191210140627843072142) (lf 9297915701458217795608) (lf 9224471013028577312818) (lf 8191210140627843072142)) (node (lf 1728707) (lf 9298276001523035996206) (lf 1728707) (lf 1728707)) (node (lf 1126021967331868874) (lf 17248583748) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522833) (lf 7231799294908138962958) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605869319544422404) (lf 3244363) (lf 801723204023762966) (lf 79791760605869319544422404)) (node (lf 3288670225) (lf 8855148809891132719132) (lf 135254024044626) (lf 3288670225)) (node (lf 59928551661581) (lf 9298140915524447191126) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 639585920856735752) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 3359103) (lf 945863679390810138) (lf 26939175854093)) (node (lf 12819292339) (lf 8043564129339985739806) (lf 12819292339) (lf 12819292339)) (node (lf 185823237144659) (lf 10805673996) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135041812513849524) (lf 9224263824355973709832) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963870386419851410) (lf 9150566924451595370512) (lf 115459727441956) (lf 963870386419851410)) (node (lf 16980091053) (lf 9150485872852442087464) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571222) (lf 137449758998554) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131228) (lf 7231925394598193938444) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1315079681447600132) (lf 9150368770466037219352) (lf 9224281871739832057924) (lf 1315079681447600132)) (node (lf 47833655336967) (lf 8855274924974350483510) (lf 47833655336967) (lf 47833655336967)) (node (lf 14832804045) (lf 1107994370789785670) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 7453223274187839537166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143965709) (lf 3424597) (lf 9002902903167637831702) (lf 42333143965709)) (node (lf 168229171789875) (lf 8043564128240474112028) (lf 135256305746036) (lf 168229171789875)) (node (lf 121509793800333) (lf 141301337702433) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 9076473698983914684424) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252850312) (lf 900827138461597726) (lf 115455700910106) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 9297996769550045495326) (lf 8120639513) (lf 8120639513)) (node (lf 48933972369477) (lf 1157540562485264398) (lf 48933972369477) (lf 48933972369477)) (node (lf 136356019716278) (lf 1098953083654569992) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 1270064576834273307) (lf 7600761203478323494936) (lf 107764085456946) (lf 1270064576834273307)) (node (lf 12819292335) (lf 7896044227642150830124) (lf 12819292335) (lf 12819292335)) (node (lf 16711885015) (lf 11006148641) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 9224254819355742208012) (lf 2105585) (lf 2105585))) (node (node (lf 11879653541) (lf 9150404799263056248856) (lf 8707773038774536716358) (lf 11879653541)) (node (lf 48933166948361) (lf 7822320309438543102010) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967070935) (lf 14094180434) (lf 14967070935) (lf 14967070935)) (node (lf 3424553) (lf 9224254820455253835790) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552966797) (lf 3309933) (lf 1098960780235964438) (lf 112711552966797)) (node (lf 33538661834789) (lf 8043699236229295472668) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439695047) (lf 1157533965012746248) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 7305649318299359805448) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670937) (lf 1135024766928781398) (lf 1126034055449444378) (lf 14295670937)) (node (lf 3959840795) (lf 954849990877544478) (lf 3959840795) (lf 3959840795)) (node (lf 14564368581) (lf 882794047717539862) (lf 14564368581) (lf 14564368581)) (node (lf 2056315) (lf 7748272099076415275020) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 9150296712871999160344) (lf 9224281861844227407922) (lf 17044242358287)) (node (lf 1564833) (lf 1116987274044571692) (lf 1564833) (lf 1564833)) (node (lf 67626072694811) (lf 1157559256599134258) (lf 67626072694811) (lf 67626072694811)) (node (lf 3514795) (lf 8707809035685718540300) (lf 3514795) (lf 3514795))) (node (node (lf 4094009381) (lf 8043681219631762702360) (lf 129755660517446) (lf 4094009381)) (node (lf 972891882211803272) (lf 981886981804605498) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 106390194915959185433296928) (lf 17248911468) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195187) (lf 9530310670) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 1204363) (lf 3391797) (lf 135249460641806) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 7600977376260437671960) (lf 9076897071433748742214) (lf 90673421238059478307602444)) (node (lf 181425459003467) (lf 1116994970625966138) (lf 181425459003467) (lf 181425459003467)) (node (lf 1826977) (lf 16510099574) (lf 1826977) (lf 1826977))) (node (node (lf 918828892453732493) (lf 3441009) (lf 9224434968838395494422) (lf 918828892453732493)) (node (lf 11363716799950966136868) (lf 954848891365916700) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8191291231262545068174) (lf 141296371826696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 90169080578056) (lf 16577880275) (lf 16577880275))) (node (node (lf 116560313417874) (lf 7526956208386795044880) (lf 7748434241857140441124) (lf 116560313417874)) (node (lf 138001394393267) (lf 981871588641816606) (lf 138001394393267) (lf 138001394393267)) (node (lf 9003002018649834406084) (lf 10805755926) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1702429936701104186) (lf 7453160222693544607756) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 52231030431771) (lf 6641584554839210524696) (lf 1062947375842918450) (lf 52231030431771)) (node (lf 2105533) (lf 7527172397661583638574) (lf 2105533) (lf 2105533)) (node (lf 121510733439179) (lf 891820487016497220) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 1098955282677825548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3260741) (lf 7453223278585886048278) (lf 1122313)) (node (lf 1360121175547961358) (lf 1116976278928293912) (lf 135253487173706) (lf 1360121175547961358)) (node (lf 1679437) (lf 9150666036628746534988) (lf 1679437) (lf 1679437)) (node (lf 860231) (lf 76974940848136) (lf 860231) (lf 860231))) (node (node (lf 113811198713999) (lf 3244411) (lf 1125990074983677978) (lf 113811198713999)) (node (lf 1499191) (lf 8043537107742221467678) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 801729253753634828) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 8707745983091911983112) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615582834835) (lf 8855211853688846254096) (lf 108862657576996) (lf 100615582834835)) (node (lf 4094009373) (lf 7379535391378320605224) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068499) (lf 10805379098) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732084797) (lf 1125976880844062732) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270353) (lf 7527046284777389129752) (lf 8707755023276515573828) (lf 270353)) (node (lf 1459212463857270853) (lf 7822320306140008218676) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869853) (lf 909835981346619425) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 9224047654872394416142) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92369178460297) (lf 3457357) (lf 7453367393773962166294) (lf 92369178460297)) (node (lf 11879702673) (lf 7379454319987958022172) (lf 1126029657402867816) (lf 11879702673)) (node (lf 114912724082829) (lf 9298239996915272777818) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 675614712641273864) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44533509398537) (lf 3539327) (lf 909835981346619418) (lf 44533509398537)) (node (lf 16577454263) (lf 7379517371482252951582) (lf 16577454263) (lf 16577454263)) (node (lf 120410819158163) (lf 1125988426924900364) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827109511223) (lf 9002920909869565952008) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774792) (lf 9298275985030361579536) (lf 1125990074984235044) (lf 10330573028833030774792)) (node (lf 4228341791) (lf 7896161319033439420456) (lf 4228341791) (lf 4228341791)) (node (lf 5973401685) (lf 1157532867380150308) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893577470014) (lf 8707664920497642422284) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 12081004709) (lf 7600869289869380583448) (lf 1062957271447568452) (lf 12081004709)) (node (lf 12027664488512367419398) (lf 9150485880549023481910) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16980353181) (lf 1062960573539254346) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 7231925395697705566222) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9887797121270329483268) (lf 3391835) (lf 111060741341206) (lf 9887797121270329483268)) (node (lf 133603213615283) (lf 819740902544556060) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854109071898132620) (lf 141304022384673) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399170220) (lf 891787497707880456) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 12013723795) (lf 900827139535339566) (lf 134148204068890) (lf 12013723795)) (node (lf 12416622761) (lf 7896107270340352737310) (lf 12416622761) (lf 12416622761)) (node (lf 12544308438262509879364) (lf 10805690382) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528440393833) (lf 9076861008551869251592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478020867438799962124) (lf 6420178589958019465240) (lf 891810589734125618) (lf 10478020867438799962124)) (node (lf 516153) (lf 8043699245025388494892) (lf 516153) (lf 516153)) (node (lf 16711885001) (lf 1125990077601628196) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 108861046964236) (lf 3227907) (lf 3227907))) (node (node (lf 828759099802157192) (lf 7600896311467144855576) (lf 945864780378947654) (lf 828759099802157192)) (node (lf 114912455614661) (lf 8043699252721969889338) (lf 114912455614661) (lf 114912455614661)) (node (lf 14966972575) (lf 1126015366369067090) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 9002902898769591320590) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 872488965) (lf 3522871) (lf 738672804676976662) (lf 872488965)) (node (lf 103915460010125) (lf 8043708241229526974488) (lf 115462277578826) (lf 103915460010125)) (node (lf 113813212455051) (lf 9150548940839411433544) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810593) (lf 1157562559563251828) (lf 1810593) (lf 1810593))) (node (node (lf 43432789811215) (lf 3178869) (lf 9076897045045469675542) (lf 43432789811215)) (node (lf 103915996995749) (lf 9298140883638609985564) (lf 103915996995749) (lf 103915996995749)) (node (lf 999912930287337614) (lf 17248092168) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 7453286321284087955464) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650343447) (lf 6862891436130552741904) (lf 9076599815166644076580) (lf 30238650343447)) (node (lf 1126004373065261234) (lf 9298275992726942973982) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232641470487) (lf 90170758299674) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067163867) (lf 9224047653772882788364) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 52231030431759) (lf 7527028270378879615000) (lf 129754318340146) (lf 52231030431759)) (node (lf 1450145) (lf 8043681231726390607918) (lf 1450145) (lf 1450145)) (node (lf 138003676356811) (lf 1157540566109143108) (lf 138003676356811) (lf 138003676356811)) (node (lf 3244303) (lf 9076861010750892507148) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133315338245) (lf 3408201) (lf 9002749780780306956310) (lf 40133315338245)) (node (lf 1450033) (lf 6641539521041959993372) (lf 9224480033421971603530) (lf 1450033)) (node (lf 59928551710789) (lf 1135019264740130892) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161833) (lf 5534662808028219293704) (lf 7584161833) (lf 7584161833))) (node (node (lf 783713206245908618) (lf 3375485) (lf 97863514603546) (lf 783713206245908618)) (node (lf 65425170161687) (lf 7527046288075924013086) (lf 65425170161687) (lf 65425170161687)) (node (lf 16174948557) (lf 891801246301208588) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 9224254817156718952456) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782161559) (lf 819734305474789392) (lf 8707773020082839044132) (lf 118209782161559)) (node (lf 12685107373) (lf 9297996775047603634216) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164759) (lf 270362) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419804) (lf 7453223273088327909388) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319057) (lf 6862972505321892069400) (lf 9224263857341322543172) (lf 1319057)) (node (lf 117111747322053) (lf 9150566944242804670516) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369933) (lf 141300532576326) (lf 8389369933) (lf 8389369933)) (node (lf 3522841) (lf 9529671694) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652559497) (lf 3162451) (lf 107762206408726) (lf 900812294652559497)) (node (lf 16174686381) (lf 7527046286976412385308) (lf 1108019656671527016) (lf 16174686381)) (node (lf 130306960629963) (lf 1135026961321525338) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441399271468) (lf 7305586267904576503816) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 79724190736521) (lf 878301993096364056) (lf 13288128538) (lf 79724190736521)) (node (lf 3825655861) (lf 7527109338470707314718) (lf 3825655861) (lf 3825655861)) (node (lf 133605361344659) (lf 141296773840910) (lf 133605361344659) (lf 133605361344659)) (node (lf 69826975031351) (lf 8707809033486695284744) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7969822190145161576584) (lf 6346382606463792283672) (lf 137449960325156) (lf 7969822190145161576584)) (node (lf 8523341879) (lf 981877086199955496) (lf 8523341879) (lf 8523341879)) (node (lf 8120901717) (lf 1157536165915082788) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 7305793435686459179020) (lf 2105473) (lf 2105473))) (node (node (lf 1425576) (lf 6863008534118911098904) (lf 129755526299716) (lf 1425576)) (node (lf 117661167575234) (lf 954863185017077814) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604059) (lf 1157559258209747018) (lf 8523604059) (lf 8523604059)) (node (lf 3178789) (lf 8707664921597154050062) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112709673787531) (lf 3440993) (lf 945838392099880982) (lf 112709673787531)) (node (lf 1089973376620331187) (lf 8043618171436002656284) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 52232104534087) (lf 725157614459142152) (lf 52232104534087) (lf 52232104534087)) (node (lf 13577380161132188794928) (lf 1062924286098096136) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12147957907) (lf 1135017070347386952) (lf 1099008059235991578) (lf 12147957907)) (node (lf 16711622825) (lf 900806795349000222) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785989) (lf 1157560353694859278) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445145505848) (lf 137448081276936) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164998020239958028) (lf 7379409281792660979736) (lf 9224263847445717893170) (lf 10478164998020239958028)) (node (lf 1056829) (lf 954857687458938924) (lf 1056829) (lf 1056829)) (node (lf 51133398278171) (lf 891810593559330866) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 7748542315054057996300) (lf 3293443) (lf 3293443))) (node (node (lf 19998818348) (lf 9150422813661565763608) (lf 9076743949046417866822) (lf 19998818348)) (node (lf 119310502125705) (lf 918836587021303866) (lf 119310502125705) (lf 119310502125705)) (node (lf 761937) (lf 1319016) (lf 761937) (lf 761937)) (node (lf 3391789) (lf 9076707889463073259534) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 4630618117) (lf 3408193) (lf 945838390623027222) (lf 4630618117)) (node (lf 846773498580074636) (lf 7896161310237346398232) (lf 13556842570) (lf 846773498580074636)) (node (lf 129207314800843) (lf 1117002667207360584) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105553) (lf 6051162634893771505672) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3408249) (lf 882795691481792538) (lf 43433863667727)) (node (lf 134702322573477) (lf 1134992876461064220) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436465169) (lf 725157614727577612) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 97865662087176) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47830836371463) (lf 6346391609265000529936) (lf 7748515306650433257508) (lf 47830836371463)) (node (lf 1548349) (lf 7600869298665473605672) (lf 1548349) (lf 1548349)) (node (lf 65427317907479) (lf 107762944606234) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135045111048913114) (lf 891789696731136012) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 999887088878010510) (lf 8043537104443686584344) (lf 134152364916786) (lf 999887088878010510)) (node (lf 1614019) (lf 9298140893534214635566) (lf 1614019) (lf 1614019)) (node (lf 1126021967399051474) (lf 1157554859760517188) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3440913) (lf 9076897039547911536652) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 7305712376390724501526) (lf 40134926082057)) (node (lf 3288703017) (lf 7600770212876601507868) (lf 129756465823826) (lf 3288703017)) (node (lf 59928820162629) (lf 981901275455766612) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642281) (lf 7305550239107557474312) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837191354310794) (lf 3473789) (lf 1125997771565187098) (lf 927837191354310794)) (node (lf 135802102669491) (lf 774706005782396958) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 88520082128908) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 108860778528776) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 819742003801809042) (lf 7600977371862391160848) (lf 9224281854147646013476) (lf 819742003801809042)) (node (lf 12685058205) (lf 7822320299542938452008) (lf 12685058205) (lf 12685058205)) (node (lf 135804116066455) (lf 134151224066074) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792886373586534460) (lf 90169349013516) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681447624741) (lf 7822203197156533583896) (lf 111063828348996) (lf 1315079681447624741)) (node (lf 116561924366530) (lf 1135006070600597556) (lf 116561924366530) (lf 116561924366530)) (node (lf 14832853197) (lf 13288874054) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 6567779558648170446862) (lf 3277083) (lf 3277083)))) (node (node (node (lf 111060205011083) (lf 3293523) (lf 7748524306153106620438) (lf 111060205011083)) (node (lf 32439284441139) (lf 6862972507520915324956) (lf 135255768875116) (lf 32439284441139)) (node (lf 114912724033677) (lf 1135043453995942008) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 8707538817509052563464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6493974569610265067656) (lf 918841536836894748) (lf 13556596762) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 8043618172535514284062) (lf 8120639541) (lf 8120639541)) (node (lf 8929206032956583854226) (lf 891801246435426318) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775308983) (lf 9224317867551502254088) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738740763) (lf 6862891440528599253016) (lf 7748515314347014651954) (lf 50031738740763)) (node (lf 12819325111) (lf 810742499382820908) (lf 12819325111) (lf 12819325111)) (node (lf 8120901657) (lf 141298250874916) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 107761535320076) (lf 1056881) (lf 1056881))) (node (node (lf 57727112224777) (lf 7822239225953552613400) (lf 137452107808836) (lf 57727112224777)) (node (lf 40136939708425) (lf 1080963974583681078) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604047) (lf 141301337882706) (lf 8523604047) (lf 8523604047)) (node (lf 3309861) (lf 7453367389375915655182) (lf 3309861) (lf 3309861)))) (node (node (node (lf 95118293082253) (lf 3539297) (lf 9224317875248083648534) (lf 95118293082253)) (node (lf 1482805) (lf 837755301054070812) (lf 1482805) (lf 1482805)) (node (lf 114912858300615) (lf 882794046778015752) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663525040) (lf 1125974681820807176) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14295670931) (lf 963886881576763476) (lf 16509747226) (lf 14295670931)) (node (lf 67624059232283) (lf 9298077834343338311710) (lf 67624059232283) (lf 67624059232283)) (node (lf 14295916741) (lf 1157515274254319638) (lf 14295916741) (lf 14295916741)) (node (lf 9445854497302812229816) (lf 6051171644292049518604) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121508719730829) (lf 7895918115857467949080) (lf 111062620389426) (lf 121508719730829)) (node (lf 1564861) (lf 981879285223211052) (lf 1564861) (lf 1564861)) (node (lf 67626341195803) (lf 141299190399026) (lf 67626341195803) (lf 67626341195803)) (node (lf 3416479) (lf 9076707888363561631756) (lf 3416479) (lf 3416479))) (node (node (lf 3288703013) (lf 7600959361861928157208) (lf 1098987168515031110) (lf 3288703013)) (node (lf 7969930299079227113608) (lf 8855419042361449857082) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 729121) (lf 141303753916520) (lf 729121) (lf 729121)) (node (lf 3408175) (lf 9076743918260092289038) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 4764803079) (lf 3522881) (lf 1125982378402201622) (lf 4764803079)) (node (lf 1062952877763625100) (lf 981868290106933272) (lf 129755928952906) (lf 1062952877763625100)) (node (lf 8043708269824413548682) (lf 8855419052257054507084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925315) (lf 7453115184498247565320) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 3506553) (lf 1062939679260966938) (lf 96216999387275)) (node (lf 12685058213) (lf 6862945487022662680606) (lf 12685058213) (lf 12685058213)) (node (lf 7583965257) (lf 76974471200780) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 7305793433487435923464) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10256777031044749778950) (lf 8043492064049366286352) (lf 7453376408669798318116) (lf 10256777031044749778950)) (node (lf 8389107771) (lf 7822239234749645635624) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415315) (lf 141300800765978) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 1062926485121351692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 756688308737998872) (lf 9224480020227832070194) (lf 1318945)) (node (lf 1613893) (lf 1135002772065714222) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 1098986072023400516) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 7305586271203111387150) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92919001391241) (lf 3260747) (lf 8707664925995200561174) (lf 92919001391241)) (node (lf 7583703081) (lf 9150296715071022415900) (lf 137453047332946) (lf 7583703081)) (node (lf 100344237589254090412032012) (lf 1080981566769725526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250187) (lf 8707502788712033533960) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361898509) (lf 3383707) (lf 107759119400986) (lf 44531361898509)) (node (lf 12282388631) (lf 6862999530218191224862) (lf 12282388631) (lf 12282388631)) (node (lf 185823505580115) (lf 9396297740) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982617780) (lf 7748542312855034740744) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1253401) (lf 9298140877041540218896) (lf 9076743930354720194596) (lf 1253401)) (node (lf 16980091037) (lf 9298059825442386935848) (lf 16980091037) (lf 16980091037)) (node (lf 9076770979996205891734) (lf 141304022384666) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131196) (lf 7305712370893166362636) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413531813) (lf 9297942723055982067736) (lf 8707809066472044118084) (lf 99517413531813)) (node (lf 4899528711) (lf 9297996782744185028662) (lf 4899528711) (lf 4899528711)) (node (lf 16980353237) (lf 945866983227408458) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 7748371179367729233934) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217707533) (lf 3473749) (lf 9224263832052555104278) (lf 42334217707533)) (node (lf 168229171806259) (lf 783712105525526556) (lf 137455329034356) (lf 168229171806259)) (node (lf 130305886822541) (lf 17247830049) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399416012) (lf 9224047651573859532808) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7674638256168252833928) (lf 918841536971112478) (lf 14093533210) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 837756400565698590) (lf 12416639157) (lf 12416639157)) (node (lf 64327135158341) (lf 88520216346638) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117028513516011702) (lf 1107960283043528712) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1270064576834289691) (lf 8043483061248158040088) (lf 9076680887656518287410) (lf 1270064576834289691)) (node (lf 12819292319) (lf 8043618180232095678508) (lf 12819292319) (lf 12819292319)) (node (lf 14564384921) (lf 11007172644) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 12416524453) (lf 9297978751853001097240) (lf 111063962566726) (lf 12416524453)) (node (lf 57729259970569) (lf 7896107285733515526202) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967070927) (lf 17248698450) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 7748524301755060109326) (lf 3457321) (lf 3457321)))) (node (node (node (lf 774704907479523466) (lf 3342701) (lf 1125982378402840598) (lf 774704907479523466)) (node (lf 64324987412517) (lf 8855355975473992138780) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 909815644542287880) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 7453223270889304653832) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295670941) (lf 117660831432790) (lf 1126035154961088538) (lf 14295670941)) (node (lf 8254873651) (lf 8043744273325080887326) (lf 8254873651) (lf 8254873651)) (node (lf 16443449557) (lf 1157532866440626198) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979483) (lf 8707502790911056789516) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870935) (lf 9297870665461944008728) (lf 945853785262669874) (lf 34636696870935)) (node (lf 2105535) (lf 1135001672554086444) (lf 2105535) (lf 2105535)) (node (lf 67626072629275) (lf 1107983375673507890) (lf 67626072629275) (lf 67626072629275)) (node (lf 3547567) (lf 115458116829196) (lf 3547567) (lf 3547567))) (node (node (lf 3020201997) (lf 8855337958876459368472) (lf 9224434995226674561094) (lf 3020201997)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 1157559260491448428) (lf 1827037) (lf 1827037)) (node (lf 3227955) (lf 1098956382189453326) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 1597579) (lf 3424565) (lf 137448483930126) (lf 1597579)) (node (lf 97318390243469) (lf 918817895323631640) (lf 9224471024023693590598) (lf 97318390243469)) (node (lf 181425459019851) (lf 1135009369135480890) (lf 181425459019851) (lf 181425459019851)) (node (lf 1810649) (lf 17248993398) (lf 1810649) (lf 1810649))) (node (node (lf 1171471) (lf 3457393) (lf 134150485868566) (lf 1171471)) (node (lf 101716973740197) (lf 8043744272225569259548) (lf 101716973740197) (lf 101716973740197)) (node (lf 936862535504150670) (lf 1062938031873163272) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880243) (lf 9076536749378697986056) (lf 16577880243) (lf 16577880243))) (node (node (lf 116560313417880) (lf 684626316653428752) (lf 801730900605157412) (lf 116560313417880)) (node (lf 138001528610995) (lf 9150666011339979096094) (lf 138001528610995) (lf 138001528610995)) (node (lf 1761367) (lf 17248206870) (lf 1761367) (lf 1761367)) (node (lf 1702428837122097210) (lf 7748308127873434304524) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 34636696838159) (lf 6715371531134182948888) (lf 11946229810) (lf 34636696838159)) (node (lf 1515697) (lf 7600959373956556062766) (lf 1515697) (lf 1515697)) (node (lf 138003542139091) (lf 1157533969039278148) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 1107962482066784268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 7748371183765775745046) (lf 13745036271623)) (node (lf 11879702671) (lf 1134990677437808664) (lf 137452510462026) (lf 11879702671)) (node (lf 44535388921925) (lf 1080976069211586636) (lf 44535388921925) (lf 44535388921925)) (node (lf 974919) (lf 9002641686692668473352) (lf 974919) (lf 974919))) (node (node (lf 96217938911371) (lf 3277179) (lf 882803388063301658) (lf 96217938911371)) (node (lf 31339772796951) (lf 9150341752166807830558) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948559) (lf 1157522970164740108) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 107761266884616) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118207768879251) (lf 774698309201002512) (lf 9076689887159191650340) (lf 118207768879251)) (node (lf 8389107757) (lf 7600896320263237877800) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631447) (lf 17247830042) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732019261) (lf 6567779557548658819084) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319071) (lf 774702707247513624) (lf 108864805060676) (lf 1319071)) (node (lf 1459208065542299652) (lf 7896107282434980642868) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6241820749) (lf 909835987185123398) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 801718802353176590) (lf 3424537) (lf 3424537)))) (node (node (node (lf 109961364504713) (lf 3490125) (lf 7748515298953851863062) (lf 109961364504713)) (node (lf 16174686383) (lf 8043537106642709839900) (lf 16375513192) (lf 16174686383)) (node (lf 121509793849541) (lf 1080983765792981082) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722466349) (lf 6051207670890045292552) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072140) (lf 878288798956634136) (lf 945864778902454298) (lf 82209907429036952849072140)) (node (lf 16577388695) (lf 8043600158137004769310) (lf 16577388695) (lf 16577388695)) (node (lf 133605361377491) (lf 1157562552583929868) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 9076707886164538376200) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10268893321) (lf 1134986279391297552) (lf 129753378816036) (lf 10268893321)) (node (lf 8523341883) (lf 8043744278822639026216) (lf 8523341883) (lf 8523341883)) (node (lf 8120901719) (lf 891802896977936420) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 97865930522636) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12282355881) (lf 7896017195049270280216) (lf 13154189380) (lf 12282355881)) (node (lf 118211393167559) (lf 900819989488533558) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826911) (lf 1157554860163170378) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 7453286324582622838798) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9887797121271134789636) (lf 3318163) (lf 9002920917566147346454) (lf 9887797121271134789636)) (node (lf 102816619585683) (lf 7379535384781250838556) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854109071898083468) (lf 137449759055994) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722695761) (lf 909801896485797896) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 107214598553654) (lf 135247849914394) (lf 14161207443)) (node (lf 12416622745) (lf 8043681222930297585694) (lf 12416622745) (lf 12416622745)) (node (lf 12544308438262711230532) (lf 17248141326) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440393817) (lf 9224434961141814099976) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10478164982626875817996) (lf 6641539518842936737816) (lf 8707755013380910923826) (lf 10478164982626875817996)) (node (lf 516145) (lf 918828890439909420) (lf 516145) (lf 516145)) (node (lf 14564270233) (lf 1157562554194542628) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 9002902897670079692812) (lf 3252619) (lf 3252619))) (node (node (lf 3959808045) (lf 7822257240352062128152) (lf 8707809067571555745862) (lf 3959808045)) (node (lf 119310502125765) (lf 8855355991966666555450) (lf 119310502125765) (lf 119310502125765)) (node (lf 778333) (lf 1157562557281550418) (lf 778333) (lf 778333)) (node (lf 3260715) (lf 9076689875064563744782) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 2483101701) (lf 3359035) (lf 801723200399687702) (lf 2483101701)) (node (lf 130304812884133) (lf 9150512885654113337368) (lf 9002956974950468698186) (lf 130304812884133)) (node (lf 129207314784459) (lf 963880279876485192) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777873) (lf 1157562559697469558) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3309941) (lf 9224470997635414523926) (lf 43433863553039)) (node (lf 12685058227) (lf 981870489130188828) (lf 12685058227) (lf 12685058227)) (node (lf 5436465229) (lf 1157559253780561928) (lf 5436465229) (lf 5436465229)) (node (lf 9224480056519836713138) (lf 7748434226463977652232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836387863) (lf 7600761199080276983824) (lf 9224173767756588924964) (lf 47830836387863)) (node (lf 137451705696443) (lf 1134993975972691998) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426781003847) (lf 141298250317850) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 738667307118837772) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798358) (lf 7600815246673852039192) (lf 9003074055346641010738) (lf 86441664369572614550798358)) (node (lf 2105521) (lf 9150485876150976970798) (lf 2105521) (lf 2105521)) (node (lf 138003407855819) (lf 107762944901188) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293455) (lf 134149814779916) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 9076536757075279380502) (lf 22541666230281)) (node (lf 3288719405) (lf 6862900449926877265948) (lf 1062964968028962898) (lf 3288719405)) (node (lf 42336231399437) (lf 1080977168723214414) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032745) (lf 6051171642093026263048) (lf 8121032745) (lf 8121032745))) (node (node (lf 927828394321764490) (lf 3391869) (lf 1062947375842476058) (lf 927828394321764490)) (node (lf 11437260579666835947542) (lf 8043555122140730982430) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14027432081) (lf 909815644810723340) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 7453376393276635529224) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118208171532435) (lf 8043618164838932889616) (lf 111061680865316) (lf 118208171532435)) (node (lf 12685107357) (lf 837761898123837480) (lf 12685107357) (lf 12685107357)) (node (lf 135804653068487) (lf 1318938) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658419772) (lf 7748371178268217606156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1351717) (lf 7379481339386699038744) (lf 7748542345840383574084) (lf 1351717)) (node (lf 954875284611965122) (lf 9298140896832749518900) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241755165) (lf 1062958374515998790) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 1098956382188814350) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9597722763) (lf 3195219) (lf 9076680872263355498518) (lf 9597722763)) (node (lf 11879653521) (lf 8043555121041219354652) (lf 1126034055449444456) (lf 11879653521)) (node (lf 121509793849485) (lf 9298276037806919712880) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057873101) (lf 7453160220494521352200) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114910844559503) (lf 900827138058944536) (lf 1098987168514752538) (lf 114910844559503)) (node (lf 3825655833) (lf 7600896314765679738910) (lf 3825655833) (lf 3825655833)) (node (lf 8929206034056162730178) (lf 738678859104550926) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 115457848393736) (lf 7986667575) (lf 7986667575))) (node (node (lf 32437673631771) (lf 6420169582758764707864) (lf 9224480012531250675748) (lf 32437673631771)) (node (lf 4228243487) (lf 1080956278002286632) (lf 4228243487) (lf 4228243487)) (node (lf 5973385241) (lf 945846092506480676) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 7453367388276404027404) (lf 1056895) (lf 1056895))) (node (node (lf 1491112) (lf 7379517368183718068248) (lf 9224434994127162933316) (lf 1491112)) (node (lf 117661570228418) (lf 963870384271835190) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376087583) (lf 1126010968322555978) (lf 6376087583) (lf 6376087583)) (node (lf 3195173) (lf 97866064740366) (lf 3195173) (lf 3195173)))) (node (node (node (lf 95118293049483) (lf 3473761) (lf 8707809041183276679190) (lf 95118293049483)) (node (lf 1089971177462849682) (lf 8855274910680699322396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 43435743043599) (lf 88519813054472) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161131920359472) (lf 9127018504) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14295441555) (lf 963882483530252364) (lf 1108015258624950298) (lf 14295441555)) (node (lf 16711622809) (lf 7600977379558972555294) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206611) (lf 1125988427059118094) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955257345633878072) (lf 9076897037348888281096) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12684861581) (lf 7526983234382605828120) (lf 7748542335944778924082) (lf 12684861581)) (node (lf 466993) (lf 963864886713696300) (lf 466993) (lf 466993)) (node (lf 51133398212635) (lf 1157536166854606898) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 909804097522712588) (lf 3318163) (lf 3318163))) (node (node (lf 19998916652) (lf 9297996766251510611992) (lf 9224317901636362715206) (lf 19998916652)) (node (lf 114912455598217) (lf 8043708259921224646714) (lf 114912455598217) (lf 114912455598217)) (node (lf 1056861) (lf 1056872) (lf 1056861) (lf 1056861)) (node (lf 3440941) (lf 945833994053369870) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 4630814725) (lf 3440961) (lf 82470351618070) (lf 4630814725)) (node (lf 1062952877965025444) (lf 8043744270026546003992) (lf 1098989367538286666) (lf 1062952877965025444)) (node (lf 120410416439435) (lf 1135017065716875336) (lf 120410416439435) (lf 120410416439435)) (node (lf 1712289) (lf 6567671468958578475016) (lf 1712289) (lf 1712289))) (node (node (lf 9961593097067841052678) (lf 3424633) (lf 891802890870751258) (lf 9961593097067841052678)) (node (lf 16443154611) (lf 6346436652957855711262) (lf 16443154611) (lf 16443154611)) (node (lf 5436448841) (lf 1157503178955145228) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 9002812823478508863496) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447049751) (lf 6862900443329807499280) (lf 107763145932836) (lf 47832447049751)) (node (lf 4094124085) (lf 7896017203845363302440) (lf 4094124085) (lf 4094124085)) (node (lf 65426780905495) (lf 141300398063642) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135045111048913082) (lf 909804095509053452) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 999903581619609750) (lf 8855193843688383250456) (lf 135251876560946) (lf 999903581619609750)) (node (lf 1630403) (lf 981880384734838830) (lf 1630403) (lf 1630403)) (node (lf 1126021967399051466) (lf 13153894433) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3457297) (lf 9224479999337111142412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 7453286328980669349910) (lf 79791760533807327459983364)) (node (lf 3288702993) (lf 7822131141761518780444) (lf 9076861049233799479378) (lf 3288702993)) (node (lf 44535388872717) (lf 1080980467258097748) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 7453124191697502322696) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187857) (lf 3506557) (lf 891820483057057818) (lf 1187857)) (node (lf 12416639127) (lf 6862972508620426952734) (lf 12416639127) (lf 12416639127)) (node (lf 50033618231379) (lf 141296640262156) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618382004) (lf 9002902895471056437256) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 963857191877664914) (lf 918813497277120528) (lf 945846088681275428) (lf 963857191877664914)) (node (lf 16980091061) (lf 7896107275837910876200) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571270) (lf 141303619682330) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245805) (lf 9076536751577721241612) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1315075283132653572) (lf 7895990173451506008088) (lf 9002920942854914785348) (lf 1315075283132653572)) (node (lf 1630279) (lf 7379535399074901999670) (lf 1630279) (lf 1630279)) (node (lf 16980353243) (lf 17248600134) (lf 16980353243) (lf 16980353243)) (node (lf 3293467) (lf 7231862345302922264590) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1155085) (lf 3342675) (lf 8707754997987748134934) (lf 1155085)) (node (lf 1378133375436881971) (lf 7527055294175667142684) (lf 137454792163436) (lf 1378133375436881971)) (node (lf 130306155323533) (lf 88520082333708) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 82472499068936) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674566190327676371080) (lf 954870333855924252) (lf 1098989367538040858) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 8855274911780210950174) (lf 3825541145) (lf 3825541145)) (node (lf 8929206034056095482002) (lf 909815644944941070) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 135805995245751) (lf 1062924286098735112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1270046982769180699) (lf 7379400274593406222360) (lf 882803390479368242) (lf 1270046982769180699)) (node (lf 12819325103) (lf 819749698637578284) (lf 12819325103) (lf 12819325103)) (node (lf 14564384981) (lf 1062939682818326564) (lf 14564384981) (lf 14564384981)) (node (lf 2105597) (lf 9002893890470824935436) (lf 2105597) (lf 2105597))) (node (node (lf 10920724719606218129416) (lf 7896026202248525037592) (lf 7748542346939895201862) (lf 10920724719606218129416)) (node (lf 57729259986953) (lf 1116992771602710582) (lf 57729259986953) (lf 57729259986953)) (node (lf 6375989279) (lf 1062964971585765458) (lf 6375989279) (lf 6375989279)) (node (lf 3326245) (lf 882783599270068238) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112710479126669) (lf 3178861) (lf 1062931982680129558) (lf 112710479126669)) (node (lf 31339638579237) (lf 8043681221830785957916) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858300559) (lf 1157532865501102088) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663295664) (lf 6567779555349635563528) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 12147990681) (lf 1135023667417153620) (lf 16778215450) (lf 12147990681)) (node (lf 4228341811) (lf 918821193858514974) (lf 4228341811) (lf 4228341811)) (node (lf 16443416787) (lf 801729254424723478) (lf 16443416787) (lf 16443416787)) (node (lf 1153058410315055288) (lf 7231763265011608305676) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990895282853224588) (lf 8043492068447412797464) (lf 9002920932959310135346) (lf 990895282853224588)) (node (lf 1564857) (lf 1080958477025542188) (lf 1564857) (lf 1564857)) (node (lf 67626072694859) (lf 1157554858552557618) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 9224281840953506480140) (lf 3449251) (lf 3449251))) (node (node (lf 3288702989) (lf 7822320290746845429784) (lf 1107994367903989830) (lf 3288702989)) (node (lf 972888033719779464) (lf 9150566947541339553850) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1056849) (lf 141304022384744) (lf 1056849) (lf 1056849)) (node (lf 3457327) (lf 9224317870850037137422) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1543626759) (lf 3547567) (lf 6567779563046216957974) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 9150666008041444212760) (lf 9076861044835752968266) (lf 8707709976289488437388)) (node (lf 8634004080183119200394) (lf 9150566957436944203852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990851) (lf 7748263089678137262088) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431691) (lf 3539321) (lf 11006148634) (lf 113809185431691)) (node (lf 134702859460773) (lf 7379454321087469649950) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436416017) (lf 141296639623180) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 7453367386077380771848) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10256777044238889312262) (lf 711647914417700880) (lf 7748524313849688014884) (lf 10256777044238889312262)) (node (lf 4094074925) (lf 8043600163634562908200) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748119) (lf 115459526115354) (lf 119311441748119) (lf 119311441748119)) (node (lf 1130536563082215610) (lf 9395453964) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 270367) (lf 6420241640352802766872) (lf 7453376426261984362564) (lf 270367)) (node (lf 46734412161093) (lf 7379517383576880857140) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869909) (lf 1157559257807093828) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7748308128972945932302) (lf 3227927) (lf 3227927)))) (node (node (node (lf 110511187435657) (lf 3293515) (lf 97866601611286) (lf 110511187435657)) (node (lf 7583703057) (lf 9297870667660967264284) (lf 9224480037820018114642) (lf 7583703057)) (node (lf 100344827939109294114947084) (lf 9298276023513268551766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 137454793089226) (lf 78074452492296) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 26939175854089) (lf 3408255) (lf 13153894426) (lf 26939175854089)) (node (lf 16577388723) (lf 7379508364282998194206) (lf 16577388723) (lf 16577388723)) (node (lf 185823505596499) (lf 17248124940) (lf 185823505596499) (lf 185823505596499)) (node (lf 2023543) (lf 909801898499457032) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 981863892060422160) (lf 9224317882944665042980) (lf 48929945346057)) (node (lf 1564735) (lf 900812292907139112) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061472918) (lf 801730904430362660) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345000124) (lf 7453286323483111211020) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 98967590600869) (lf 783709906502271000) (lf 115461874925636) (lf 98967590600869)) (node (lf 5839118407) (lf 837769594705231926) (lf 5839118407) (lf 5839118407)) (node (lf 14832803997) (lf 1157540566511796298) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 8707601871202370748430) (lf 3440925) (lf 3440925)))) (node (node (node (lf 24740957888517) (lf 3539285) (lf 7748542320551616135190) (lf 24740957888517)) (node (lf 102816619602099) (lf 8043591149838238384156) (lf 137455463252086) (lf 102816619602099)) (node (lf 130306960629901) (lf 141303082745889) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399415980) (lf 738665108095582216) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1237139) (lf 954870333990141982) (lf 1108000964973576218) (lf 1237139)) (node (lf 12416639145) (lf 7527172388865490616350) (lf 12416639145) (lf 12416639145)) (node (lf 64327672045637) (lf 141296774479886) (lf 64327672045637) (lf 64327672045637)) (node (lf 136356019486902) (lf 1125974681821446152) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1286173) (lf 702645113209454616) (lf 9224254840246463135794) (lf 1286173)) (node (lf 12819226783) (lf 8855274919476792344620) (lf 12819226783) (lf 12819226783)) (node (lf 14564368585) (lf 17248321572) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 7748524300655548481548) (lf 3187075) (lf 3187075))) (node (node (lf 11342749833) (lf 819738703521300504) (lf 9002920943954426413126) (lf 11342749833)) (node (lf 99135754527527676485877828) (lf 8043681238323460374586) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14967070879) (lf 1157559258746617938) (lf 14967070879) (lf 14967070879)) (node (lf 3522857) (lf 891790798524825614) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918820095555379338) (lf 3285391) (lf 129752439291926) (lf 918820095555379338)) (node (lf 64325524299813) (lf 9298077833243826683932) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609439694991) (lf 945844441561317384) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662547) (lf 7748371176069194350600) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966516727954) (lf 131954482593904) (lf 7231925407792333471780) (lf 98966516727954)) (node (lf 67623924949019) (lf 8855419026968287068190) (lf 67623924949019) (lf 67623924949019)) (node (lf 134705007206597) (lf 891795198249058326) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827377979451) (lf 78074720927756) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915351) (lf 711652312464211992) (lf 8707809056576439468082) (lf 52228882915351)) (node (lf 1548473) (lf 7379508373079091216430) (lf 1548473) (lf 1548473)) (node (lf 104576584825608357357961290) (lf 1157560356110778418) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 9076743917160580661260) (lf 3383707) (lf 3383707))) (node (node (lf 7315234853) (lf 9150485864056349065240) (lf 134153707094086) (lf 7315234853)) (node (lf 50033081294923) (lf 9298239979323086733370) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 1157560360003092588) (lf 1827033) (lf 1827033)) (node (lf 3277107) (lf 1125977980356329486) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p41384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158c2b38105153e4bee199824907254bb698f9303065a4c3a562c1c902be00b4014802b0022009497692fb15894ba614c81c4958b057c05b807d00a2001c042815f02f60424043850b158a054c9749321263a4c8e07d93070aba134c2ff86070ace164c573532186f6021c0ca835f0bfe177c2f293071372023c50652e9a63e4ba4285931d053a06ac983861126154c7e0d38192958b0424285829d02f6021c98193130212142c14e9303158a4c76080896d2637157c98cc4ab262f0eb41fd4ac5821203ec983855d09a617fc30385670b260ecc5728acb15c62b9c1aa84b70dc22b148aa82ab23814c5631c8620a6270dec043819506b20d7c2ff85e5260e4c464f2808f13594c0e184930303264c3e4b5930915954c3654e82eb12d54c163e183730ef6206a981c1a7035625aa976c207041a057c0bd802d005200ac043802525f64bb2980c2eb25df0b840e752ed8212057c28581bd25de4bb40e752ff8bbe164a97dc29901fe0bac0e14b3d8b821d0a4cdc99b26122cf2977d2ef03260e4c4b08611260d4bbe0d381ab12c14bb61ae92e9953e4c244b052e786aa0c22969c3970015352e14c884f83ba070a285c0ff0a16041241ccab9261225923b5c39525a5072607081c902be05ec0848029001e0094000876b0d0e1a2c34692e9229e44fc289811d097e213c3ce47e390fe1f9a3b5c1c902be05ec014800125ce1dac04792ee8ed700a405b80010ed60a9408d879d0ec61f8c41c92ed03e607b23b5c0b704e60bc40ae87b50ed61f9c41e92ed05e2352a976d2dd01094b9e00792ed25ce014489752f982ba1ed43b587e703e14b9e9768011001e4bdc9739112a5db07240bd802900024bfc152811b0f3a1d8c3d8815d05e20a4c13841c981c20722974c293038603fc08281dd0a17158c98341c98392142c0a9815f02f6023c1108029016e00040e882a502361e743b187e310724bec042842508054b1614980fea50b100c6e7d28503dd0726285822102be0424007802503921a2c97480511b9e44d497c92c4a5d3187c00552c59b9e072c14981dd25d107260a9817b001e072402892ed258a44ba97cc29325f14ba607f92e902094bb6014800f000207cc9769302a5f707cc0f741c98a16054c0af817b005202dc008800f000201f403f81f325f64bb41108273065a4c04889845103914c06110845d0393072410b52fb82be02dc03e81f302a605ec014800125fe4bb6152811b0f3a1d8c3f181eea5bf0aec1c9450b81c2142a3c5c68b0c41142e0af8109001e009428585790f161a2c3468de525da44fa3c5c15302f600a400093050a1615e4980800702a615ac0af817b021200a405b8087001e09cc13792fd0f16021421292ff000207c497d87e308d211bc3b1879d023a141c26b92dea617076c1c9478b805a00a40158025000207cc039930b07fe026c3c587630fc607a2985caa112de2b7c17293098356159c0a6530783560532285d30100a2054c0bd800f260e142c345913503a20a4c0e2826b041a0d5c187530780520004982c2a502361e743b187e303e1352e0f981e88a174c0402880070b4a054c0bd802901820694007800104de0a4c6a581f10fc61d8c3c5879d0136047423485cb0a0e142c1e7911ca60709cc137832b25fe44d46a68d49060e0a241c98241039309240e4530182a6057c0bd8029016e0044007800100fa07cc0f487e30ec61e2c3ce809b02360a940058395072e0e641cd861f260215e423791a0a603444c97fc29304dd4bf60d3835903254bee000809b08061e2c4518838a5f3041407f82b325d14bde1ca800aa5eb1014979c83b10a14bc60ae87070f6e219c45452ef880e4b4441c82f10ec609cc3ce82a502354bb6149810501fe070c2b182eb02994bae19492d8a5d3158c0a652e78732002a972c8930f194b8e28685090bf54b86071800aa5bf0f3c88f52dd884a10123a5c74f0baa1d2a96dc74f0e954b663a885b106e605b496bc81525ab22c43de52d389ea1352968c15d0f6a1dac41e8406a59f22c444148a590a215fe44988a48a171444285857f0bf6218c45e8868a59b1a1c31052cb81c2002a424c881117a2122964c397079d21de4508876a58f1f843af88770c994b1614981c4a5870a840e245ef900a201c3ba8777102a1efc1b985ef02d91e8643f87a0a58318541c8838f00f20362946d28d080d1d963b28002a57f4a2c3d947738ee61faa95ec7e90edb000c3b7876ca577101c95cd28503e14ade0bd815d01361ec495ac8a30f15213e451884e9077224c41d52b3802e06ea958c7e5036e1d9c3e847d78ee61f5a94fc75b0eae4a7a957c39908960ed2956d2970fc14aae93f884ca4e7000c93981baa5531a5434992a784b64a9694d84bc90ab219c42a52a390fe214a950c0df00154a7e224865ca53b12fc12e929b90aa219c40052998ff24a5e45087cca52b09f412d478591421e12949c7590eae13dc359529190fe1ffa947c405251b000c41d928b91261d92944c017036d0a563ac8757052a1ad2943d281074d4a163f4883f90ce20fa941c42d08094a0641b927f9142208293ec7590a521b6293dc04f019a02c293cc0e904e549de0dc9275800649ce3e688a10eb9357e0ff8d5ea4e3013c005526f91261f92936c5791bb949ae30e861b24d314ac26b52678c8e192462252658a0e12e2931c3c707e5) (ReplayFast.packedGroup 6 0x794793837d06f20dd437d815f037a0a4c4b1933f02023ce479d82ff12d64cc61aa8f3386ae0742793c6fb02be03fc08380e30abe3ce47a8857b07f625dc30086090b29329e008800d001e00947998ca7051e0cac14e896b05fe3c9a653d33112c625b40af8ca701c20a5c149810119464d047944f3382be0034007802501fe041c07080e309b23ccc7938f2f05fe4d1e2bd9329897a4bb60ae88510f67224c3d94f33838a0c049764d45804a00a4084931302f600b4007800d00220694060802b03920fdc6a28025016e00a40158961005a25b41bc837526523ccc0f2532b8a9a16ac273885910b61dd43bb88950f7e1bbc1b4816c9e730df41bc83750a02140c79c873f065225f2799c6fb05260c44799532982be03fc002930fa65601fa7adc2d525b1351601280292626057c6a28f5b06563cca7adc6fb1eb53516014802d12da00ac4b080b70022003c98780ff020e0014070807d00fe09241d68d451a8643fc1c982ff065a25aa987c6fb038a08347adc30f1e670c044b543f782be042498393290ac6159c9878105153e0dd41bc81e50df60a4c1888301159507260af817b021200b4014802b018206940438011001a003c0e483f706ee0dfc1c3838b263e4c044b0896d05ca259c19081dd1e523ce408343f7839205ec084802d005200ac05f80c1034a0044006800f004a4c4c799837506f20df41fb932912c225b47ad896326764cfe192800901c603d44b985ab02da1f043bc87f1108a081499f81e4a68b1534273533f8c820a8499f896f076a10f43248f510af225f44bb85b70e854cfe32084ab167a19e44bc864512f93d6e98c817b02124ca47ad896c860f0c1c34582bb04d93d6e4b3832100120df41bc837502be038c083855f1e723d6c99f83fb0c12188433e8504a67f0de41ba863904353ce628083ad0a0625bc2d7816d0f821de442284410c821d0c4be864312f22b16258867887ef0094007800d0022069406080bf005600a401681c902124c4c799837d06ea057c0bd8ac512da4cfc07f8f3907ed4d0e31c866287ef057c07f810107ee3ca47abc50305450fde2af8963118e0a8437c897b26823d5c1fb83fb1ea6182425286e50a0a0f3c2948f58a6830c9428083ad12de16bc0b687c10ef21fc410286410c921d0c4be4f3985264ce479c533f80520094084931302f600ac007800d00220694060802d03923ccc562896102be4cfc0de8f291e72040499c8503264d4cfe012802902124c4c0bd800f001a00440d280c1005600b40e48ac5267b057c07f5339860e0aec99ac68b04e52b160af8109260e150c2b185670ad2157408288db153e2b945718ae90b561d4c99a8aab064a2b1299ac1bd07663ca2799c17b0212021c799932912c24cd40708ca707024ce499dc1c503c94cd6994896d02be021c99889670642038499a8ca7067625f43a885b102da1f0c3bd88b70e621a4434c869512e625ec2af86f8a66b259c3ab8759195625f44bd81070d2a140c6614f3382be0424987896112da4cd407f8f332673329c195829d267625aa653d303194e4ce41c981db26770bec793533985f63292653c2fb194d3cce07f896302020a4c1478ca319423ca479c8393075a09444b789790c8e3ccc99bc6390cc14cd607f933184920ccc0de932f994632841c9531984920ccc0de8214a61f057c0849307261e150c2b185670ad215745558ae515c62ba419285ab0ea62b160b687bd0f7e1dd43bb886b10b64b8c27041c982f604240168029005602fc0d28087001a003c01281c9158a4c6499745ef864217ba997c0b702be001403f807d034a021c9899331265225844b6837902be4cba994d307265203b42b38321157d4cce0d593070c220e4a998c15f25da0c6c994896112da0924997d32b265b06f40f2532b8956041c2af9316a6534c1c07680ef0ace15a455f8ae315d20b542d58697264b05b414287bf1132201a991c6830c414c4e04381a72626064a562c1c902f60424014802b017e0694043800d001e2b1498cc2cb06ee0dfc98f8309261a0c6c98e896105ca0b7c4b385ef12d12b1656281c902be05ec084802d005200ac05f81a5016e021c008800d001e0094992837b26464c4c98c532180e6002a989d31302a64c82991c61f02be4c1c2ff86070c1e158c2b38195020a2a7c57183b30b564ca4042807d155601441929322a65306f4993867d22354c960af8109263e4c9498cc96112da040407f86a90abe4c9c98c8084a64f06f419982a2a64b187c0af9307261e181c30785630ace021403e8aab15c60ecc02883250b564c8e230816d0c821f0c102877b0fe52b160e4815f02f60424014802b017e0694043800d001e2b141bb837f263e0c24986931d12c20b9407f531d86360b2c17382eb05c22a6454d85ef84aa0d042f78280958b2b140e4815f02f604240168029005602dc0438011001e0094992808500fa001c028931d06ea4c8c08080ff0546140c27b90ff2226445417d8579262625ac9688357011e20e2991c37b06f2042498385ff0ace06540f28a9ea63b057c98f931d263e057c98385630ace0414991815326060cac5655325810e4c941ba837906f6085c993810101fe0a8c28190ff22360bec31c9313118e1882993d3070bfe158c2b38569032a041446d82a30d6619443105325a63e4c3c4b0824903c94c3e0d593070c22)) (q (ReplayFast.packedGroup 6 0x254c4ee83471eb527264aa89ed139a27c44f782d5069a4b624a8c9c912a2271c4e585a502ca151c3d84aa18efa21d254bc74f1453273c4e1870f13c125e63bb88968fe7059c3d8c5fb0f7a22c4435470b98162e945e08753050117265f0875317b62f745ef82658b3e0992272d30502c90d862ce85b90b7e25dc4b982658b924d7a0e4c1a5018202fc015802902f60724132808702120ddc98f836112c20bb44bd8001001e0b944b382df12d21d4c38781570f621d8c3ce811d0a8e4c344a4838b06fe0b2c27282ad0d221a5c34a897312fa16fc079873f0e1609bc184470f86820a02272c1a5018202fc015802902f60724132808702120ddc98f836112c20bb44bd82e512ce25241c4837f05960044000831f06460c5c4b1897d02ae10f42e287b112de05dc3b1806f0f3a04742a3836d12e61a5c2d383f686db231c079800a86c30dfc1658011001e000417382eb05c20bbc5148a9b15322a9c07c8aa30d2e1534156831f062e2a5c0ab843d0f622a843b185a70f3a0fdc08e42ad8ea60a144028775102a22541b982ad0dd509961b0826506fa0de41ba817b00520094007800d0022069406080bf005600b40e48223032625240d4896d12c203f44b9932d12c613944b7870f064e0db44be85c502ed1c3e2d3935112f212c433c86410fe50db605b84e5004a003c0088029005a069406080bf005605ec0e48223032625244b0826506f20d84996808100a205c407e897312de169c4b1810900020db418c832712d6055c4be83570f6225fc41c8763011e1e744b8811d0ba24d7c4bb85dd0e1e165a272c17b005200940078011034a030405f802b005a07241118193129209941ba836101e206a44639302887b06a42e1807b02ed0d86012800f0022069406080bf005600a4016817b0392088c0c9826512ce0de44b0933b04ca0dd40bd8029004a003c0068011034a030405f802b005a07241118193129206a49aa897306c205dc2ce85b90b8617144bb896f12fa4d5c3a8869926b21c0439888b3116a1ddc3bc885b108a13942bc843c86c305ec0148193004a003c00881a5018202fc015802d0392088c9aa897312da042413293531072023c4b884a506fa25240d4800102e201ec4b785a726ae4d64178897f06c21d3c152811b0f3a1d8c3d881590b9a4d7c4ba85590bc218629afc545096e17ec270935d90d64d6e4588858a6b30cfc000896b02ae0d543d8896912fe1d8c166874f0f3a0dcc08e881b0a8a1744438c77b10e217ea9a9c35726a625aa9abc5a704ca0cfc0c98025001e003400881a5018202fc0158029005a05ec0e48223021200041b6831712d6055c1aa83570f6225a44bf88390ec6023c3ce811d0a8a174436685fb10d221ac3bf87751176210c3a3843d0afa4b429aac26506ea05ec0148025001e00440d280c1017e00ac01681c90446064c4a481a9118e16fc079817700de002a9a9c33f06b625a44bf8f398e9e0a02132c17b00520094007800d0022069406080bf005600b40e482230326252479c833503522584463808701e203f44b9934f12c61fbc1c9825112f209949a8896f2607170c9818176a6a3169c32387f2a60701c40054265804a00a40168109005625844a48335001e231c07e934f12c625cc078800106320c9c4b5815712fa1ec42e287630f3a04742839303052e0a4c132873f09a61c3c4bb84b722751fbe3ab87590eb625f44bd89790b520c9c349854d0c8a139c102885b11321fba9a7c24926593ce60bd8029004a003c00881a5018202fc015802d0392088c0c9896112923ce41c0934d86724cea9a5c5430ab215942af897512f625cc16a86970b520fda423c5ad0c921fce10284410fe621cc4234f39834a02fc014817b03920094007800d00220304015802d0446064c4b38f39129206a44b68961021202dc1c9824904a2090c4b1897910720c7c3aa808f12e24d2c98981770b3a16fc2e185c512e625bc4be86990c92081439a87f1111222d2989c1a902e24c4a9a5c755063e00042e385e112fe25d41a8934902361e743b187b103ce055a9a4c2cd0d9a4d061b992db267f204c98ec8bd11754c4e25289670c32150c2ac85650abe25d44bd810312e60b5400280e30d2e0fdc040859f12ee10242c94f39801e00043a687570eb225fc4be897b06461a5416a8285100a1dd440a8373068e0d340ab811b1a8b1ec4575c8a30f392ba63a687570eb225fc4be897b06a22b9619182d515c71a5465341938212021c0d3819315bf0d741af81d0957f1b143668a18955744fc2bc91348bdf0e5497b807107690a0618b82cd04aa0dcc2f78280946322c4402495b9352023c4e2494f929e023c4ad42238212021c0d593070a8617fc30386110ac6159c2b4855d032a2a7c5728ae315d228c43a980f7157e1a5c16a822307ee169c2d48adf15d60cf41c98177067e01ec555831f194f0a141b985ef900a22c440a43f78ea6139c42c877510d622542fd85150dd5088e1248243155620e418f8285100a1dd440a822306e507260bd8109005200ac05f81a5010e003400781c90df60fdc165837706fe4c7c653896105ca0b7c4b389690bde0c3c9864ca786fe0ddc175931d061e2a721fbc1c902f604240168029005602fc06081a5010e0044006800f004a4c4c1fb89611a8a329a793c5650ded329e4b68011001a003c0128ca706f2) (q (ReplayFast.packedGroup 6 0x694006816505960c0c272898b153e291417382ef030e2c4c4b28b3a89cb0b2c17282eb05da270c4b68957193a27fa181c1650596064c0e48029005602fc0d2800d06064bbc4b0894b030e02344c78f1709ca0c844c28f2385ba073a78bc4a507160e1c3aa8677132d3c4e1bf837706120c3c0708d0f8d1609ba64ec18712cb0c843a984e48fe7023c04689648607059417582e5039202dc006800f004a03fc0838005263601fc0ee8f0e82cb064c0e48109005a00a401580c1034a0034012830302ca262c54f8a45260e06242a185630ad22cd459d85ab0ea61fca0b2c303032607240848029005602fc06081a5016e021c008800d001e009498489610116061c0c4808d130605944c74c5986ae0e4a4f8c67d0c4105960849309129625840b289f097c3090410d49f19936327c7878f13193a070c0e08bdb053a0a4c120899507263c442d2835706b6059c4ce8989130e1eec38182ab0efe22ec3a3416582124c240b284a506b6261c08b89930ab21e761e383f882cb1294084930912962f846878989063605943de87c10eea1de440a886b0fe23164002807d00fe09043ce8333089627c42444c5982124c244a58be11a1e262418d84a502023c5c0288f2304821e740398c590a0626343a687591a6e16bc1b989990dd217ea791c981010a08141d685bb0c82118262cc051094a09043ce833300e627c41c984f5131a121468f8c590b5e0f1c97189929a1f0cac6878f1981c20c22687c32b02020c241498d0d1a1e42541c983ad0482021278bc55f094a4b4c03f83ad07e92f8607f8107000a2f8403f8241075a1e72655c5dd0c311d8e3b1895097b70e5425285dd079227bc30c84090abe0ed2570c5db0c312b163ad8ac4952f32a4655839293e3180c302839293db0eb42dd84629367177425287e48cf31d6c33c47e5881212223b1c08f011a20e21e4c5b30b6a0ed2181c3c9032607240168029017e069405b8011001a003c0128303000a1d8c4b6808b030e26bc12187e501ea4c0c0f247e5800a2f844ad89c312ae1f94083495b86ae0d6c4f847e5864205943de8775102a090c3ce81c70a02140c4e782cd25d60dcc500874d0eaa0cec3a1865713f91d8e18187e50ec600140e4800d004a3c7c1bc80b7265a01f24a8c971011626ca4a7c81506e51f960e4800d1e3e0f2418180b7000a00949874763860600140e480b7001a003c3b187e513da01f47878c9b17b51f966878f5b193d1d8e007800d0022072405b8303000a2f84124879d00120f240848029017e03040d280e101c6041c2af85010a060eb403f8c9b193e32747888f1907261be41968763094a18642e385dd0bc2254416486d90c361a0c2108f251e2e0bf42bb89ea8ec7072400680b7060600141e48107001e00445f082490f3a0eb403f80e31e32038426c81f3001200a405f8763044207b43f2876710a212ec2838511079e3c523b1c0b7020e0eb403f8c9f19360e4c18a81a5129e256c0b292d70ec51e7668b90951e2634542054763929e0c840d280b70a060eb403f8c9b193e32747888f21072609e4196837305ee4c42181c3c9032607240168029017e0694006800f15c20cfc1ba837d0ec625b404589af06ae0d6c18189f08ec74bec13a8ae106fa0dec1e481c9005202dc008800d001e0094080855f263e12949828f0f1e260a84149850109ea1be478886191e3217843b186df152e3c8a3b1c001054a09643fd87630f3a047c28982c51e454c1625281010abe4c141fd531f87924bec57081c90022003400780251e3e04042af837d06f602dc9829095037a0a8403e8085000e12ac2dd861907ea141429183cea60b0de41d6932d01094bee1e480fe9817045c4e94ae18792064c0168029010e2b844b6808b135e090c1154ae187920724008800d001e009457080fe93df12944f7861895c302dc0808ae11936327c7878bdb853a4c2a4d5c969011626aa570cbdb15c2343a5edc9ed17874c6c0424ae19a2e06f41d6808493db06f468692fa881708341c943c983260724084802d01820044006800f004a4c1c2ff86070c1e18442b185670ad215744f68379010e07942058005000e04145ed829300a20ecc8538b8721762b841e44b8789a2134c2e4c6890b2d102e1bc81e506ea04240d280b72606142c5f0800901c2038c1d990a71e2642ec03f821108c20f24204840b170e0d542e482fd21861c7c38d867d0e852e1e36f90c10556144c5e143c995720f241ad90b70dbe144486082ab178527b60128109032607240168011001a003c98385670ac602dc0438c0b170e04144f68ab8a6072f6c7adc1bd00f92e1e983855d0ace158c308860f0bfe06ac605810525f62f6c03e800700a22b861e6848495732b84047808d15712b86570808b170d27b612189ec98174c1c2b38563000a00240768be104924ccc0f2820d07663c4a4f6c9ed26652f8603e81c51e1d2f6e7898bc1872a0eca5d2c74715474cfc1b949a3a65a268a2f7c5ef2181203e1ae81d08607255c50189e1139e1d3c18d81650f761ef43bf8775101e20541b982d1054e27fc18186fb0e061bfc4fd8a010d5a16dc39f4a978a260aac4eb4a258cf61b6a4f8ca97140506560d3819493df0f9c24249ed853a0792351c6f90dee1a8c37049cb8d061b624e4c74f0ea628924a9c2fd04b9254618a89510676272438789df13b6) (ReplayFast.packedGroup 6 0xe4c3a687570eb2280457289fe8b8f0cbc19e8a010ea2071c5144281804a003c0068011018202fc0158029005a064c0b282230352072408481a505020cd438581870312171c2a185ff0c0e18442ac85650abe17bc121839306ae0d6c36f88390d4623444eb8a1b13d22afc4d888bb142d1a8e1ad86df13920cd408b86a3119a277c4ed80f10d86204a2f7c08b021206943b188cb136e26ec4da875304ca26b44dc45c7811a06240c381a5010e1fbc2e3874d0eae1d6407e85ef0f3a283c5088a0911cb153447245ef838e1d6436f85ef13ae286c55f8d388bdf1d64305811713be276c07886c30bdd20e64ea81171429171e121833503520e4c1ab835b0b8e272441c879d142627944e98a0f0d8a03f4504854d136228342dc85db0c3212ac4df8a0490730cd40d4824307260d5c1ad85c7139220e4252876701fa1a8c4eb8a19143627a450a8a170a9a2afc4d846a3822e275413289d88b8f1be435786a30dee1a44356879d0d7e284450989e514121d442e347ef8312022c08481a5010e1d8c3ce89b701fa26d42a287ef0e9a1d5c3ac89bd1376239634985a9118f17ec9ae84e68fdf12943b389b904ca1d443a989bd13761ab437c470b866a069404388c70fde071c4b4870b0bfe181c2ac85650abe25d44bd89730ea61b1c13286df12ee22ee0788813835205dc18190c100a24bda385c1c712d2204c4b8879d12ea1c2c4bd86c7133e23944ba4813838e25a4121896f0e9a1d5c3ac897f12fa25ec2ea834d05a21b1496d88bb0efe204c1b98327265a258a4b7c1c712d2090c19a81a907260cfc1ab897f12d617544e089c512f61b1407e89730a9a25bc4d889770b722b824d8c74f0b3e1c0c2fd89b10e8d27163a786f90d5e1bdc34886ad12e61afc4be85c7863a1bfc2d485c6938325fc3a781c712d225d436686a30dbe03f44b9826512ee16e407885ef866a06a42f7817692df17543a784ab12de26fe2d389b38bf64b6c4d8d31d10d11fbe46381a5010e1d8c3f785ff0c0e15642b2855f12ea25ec4b9875304ca25dc4d6c0f10016105c18147ef894a1e744ba89ad12f61d4c07e897304ca25dc3b387ef269e258a4d6c4a50eb21be435787670d5a25cc4bb897d0ea209924cfc6df1a7123964bd8753094a1d9c4bb826501fa25ca3b3c1a913611c2e3ac86a2850300940078011018202fc0158029005a064c0b28223039206940438281030e0624046870b0ece150c30885590aca157c4728839038e090c0d4899f13ae286450a82cd0ea61a5c38782ad13d20c5462c499f822e276c4ea875305aa1a5c13283f713b2169c4d989d09073282c0e38c0a8ecf090c4cf8839094a1d9c3ce81c7035226b44eb8a190ea61c3c4f4832f06ae0e4c36f8a1b0d8a34e24d6c11713b626b44df89df0dbe1b0c69c49bf83520e4c1ab89df139a1b0c4a589d9136316e465549ad85aa1d4c18a833d06e6277440a869513531dd44b2c805050920e612181a9038e274c16689a91072283c3a9870f13ca0cbc1c9875712ca28424d4c35714263ce44f2499f938a1e74472c9c7022e071c4e0476784861d6437c88390b3a1bdc33d835b0dc11c2e04581a90212069404387631352129438585430bfe181c30885590aca157c4db89bb136a1d4c16a869704ca0fdc4dc85a7136210244f7846300f6071484a470b894a022c0c48187034a021c3b389bb0ea60b543ce89b7022e26ac472870b0eae26f44b2c32315c51c2e0d4870b0c3123962dc85bf137209944da470b85aa1d4c2ee89b9137e1b0c4a589ad11ca0924385899e92af1dfc45d92da92970b543a9894a8f3b12942f083c709151d9e252808b0312061c0d481a5010e1d6437c859d0dee0fec34889b70d7e2f6c4dc89bf0e9e09944da86ab0f3a26f2140c025001e004406080bf005600a4016819302ca088c0e481a512ce0a04110824326a6071c4b48767107225ea3b3c1650352064c01480bf034a003c000875305aa1c3c4ab896b01360cbc3c683930ece1d5c3cf897d023a0c8c34a85470559255e16a875303521c3c4b5832f07261d5c4bf897d069a1b141918aa30e9520e60d48759269a0e4a140c109034a02dc0438763050220e23cec3230b461bf42e3c7470e620d8645d88bd11590a064b38ae903520a044bd82d506c2150c2ff86070ab2157c9a5897512e625f434b833d02ee0fdc98984e58b4e10f44b743618352259c574828112f61d4c252859d12ea13942e383610c31171e16a87530b8e17744bb897f0d860d443ce88e512d6252e18b8703174923960d4832f06aa0e4a3cec35105aa1d4c12489630e170c7c9a0459d894a1e72272c96703522ba4140897b0ea625a4387896b05aa12944ba854709ca25cc34b83f704ca1674655897689cb25ec4b489750d8e1b7c079832f0b7e06a40bb90a321824bdc03781c48503129446385650df20fec1fc86f70a060f1c33d8bdb12e625d42678977096e3484132422382120694983930901ee03e407585430bfe181c2b4855d0446022c0c384e504861c2c0e388e505020b3416a8bc4850323944a582810ea6303408b8bc48e170cbc1ab933285030a043858317178a1a5c653494b976e045c5ee48e5973e045c5d344e5834a2ae45c48b8b11ca2dfc5c7869705aa1d4c1fb82650b4e2e345c2840906072e1c2c9422382be088a0b2c193039200b4014802b017e)))) (q (q (ReplayFast.packedGroup 6 0x51401287db125a254611f84a10ce1252e3ab8bd90e9a03e407b8bcd174216a4472c3230e69234616d82d513be03dc5d048cf865216c43778735119b2254366c8b1115d17e63ac8bd70d9a2c8c16c84b50eb61d5c387865d0cbe204c5ec874d119e2f3446688e512961bbc34a8ba10bf232143ed892d005e03ec4ef47db8c2a0e441c788d08bf31d6c5ea823d0eb22f5c16c88130c821d3401281d90fb61f743bb8779110a1ea433885f9093a12840a28bc7125a00fc4ef494b8e9a1d5c5ec875917ae204c25a86cd16460b644678bcd0e1e239c2a38bcf09861882472c75b17aa08f43ac8bd705b21d5c387865d0cbe204c320874d0c2a0e441c7889711361ddc3bc88850fba19c40ec84a1004a24b4468c07901b9233e349854d0b521bbc271935b112923363ad87570e1e1974212865f03e6204c3ac8bd717b22f3427b84f51be6364434a88cb802e0eac41487d7037523263ea87ef90ce209a366c75b0eae1c3c32f875917ae2f64473838b070a0df445d86210d1a1a249938ba10d2a1b343f748bb8cfe1882429c0870455211e44c88b28a871d5c5ec875917ae2f34349875b17aa18cc5e386351646010c1f485432632040a41cc77d0f59204e3ac8bd70eb618a45ea47819bee370c2bb8dd48e1f19043ac8bd70eae2f643a68781035e1c3c5d081c50d2a0c8c16a8653050a2f2440385ad0eee22cc39a470f8f02204c38786390c761d645eb875b17aa1d5c5ec8615070a0df4149830b177e1b343498bcd108e27b433281bd164618d441c484786fa0e141858bbf0eb22f5c3ad8bd5178e18cc41ccd7505fa37da409c61b0fe71d643ab82a10d691fbe1858bbe8f031d645eb875717b21e045d086950c361ad470147818c361d643ab87ef0d661e0470147ef8c7218ec3ab8bd90c16180c1c2837d01fa29941878597177e2f4c3f2c1530f3b1c0469e47818c72186c3ac8bd70eae2f641c5838506fa1a4c34a8bcd174203d4151830f04e51d8e5e585d715911c3e31c80570c821d645eb875b17aa1d5c5ec838506fa06bc1088b57038a08e4193820505261fc41858779177e1f043668693179a03ec07e89df14ca068c385c5b102d91b3670682fd1af51a8e65c81fd1ab1150e07180df0a8517be3058391070a05da2e3c17714c9167606f81968a8734246ef86110c0636e429c8511179d0a56340829489cb1d6c3ac8c1f0c86310a1fbc2fd25390db625f83498006214c43f8768863f49bc42843159c021d641c2837d1a560c3c1808bb917f61b145fb42eb800600ec3ae82cd91421e02165c6231bd10ab629592c8850315dc25e42238b7205da0e4c349059a0dca0c9c193063a0c64528419394960c9c53941658f6205b2016c37d0c060662015c02d005200ac05f80c1034a021c008800f004a07240c981650352088c165838b05020ab44b0898b030e0624046898f1e2e129417589910bde150c2ff86070ab215944c98999022e09944c3899505ba261434b83f70b4e263420489ef08c601ec0df909485d712941c581a90b7e157c30c87670bc226544ce8993022e261c17182dd13322614361894b13120dfc15992e6855b021c156838706ee08aa156c2df0502021c3f989ab12a20ab40458117135e1e744db42ad85021fcc4a882df13560bb4172838b06fe0b2c0d2896d12ce25ec3a982eb12e6153434b82ad063e258c18a855912ea13941fb4315894a16743b3897504ca25da175c7f312a20b7c4d582ed0abe16744ba897f0dbe1b342df82e506fe06a40bb90a3038a01bc1b64281834a0b9c17582e105de0a040c4808d062a2c4c58c8b3b0ea61c3c7898b24862b0bbc17082eb05ce0e2c165856701f20c5425287670b8e167458b8b49168a2d1c3a9854d0d2e167c46345c7822e2c7c5888b1d1642167c2a6869707ed0c565a18b1516361d4c3878f13164d0a0617782e105d60b9c54c8a9b154e1d4c3878f132619088e0b28193039204240168029005602fc06081a5016e021c008800d001e0094111828112c2262c0458187031202344c1898f062a171c3a687570eb2266c4cc80fd11ca26422e3c335119206a42e380fd132217bc2ff86070ab2264c08b8265130e26541ad80f1072609040d4830302ee105c2048080862b04244c283150e9a1d5c3ac899b15ca266218ac985131612942e38315132217bc2a185ff0ab215944c9899904ca0b5434b899507ee169c3f2898c8bdf264425287670b3a26541328992862b262c2af83148b8f12943aa8997048e19da18ac985131612940d481090b7e18642f0899d13261d3c08b898706b60c541c98241037e260418f85c713320b5436193408b8f425428186f8862b262c18a8339067a06fc4c0899b108e26341d69094850304240d28087260e4c2407b80f90a8617fc30785690aba2a7c5898b3516762cdc04686970ea60b541328b3307ee2ce42d387e51661088e0b281a9032607240168029005602fc06081a5010e0044006800f004a088c14088cf12da022c0c38189011a26bc4fa82430b8e0cd435183930bde0d6c50189cf022e27e42ad89ff0d8a155c30785ff07664304290848a8d471d343ab8759140227fc07e88e513ed17be19a824303520e4c1ab835b140627844e785ef13fe1b1407e89f70a9a26c44fd8767094e128c4fe89f313460c649a845ef83ca0a8437c45c7848606a44e1895b0b8e) (q (ReplayFast.packedGroup 6 0x1ddc3bc87a7103221bc4b381428fbf1d8c3ac8bd70eae2f6442986951742150c4ef82db0eb62f540508bc70c66154424e85f90c2a182c1c7838508ce087c1ce81af037a0f8c5918835047a07643be87de90a71d645eb854313be0b6c2e3875b17aa02845e386330aa212742fc875717b21d3430a860b1bfa1bbc321889b17921de4418876307c6233c1ce84668ec7150c4ef80a1178e009401887db1259150e220875b17aa1d645eb80a1178e18cc2a885f90eae2f643a6838f070a150c3b180fb01f22e84532832305aa1bbc4298895043e1dd40d789648ec711043ac8bd70eae2f6434a87628a871d6c5ea875917ae02845e386330bf21d5c2a18bd8919f015c3ad8bd50eb22f5c0508bc70c66154424e874d05b61bbc44b877710a6068c3ca8a6500ea24b411f80ca90a7015c3ad8bd50eb22f5c0508bc70c6615443ab8bd90e9a233c4ad8643125a01e45e445c78d2211043ad8bd50eb22f5c0508bc70c6615442fc875717b218543058de90c8a190c5ab8bc90b8e119c02b807900f624b4532895b05b60b544ef876381f62e822e3c5030883028447383b30881150e5ab86451bd111065e6860b0c2a17e43ab8bd90eb62f540508bc708822f24233805708c201443ac8bd70c66239c6f4864516ae01e403d892d14ca258416d82d513be2e84076800a8883190c1cf8d948143239c30a86110a86009446880a1076a0fea050c6150a86009430883f912c60e742fc875b17aa1d5c5ec88d11792190c62f84990b5a150c012874d071e0df40e885c700ae25d4220896f10861dd43c9886b0bf60284496823f10a6031a050c61507220e3c06d80a501421d8a2e3c8d11792150c012861507220e3c06e85c7125925d63ad8bd50eae2f644688bc90c86150c01285f90c2a0e441c78005009e00b469580db19c62b24496817b011a340c5e583c70275258e2a180250c2218541fd48d18a86009430a8611262e1d6c5ea875917ae2344591863505b2150c01285f90eae2f64473874d0c2a1844305838b179a1a4c2a685a90dde22543ba885912c619145ab87db125a00bc4ef930701be139c1ce846112e6119a4b1c75917ae1d6c5ea88d1164618d44b148d18a8600942fc87590eae1854308838f071623444ba8dfd07f607941d682a10d7925ee00883a692eb17e43ac8bd70eae2f6447386150c161a4c34a8bcd17420eb4230846701ea25ce028800a91a3150c01286150c2223441fd497181ea002a4b7c75917ae239c2aa89df01de002a4adc75717b20ca42d8875b17aa128411f81a50eb22f5c3a6839112b525863ab8bd9065216c43ad8bd5094208fc0d2875917ae1d341c886930a9a256e3778895112e1dd43bb87bd0f2a21b40b580c70bf6060c043802d159123463ab8bd9075a2f343ac8bd70d261d6c5ea8543004a19145ab838f071607940de86bd1c05150e2fc875917ae1d6c5ea875717b21854308838f0716234431a8b230a8632241fd81e50c8a190c5ab8bc9037a0eb45d086bd0d2a323a2a1c75b17aa1d645eb88d10c6a2c8c3ab8bd90e9a256c021804113be24b40d184a10a862f2432185c700ae032c3cc877b111619b22e3c75b17aa1d5c5ec86430bf2182c1c883851972016c2e345438eb62f543ac8bd711a218d45918041125a010c4ef896112b617e430a860b07220e144b78467075a25c42a18b5700b2171a2a1c75b17aa1d645eb8635164617e43ab838f070a087c2a181bd0d7925c63ab8bd90eb22f5c5e686930bf21d6c5ea838f070a32e466186450d7a2d5c0de821e92df1d6c5ea84a10eb22f5c2aa81a300ae25b606589698f2a1ddc3d3814492cf04243ab8bd90e9a180c1c8837d0b620ca42fd83730316065c56448d18bf21d6c5ea875717b2185430589630c8a190c5ab8bc912d2259c468846700ae01e403d892d14ca069411f85b10652204c3c987750f7a05b24b4c75b17aa1d5c5ec8643179219145ab85f90eb22f5c4738611071e0e2c1c282d905b60b544b08b2313be2e840de9307043e037c9904967990a1d645eb8bcd0a9a1d5c5ec86930e9a1bbc44d87790fba225c3bb87950eb62f544b18643179219145ab85f9071e0e144ad8813043e06bc6f981d90d7a06f4591481380ae01e449681a51025258e2fc8de892c30b6416d8b230086277a4adc23d047e2c8c020892c91a317e43ad8bd50eae2f641d6882d9792190c6f448138942032a387c6fb061d17e6409870f0c821d645eb875b17aa1d5c5ec874d0c22182c301865f0cba17e441685eb0be2151c2a685510aaa2f3c5e68bc713be0eb4282869101f203ec53286b5065219ec39a853b115e051c3ba87db110624b411f8670905b17e43ad87570e1e197440986410eb22f5c5ec874d0c22182c30188d10d221a4c34a8bcd1742141407d80fd073a11241d689df14ca2f1c0d185b1065220b43ba87bd115e05a4399859317a615ec4a5c57d1b7d20b63ad8bd5093a1d645eb82db03461d3430886030f4a20b444a814107be1bb408485170d7e14ec5e748d1902619043ac8bd70eb62f543ab8bd90e9a18541c8838f11a229940d085b10652233c39a836f05b20b6c45788b71646277c3ba877b11061f0c338816d093a128402b8bc7125a010c06e48d18eb61d5c387865d0cbe204c320875917ae2f543a688d10dde225444b889d0eea1ddc3bd88af110a1eac4a589df0346) (ReplayFast.packedGroup 6 0x26c63ab81c3135e190c323881316f926be3ad875718a6204c4c749ab8c2a18441fd875b0eb226ac6f48c51182626b631b8b4e862b0e3c1be838507164ccc4cf83970d221d643ab860b0c0607940d782a1038a1af435a83cd09ee19ec33e812d0142086c02b8595135a16b44d786431bb237fc7008d2b0af60c524d7c75b0eb231445488bb305a20ca44c249ad8eb21d5c62a8bb5189a2a5416883210b4a261201ac6150c220fec1cb87590eae182c3018391071e0e2c1c2803503ca0a840e286bd0d6a0f3427b867b0a76037c00580ff00de05da01ac6150c220fec3ac8757132226ac3218c55182e289c5a88633006926261cb875b0eb21d5c30a8603071e0e1433289630cba18ec150861b042a0f2c3598989091126ae30a861107f61d646f48d9519120f744d18c1493530a840f249a38c6a2cfa4cfc7590eae03e407b86bc933b1d5c3ac8c550eb6314c30a861107f6305c31980311909266e3638c3c93331d643ab8c550d8e31024cbc64716f926563ab875b18a618541c8838f070a037410f894716fa01743238cb8931f1d6c4c7499387aa36b24c8c75b0eb231445108b4f182618dc01ac0351909263e321864916ed26363ac875701e603c435e49758a060ed24b2c2c70dbd25861c583851ead24de1d588f3919206e2473c77d0f3522160178c848e1705ec66f46718ce2239c409870a8fbf0b6c4b4470b8ce2239c3ac8c2b0eae30b43ad8c270c160e441c7838b070a2d9c3228de90c6618d46048b4103ca009402089370fbe2a040bb875b184e24dc25088e70eae30b45b3864518be0c9c11c874d00ae02044b080cb00a21e4c4428775115e1cba338c67105421c2a338c70b12ca1d6461588f30eae30b44ba8693183619c45c8898b871e0df41158989809e25c2338c67112fb08840e649758eb230ac3ad8c270ce225f2385c1c30ce3259402b81af0eb230ac3ab8c2d0eb6309c3a6870b1812154424e86330ce22d9c0de8ba90d2a0c8c16a86ef13522252338c2390c8a0c9c1028671259e1fb2385c96500ae06bc3ab8c2d0eb6309c3858025008224dc0d2823f0942032c3c987750fda25d45d481bd16ce1914193820492eb1c2c0218a07008224dc3ac8c2b0eae30b434a89748e1725943ac8c2b0eae30b438586950d262ea460d81bd01fa260a4c3c0e90015260e30a8391071e0214041804f01b51c2e4b28057035e1d646158757185a18541c8838f0e1624dc06d804f13062a0404185b1065206f45d482d5130b0684992498392ca239c3ab8c2d0eb6309c03a89828e17239c3ab8c2d0eb6309c38581bd16ce19141508dfc8e171d6c61384a1047e06944b28057035e1d646158757185a1d345d4832305aa25d45038285100a201c3ba87770f2620543df80c706e626143858a80930b021c3ac8757072203e401686bd15ee060469b49758eb230ac2aa82d50eae30b4191875b184e128411f81a512ca015c0d7874d0c060e441be8285100a1dd43c987a5102a031c0a08373010e04240c3819b15ed25960d7875918561d6c61389750c6618d46048b41130224dc4b281a5130a06f45d4875918560b543ab8c2d06461d6c6138635168218cc60488f3050a20143ba87a5130e00940218a070aaa05124c3c6150c220fec1da85031c0526164b2875b184e239c3ab8c2d13072d9c32292c31bf925963ac8c2b0eb6309c4ba8633181218d45a08981126e239c3ab8c2d0d2a1a4c5d48c1b037a2d9c3ef8964930318541c8838f008203724bac38511ce0e3c3ad8c270eae30b46f4864504362d9a473c8e70eae1d6c332838f070a08543ac8c2b0eae25d43ad8665184e06f45a086351be125f65a086351be525d63ab875b0eb230ac6168ba912c61a5432e86390c762214706496f8eae1d6c429c8530cc9259e1d3892d919206da473c75b0eb230ac6138057125a00944b088e717520b544b18df318c218cc31a8c09168201040218937140e08fc250855512d9258e3ad87590eae1ad430d865c91cf015c3ab875b125a00944b086410eb2258c32e861b0c7218ec35988e712cb03f4540496380ae1d5c3ad8665042224b4012896111e61d646158c2d184e0e441c583851be6318415186330c6a03846048b410082010c0058937140e013c037823f05b600b469b8ceb15024bac0c08af692c31d646158757185a1a543498ba9183603f407d8a81140e06842d8832902da155416d814512b71ef445887a4925b1d5c3ad866504221d646158c27071e0e2c0f28b410c6a197431c863b110a37da473c757185a1d343058603070a0df40d085b106521cd445b877b0f8605ac187859717da054c61148d18ef2221a467c06b0015221637d8757185a182c301838506fa0c3c2cb8bed0e02308a429c38f070a0852416c38f070a002c40981bd009201ac10d4813871e0e1410b47df82be07cc3228059010a32e23b1c1e5039d17e63ac86da8b8f31ec63b83d31909110608484408a871a1c36d44418c060e441be819681431d6c5ea80a1178e12743ac8bd70c661d5c5ec876316ae19143a682390ce2221c3bc886f103222143bb87a70b8e17e46fe86951742150c4ef82db034611042a880fd0282259c53247638eb62f543ac8bd701422f1c31985f90eae2f64416875917ae150c4ef82db034602845e385510eb62f5424e87630fbe01ec03c8a65125a08fc40987950f2e))) (q (ReplayFast.packedGroup 6 0x273c00549d5952216c44da895b0281274e40b837293a30e44027802c939f180c1c8837d0b3927361868c0093931bec2ca8c46938f0434050496d87160e1407082a2901b30043ecc701188d1f1e2d685fa8efb068c4b6418f8f4e22643ca41278346225c44e87770ef61e5440b87ab018e0dcc0c3814082471d643ad8c51007a288416d85550346015c3ab8c531a12050434986950f4a30dc5d9877501fa1ef44da8a90807b015c01e812302121d6c3ab8c5311fe1d64628874d0c2a182c1c8800b009e01443ec802d15222c2c0d085b1065226d43df87c30eee1dec42d88b7024a063c4e38735014200d4320812d08c230f41ce85030a8e139c61b41258eae1d6c629875918a21a4c34a8c3701f62eca091c1090eb61d5c629875918a21d3409180eb024e049407280e716162a4461e80a10dbe151c36382d1069634e46f18d7f02a2053c95486eb113e0ac43be880c831f1d5c3ad8c53065216c40d0874d0c16180c1a589c902d61eec3e1877f0ef61f1c45b818f0e62173c37d8597188d27261a587590eb63144168875718a60ca42d8874d0c16180c1c2837d02a2053c6238c010b2e0c2437d82530e620abc4568809917a20224e3c7570eb6314c19485b1072200b458581090eb231443a6860b0c060e141be8d3719d605440a78181188e30042cb83090df6094c39888ad057a1dfc050880905a20aba01ec38f07160e141be803d26651f663ab875b18a61d643ec8c50807b015c3ad88ff007a002c1c887570eb6314c3ac8c510e9a182c301837d01c603bc07680eb032e30dc5d986bd15222c2c2d48693064631844da8d370f8605443bd8c47116e267e2ca86fb0e6100f61c887570eb6314c3ac8c510c060df4027819b161600f454887d981f2267c038806f186e19c43328b770d2606c63248dfc807b067c01280570eae1d6c629875918a21d341c285b1065226d43de87750fb220544e38b77007a2d3c16c823506e60d2c1a280a118024b9c12f81d703622eca01ec7590eb63144021803d1826250c11b818c938f1d5c3ad8c530b62067c02b89b50f7a1dd43c9804f004a0e3c1be806b00e6250c338849b019608c41158b98831b1d6c3ab8c530b62127c3a68551034221ac2fd85d3187a20543c983290c220e2c06580c7004a00c40c68a2106e64c1c168812d01411ec63ab875b18a61d3430a860b0c060e444e1805700e601c4027806d00a22ddc548802d1286118419385b11616127c3d88c470b2e18e432f49c583ca1e4c01280ca8f6306840a885cf0f6205aa4e1c75b0c2a182c1c8838f070a118c2088053081a311c06c8177005a30bc4a18a91161602340a88ccc93831d3430a860b0f7a22bc4da873500ae26fe3208466937b0b6c3758145113a26ee43987aa9373014c00549b7825a4c1a4dac32902d9264e07184d291cb1a5447245c79326171c6c383d71b2126b63ad87590eae1acc30d865e93471d6c4d186331359268e3ad89a31825265e1c7838b2659221631a8884931317ec063879710dd209e413886892df05dc08049638bf6211e3d3889910d91e5e3bc8796904f22f43e348138c22180c07180df0a711aa6423885a85970e541da41b3828a256c0b64035806a1d5c3ac875b0d66186c33d865d03660b2a1ddc391259204dc054802c83671d6c3ab80350eb21acc30d865d0d7a0a844138670806b19c43ad87570c22180c26c84f7006a0e5c30e88ff1202265432e86431b6637646bb89ab0a6e37fc28788fc806b13dc26c8781006a1d6c3ab86150c060e3c1c2837d077625bc354866512c6197431c863b131207cc13a82a101f603d410a83d10016013c035822b091201140e892c903a606ca354c96f0ce2265c4c786a90fe6204a354c6710f0200d44b78997131e1aa44168812932f13dc26c8dd91aee37a44cb89ab8eb21d5c33d86d90db61ad428382a504ea26a625d929b04b1265e3118dfe919f1d6446749759a0635dc1c5837d059237fc15580a092df19c414a8681052e0384137896310260afc4c782cb859637fa467c5350db10eee3c086150c220fcc1dd476f828e037c09c43bb8f0200d433888cf07761dbc416c1df03851dbe3388781006a233c1dd84f70f0219c43ac87570d6a19ec4da876f104f204c4c7476f9b2a36cc1e98de8877713dc26c82a101f603d402581d304ea20b44c78d951b6637646ac801703721f343ea875f0ede1d744268827000612ec1dd83a8919f1d6c3ab866512c60a8407d80f512de233c0234781872a25d201ac6710eb61d643ab86150c22182c301838f071600d41fa89a91326304c60a899712c6197431c863b0542186c0f29293167e164431a87811821265e308861507ea265c3ac8757071e0e2c4d581e505421af435a84f70cf626d24c9c5c707ba264a4dac6030c2214dc4cb8c0f136336cc6ec850f1bfd26a601a86110c2a0fd4338875b0eb20e3c1c58c771b0e36441eb8c13182a265c31a8d95167e26a44b149978eb61d5c60b86431825263e3ad8757131e265c62949958eb21d5c34082970d6906ce28382a5132a35040d98d6a932b26540d98d671a9a35444d7c57707ed26566c68d171b4623262bd83f68367005c0d988c907510c5606e8942806b1a4433887590eae1d3430a861107f6262401a899f062a26ac4d882a101f626bc3218c55182e2a544ca8c390c66068402b839f2655) (q (ReplayFast.packedGroup 6 0x2d3c4cb8b76817720543e487a50eae1d6c6298329034200f43ac8c510e9a18541c8838f0d2a0b540918a21036217a42a3854d0aa230f461b8c1301de079c095812d161602841a583730322021c06c8943017602fa0f3c03d0eb623fc68480350a0608d205dc75b0c220e2c1b3823b01762d3c0c88043161604ac98340bf8eb61d6462881b10aa2304c2a38c3d0bd21e940918a2105aa20543e4875718a60ca40d0803d0e9a3264095812d161602841a58373032208ec05f8b4f008631aa0d8c7590eb6314416a875718a61a543a688950dde1e940918a2110d606c43ab875b18a61d64628869504ea00f447f81e71a121af401a850301de08d64e1800a83cf1d643ad8c5105aa1d5c629869504ea0ca42d881a102be00f447f874d0c2a182c3018391071e0e2c0a380df01ba250c02d867103ae304c4d1849f03ca17ec0d7810500160a144e1880709ea1ddc3df88b302d21cc42ba89c883af185430883fb075a04120d8c7590eb6314416a875718a61a5419485b1007a0e3c1c58c99130a051c0d78c6b03ca07545a7412385aa06842aa8140807b1d5c3ad8c530eb2314402b803d1442068c2aa82db03ae27540eb87570eb6314c3ac8c5102462ecc34a88ff0362002c06f898d1a11075e3ab875b18a61d64628812317661a544e78b0b007a288416d855500ae1d341c5837d0212043405081d705921afc37588950eea1ef411a81e7152108d60d185b11369079e3ac875b18a200f451082db0aaa1d343ab8c5302462ecc34a8109139e2c2c08680a107160df40eb82c90d7e1bac44a8775115e201419188ff070a0a0c0d8800b131a03cc69b8c370b521cc437d82ff139906c63ab875b18a61d64628812317661a54037807116ee199433880350361075e3ad803d1442273c585810f187a04243ab8c530eb231440918bb30d2a23fc3088603026214ec074868d00164cf4548806f00e22ddc3329293036219c20c6c1510f3904c63ac82bf0a85048e09187590eb6314401e8a2105b615540d180570eae314c47f80e10526079c005804f026205143d287a70eea1ddc3de8795136a2a44037806900e22ddc4a18671046e126c06541318eb618541c8838f071600940f280db169e00bc4a141238eb6048c5a789cf161600f4510875918a20e2c1c28131054606340e0875f0f9904c63ad81230c2a1ec4308881707f207340e78235169e273c585875918a200f451082db0aaa068c3ab8c530e9a0e2c1be8691126e06bc09882c90d7e19ec36c86eb0d660f1c44b83ad185e1ddc33885d7091e21b43e341318eb21d6c628803d14420b6c2aa81a311fe04240988943005e08ec0a181d70fbb1ea444487dc826318541c8838f01b6275c9388131259124de3ad8123126e2d3a40bc123007a01140668816926f06344b0481782460e3c1be822b039908d609187b10eb62d3c30a861107f600940e782350d22205a0d9c1a30365205e3ac875b18a200f4510855503461d341c5837d031a26f435f82c8846b1d6c0918b4f139e2c2c3ac8c51007a288416d855503460e2c1c282a3031a06bc0a287cd0f521d7c3bc8b770fba08d40eb47b1807a012c4c8475f8eb61afc5a7875918a200f4510855503461d5c62988ff0e9a1854308875f186e1a4c6f989bd1346009401783fb128601e41da475f8eb6073447f898a83cf1d5c3ad8c530b6216a454880fd186d06363ad89cf16161d64628803d14420b6c2aa81a30eae314c47f874d070a0df408480df0282002c3d387770612205c600831d068a0dcc11d8235128601ac5bb41238eb6273c585875918a200f451082db0aaa068c3ab8c530e9a0e2c3af932716ee0c9c091810901be050409a87a7038e1ddc5cc8817069e08bc1b941238eb60e2c3af932716ee0e1415181df035e273c585803d14421d5c62987b1031a30dc2d4812303ce271a0c6c7570eb6314c5bb8327139e2c2c01e8a210346015c47f875918a203d407e800b1522260c03685b102da0eb44a187bd182608dc458818c8f9b0e2c1be82c9014204346848d010dca342a3d8c75b16ee1d5c62988ff0eb2314430a86110c160e2c1be83fb0f62304c34985c7186e0f341e5850513b614a4164475f83a609d43ad89cf16161d64628803d144215540d1874d071e0e2c1be8691054200d421289c112c21d7c08680a105921afc4de802503c91d7e3ac875b18a20b6c2aa81a30eae314c3a6814119f233d467e87a50f56005c49b87750ef606e42d48859113a1f3427186eb0ebe12d435f87f9133609624b0c75b139e2c2c01e8a210eb21d5c1c5837d12c21fb4359867b05920284086899a938300d434887590eb6314401e8a2105b615540d1875718a623fc08480df0282002c3d280710eea2a4408085b10652140c4e049dd8eb228924cdc7590eb6314430886031a1614ec4cd47ed8eb21d5c279867f0d65079e3ad838506fa071c5cc81e7061230023d8c7570eb6314c5bb8327139e2c2c3ac8c51007a288416d85550346015c47f874d0c2a18441c5837d07f6304c2e383cb079a276c0e38b99069e08bc1b98815102e1dd43bb87ed112e0814375898f0d7e19c416487b10262002a4edc7570eb6314c19389cf16161d64628803d14420b6c2aa81a30e9a02840e8810d0696275c4a1823700620dcc0a1881713b322643d349d78c2a0e441c780a501b5273e4e8875b11fe) (ReplayFast.packedGroup 6 0x3ec5d981690f7e1f0c3bb877b100e22dc0968735035e190410f81e6886f048c05d8109007a1d6c30a860b0c060e441be81971616053c0a88c01188e165c2c987130e2210dc5108125252613d46618d9f1b9a118c2178670850b048c05d81090eae1d6c62983290b621d64628874d0c16180c1c8837d0d26153427181971616054462385970b261bec25a873111661ddc14244e38eb21d6c628854d0eae314c3498123065216c40d0803d0e9a185430581690f7e1f0c3bb877b10b622dc2738735073a118c33880350876330a248c1a105b608d60a2895b02d106c60468ce282470ff405d8109007a1d6c301839106fa065c5858123188e05442e78c9f036208d4510431584be0c3211ac7590eb6314416d85550eae314c19485b1034200f43a6861507220e3c0b487bd0eea1e9443581450bf60094061831483631d6c1be8603017604241c881971616173c0a8875718a60ca42d881a1070a04940b48d370f761dfc43185830df61c0460089950619048e3ab875b18a60ca42d881a1007a1d3430a860b036208d4510812502d234dc3e180350ef622dc39a8123137d08d60d8875b06fa180c05d81090722065c585875718a61d6462886110c16043c0868c3d0142124411a8c370982165429d863d0dae1c5a11ac2db0aaa0ca42d881a10eb21d5c3a6838b06fa13643498d3702d21af414b87bd046a0b22248c0bb0eb60df430181090722065c585810d021e1d646288555036215ac3ab8c53065216c40d082f1025210dc61b86931a6e05a435e82970f7e344c3bb929d050b216c27141b18eb60df430180bb02120e440cb8b0b070a05fc0a78c01050a30dc38781b0850b1d6c1be8603017604241c881971616053c6008129086e28840bd8125050a014c208803519d50a16142875b11fe002a21bc75b06fa180c05d81090722065c58588ff0c22043c0868c3d0142130429d86d70c410b4619485b10e62233437542858eb60df430180bb02120e440cb8b0b029e30040bf875718a60ca42d8875918a21d34308838501c20c3437d858f036230dc07a80ef1766288434a82d50aaa043c3988c3d115e14ec11ac7750d7e225437541b18eae1d6c62983290b62068401e875918a21d3430a8391071e1a4c2a68731115e22cc45b87750eee1dec3d2886b10b61f0c2fd84e7136a10dc3388409185e12542488943182603744c0803f004a2d3c51082d9028904a61c2837d0c7a0c3a091c3290b621d3430586030d221fb44cf40bb8eb600f41c78385025202ec10a8b7681771d5c3ad8c530b62068405d87750f7a04a43a6875918a222bc091864111ca2ecc19487350d2226d44b68235007a23fc30a8391071e07cc02c894301b206c4005412381761dd43de8123050a1d6c01e8385071e04a410f820116ed0a163ad803d070a0e3c094821f0d462dda11ac129007a1d6c1c783850ce208d410f8b77131e018465c423582521d5c3ad803d10a504a605d8775115e1d5c3ad8c53065216c43ac8c510e9a08d432088e50e662ecc094865d0c761bec3ab875b18a6182c301838506fa0a4c1858c010b2e1f62094c75b0eae314c3ac8c51065202ec3ba88af0b621d3411a86410e6a1a4c61b88e5176604a401e88ff075a270c4b84235825202ec3ba88590eae1d6c62985b1007a1d6462886150c1608d4233839d075a30dc3499344846b1d6c3ab8c5301761dd433887bd0b62068401e838f070a26d4030821b16ed04a605d8775115e21643ab875b18a60ca42d8803d11fe1d64628874d0c2a182c6098551025230dc34987350c820ecc2338671073e139a0f3c465131e19c20d8c7570eb6314c19485b1007a1d3430a860b0c060e141be805308ca190432f87330c72165c187880c825304a40d780bb0eea20143ab875b18a60ca43ac8c51025a2ecc0ef80fb009504b634a82d5050904a605d87750f7a1d5c3ad8c530b62068401e875918a218541c8838f01ba250c0948c37025a1a545d989b500b22ddc0de81b101f626420d8c03d0eb618541c7839101ba250c3ab8c530b62068405d87750f7a26d402d8671025230dc3089316825b1d6c05d8775025230dc45787bd0eae314c19485b10e9a1cc439a86410df61d6c30a838f072200f406e89430eae314c19485b10342182c30189b502d2016c33884670a0613d42ca8ddf0af6311a094c75b0c2a0e3c1c8803d01ba250c45788590f7a1d5c62983290b6206843ac8c510e9a182c349854d0e6a19044da84e700b60e74233867082471d6c3ab8c5301830ca42d880bd834205b205dc75b03421d6462887a5017628842aa82db028102ee3ad80bb176622543ac8c510eae0e2c1be80bd024a03ec6848c37052e153406082d101420b2433d86b281830e2c0928d0906fa1d643ad8c510e9a1bac35f82c90142266c05fc67f252502f601e875b0c2a0e441c780bd1286051c06e40bd8eb21d6c62880bf187a151c43587c90eae314c2d881a1007a1d34091836505a2028409481471616174c2fd8191018202f46354123912a1d6c05d8bb30eb2314405f8c3d0a8e048c40a875718a60ca40d0874d070a0df41b981250dd61b1c050812916160d14600825f0611048e3ad823b046e2d3c5bb8147132d02fe3ad80bb176620543ab8c530652068401e875918a21d3430a8391071e04ac0968b0b01420b441a58373028e03744a1823b046e))))) (q (q (q (ReplayFast.packedGroup 6 0x140c1d940f597b21b7c24840bb81ea265401a875712021d641c886150c16180c1be80bb09ee140c23384630ca6059c0c6867b040a049c58742058eae240495086c682cf1d5c1c8860b0c060e141be805308220c240cc8177180e1c6c2c18a94817703d43ac8757071e0e1405d86bc824f167400540f5806a1a443ab875918aa240401e83910c060df402b807300f201ec4a38a95047e12840b3844b0016038c07080df032e2c3c363867b01ea30e435b854d01da289c16d899d004a1df207ac0df01c2038c36386bf007a128411f87570eb231543a680f501de2ed451382d50642155409386ea831b1ad44b886b282cf1d5c01a8079128e01ec54a807300ae059c3ac87570c2a182c10882a108c2140c35e4167807a128411f81a50eae1d6462a89010722182c301838f07160df400580e301be164c0cb8c4d161e16940a881671a4e1ef431a88b1138a2d42096c035025a015c3ab818d000a01444e8807100da08145be92c3064e08e428ac1ff1aa90c9e3ab8b0f152a182c301838506fa08e46f48d27135a10dc31c814f132a13dc18685950a8d08e63ab8a950eb2315401a803d0c2a182c301838f07160e141be86350c662d4460b81e507d2010c230810101fe10dc31c84f7052e0c342ca85750a8d0816348803d0eb21d341c7838b0eee2a4c529891304720c9c32281a50942145445788b50eea1de43c988830fe2032c4a88205004a18d40d781e514911dde01a8691007a1d643a686150c1606842d8832902da1f1c3df86410c8a1ddc2308b7b10b60e74281934516d906361cb8691025a015c3ab874d0c16180c1c8838506fa002c4c680e301c2037c03e81970f9a1f245be8a53065206842d8816d0f861dec45b87310df60c342ca818c8f930df43018391032e04b402b803d0eae1f243228a95161e1b1c33d87d88d8f1d5c3ac8c550c22180c1c5837d0a760b2462080a10d8e045c68547d98fe61d5c1be86030722065c01e8645161e1d6436d86d9054a141c3f287d903fe35423f2c1ff1a811f663ec8d328f930df43018391032e1d643ab89751a5635dc6ec867b0db61b6415285070f922a5458787d982a2053c94e47c9864e1f223e6c7590eae26b421b89710c361ad23e4c6910e9a25d462f867b0fe61f1c3ac8a93007a0e3c1c58de90c6a18cc5248a79008207923e3c5b1136a1e7439a47bb8a5604da091c75b0eae048c33847b1807a1d5c322805915291e9e1cb83e9076112463ab8999092231023cec8b70eff21cc3e147118cf61882248c1111a1504b61c2837d025a124418744c58d9a2052248c3970c2a182c33e80350c4218f431c8464881b10345478a7502aa2902206c49115ba05445fd4235872e1882096c60b081a0e5c3ac87570c0604b426285950cfe08d435944c5825a182c20683970eb21d5c301867d0e2e18f43598593046b1314005412d846a265409642358eae19f438c412d8c160e141c881770c2a0e3c1be87110aea2fec09680d9005a24c456e8151199a022c1158234825b103409683970eb21d5c30a860b08fa1074211861b0c760f2c359875f875a119a387c39701ce19fc93445758aea0c0438747118eae2a545478a750e0215d4387c2fb1b05103620680530259030e3ab80c28baf1d5c30586030b2e164c31c86890e2d160e24885759a7a0bf4689454797f62b740a88d1d1a4615dc69e418d8eae2df455a8b75031a2d8210fc053072e18543058391071e1194338821f131e037404f8dc719720f2c21783e91b2910de3ad87570cbd10363058385072205dc3ad87570c2a0e3c1be80d9086e015410f8411081a104c11585470cbe37ea2a3c60b070a0e440bb803d0eae151c54a864514a5151e1c8802d0c2a0e3c06c803d0eae151c3228947173a30cc02c808f192d151e55a8b7502a234ca10fc75b0eae19c4332898f043d14563ab8a950e9a182c30187350e5e168c37d8597151d138e01e8759180a18d4597449182a6053c5824437872e1d6c3ab86150c220e3c1c2837d00aa086c10a863b253e1974206822b079607340ef83fa846b08d452e4285860207ba11ac757173a2e5c3f28b82843f0e3c1c28cb90436087c4898061124d087e02d805d14a504b63ac87570c2a182c1c78385006a119423185030d7a26b405dc2a1042900f63ad860b07220e1401e80bb02ee2a42092c3e9008d030e31c871a817700f43ab875b18a61d64628861507220e3c1c5838506fa02ec084812501ba4ccc4a18a21018619c402d8c6b005e2d3c01a8cc30d2a2ecc4cb81238cca263c65c40c38eb21d6c628838f06fa0e141c580bb021204949998a2105b6155430a8391007a03744a181230eae314c19485b101861a4c61b843713da304c018812c8187030c30a803d02461d6c1c7837d070a0e2c05d8109024a4ccc510839101ba250c0af8c8f198600c4017805918262d3c5bb89ed132e041a061c615007a048c305846308ca19043ac875b18a20e3c1be8385071602ec08481252666288416d8555072203744a1875718a60ca42d881a10e9a184430186910fda1cd4457877510d6225437586bf0a7630f428985151966320406185fa824b1d6c0128285186e0494510875718a616c419484370eb231442aa849083cf34742198c9e825b068411a4125886e048c3ab875b18a60ca42d881a1007a1d64628874d0c2a182c1c78385024a) (q (ReplayFast.packedGroup 6 0x941328166831b04ac3ab875918aa00f41c88615071e0e2c06d81e50471059e3ab875918aa0b6c62e803d0e9a32140a2823d0f5621cc445866e806706c41db87570eb2315401e8c17093a18cc2a8803307c220c444487a918ba059c51382db0289059e3ab8167176a00f43ac8c55182e18cc0198c5d190a12742a881b1076e0f84417889910da1d341c8860306fa051c07d80f70336340461c8a95161e06242d585fa82cf00cc01e87570eb2315460b8633190a04ac62e80351be6355424e855103620edc1f0883111121ea44198873103624043a683910c2a180c1c7837d05aa1a5c13f81451872289c07781470016066c680818d161e061c06c8373047e251a019c757182e04ac1c88615071e0e2c01280db128e00cc0f28b5082571d5c3ac8c55120200f41c886150c16180c1c781d901b6251c16c85ef01be002c0958c170c66337c05c8cb70d6e01440b38dd4825718541c881d903621844301837d07f604ac1e381990e161d5c48085ef01be002c16c8615071e0e440ec80db128e00d43ac8c55007a2c3c09d82c70ef202e40458b9d038e2d440e181c10c6a03ec65b8073076904ae0d8870b0bde1d5c30a838f0722076406d8947006a1d6462a890118660f3c0958535161e02343bccceb19be1b94676470b8eae17bc06f82d90c2a0e3c1c881d901b6251c0d8860306fa289c018802f182e2d4438583c70b06071c3bbc19902691c2e06f83910c060df40cc81368bdf0b643ab8615071e0e440ec80db128e06940d883b70c22180c1c5837d029a066c5138b0f006200bc60b8b510a320f1c6198583011a332408681c717b114663ab875918aa155416d80351882043c2e98d0902821e8c45e88610a321b9468042d983b206c43ab875918aa0e44308838b0bde0534513855505b60b62333c50509ba30e22f7c035191e1d5c3ac8c55190a1b94648853512c90b6601e87570c2a0e3c1c881d901b6251c250823f0eb2315409e877d05b218cc31a899d182e17bc5a842d9990a07660d787570eb2315401e80250cce08f43858041007e2d44513863505b207640d185550fba0512385c7570eb2315401e870b0c6a077c5a8477580b630b20ecc2d903b11c2e66f87570722180c1be81df008a16760a3819b1a0216745874667806a1d5c3ac8c55007a305c3198df30cce077c02446678eae305c48083910c2a0e3c06c86b70e16199a35bc1b10eae240435b83cc8e170ecc1d8806d00f225c40e24667807a1d5c3ac8c550c6600d4308860b1b2214143338c388d6f06c401e87570eb2315460b86331202038c295800b031a3402333c03d0eae1d6462a863312020e7c26e8c2d1baa01b497042058d0a49f20d8c615040a18441fc81b10eae18541c78391040a036c4a3875918aa00f460b863319be321405c8cb683631d5c1c8860306fa06c40cc8b0e836306c430a838f0722081406d87570c22199c2f885c787ea171c60b46678eae18541c78391040a036c4a38603090a30cc0468ce68be3112c28bc05100fd0f8e2aa84a1047e0694319803101960f8c3cd881f106906c63ab89010a2e17c458781b1001517c61c8802c8a2f145c01e87570eb2315460b863301be199a0d8c7570c2a0e3c1c8820501b6251c01e875b0c0601440378071090a2df43328c2d1866191c0d845178c2a081430883f8840b1d5c3ac8c55007a009410286330c6a305c5a8823d00860104513894705b61554250877d0eae00f43ac8c55040a18d45a881df0a2d17be02b803d09421d5c3ac8c55144e155416d81a30e9a05143d58873111619b42f78a950f62016c5be8c2d037a0eb42f8451780ae00f43ab875918aa08143198c170c6a2d4402089470086185430883f3006a0e4430583850a2e17c44b6896e8be317bc083451780ae1d5c1c8860b070a0eb4616805b08e305dc54a4265804a1d5c3ac8c55007a0e4430a838f0be217b42508499128e30b406c8041007e01e403b805716a2289c5be8a9505b20c940d94205840a08f401e87570e9a0e4430a86110c060e3c1f982650cde12842498499128e30cc61680d908961212132c0250eae221c4448265144e051c33342658f52226c62e8dad0eae1d6462a874d0c22180c16d85550dda050c35f85170212099211ec03d0eae08f411f8b510082251a102c7570cce08143ab875918aa1d3416d8c170aa2009433381090346050c01e849d0f5a207c41a83e110ea18543018cdf0d6e17ec238848b18651ade01e8757182e1274012875918aa154408481a305b6050c3d6881f106a0f8c09e8901072218541c780df008e002c06c806d00a230b42158dc28ccf1d5c301837d0722066c5878cdf1a0216760bd8d268b071d5c6198b9d011e339a2a3c88b092321cc3cc4327847e128406342658a7e310211cc947110a2d420c6c75713a2013c587870b1a4d059e6e185931a4e04b62bc8c4c824f010c51340bb9baa34042888c40806b1d5c34880bb006a059c09392c3004a04b45be84250eb2315401e874d0c2a18441f98c170c6615446aa8dad18ba364400b818d09b213dc1d58dd51042228442684bb0a1e14444de8d01040b051c513418d935a07fc6f44167817604b43ab803d0eb21d34308860b0c060e743f68503187226b4359867d0cf6165429b8c4d188212dc4d88c5b1baa199c1324127817604b43ab89010c2a18441fc8c170b8e) (ReplayFast.packedGroup 6 0xb9499340dd835a037206bc1ad01ad03560d680d481b706b406d43b1872a0ec206cc1ad01b105de0d48176883f0e6420f419b834e066a0cbc1a7032d19de3ad86768ceb1d6c33a46738eb619ca269c39b09a513461cd84d0899f0e6c26743af872a0eba1e6c39707990f2e1cb83ca89ab0e6c26a44d78736135a20dc3990835108e1cc8422883b0e6420e4421873210823d1c63b253d1d0e3ab87428df31d6437c46f78eb21bda37ac7590de91bce3ac86f28f37039c9354199834e06623a0c7570e811cfe3ab873e8e7b1d5c39e473b8eae1cea21ec33908791e6612e877903dd1e3e1b985fb154220723c6c373103e20723bdc25d03e21de63f187fe891b013c0668080890f123430084868eef0a9412e47759b6e18946f847698c4637c2385c76900051b9e6f886c78c46381a061c7570185026605c80988d6f219c3c746a58a0e0a9436f466f90fe229a333c6671296348a333c57b0aee3472319c759007a312c31a8b4c8bdf182c30185968b8f1d6c3ab803d188a1bfc5fa459d9a4e370c2c1c57d080d15ce15e813a8aa31c2445284be8a9b1fac3848811115513963818701006512762728c48872305445ae402d871e021c1be822b07fa182c3018385061e165c24c802d093a2fba016c3fd0c16180c2cb8391010e00b424e8ad5012a2e0228cccbf040237ea270cb5d0dfe2dca262ccc70866380224ecd330afa382a24ccd330602382a238c92b126a025448d43e183be32321efcc21183a19145b243cf957224ca1ddc17b003e026c001928b0f190ed60d082d702890b66018823700b21df216ac6a50c4109fe25585b50c3109963aa866e847b12cc06c4239846619b210fc6b10b7a1cfa0ecc75705d21ab437a41d786521cca0e4c5fd0c0211920d8c5590bc2129430c418d8bf6209c0c8412d86461d44117864903921314096416d8cb60ed20b3c1a500b616bc0b6414d83420c9402c816c825b1d442d486990e6904ae00192bf02ad048e33f839b01c613dc26a40bb85b615542fd8847028100d6028841c806700d4019804f0eae24041c8860b0c060e141be800b01c2037c0718309032e301c58785750d8e1a0c38b87190c7a164a01ac60b0c2a00d405d846708c618ec01980530eae24041c88603070a0df400580e101be038c1848197180e2c3c2ba86c701871a0c38b40bb8eae0e44305838f070a30b405d821b16fa048c030847081771d5c61680bb0eb60e3c1c28665042a197431d81df006a1d5c3ac8c55007a2d4431a812a817700d43ab875918aa00f43ad83910c2a18441c7838501ba251c05d8c2d0186086c1fd865d182e18ec319812b9b8636442178cb681871d5c6168b7d00ba048a05dc615006a00cc3ab89010c22182c23180bb08fa0fec1e540bb8eae185401a86110b8d00d601980870eae1d6462a803d0c2a1844061812b1872153401a86330c6a305c5a883f90082010c012823d128e289c0d284a10fbe032201ac03501861d5c4808dad0176002a095c0c3025604b401a87571202002a096cdad0eae02ee06f80e3102602ea095c0c30066021c3ab875918aa00f430a86110c6618d460b8b5107f20eb40208025047a010c6168947144e126407ac1a501e900d60618033010e1d5c3ac8c55007a0e4430a86110c160e140278177152a068401a86330c6a305c5a883f90082009411e8043128e289c25080f585b615544b480c8806b1d5c3058033009e0e141c88177000a0e3c0b38cb701ea13d40828293006a355207ac03300a6370c69387570c16180c6ea85930259030e1ce80330eae1d6462a8901007a1d341c8860b0c060e141db80c3182e1274319855107be3174417883111322224436885d01ea49c40058cb700a6349c0bb8dc3152a058c2fd8573189a164c25a84f509c230e207ac0e1018600f43ab875918aa305c3198166818700cc3ab875918aa240401e83910c160e3c1c2837d07d206c431a8b5101ea04ac938800b00a605dc1848c070aea030c10d821e8187175c061412b800a0e2c3ab83910c22180c1c2837d01be065c0a68b0f144e067c0c68cf319f20c2409540f581c20fa43ab803301ea24041c8860b070a49c40bb875b0eae0e3c1c583850526142c0e281d7057a086c32e861b04dd06c601983e901ea1d5c48083910c2a182c1c7838502ce0384149927101ba32dc4a38177152a075c3ba418d8eae2c3c01983b7021a14645ec83c7038e02d20b3cd750eae0e141be83091a4e04ae17d8c0681eb00cc3ab875918aa240401e838f07160e140f28b510c6a35540ec80e124e232dc01ac21503fa2df2019c7570eb2315401e838f071606c40958033006a337c3198635182e2d441f481e4806b00cc0d880350eae1d6462a80f5040a1de2093c92d075103d60198cd3006a33ac3ab86110c16199c66d4033806604ac0d887570eb2315401e83910c060e3c1c5837d024e18d45a881e50082010c4a38a2702ce066c587808b011a2e7461981c7078e03d20b3c12b071e0e2c0f281b10eae01044a3804312020e44301837d01be002c3bb81c70b060f1c1dd412780661d5c1c886110716059c513818d024e05320b3c7570eb231542aa8166824f04ac0ec80351be61d5c3ac8c55071e0e2c09882bd1bea073c37381e502ce049a0ecc0351be635543ab838b070a0a8c6ba827d176906363ab83910c060df42ce4167831a))) (q (ReplayFast.packedGroup 6 0x1a847c1820103de1fde17d90e28d4337b46f890e31442218417d87f903de1f7c350840308d24b241e585230a360f9430c84ed126d1a860f981c504ea109432482cb09b21a823dec0e9051a4b7a39cc689073613cc1d983e707ca1ef44e086b3099e1ce44ea44df83ba0acc0e743db8bca06621ecc011085a097440087ef107e1db449a83ab0806101400c83d907b6137c2e587f695431c2c3da8158953f0bb43de4a9b832e02d254cc33304820e4a54accb319620e4a52ecd231a3e0e4a522c56b08091b9626e86a08d3b1b9434e49a394ba09444d183b0936b14dc09b4951948a208c41d840308d226d4964428d8d160a344a84a938386070413a81f304b21de40f64a91849a19e2540c3d51cd529d625383ca825f178c097853a94cb2a8c3a44a5d958a094412681c094a325ec524c7e910022182522c3a507a20f344dac507136928a61008064944f12ec512c3d10a0e0f32205c623081648c2510c8410ee620f450dd29110c128662518488932f265c42047778eee074250bc2fb0ef5285634484d5140215ac1f28887080d21a64348a138c464502508c3ab09b21352507c01100361d92506c6232241282e21683aa9413006c503c765135a20ec4e14a0584ba280e948870a94031a2426a84d30a362702434c86913ff189c4fec62323e521ae17d90be90d307fc435862313fa471c216801710d127f631180e31bda37c427a868909a6135428d89c113f70f941e584a3075d27e617d825c93ef0aac12e49f581d209c2435c86b13e7188c91849ef8c4647924f6c7d113cb49bc0f749e183de277e3bc825a93b70fa41e649d780fe090419c821693ab148c30c49d18ad6135426c89cf92fa0eaa4e6c0e309e213524e4c68901c613d43d684d5075e146c1f289c0938f1fa43f7883f138b0e9c4e1c889080527062c3858b0c3126fe27982ca937b1a2426b49b589762144426883b24fe100c44483a493634bd425f49ad92fa0e9a4d1c4ad0cf1267e203899da5e612f24cdd29104b921be2bc886e8d6f1adc3f44999869212ea41ac1ed106a1fa24cbc77303d91c6e1f283ca8e331c6c30d87189327003c453499195d604824c7d2a3097d262e3e58372930b11a40bc80b4930715ac20347f788e61fdc3ee4981a55a07b24bed27f00051eae19b87aa92f7215441f89758af2101425e896f884a1364165496d854220b2205c623081525a61ee8e64837f077c0df440b8816189c8f9495b8fd207b2205c86b1bda37c44ad918712d2438c2bc881d10a220ec20284331f060a4c18381db03850c1e1498d4b060e102c0e249698d1637b46f885070a2641e407282bd10e604e499c81cf04de0c14173930a92b7256c44c90e292cb00643b649618eda200412c495b8a0e1b3c9648469105e438a4a8c30504e1213e16f82c885370a6c427494b8ad2040a4a3c29d0389250e0ed81cc926f116c1654935885a25ea499c0b900c924c60ff892a925b391c00890209257075400781b691630a940e8486b8c4e188c8f9914103fe438c45e886b002e003c8e383e91db121ae2bc88b110d623fe40e88e5880e23362838469259122f62bc83cb079a11a4283886f880e4bcc40e486990de11a41e583d1074e208c414926f0fae21a245ac42d116715e497a881c903f1d94001926f252e07bc0dd82f1103d22c6428884d24de4a5c43448af8faa229e00d876c91470cec3a148a1854a22160e881cf0442074c442489ba4de08840f648998af2207417d8851253a49bc44bc2a5112707c4446c22103a122261e8888788d20f2a442d2b103d9220e00c80b9001a1d943c3806490ff09f443cc259253206ea43ac2bd03a121ce34580e5057a09ca437c1ff085a005c435840290db0bec3cc486b906e210494b877310d306dc433c1ed10cb074c4be4863872a27c2430c2fb10bb096c0f7885b84ea07cc0e24859872e27c2429c32d0435212e26e84ba83f319a40fc864a908f051c080484590e2230a3f8c2250fe21d72421c2010866193241ac855097520ce25d92ab075520c62198402905f15e417d8407104f0974410c7ff1081207e13a8270903b15e425f481b907e101a40cc66d102f23443ee48158b6a1652409c34d269105960d0816485b3127c16c42d18ea20b4205dc1a301751f1e0d087c690230c844c2480d87362e1a403c1a125b120160d092ea876b153c1da42398eaa08e20b6c39502d9075e3a881d690071d4c47246ef8ea61bba376c7530dd905ae0d0816a82d306840b447478e9e1d1a3a4c74f0e911d163a787448dd71d4c375472f8ea21cba065c1a50195031e0d280c6828b068c0a24141834605020a1c1a302851cc63a887308e6b1d4439a472d8ea21cb2399c7510e6519b63aa866c8f8b207c3e247cb90e61f2a3b8c8110ee11ffe40888028f7320443dc47b790ce1eda3c4c8670f111fde444884a8fe7222442247f191121fda3f5c8b110c91f9645888428f6b21fc3da47e3912621e23c3c8930f0d1e0e45187828fbf228444645fb90ea17ea3eec86f0bf51f6643685fa8f9b21ac2fd47c990d217ea1b9c81b06e51d7640c837280071d7400147718ee2000a3b0c76100051f0e1ca9270819306940644191833e064210fc757043d1ef63ac8f26847b06b411e4035873200d2193c1a5064d1ec63aa89508f5b0e6c4c943c9872a0f22111c1a904451eae3ab8b3c8f53) (q (ReplayFast.packedGroup 6 0x4a4412c4b379b9e101259ac0bf1bf52cce21280828a2b02fc28a8de89663088405a4b2f8fc6192a596c03d0c8600ca593cd4502412c5e58b8774964b085c0424b23803e4ada35bc6b7013504465698ac3022225aa590c6fd15b92c7e028844b083d2c76323864517d52c6e70382051bb9150e3ac8542962f081437349dd884a1e9c4b349ab8d7e1d1a4cbc6830a751a8e35181ff0402328a4b3cdd1085a368a3d4c507097d1b1e0de8216852b0a541854699802e0eaa31ad2b90805131e1c5837d16360b22146c1df038102fe05f8df08473005c4b340c3904649bc0f540bf8d8e131c3058603017e18d44cb89dd01860a346e88dcd0472138c2c886978736175e34286208473131c11c87590bae36fc34289aa8baf030c2638dd105fa08e4110875b0eb21d5c2eb86df0a0e197c0f981eb0fd21f9c42a92910976096c34c86971805175e0e38238851b1b1c31a8997047208842eb8b1d051a277406180bf0eb61d643ab86db0dbe1a14283865f0cba1094705825309c61ea458b89b11bbd2c5e6ee87590eae15dc58b8bf70d2a2fe258bc7590eae2eb45d78b1717612c764cb82530d8e18d44ee80c30ae9175e4cb89dd098e175a4eec253070a0df418449ab838e1b6a4cbc6c7026235e231ac6c7098e08e43ac838506fa186c31c86db038e04c41858e0b0bae138a05fc4c704721d643ab838506fa19ec4ee86d90d6602fc31c81c702620c2c21b84e31c1510de30586030982164205fc7590eae19ec35984d913ba131c11c82210eb6182c30180bf0cba109409881c70c6a15ac2c880c305e210dc4d58d6f2572101221bc4c7086e36fa31ac7590eae19ec35984d9070a0df438a830b09c6379c4d58d82886f18e411c82210eb61d5c33e84370cba1c540f984250ad6265c2024633802e4a1a272c5c70c522c72271c63509c6139431946358eb61d643ab8b1f09ca1bf45ff8c030c6a2cb258fc7570b8e2c7431a8b4b0dfe2ca258ec7590eae312437f8bf69637184430180e901ca14ea58cc38506fa0c3a58ac38506fa0c2406144c7898e1dd23b4d2bd03e1131e263863b0732188434186e6898f18ec11c8399071e0df4115805308fa18849648423098e1da22a6c54d03e12c4e33787e68ed3182c30180530ed1279631d83990c41263e17887168bf3263c41242398bf218ec11c8957846a1dd249fc8550fde13741d4893d944a12e249dc6291be100b60168ce691831b343e6481b90361fa22fcc775072e08e431086391c1637c436388c11b9608e43ba85f90eb21b6428382a5040a37742bb83f71af123060e882bf0dcd22062bb84be8fb71b5c58a47a393ca21423b4c595084508e63ba87570eb6186c32e82391b961e8c6cd8451197e005445887db1af210943b48e07040a1a0c33d8ddd1c16380c26e83ab105220943ff92a304ba139425e47db8eae1d6c30d865d0472372c2288cbf0f46366c00a84250d0e1a043468e071c06377426e83ab104a4a8c0e882bd0f7a341a11cc8b107fa1dd4320875b0eb2182c30186e70d7e081434186870cf6377470585911af2380c2bb8b190fb624ec1a882390dfe2c5c94e8c430ba2128446092da84730d4435f875b0eae2f4462286d7094230ec11c85d112ae220249dc7590066312c34a8693254a09623edc7750dce08146ee86831c1615dc30583fd0c0616443ad87570c36197c32e8615127624fc3ed80a092771dd43ab875b0c36197432f83fd0dce08146ee86831c1615dc49e86871af219ec701860b0c06164421287590dfe2c5c12e893b10024b0441f8b1308d2100249ec60b040a180c34185910eae185449e8bd10fb71f6c03c86d713b6118a58cc7590eae2e5c5c98b95162f1bfc9544b158c22180c1c5837d05921a3429d4b138eea1d6c3ab861b0cbe19741e592c903a2073458980410fb52c4e301837d016604cc0cb49b18aee26c2460c23911a22302588c1df03992c3e31d805108a2107a585c2fd0f312bde31d841e95d30b8c37b4ae581b2035c127804a95c705dc19a810295c316cc2cb4ac98672086a53fcaf5029e29fa562c22b0486073a55fc35f03312a9e05a80af1547091406e4a21844222c250ac3fb0c0214ea4ffc2dd0591275639887f78d9a253a3dec51309751ce621683ab080a13642b584d48d430a940e7440ba57a07ba1ecc1cf060f0884146c2a50ef50a1e31186a1238e10b46f68df1081621a44ff8287051a461c1ec822103e2271c00a80111f063b6418381df154d0a364ff842d051a491c39c87e7138e4a44008825b1db209d4416473983de07cc96143d9839a07440ee8738851b27fc313842d051a1fa43f3883f2522100c4fb8469055a41e2146cdef1bd607c411081cd03a2077c15283d91db10a1e6f68df10d120bc43fb918701d20a344fa827326720a1c39c89d5154e0e4a3cdc015140d1a86434840b07361a243108ded1be2288455187e90fce20fc94889ff0d42438c3de879b20f227dc8c380e909ea28523cdc39b01ce14ac156879b00160f340558bda8f7b37b46f8868905e20bec8c380e913ea0a1c13987bd0e722a9e12081c0954721a46f68df108161a240f681f103e60bc40e081c505ca438c17d918701d21ce41394a2184421a824eac1cd0e73076c3de46a19bda37c420588690d7e27fc0e681d103ba076c1528739248e1ef48c386a10fce4a444fc90e28d43) (ReplayFast.packedGroup 6 0x14563ad8757098e145458e8be68a2b1d6c3ab8a7f0c8a2bcc0a78a7c898f2d64526814f155901ee3ba820500f5062e1c280050eea0e5c308860306fa0bc4184868b0c421c4c0c58131030e14ea262cdcb09ea2a5a168cb451499062e1c78385017e086c59a86150c16119421b87751b961d6496489bd0db211a40c4857903ce327c10092848313372c59a82871bc503be14a8cc7017e372c262860b0c06165c69e861508ca2cd41c7838506fa086c1878437040202840aa8b58814328ac5578153155100b60278dcb166a1dd401680a100f300b43ba86150c06122496481090eae1844305838506fa12d42c9853b0e3204c4184402d8c2a180c01640778c16180c03b807901de164c0c3c4b51b962cd4050877481df372c59a87750c160e140bb807100de10dc699857901430a1c58d407980f201da03dc6c11a7101e63ba83970eae182c30180790e324b842c940798eea0e5c005838506fa3c6203bc2951b96182c30183851a7a05dc2cb807700de01ec03680e3131a03cc6f38e0d059615e44b38da309ba306203bc60b0c06165c1c28177052a34f42208b350eae01dc03c80a100da013c0388cf102f62acc3238af481430a546e5875701c603c4070898d1bce07146c18e0d0af2359c13e8bae80f301dc30586030b2e0e140bb82951a7a110459a8dcb0c86191403c806d01c626340798de71c1a15e43498b6a80f3013c0388cf102f62ab203bc60b0c06165c1c28177052a34f42208b350eb61d5c03b804f00e233c40bd8b0915e619245584077852a372c3ad875700ee3114036857901c6379a03bc2951b961d6c03680e301e226346f38e0d0af21a545d5406da5a61dd2019c1090c060df4019819700d900ce30a860b017e2cd428a846108ca015c01e80330c8a0a543ba8397071e0e2c1c2837d26660fa45e080ef01f203ec03b83290b6202f43bf88b70e621a549908b5480ef4c84529406d817e18543058b350a2a119402b803d0066191414a874d05a201dc036897f12be269c0cf83290b6205ac03c87c10efe4b544838797116e08fc25083270e62061c0c483730dd21f32036c07705a202fc30a860b166a1454232805708c200f40198645052a1d340d182db0aaa01b405081870312062c26383290b6205ac3bf92d506e619ac3e644c794a601e4489418b8312007c6e585550346185430580bf166a1454230839d08ca015c5968033007a1d3411f84a107c60234201884103161f743cb80cb00561dc20c5c5b10b5229e41d68a8481430e7402b8ab5148201e419485b1123e05ac1f1877f15da22dc1d687310d262bea036c07705a202fc30a860b166a14542328057007a00cc322806d156a290403c83290b62247c0b583270f2e1f02036c55505b6068c30a860b017e2cd428a846500ae00f401981090e9a043408780a100da01cc03c84c7047e128419387950f2e25e40c586ef0c461baa0c5c72b0e521d740c587dc898f155416d86150c1602fc59a851508ca015c01e80330eea0e5c49c8913065216c4005816b098e1efc35f89790c521bb2036c6150c1602fc59a851508ca015c01e80330c8a0a543ba839714a60ca42d8816b0f821dfc3cb88b7064e1cc449386930d2a01b45b6897116a901de30a860b017e2cd428a8461073a119402b803d0066191408487750eb21d5c038807b00ee2ad44d38927021a043c1f180a116de2d8c3ed83c7075a1acc5b480af16da02343498cea85a3185430580bf166a14542328057007a00cc3228775072e1d341688071087a01dc55a89a7124e002c0cf817b02fa0b6c11f832701e212445aa832306e50b4658b80330c16180c2c9866705a21a4c6ee8dcb0c2a182c05f8b350a2a11843ba88bd0af20eb461a46679b9604243ba86110c061afc29d92c908d23774289886e85a3182c301859300660a546e5926d151e287416d855505a1167611087768a2b2cb433844378eb61d5c1ef8b6516e6190c5b843df83e61d6c3ab926707bd0a5621b8667052a188c6e584370afa1dd41028d38886f1bec30586030b2e10da272c40708d21ea49644437886e0a5437d838506fa0c3c2724437852a1d6401e862918950a5637d87750a2a11a496485070b3a1fb45bb84250596136421b84f51baa2d9c25c885124de15fc14a4b778b3a372c20288410ee620f4337859d0df6182c3018d270b2e0c0414a47ed8b3a02fc6f48dcb0df618543058603070a0df42308d91085a349c187859706022f922cecdcb0afa349a28ac59d1b961bec3058603107a210433787730fda16446ea857716ce0a5605f8de90df60e141be870703de1c8c28a86451be60a542e347ed90821dcc41b87df017e37a43ba87590eae08146fa8b7b0fda2ddc6f9872300661b046184b7b817e37a46e5875b0eb21d5c30a860b08c2364421686710d8230a461286ff0c8a07ba5bbc775040a37d405f8de90eb21d5c3f68df30e4600cc36086c9187e1a6c1e384d917812dd618081f096cf0c046934b57801e22125a8c4f505952d3e5fc814f15192d3617e877a969707fc40f4b498a56135a3b5c0e30ed52d1e2be83012575259e05f89671c012d160a88aac87bf1d6c3ab83de952f0e3c1c5838506fa2d142198a97085a2d1605f8d95085e32e2016c489005a372a5a1c2bd02692d062bc84bc967f20ec2034b3d802e0e9a3ecc9790fb12cee26e83a89673)))) (q (q (ReplayFast.packedGroup 6 0x247e210847508f608142dc85949227083c1048076920f081c106807691e712ec95583a8919f11e42408129014a0f9c1e648cd86fa4b2210fc337043d203e0278229101e02b21d9c05308fa107a094c397078e04a41d885bb07651fb63518a750ced1f761e592c90ab20fea3edc247098a1a8c1e547a98c7a4c8a0b6c16d0d791e5616181d08eef144425d47758bba122a3b3c2c503a119ce25386728eb70fec1e647598b6e1d023abc1bf05ba00ca3a6c0e302011cae2b2856107651ca638c871f0cfa1d0a094c1290bc20ecc2ab80a48e270b2c21083b10abe17742d984a501491bb61e592c90263176c09846e9885e0e9a373c5e3157d1b4e2bb899e8d87230439846a58f722102351c4b10ced1a4e0ef86668ce345941ea91568cd716ec05242e7853a0b9a333c1c10666070a324c5350271191e36d86e10ab61be2317c3d5074d186619d80768c2b163c4de41318ab204c2308cae90da61882305c83b0805180e22383e7014917d616f85ee82670d7409985e30335121e1ae85e5090e12240cd84a502660f322f7c249065a01da2bac1ad035615d22e3c1a703562d0a2bac1df0089150e0d481ab01c24b1228cc1a9035603840804515835a06ac02244e38d1a134a264c65f0cc20cdc2e0873e898b129c1238676893b12c433944998bc60652220c58f084110de3458270886310b42014127802e049a214c0530c7a1082171c2e30df10f862ad86f687bf155c260853a872713dc29d438f86660cb41bf8375059227d429d438b8bd617cc2fa86ff068e27521c2c2ed0df105ae2d886cd25aa1ccc180816a86fb02cc2f1813306ba065a1b3c44915ed0c4e19d865b0e810c462ac856702710b9e0b780fe852b14d4964427f8b1e1a24210800509a9099e22e83b084c716d42dd84d4840b020c03f824b01b5079e303817109e206c6082810105ce4c1a0d1c01f256a2bac04d88cd024100b60168a98831300b44e44187805a280209fc02d138104c6016827e825300b40d840ef805a2f6a05fc02d0ecd0296016861880ef00b41c9403d86220dd4189402d805a00f431e8077162a1b9a03cc1ff16ad00f61c2837d007a1b9c343830b0cf6382c05f875b0eb21d5c6fd8e031af21c8c17e807881472d3c581407b82a229ca01ec0bf1bf6382c01e807b0e462654701407b805a0e643108499025201ea01ec02d07321884705838506fa0c2c01e80bf0eb61d643ab838f1af20bf405187231c061ad40528bfd16be085c0de8b2b0c5e37c2052c02d1c16028c3918e031af20bf41c2837d061600f432180a516c22d6437e840f16b902963ac87570d6a00b470582fd017e0e3c1c28217037a37c4271840f0c522fa2051ce0b1af20bf41c2837d061601ee3ad87590eae01e65ff893b180500f601680bf0eb61d5c30a861103e6255c6af8d7905fa14640e0803d17fe2c742258d9b051a0f846f883fb07ba2f8a01ec02d0eb61914324803d17ce1bf420785c680ef04c4373406b802e23cc1d4403383be073a016c033005a2cd40358dca805b00b43ba8683119e341a036c20103d901ae1438e06805b1d643ab8109005a01ec05280a3187e01ac03b806c80d700b405187590eae1104586838f070a02fc59a80790eb6313c3238b7904360df4027806b04562514673808b1735028e6e58b3500f210b4212877501461e9c6cd40a3821200b403c8b350c220e2c98380a3191a068c3ac802d0eb601e459a86431b9610c42148b2d052a1d3409f8441160e17641a9887111861d22052c079084a00b459a82951b961d643ab860b0c06259c16584f51a7a165c6f385790939028e3ad87590eae029203dc079084a0a5403d85130146259c5a88de6814b287c3218a2281472cd403d82871b9501ee28382950eea028c284807b040a061c707407b9bce01ec6f140a3852a141c077877525922cd403c8b2d0ba2372c2188433085200b43ac87570e9a185430188710fba230c3cb874706ce0d4c1a88489010e031c0518643173602944a240a38eb61d6458380a3128103be632807b18c501e6019818700f2141c03d8ddd0a26381a03dc759139501e66e58ddd116634ca03bc7590eae18443058603070a0df403b80790b2614ec38c86db04ce0c2203cc005099201ea03bc6110c061a244cb4033852a382a016c02d00da038c0848033088201dc01680ef03ce1dd46e587570c22182c301838506fa164c38c82f10612099c2a1853b03124b2403c81d108d2029403f807d084a07cc94241e7852a1d6403685ef1a7a079c6f3826307be1a9414a8de700da17bc6e587750eb2098c1ef850725921b6436f846904d220bc6c143df9b9615e459a82950eea18541c784bf10de22cc4288469084a2774937807f07be036c59881ec84c70a546f38dcb0eea1844301853b1c1e4b24361846910dd079e58c82950eea081470786c50eea081414a8b350eb61d5c1c5837d01d215d41648d83177a2eec3228798831729ec578814f17c903be03b844101de0424016806d01c60e3c1c280bf043618543058465166a1dd46e587590eae1844301837d0b261c6421b82f10612099c131868b0db6071429d81890d464b242bc846903ce4a1203dc775072e1d5c1c2837d0e32261c184402d821200cc2208077005a03bc1c78385017e086c30a860b08ca2cd46e587570c06062c38c859300f6145454b84c50595) (q (ReplayFast.packedGroup 6 0x8ee11d8617071a2c5c0d5823b13d60b5c5fb855505b60ed40d48a6d035a24bc0d38ad5033a0e0c1c6823f09420c9c0b18321064a05845d18b5d0efa00bc3638b28864f06ac4f581ad125e069c56a818102fa0d3c1a5818f17022ee40c2c02f038e2ca20b1c185094208fc3c7837302c612444dd832702f605020c2c23f03090d0611f855505b60ca41a08185830a05fc1b989bb02810d0619485b1094208fc2aa82db0f1e05f405d42d7876a08ec0d589eb035206b449781a715aa2114309864506820b5c1698b2917462c345fa840d094217641c281ab13d606a453681a715aa067434886af0d5a2fc45a785ab0a9e1b0a1dac23b0c2e0e343aa8b16868308ec4618645068206ac4f581a914da06b449781a715aa21143098389033a0dcc4a789bb0d9a1d14594802f076a2fc42f486f88e8b08ec4618645068206b44978845161a1d142508bf49187069c56a81a906a61032322c1a9047629b40d38ad5070618341908329174619145a74745835627ac0d48a6d034e2b54309819d06e6253c4dd86cd070a17a45f885ab0a9e1e3c0bf81408bd31a443558b4f0b621cc21a0c1ad125e08fc5868bf4847721140d681a7033a06a44bb8745029e0c6c48e823b0bd217cc2f5854f0aaa2be45808341081a230c462878d047e2caa462c613034e0b5c1698aa515821abc1c248c38c260e240d388c511721d1c35f86f50d221aac59a4341834e06a41a3840c8477069c3a2814f03520d04552840d12ee0b5c0d681a7029e247418d819d0e9e0d1c11d4341834e1d140a781ad123a25dc422819d03520e0c3068b2d06820d9416782db05a62b1c5808ac1161a2bfc250840d06861afc36a8afd0ba21d1c46188711522191635687428687184c1c486f686831d140a781a70c8a0d0c1a08abb038e2b1a322c745029e06b40d3891d0c2e0e34322823f15cd19163a2814f165a069c18d88450c2606743c688b9151a2b043228b01070a1a443568a91166b1cc458146458e8a053c0d38a8d158225dc0d6891d033a2cb418d89d313b20dcc5988b0d15fe1dfc3c6885f11720e0c30686450e861a443588af90b561a52546c19d0e8a053c596831b13a627644bb8a8d02891a560a2816709ce009c01489ac8c8b1d1418d814f108a069c0d48383071a2a4458181d70e621a543228ac10d8e0282598c03102892cb60d3875516572c3457f4a8d834e1d140a78617071a2a343aa8ae78cf22bfa546c745034e053c4bb81ad123a00c4573802504ea0c6c309819d0352185c1b9877f02ce062c546931715f12a360d481ab09b2041a545c511097d1d160d483830c1a06ac3a28a8d0e862a2c4eac6ad0d56041a11dc02f047627540a24a8b835206b4488838d0c2e25dc54582db0cf22a2411f8753034e28e41a28845033a10342ec82f30f1a231458ec6c10e8d1d160d381a914720d144bb831d0e8a2a2c16d8751035206b448881a7147221140ce8617071a10342ec8679151208fc5324745863a1d440d381a914720d140d6891112ee21143098389033a185c1c6840d0cf21bdc37c8a890d7e1a4411f8745117e2314366878d0e620b4c2d48a5f16371abc5414b19835a069c48b823f15ad29c60d381a915b20544538407b834e06a403d4955834e06a40d5895502a225aa58aca8b029e2c02548c14f0b622c0a4bbc1a7035206ac4bb814f12b9211630683830df61d040d681a70352185c2068b090dfa24bc4228237047e13845488bf4908b06a4536860d07061bec3a08bf90b620ca40d38ad50bb20d4c3a7819d0c2e0e34422878d118a4b6c35f8b15162f19e45fa4b15833a06ac4f581ad125e184c1c484a10f1e155437b8bf6908b069c56a85d906a606ac4f581ad125e1d3c3098389033a0b3c16d82d317722fdc5d18b0d17ea128437b84ff0d7e1b545f892db17e615144224b0d8c2e0e3433c498b821a0b3c4c581909613069c0d487030dfe028a37ec1a703521bf403dc07b15b52c1e2258b1f08420ecc07783b095f725140524af78c4a450257ac3cb25920f4428388f295e72cfc4284aed87f612c42558664956b07f40db475b95321d6a559c5db0a7113fe17486af0df113e627c84ff01492ac62248420955f07fc0f74a99879a12949644a97a55a06ea547c6830c721c7a35bc6b703e12a1610e857b25d91c7631c867d0e6e1c7253fc20108662cda45dc39b117518be008862e94fb1ff4428825b097a09d453dc4d9020929e6225841c8beb0d540e285f5038529d61f38bc094a714a496448a5897a22943834a4d86ce1774210414b82960112520c6170c1a11840d681a900fd288e0d681ab008d287e289929c943b06b40d380ae940306b40d3847d015d27760d681a7035201fc20480ae8f77069c0d580e70f7527564ec89d293970ca439849c987120e340f249c18d0209ba4dec4d904ea041a4d3c3dd07a631e24cbc1e325de01324cac2e51e45263610881c4843b15ec25f421984320e0410e4987804211bc305c60b0ec925fe02580450ab212cc0524541847e1284132418f85b615540a1818f019114f62a085ff0a7925c61ca839712cf185c30983f28dd70b6c375495f81d21a344b3827325fa0d640cc852712bd259e34680e906ba04cc0cc895f8bbe135a4abc57b097925162af8557079925062cc85970bba24ee29192c892731b8436d85210df1249e2fe86090911) (ReplayFast.packedGroup 6 0x2c6c37a41678352050453681a714720d140d5895d035a244446c8d2f04761904309819d0bee17b424d84a103161d7c32c864f0caa028c0c981670e6622e43c682cf05b6298c308874282cf34bc0d381a902c31bfc20641419a5e05040b3816b05f205820b5c1ad034e34bc0a0814f123a08ec0d487550ea21d7c58186550cae2bc4042805b18ad059e0d681a71a5e05040a7891d047e1d7c11d81a9046e028432c8af10cae2a44051831b0c820c8c0eb88b70efe059a0b0c1a71a5e05040a78977047619040d48161059e0b6c1698ac70e862b04206816301462a4458481d7115a4c740b585d115fa1b541a1416b8e8e1afc1a141638476184c1c1860d03b21ab4547873e82c3050418d819d0eba253c46881611a5e050411d86410c2e0e3433686770ebd05860d681a71a5e05040a7891d063608ec32081a9093612840c5875f0caa196405180a100b205aa0a0c1ab13d605043a185550ea60c840b081ad125e069c56a8d2f033a1d145fa823f0942058c0c0817d069e0d2c0c78b81030a1cc20a0c61307121be469788c3064205040b081ad125e06ac4f581a715aa08ec320819d035210343a7874517ea08fc0b1878d0bd6153c45c8bf10e6a1aac5fc4321828205840d6892f035627ac0d38ad51a5e08ec320819d03520dc416d82d30e862e8c20685d906421ab435780a317e216c42a787350f8e22dc02c805b10e22d740c584a10cb22fd2190c1ab13d60b6c3a182cf0e62184c1714141835627ac309869102820b3c16d873105c61d0a16cc6890c4105060d6892f06422d7411b81611a5e06740a085f30bd605343bf88c306e505060d6892f06422d7402c8237035627ac6978613034e06a430b82d917be05042f685af0b561df40c58bf1004a4c5a0a0c1ad125e06ac4f5832116ba016411b869102c2069c56a8d2f0c2606740a681b30f7e1dfc01789d9165205041c2817d0e861d4c1b943418c260e2437c43218d2205840d6892f035627ac0d38ad51a5e08ec309838906d2028c3a885b106420dbc11f8bf50df219643a18be50aaa126c02d80bd02ca1efc0bf89d902810c861b480a30b6206b449781a715aa08ec32086050c2e0d045fa865917ca126c02d84ff0f2e1fcc063843f010e023419044ff835a24bc11d836901460d045fa865917ca05843e0816686831d440d6892f035627ac0d38ad51a5e184c1c4819d06821be43a1436982c206b4497823b0cae196c5fa8be500b616bc1b487c101790da60d6892f094208fc11d864111a219b2190c3fd09122fba0b0cd2f04760da41b5832502c20c841948b5d17462fe432b8bf5108a06b449784a1035627ac309877d0a9e15545f884ff0e8521165ae8ba3035a24bc0d589eb07120e34012802f265a2ca241cc7350936230240bc6550df91ec625088170f611f963f2843e903334bc41c823b0d2219040d381a9035610344ea81a7035228bc1a985cf0c260e2403d86fd0b462064396483984761a4469786410c260e240d381a902a6055420687030b9a0d1c3ec8a3f063a1cbc40cc8ad263a201e3a386bf0ded1f660d581a913a90a0e0d381a91a5e103451c834512ee1a440ce82f516120bfc3568a5f05a6253c51882828ebf069c0d48a89029e2bfa3a2c617071a19da3a1cd2f0e862fda051cd2f034e06a40514743834e06a458a47319a5e069c0d48bb915860544530472980a21082363c3f3008d1b0e34382bf0d6303841394679835a069c33c4695847e19b233cc007015d191611f84a1103117a61cd86208aa718ec02884510841152630b860d07320e54230454185ae07b21c5d2bd03d90c9e02981ad034e0b5a191c3230e021bfc582432396422b5211dc23b1a5d0b5e11080ac847721141c1860d04761d0c16b423b864e06a411d832302aa06b40d3815312122c3451d84a1047e1d540d58949108a06743488541147e168c18e8731116e21c42a78555146e28f43578a2d081a0b4c1c54541864e06a411d832302aa06b40d3815312122c3451d84a1047e1d540d58949033a150435686b1147a28dc16d85550b3e21c4206834705e60dca2a0c327035208ec1918155035a069c0a98909161a28ec11f875503562524422819d145a0c5c169840d068e2992193c23b0352069c2a94323835a069c30b838d064e245c3228617071a19e411d8955064629c42aa819d034e06a41938a2f0b4a152420685cd10e2222c0d6891715ae15040d3832704760c8c538862915ad0ed641c8144864715240d38327047606a434a8323076a154e2e6840c8a93069c1938617071a1d542f44323834e0c9c0d48a2f0476255430983890a9e15242a98ad115a62b2c2068b0d16321b0c37b86f909fe1b543558abd158601ec19182d3069a201a361c1a7035a245c0d48a2f0c2e183402b805b0ebe2b3234ac1a7035a245c30b838d0c8b12842f443b58476069c0d48327145e16940ce88710f9a17ec45b92d526b620e41da45e98cf22b5a1dac23b034e06a41938a2f0b4a2554422861307120ed434886f8876b069c0d68917035228bc1c1860d13962b6c3a186ab0d5a2b4455e82d306422cc434a4327847606a41c1860d03560c9c3a183b513aa29c21dac1a9047605445868a6f0b9e069c206874f035a2434250860d07060c9c3a186910e821ca431e895505b61554314819d1b821bbc2b787d8864f211416bc7191c11))) (q (ReplayFast.packedGroup 6 0xb6c0d689090ea608ec0ce802f0b4228cc32a865b1476028411f831914c900be11d8d2f0146009c0a98155005e0d1c2e687030282069c0d581a9129215543a9819d0f924c7458e402f835206b40d389090936128451986551475009e0a08753014634bc0d681a7033a06a44aa855505b600bc0a885a5122e10342e681850146069c0d48d2f017600bc0a8840d0b9a06b448b85a50d2205044aa85550ea60674013849b10e2227403d4027814634bc0178151034e06a411d80bb081a17340d689170b4a1a440a0895505b615543a98acd004e04440d381ad122e067456b84a1030500a60a284e726b61e92013c1a7159a2b2c0d689170aaa184c30b80250052009c4d680c507f622541d6935b09ce2b42017c23b01761c7469780a312aa06b40d4890d019200c4014802714ce00bc2d0859f0ae229a44d6832114d500be0518d2f034e06a451781ad121a255411d80bb081a0d4c2e7869102820b6c2aa8753033a00bc062889d113e21c43c6849b094229a453786590caa064a062c55500f71b04375402f835206b44868d2f01462554064802f1486069c517823b081a0d4c2e781410aaa1d4c320819d047e08dc11880c514de292c52a87c910e2195c40488b700f6200c0a140c9834e06a4697823b017610340518a2f0b9e06b448686910282255416d85550ea619040ce80f5031629bc064836b046e292c32c865714d220e403d40c9835206744aa81ad121a069c51785cf031629bc1a980c9093605ac40b8a68831708fc25080c881eb34bc11d80bb0e3a028c2b8856d0246379205dc1a9014634bc05d815112aa062c2d0859f14d6063c69780a3017605440d481ad121a1d14537814112aa03d4043808b02c229520c7c1a9031e29a207ac1ad03522434250823f01e9063e0d681a9121a184c30b802500624c5c533418b835a06a40518d2f01760544486874514de173c0a089550aaa1d4c11d8641033a18a43d841438352028c6978151035a24340a0895505b600a401381c70eda1cc4400810d04b60aba064c1430bf6239c064416b835a06a44868641033a17b424d8a690cb219540c9807b0f1a22e439941118cb202841928059036502ee30b838d02d6028c0d381a9145e16940d68917028234bc4aa82db0ea608ec320819d081a062c05d849b094212545668ad7159e196432a84c5014201ec55b83250e660d443fb40bb9a5e028c0d381a9081a062c2e68a2f0b4a05044aa85550ea608ec32086130c0a0e240ce83830c1a0dec0d58871116e075c03d873f0c722a3c38f868b0d1202ec08482c90a7604420c5c3830c1a1bec39f86fc830b00c424f8183876a17ea0b3c639264505060518d2f0c260e240d3814102a2054c56c86f9014634bc0a0815102a6185c1c6816702d719dc58c41678d22050469780a302a605440d38ad90fb201ec19485a50476190439a88ad263a06a420686fd0b9a184c1c4816706ca201a0b3c691028234bc051815302a2069c56c87d900f60ca42d2823b0c821cd445c81a9081a1d3c0b3819d0f1a05ac1a6873082d71d3c0d3819d0f1a0d440e38ab682cf028c697814102a2069c0a98ad9035625ac0d68917047606a454e802f02ce1c743ec840d0dfa145464941679a5e028c0a08153034e05441a08ad88283028c69786130712050440c86f882c714d41e64141834e06a453881551479028e0a080a31a5e06a453681ad122208fc3a2875e828705ec0c189630285028e0d381a9028206140514161871a0dec11540a3814606a40a08a6d1a5e069c51c8345035625740ce83830c1a058437d82f50e7e1a44206874f05061d0c2aa82db13a625e40b34161835205045368d2f05e606ac0d4814112ba028c0d6891102c200bc52381630e860b6c3a98a6d034e28e41a2819d06e6274c3e5897902d608ec31c81a9028229b40d38a39068a06ac4ae8d2f071206741bd840d151e1c7c2ec868b0322262c08482c914c505ae0d581a90282257452381630e860b6c2aa83830c1a1cfc34881678dd6188c3774163835606a430989d50709058605181670352050453681a714720d140d689110476184c1c4819d019212440b0816b0e861bd40b181d90e3a297c633831706e505ae0d481ad028224440b380c90922028c53681a714720d140d5895d0476184c3028389033a0dec3a982db031e0dcc084810d021e0c6418b8a63150e293c52f82c90a76194413085e882c306a40d681411222059c0648791263a124453681a714720d140d5895d1a5e1afc0b08743031e05fc3a3840c82c3028c0d4814114da069c51c8345033a058c0b58373062e05820b5c1a91a5e069c3a7840c82c706ac0d4814112ba0b4c0b0c16314bd028e0b381a9028229b469781a714720d140d68911014605ac2f385ad0b52062c5418161081a1c64167832301921e4417c931d13550c8e0d581a912ba06b448880310052009c53b89ad06430eb46d042f982c206a40a08a6d01460c743a881a714720d140d5895d047619043098389033a1e4c24886cd06e61cbc16d86910dea1d0a167c1a7035205040c2ca39035a24441c6837b010e022c1158a5a82d7028c0b58161834e06a469780a302820584536416b83520504536831d0ea2059c0d38a39068a06ac4ae8d2f047619043098389033a1ccc45688b711724c743c682db05a61d0c52f840d0bb21d1c43886bf0a9e) (q (ReplayFast.packedGroup 6 0x2b02408c2a70ada2042560c1ff11592af600b8610957707fc55bc017003e000c3b2929724de2442318c1ff0c612ad600f8770954b14841e643ed8a420fb2179c3b308fa0bca4a4caa501d225224eec0e113b92ac62bc9282955f18948c24aa5a066039c8aa4a8d81c22a32523c42d148d2a7682280e522a528be51780e701d2403a548ca3701ce40ea547c0df206d2a363129170951310942464a878c4a41da541c0df01c6411a1dfc81d077e101a53cc0df20892616110898494ef144440e4a7183fe1de617d88ad0ef24a52537c12102aa0972535c2fd03e116763ff859c94d3189486d80e7202d0f061e0881c94cf037c8094a6585f6180a531c2fb0815298607180df204d297e071920a94b7038c89c4a558c4a4902526c855087d291e2bc92f5147d290e071913a947f13745a04a3d81c644a251dc62524290ef626e83bc947308040f74a37a0da03948be4a31802607f49394a2fa02a03948554a2d8bca065a500c0e1215527d631290ac93bb037c81949d98c4a461a4ebc2c71109275621d89ce93a70bec22248f38d420bec48643bd87860ef447949cb808a08f402549c3887626b24ddc6251f0526ae94c825a93230bec4c5c7e910021672433c1fd10ce08da4bcc27d087d25de07180e122a9258e0ae87b71001257617d8644888b2c440ef83d881d7001422280eb083d2556312906c929f00740118e589293039482347578eae06fc14e8076927708840f8478d801e1e322cec59d03e124ce0ff87d50fd224464339288921b1fa40f748e780421db246cd0c305f6457a468c1d105be0732462c9910ff5230e17f8a84918305ec44548b980421dc245bc625104922b617d81ee913f18948714307839e0c1c0e6489d81be406a44ac2750371222e95a8aeb013628840904637803a18da438c1cd109f074416f81e4908b189476c48398c4a471a412c0df20f1208e06f902a9033037c72c481781be40b23d2c047008a0f440e982388c6318c411c8b3d0c5a1e92336c113253918c6318862b251219b43254809858e073a075c00501a62024075807e902718948ab480981a6129402348078ffe22aa401c62521791fde3128ea28fe7189483d47e3804614441a943b987aa13741dc83a88fb3189476547d38c4a48223e5c62520910abe2bc82ae8f93189472947c78c4a39aa3e0c6251d7d1efe3128e808f63033400289d709191e9659788228f2f00740118e508f231894918478d80361d8e93a89308ebf091403b4747800a1d1a3aec0bb003625f23a3c0cd24f602bc3a2c35f032d1d0e57b91248e6b0afc442473388be0292398d2950ff21ff494b926f037221940f8472f8c463fd2395c7d50e271fbc41f89c316791c0e3f788550dfb289c1d446f58a560f32377c42d140d1bb6211841f0bb62052375c333042d1b8e1518335020101a62ae8559020201a402346cd85d21be2360c1a9035a01f2357c15f02b51aae15f81ff110917ee19a83330bf60e0419a833301b601f2350c0230ed9125600b849483970afc0e546958e461c1a336c7e30fa1196e94d84ba8cb303c4041465788ae034c040465588be19460b880828c9f0bec3ff877102320972322ca0304b518de1ea89ac8c533f9426e8fdc8c230bec0ff8603910a0a943cc45fb810612bc03e45f786aa01da18ec445063917ce23d893a8bdb074442781cc8bd70fac02345e986ea0e041bf82c90ec50fb61f683cc8bcf182449387dc8b9f074412181e48b8f4b9c79983088b5f078c0e745ad8e7e19922d2d0050b3f188c7fd459b81c613c40b881048b3306ac0d480fe8ae33f2c3118fd08a8f0bec0f84515854a072a27fc1b916721f4a109cfe70c463f7a105c213041601da271c62720090dce0748372898b1f5c3ff8392893f05c4282449b84fa0e4a24ad29724fe1f7c0dc83a90c6e1a7a248c3b51fc5113e2bc82fb254d11062bc8404887f1f541efc80107270e4c0dc43b9904a4a8c3bb43b58c4a3fea1c9c1d30d4209621c2c0e106e70afc137437190ae20a425d83b907510dbe7e184dd1f790dae074826e86d30bc406243658b6616ec21043538ee2215c40e434f8af2101a01dc13d00750d3613e81b9068f4a5c3fc9294868b15e4947434385fa0c8a1a0c2fb14064a52191c1ff152e2aba190c507054a1b8c36e431d889e029218cc595004d0c5e13e831385fe15ec95342f98262108a169c56b05a50bd620f82f38dda108a16dc0230a222662169c42508410b3e0af81f301050abe1a484bc85071d3c40941a5834a191213fc55d072509960288b0684c30f94301423f8e26107a11dc3290f8d028e11f80a2846708cc132423780262ad20ecc4491499075e00289dc838f003449941b38b62272a0c9c63b156106462818bc0831f039c5a4418b80a229e20c2c5db07bd060e31e844082d703942e341538c7a09fa0a2c5b103ad050e0298a00828315941c24111872a1caa07ac0e909c503262e08312818f1a3493c40c58d1a27d205dc01107ba0ea2051c4a1018e151c34a407b8b3617f42cc4031858e0742017c2110381009e0d381a91a5e10340a08d2f0146009c0a981a7035606a40aa894905b615540d689090ea608ec320819d0e0617341a3802f147e168c18e8733116e22e4438878d0936128411b8a3314761964050402f804e0d1c05185cd0e0605046978153034e06ac0d481551292) (ReplayFast.packedGroup 6 0x7e400b81ff14ca07e40ff80090c4219ec34180170ece0d0c3d78acf0faa1fa40dd928904fa074c87d81cd05fa08840f547af8012188433d800509ba2b9c06f87af156e406a1a1d0d921ae09f41a146d583f2005c0ff8a6521ea17e436a488b8af60bfc407c01f02f62c1c38544018af210022fccabd03f1100621681f9002e17e42348401106e20f493f92a3074e289425f45f987964b241e885070bf22cf236ac1f9002e1b5457a8469101e07e41d990d5157611f47d646d58ece1b523d7c4dd1f5d1b560fc81ff000a0ecc86a8abb0c7a3eb423e92c90daa15ac20e84250c62438a36ac50709ba136430d8017097e213494b92890376074c13a81cf054a1b541fb86b924b91d9e42f81f88e4f03848ba46b781be136e070903e887300543b643a581c242ca18dc7a102410bce509914a83f30c6c179843914860e944118d5b17563f0417d817b09b645342bd8b7f1186057499488110a1a1ebc3d987b707464bc443b87fd11524504393825d04b61c240fc828289b7007c6ae8009000a18f43d482f5229611a428989f711821fea179c3a5000a050c179863d0872290c18d847d2592141c0028bab229a0bec10e8a8510a205e4937893b016910e618d909e840b16fc102431b94860e9418d8766886b49bc0f988ac863703845dc84b5073a282454f8bbb08d211d418d9187172a3b6218dcd4b17720c6c00080150022389474a8c8b1c7e0bec0bd83070c461adc0ed8eeb044207441628077120e251a18dcbb906363a5471f801f172d0c6e5dc800500360f744e18a1b02f62c343ae8a0f0ec2222c21284350872136c3d9850d096e05640ae815f0636081465e81649437006c50d8fce97772ee41ce8a091776004406f8e5697772ee45bc80df176b40fc72b8019172d2a7e00283cb0fba1824300861709560bd420e863d0b2928260a18a088ecf1d9c8714a09800a11f417983cb0fba18f4377c6090c0212ac377476787662ee47378d4b0022006c1ee8d2f12fa02ec1d384dd087643cc78f92c303e6241c507926f0c4607b487a82210ecd1bbe2ca841c874b290c5da86ef074a0eca49ac0df1c890e965218bb5141215e4558883724fe10b441e92a3074a136443b8a4717721bbc45e83d1126a2a7c40c4a09975e1bbe5dd80e10dde2ee42168a0916e639ba504ca091cd51bbe5dc842d0af2291c55886ef106e20f493f887725460e9426c88bd153e2f165be8e96977f144c1b64bbb81c243548ba8bb797722edc5dd4bbd80221d725ddcec300222e5e385876d172d196e289865b13ed2ee62ba828c976f006c7614bb5a13e290c8978bb396fa2eaa504c01114112ec600f88c096ff13745bf43b381be406217cc00508fa0f2c964850705f2087431e919885f3050c23e82f907652e364288b8d10ad2ebe06f9064951f03845474a9f85424b0c0e181f30c9a1c8435d86bd0cf62a7a4eac01513a92eb606f90308ddb1bb49644bab81c2442a5d4c0df20192e8e5ca8ba2974f037c8384ba58afa10125d1cdd3051a3b2a349c63d0f150a363498b1103be0a340e781c304820d6c4ca80769743132c31049c5885a27125cfd12f10d2452a5cec4ab0fb92e6e0ae811304b92e664ca802c972f4a443f488609487038c86e80e314862dbc06f907116da2e560088b938036286e507870b24de286a5c8c6bb0d660ba41f04b8f80321dc25c6d26f0ffe21825c5c72117110b6631e82d8971309d435d4b8785f605ec5664b8581be2e0e07190549703404407390c696ff15ec391830111492a463119196946f2a440748a3696fb0bec2bc88990a0e4b24234882f14424aea5bdc2b70b5d16763b9859c96f3037c7d04b778c4642220d1c1a304b927e640089f896e700441ee801b13592dc626c83a896df03848c04b6d9d9e111417d90dc8ddf004400d86ee96d715f456a473388ae1cca42fc85f12652da60ff81ec96c70f44544c4251619282e0f98a88901f10c49408a0a82970014066880f02962d8c105822700fa05bc03b4731802e09f43984b678fae1ffc24d473185f61cc25b2c42f0e252d8e066800524f602b4240819696af1904212843b0f623cfa42fc42d0e251f1605e87c510bd2d56240847901492d3e297848125912b0e00b8ac29693007c3b64b4581c643725a1c5e3015d2cfe13e844e88bf137400b827d092a1fe4426845f00051a9620286a502b9117e25d811904b105c600280cd02e2117c03f496392c609723d8c005019a1ec440780ad145a49ea598cb3116692bce2bc8af3147d2cd62bc8b34967315e43b88b3590ae210447f4b318c9e2262597c17b05f605720a5c1e302952cb60af8106965713745694b2984ea057c25b8107027a0472590c1ab070606a41c482a3020d2c760fe860296370bec4c5c76d131524f60ff8910874b24f41d24b19800a2b9a58bc0e121612c56066807e961b007c4d64b0982ba045c12e4b078f6a0572580c2a5142d068e0d187fa95ff274c75f4afd888a3afa3abc4451c6d03b678f80ed1cdd081e0bd932881db15d40ef8b11039e0d6c076822b0eae03340a5890681db077c1038245037e03b40224af993a6386a578c2fb21e52b9e0a182f295a71dc4568c85710521bf2567c0050fde215434c82d3097920460bd801f05f61db43b2812b0fd220043d988ad04ba096c0ae820110212b1e6ae82f31f812b0e00f876d0fd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c00487a90c761bb423d847504a600f4002827905f62644183859d1d9e0fb40f0844d0cee20542ca85b70cb9167600888a681e309e405f82d30dfa005400b80110b3a2a3c03d810904a60bec01e802701e23cbc51e913f1cfe15f40a589911f7a20663db881782f60572078c00517723b5470f8ebd0afa08444c6899101e220fc96e80828b3b1bf40088017017e07ac2ce8a5a8f6302fc0f592348eff1ffc5cd46fd85a602fc37e877f151e01ec129803d004e1ec476782fb04f204244c883070eda074c00f913b101607f411b92ad1159202e7be814b1fe51ec613c801b16351dfe1698279172602fc5b646fd85a602fc0f58a5f03d609e437e9139021226444c9876d0e263b3400f8425085e3fc43d88f7a8dfb2e4c2cecbb91d990b4e05f8b4481db15e44ce8440817f02fc07682d30012188433d868304f2094c00282fb007a1bf400a80110b3a2c64376847508f61dfc1f6844d102a16542db865d0cc609343f6444d8842009c22680a48eff1dfc7088e271c5605ec26e93468b3b1bf400b80bf0b3a09e237ec0bf05f6002407686210cf61a0c13c86fd10162c6440b888f13221edc42a876d14ca007c8044817902e137456887730ffe2ad44308fc0902f2ee44c88b491f85202e05f80ed0dfa0024310867b05f6205c5be888f24451bf600486210d0619ec17d827916fa1bf440c880b111f137494a87ff15a12066002880b09ba2b443b987ff156a2184563480b93221edc42a876d14ca006c77846fd8dfa09e2169c0090c421a0c40582d3111e09e2405c0090c421a0c13c81eb1032005c40540ed84f202fc0768017113a18ec2cec59d002e205e5be88168b3b2df42ce489d80222274169c01717720b4a44ec1eb1dc103b605f8279001203b43d4863b111f07ac4c887b710aa1db45329256903326443db88550eda006c5328ee690173b845ca914681db09e405f80ed16fa202c9134817977244ba405c9910f6e21543c7ca650ed91d1e4c989908dfb489c76182ff0af607d22cecec3172a44ba169c1eb228d07d600d8a0f0e160db40b8c7b325222c22076c1eb0c722cc490e40bf83ea004400b8015001203b4310867b0d0609e416981710dfa1d1c376878f07da202c2a980bf0ad6429425e885705fa1672405cbb91e1d1e3e3bf8e128e8f0024310867b05a61bf43c78bb9213d1bf626e90a1177239c20b8c2d30012188433d868302122c645a786fd09ba1e3c1f684dd021243dc78f81710e8e11a45aa86d31a351e3e0028e671cbe384c4a88211131a109432c46fd969e34d47908e7102e20fb45aa874683eb09e407686fd03e91dfe0028451123d1bf600486210cf62c6437e8ad10ee2007c7d646fd89ba43ca0fac0090c421a0c37e81eb0efe137457a846921ee1b4c68d81f521a51dfe00486210cf607ac8768d3503e91bf600486210d0619ec00d86fd0ee210ac87d4701933e2bd237ec1fb0ee2435c215c4dd15a107ee2bb812d8ee207ea076c12d002a005c00880ed213d0b4e0f5909d177239b2096c27904a604b41698a8f0c7601ec01e802703eb2a3c0848e6f21aa34c469690f70aee0bf45dc909f0dca3c7c0a581f483f70db442088e483eb3eb400f8ab70cae0db450381f503f60aa4153850d0a1210ac213878e8dcb10bc0fe8b368cab07cc32a42b189ba1bf2096c1eb025a0ac232bc2fd140904b6169863b04f2435469690e30aee04b2169c1eb21d504b600d82fd141e1db43ae8a0724de15fc40081f103de1c1c12d812d04b90ac687b863921d509e61698017002209e453080df1772394213cc2d3002a005c0088009111e1884341867b04f102fe0028b0f0422195c2a98451017e020a13cc6bf0dca205c26e827901be1c0213cc2ff0af60c4c4ab932904f2214442b87b30ffe056c12e834b0562202c3bf80c11149205e40b8bb91031223e06f82d3002e004450d86e48e032eb45dc8e5c8dcb2ea45dc893485a7037c16943b38e42198a169d07101be1b9400483b30c4219ec341893f05a6421c34cc4dd062d0b4e002908f09ba09f42628857105228fc25e869905a641aa372c0090766188433d8683127e037c526889d203a137413e8acf098a2004447885704b61b9438084bc949b299c44e901d0aee137413e8a4d09790ece06f83b31437286c55d4a8f8012059a18cc77316690c361bd860d07060c3418c493f904a2a3c1d980df157a24fc58c825305f60c1c8158b7903be2ed249fc0090c4219ec06f893e960f13744ab493f96fa409483590670af624fc5244abd94362aec4124a1b83d618ec50d4abb96fa419254fc4c90389267e2bb8469133d2a3e00486830c4218e40f58a1b81be41fa4e2c7730fae24f2460c82910822712318c9f3247510068cb8623230d07ae07181ea85f307fc0fcc301081507ae0f58b6f118210040f581f9126621543188a1b15760be2532c57b06020874521c11502b90be607082f91f9d286e0f586b68c6307e449981eb151e042455d8a1b132603840fc81af1d1a2d5c3189170943703847e348c1962e07ae0f581f9002e2302504c0e321bd230607188c0927711f496448c18c224372412c0e3174d1b56155886c8637007c0bd831b0e1507ae36a81eb104a0aac0fc886d83fe21b2412c1eb0f5f188c412476781be422a376c0050dd91b560f585f98c46438a1a1c0df211107ae2fc86d521ea) (ReplayFast.packedGroup 6 0xbec12d87fd24de22b2573c13d02052b1e407812b1652096a546c22116011a7e983860702ed0c8626e827d0d3e12ec1908258906725cc795464f875620cc327882894ef2e6c1b7420785fe15ec1034807900e1c1a4fec3991371266e0298ae6916f1cdc9a148b58c4e43d232cc0050cb11d9e31386251f0d052e3118f60817b02f445b814a864b037c811417f81be414a0a5c14b017a037c82c40bd82fe189405e90e2845f27f4900417f8296433405ec22f02fe004400b80bd064a18e431e8625242a29dc428883b15623b846fc828d228d08be0a58acf064a05fc0a580bd0c7a005c008822f05f615e405e83250c72052c8fd88b5085a2ac4352883d022e266a117d11d1b4e0a34757417f82fe1f8c117817f017a0c9431e8a8c845f08bc0bfc17f02962b3a0bfc0bd064a18e431e814b23f60bec8ee8579116a10b40bf4325958e1d9c26e8325017a002431386250c4219f49264af580460482462c8c513ed1d9e5838011001202f457a83250c4a2c243c5876696130c9444e8776960f0b6c1924af5864a005c16d4325801202f4192814b0f1645a2192cac715ea005c008814b24020bec32d84dd064a47fa57acaf509ba052c05e800916112bd657a814b158e2c1c8938bb923ee1d7475c4af5817a052c0048af509ba2c264f891fe95eb2bd4583c2fb0cb52bd60a58ac7017a002457a89f124092bd60a5845f23ed2b3e0709168958f02f40049322949b18948744a438eda24ca506d26f252221724b6c1c3038a07744834805858a08a40e847679d222ee488347058c4e465a367ca0d224d05f63a787510e0902f60be80bd113d1b262168b3682fb052c86680bd817a05f43b343f78ad6154a0bec0bd01c20fdc364801102fa443c5dc8e9a82fb0bec364801107ee05f405e8625229a111476f46c982fa038405e8625231608bc0be43f782fa008c05e80e10012005c16d87710eda137442b87d50fd229dc117919b127a293438882a98c4e4672117c023163505f605e814b240502f60be822f0d6e0c042bd85110046087442887b30afe056c38385b10c4e02f2117c22f116e05f2117c17d05fe15ec2888023097e0fdc1b68851054e0aa400a87b324de15fc0ad81f1050a1c1c117880486df00543b841f58d9e1b241b7825c82fb03840a5916902fa037c1808a43029647fc82c81f500220c96892896d1d6907d62bd814b03ea0c948924a4389ba255c428885724de1ffc12e82a511191e3e1108b7482fb037c0be801702961a6630891fa82fb052c82c814b060215ec521920102960c0400480170d321c4431d857b23ba22644c8817d0f6e1e3a34cc699029647fa55ed2910cde096c5c587069487416450fc2ab143d0c965dc8eb482ff1a9408a834482fb214442b87b314861dc205ec57b06020874542855110a2215c0be817f0f6649bc3b892db02b607bc00a88bf064a4b5405e4abb9172215a55bc57b0af2478a533c57b23c5052e25a814a94130d0c5044a5f84224b0a526ca4d0c7218ec8bd4a4da32618f48b9414b81c2052a380c4dd0e01052e1a18a4d0296297c5048005230e45d431d8b191f9e007c5338015002e3d1c32c910a94cf00243b888570c46465c547871123322c1c8ca48ff849e036a0a5c34303d646340a58a8f0801052e0f58343149a2c5c8c68b350f72042447f857907fa00f403d80272332052c18088171f9d052e59a877323323a541808bb9029607bc5d98a6583fa3d1a47fc5790022006c50787711076215c47f488d911a2dd252fc3432161296e25983fa949b0d0c35b4a3d81be33da504c1eb23190dbe4038708817f02fc1b786232475267e526913c901725944c846fd88a2198a32cc211131a114432c4343933e1bf41a18a3d002e0bec4fb88010eda007c155810906de07ac3cc81fd246a376c4058a08947b0dbc05f923a94130bec4fb8a3d1d9d267e4cf836f141229363119136947b16744004a0986de2d141a1836f0c462e8a4cfc34306de02fc89e8a0906de02fc5dc8b951da5048628982ab0e160db43d09291024205544fb46fd8bf21bf24cec4510cc11bf605f90f486df0d0c4ce86fd06dd239608988c28dfb205400b81eb16fa1bf4155851311920c6c472922724ae267c80348e58012239431e8621163219f480148e583d6488c472921c8dfb2df440a8017017e1bf4912899103d61edc42a876d003e29948059259133f18ec58c46fd83d6002437e863d0c4219f492d46fda43e2394914436f933a0d0c37e80bf03d62df417d914b0556144c4fb88c9253a1fec400856b10aa12ec26e899f06de286e311914486df0024002863d0c422c64211867d06de11a45d8499fa25a44d44729130933b0d0c37e80bf213e205400b8009133e18844ce8b1921e619f487a90f705fa27dc7d69291003e1c2a4cec009133e1884501867d1339280e40a90f2933f07ac875863b03d643ac31c899da1ea0aac28990d5135e43da49fc01f03f524d617e891f803e280c4fb48e58012223a453c957113b21544c8488f8c7227c240ac01709ba2d9c56847b18e6e1aea3d7c47b25911bf61a186fd0f5e144c1558b9505f627dc3cc880103e6215496184bb09ba188c5dc8eda8f5f17e437ec343017e43d45ca86ed97723baa1a1c7af017e0d0a226c2fd13ed0fb62c9802685a72ddc83c427980322ce2078c60d0b2902fe07887b1017e)) (q (ReplayFast.packedGroup 6 0xe3410b84510ca608e2134c39d03e6109430b860d07fa118423182110ca601cc1348d5c943b18140d681a70c2e120c057426984d20ff43028617071a0dec2418a1d045607340e992890faa1f4441f926f168b10140f7856b05e2009a2e4cb310c0a183459c85c90c0a18342c94b3987060dec5944b318c0a0e0c306837b0d161a342c88b2d861e009a134c397046a002c05e87a51a9e0d0c00b8d7104d222123d2c38306f62cb211cc1f31a921e946a4838306f608e41cb8235001602f46de8b2d81d21334594c309004d08e663e8da707aa08e40ea8dc08f4b06b40d587a49633052427e810089cb215441f84e4926f2c3449b8a7501492c3627d850101492c26343826e8d9b04440a086cd038518660e181c503b61862583c5e10a75252e2b0894a95ff2bec0e8835f00ed2bf615f8afa87c31bdc1f0856109a52bee0e7824303a11d660f08227039917de39e87590bee1d022b1c55d0ac6134a1c2c68707092be616583f295eb15649314ac7849e0372555c1bd0d7529be18082fd2125155e2ab85bd0149299e0288596945b0d7409c819493ff097c4ff4437860a10da50fca05218a299c8eb4a05940a47bc2be90c6940b15e42bb90d0936f19dc332475f86b61d7a4a1c24915911ca602892a08ca335140ac45f789de1ca2170c2e1136d0c7602886c1014a0c7432842dd85ba17da15ac22712850a2615a828904dd239626c8102912f03fc08185bf02ed222e340827090232044419c8330af215ec8dd4833a38615f48d74811a18642ec2bb90b88fc71f8c852909b0aee42623f1caab0afa15ec8944487890e179455f81d08efb2bec245475d8d1a03a426a47578d0e0afc370457381ca15ca3aac0ad145a02c21b5c68d06d517162e281768e5319fc26a424786b6091c03b46618cc2197419dc33b0b7a1cfa38ac5b30aae176c052466d8cda2f02377c94b0d711a4e21784048ad312c432e42ef8ad20bbc37b466d859604c426a466b97820ec42ab866a8cb7112c1d8464f8af6203a04cd2e5013118a617e92a686e70a840e142838ba20a0a16cc4a50ddd01a62ab8068834b1d540d2425987320b6211dc3990f5108ce1cc869283cf038c0f341d98ea208ea0d1c68506e504ae2498232823318ec0ec403b82321894095811b0232144401d801111322bfa01dc12b0236046401180bd0fc60bec16d876109b213743c192170542070c57e810303a60f5401d412b823218940958017228104ae08d81190fc644ac3f18af52432008c28882db0682184435088e509b2485c90987d51002486c33d812a823704643128399017a068c08d80150022002c02882fb0c51068e1cc80bd0236005400b89731e61046e17d81190d421fa4288802306da1d845758801112e29ba08cc0bd02320054008811b05f62df412c864f1ee60a343ab817b1d86077c58881cf04420a940d1464f84b2046c5be8119002e44ba12cc11b072e046405e800b00220054028825913a63892314c4451c41096608d8397023202f4005805104b10a361cb927084b3005c12ac0151e69046e08c801102360964146857904a90a364e98eae84b3046400b912484ab29245c6883f097a0e8c220411b8232004400b8015017a046c12a805115f1046e1cc88328233046c08c8b7d04b20a347f58b0724490a3612c828d0977188c912445f8cfa0d4a146c45f04b2486417d865b09ba485c33e83530519117e12c82fb244e15ec50f922484b3096422f921d0c222edc897445f8d060d4e1cb9314851b484c308912b072e02f414684d909ba485c00582a125861aec02781c304920cec10d428d872e02f4327843b24e23dba12cc45f1fd6094c01e84b500f604245a78805032e489c2bd82ff11ca2b5408a81171409084e2ff859282e30cb4184412b8e6e04aa090c7370e29046609082fb023104ae5c483928243046c8ee41198af204641a9876502e21c2a08cc579024205743d987fd10a2097408c881c82430454336411b8236048422f839d096a02f408485a50732266c029847d127618f431d83cb0ab21bbc29d85fd0bb649c4233841c8243046c095801f02424802095c11b017a27f4109411b8256117c05e89fd02363f045248bb90b3a38fa12ac3990ef9046e05e89fd023618f431d84bb1116184492b411b851a18a43ae801f00064a5c08d82a5039e074c0dc8255158d046e00f870b25221d8457587650f6613640bd831b0236096425b813d04ea2cb40ac4629902a02f44fe83990e22400a25dc61120010a3640a80bd13fa0e64146845f956a2b4417d8ac6851b1c447fe412b88be2c34095863d0c762c247f191fb09ba2042095c45f161a0a341cc84b505f604ac563862882571c2c94882fb04ba0a943b2926f0ee2215c4e784bd097610942b581170e52106c095846903a208841dd81e900c23be2146c01f003633547dc828d1c691df605e800a88bf2c3422f863d0c761df444592028efb18447f0445f961a117c58c475d803e1d845758003252e1d949728ab51052215c0bd875d139e109425e84bb075215ac2848497083611a41dd8097044208c40e681d103a60a9494481b90236017413b877c96330e647ef8611003e47c41a0863b0e2247d2586c0bd13f92c26453920288bf117c1cc871123fd18a63888628958f007c38592910f4213640bd8ac691cb15ec46488e506d92c1e00f81209603) (q (ReplayFast.packedGroup 6 0x30a1d9c41101c60e0c1bd830b004e15ac24183b31ad2360468880150602203c66881431ada008c3b687e9050a15240fe8d3e8767120c208867f004e15ac1c189210766345469d801511e61c842fb87070c7622a411a86a11a3123ce02b83830c2e0e34479821b0c7619dc32e48f392e234a4455c63b0cc50ece4908411004e15ac24188f31b42268402f89230e0e18ec1d9405f915222ac3db87730ffe056c0f78b9b00be1db24d0c05707060e342a4821491e7104449088f30c7622ea3bfc707115222ac3db877f087123ce013856b002a015c1c1838d043625c447981fd2586355a479c483101e33840a188f31b5d25c621d820116b1248e24181a70356364c1008799155204344d0492185f60bf469d481b83fa07b23ddc0070d811b7631c83950c4101ae0e983d100d51b1e071881a8807210420145f18c2606a430681ab020e14140718598890b1a0c36e4483811a3412238c6050c1a0e641cd859284d325c401c416b817a35c2046c08d02d62ce2046c16b04d1022e0d681a703520234238808b16a6016452b408b8116023c57743ed802e06e2134c483035a06a4134865307da01442f88d69018706b40d486c1018601fa1f6c48304d21eec6b486c7090635c405e83ed09091b1e24186c7146a35f23ddc483194a09a46b886530ad604240d681a7035206ac3dd8d6d028604946688c73003200343b88857147a040409b84d924c91eee2418ca5124234fc491800d0f75248e2418d710ca606a40d580df020227f426c8cd1157612f2490c383071206a40d581af01be16647ab81008f7715d46394073835a06a4042807f00a201ca134c4830f7635b407381a7035604dc29682688cf30e0c1bd858f1651120e33c84830f76039c0d381ab026a0b1c52046798906039c0d381ab026e14b433c490f82c20212485c2a30b31206e0d481ab09ea04023d2c449076119e63138e0487db0fb41864591861a08ec32943ed834e06ac16383ed026915062a080bd05f634522a0c2fb1a3d120e24183b701be121406f81a703560b1c09a44858c2618140d381ab1369120e24181a90356037c080859909b209d40d381ab026a04dc15285071351120e6d486c709090c36302830c87db08ec1f6408d835a069c241808d0a82018448a8095124115060d681a70352242c04a8908811b069c0d4805d011a016c51544838906016c3d24483835a06a44918061121d058603985750a82181430b848302c20e341bd822b19ca36d464589a71bd905860b081ad034e0e0c1c680af0cf2013c2088167043515061c1837b10360c2401386050c2e058455c852925921224234856b1b92101c4208773103616440f981ad034e104452c80050a812ae640d86528b231a1434185908d8f069c0d580df0a6a04da0b0c41115721a241cd816107060e343638ab90d12058450e80e314b12ae632986050c1a164c302861302d614ec0b084110d1607cc0d681a907060e3401382f115720e5c9648a59262a11a4002821b00fe10949428dc895730584208868b07060e3450e80070d8f013c3634a5987060e341cb92710d8d206e2a1807282c301cc2a1816084d3189c6be416187120dec0b0826905920742134c2690ca512166f086231ba509a603981610c0a185c3dd84851482184c2ba86170f760fe413484f5178109a6309861707f2206c134862519b929066dd86231b5528d63118d72934f184c3028617076e0f5c24283f904d1260e41f898292e31e0c3b04929884a2cda40dc40f1b1e0f5c63a47a5834e06a452c808b14690fb607383ec8b2318141c1860d06f60c2c2c880268d8f4c5410d46538c0a183432943ed8c0a0e0c306837b01ca0fb2039c073071a0e0c10a8217035a06a403f80070b93104431c85c90c41194e2c98b388a6f206c0f644cb803249d449544118c0a18342cb823880e70f3c1c68383042e085422e8d430ca601cc598841118ea003c0b584ca8823184c0d68617035608d43634073879e0e341c18217042a11746c480730ca6184c0d68617035635a42088c75008e25c41f9800b046a1e946c58b7d1a29104620883cf071a0e0c10b821508ba350c00784cb879e07cc2128383071a085c10a845d19f6362400d87710eda21043f48b44882318141c1860d071a0dec10b821508a2104499080e707db0c241f644118c2618140d381ab072e00241cd8135026e0b1c29b440984ea16621e7c39d0706185c306837b0186118c1e7840909950f3e1e78383071a030c10d86530c1a185c1ce846303e610941c481ad034e0dec2088005017a108c05789290b1e31fc66c8883152924a6302860d01c6165248cc2fb101d152615085988823183430b839d0186118c1cc838306f6002c20884cb804e0c3c119830887eb00544d64269835a069c13443cf81860e341c18575042908e6013838306f60c3a0ebc613035218340d5859902020a8428240c380e60e7411c8211148207cc21281ad034e15d41e789fd028602b40eb80bd0442009c17883f51b5231fc061862e87eb0e0c1bd80e906110f3e0b082390aea01cc1ce821114820fd42a48613079e1d6c00580bd03d608d42658dd6881f269c64183d51b550fd61c1837b081e18f459643cf847215d430b860509160e7430983f5035a069c6da8c8b19ca0f54134cab904d224a404a891884d306b40d383ce847301cc13484250706) (ReplayFast.packedGroup 6 0xae0bd802b1239009e0138d9880b701840ad4027804e005c00a801100b60174650857518d101760d681a9121d016e0138015035a06a402d851705ad016e02f8679004e005400b810d1942009c00a838907060e341bd810d054e075a013c48307060e341bd805d00d6015c045801f1a5e05ec3b2805b0f660854078810b0612009c2b5881703ae15040b5410b80ba08cc02f40f184b2017a045c05f00ba120c1c48383071a0dec0458ccb00a6050c21481831a3215ac52e80738a2201ca045c06b00ae017c02e8483035206ac045800500a603c466c811b19a2040430983830c1a06ac2828297112d03c631e808d0c0a0e240d681a90c2e0e341bd81ab0cf2163c30a8027083608ac24581d1078e097c023850a8117017c02e81831bb60174045814319c9022e02e84830236017c0c1808d0c26181429c808b0a2614446dd87571ad9022e02e805f0c7a10842b5806b090606b40d3807319aa12fc1b68851003649bc0568c790aea088440d8d4680e7008c1b6406b9976043402ec1ad035201ac02e890f19350176035848307060dec0b0805b00ba01cc08587710eca21049378d1b080a15ac01382f1061207bc2a181fd1a190176035842f1a35016e02e805a80e706a40d58959035a06ac4d28059120901760d681a7035201745198059123501760d681a70352018402e890880d701ac039805f02c2022c45b92c306de21040d381a901e210bc349856b0af20b4409181fd1a9d03c60d481ab1b8a35244ea89bd1461022e035807306de21040d481ab01e2041c13a835114623524186808a86a306a40d585430e9a194a186cd61164213746a7875d1a9215ac34940f180d601cc02f86130c1a136428289d507361a244e7842f262a3712045c42f139d01ce0d681a902c2021465d406b80be120c3028389035a06a41c1860d071a0dec0d5801b02c20214045807305e2009c2c980f118d20bec2ba8ca5265e031413a8519008a011c26c806a81e30bc40d381a9085e131c344802708e215ac241801b00460bec34981fd040220dc3ef80f1262a321a078c5751a7e351c6ab80c508be0c3436182751ac21c846b1869d1aa5022e0d681a902c20214241801b035632bc63e85751a9207f402d810b011501ce0d681a900e6058404281a707060dec07880ad015e2874110846906a210bc95d856b0af2009c658830901d24b4a1a8c2210c6903c60d681a900be058404284830036185c1c683510aea31a421780f1040219dc99b8c8686a306b40d48161010a120c00d835118d231c421781fd01e10d460d681ab008a011c0e983d1035a06a40b08085197610bc1d388290fae35740028383035606e413a889680e7120c00f801b0046017c0d681ab19aa31b466b8575199e011402381d307a20d44670845f00e632542178b3d105217c43eb889486a3120c00f801b18da15d4667802319aa335c4e288c0864f006c00f8c6c85af005c1a841f78afa203a045c08b1205016e0d681a703522ab4515805b1229017e6cc805f082103c624181a7035607bc4d28aad03ee1fa2061c1fd13da08da045c1a90356253402d89a480bf030c00a808b0906017c16b80f119c90b5e00f876880bf017c11081d1057e08e670286231bd903c6061808b035a069c02982d7028636d400a84088187022c02f8483074603c40618c95047232b40118411064e1da2204c48300461da211cc1430821030e30282390c1a299c06143a38c0a06b40d4860d002e0d4411c8a6700fd0d462a18ca081e3120c00f808b035a06a465d808503e6102a045c05f05e2009c20486050c1a299c2cb83a300a6105c17880f1018a09d4241808b06023314677801f0a8628c41a8408b84ea326c665808b0a863432045c01507060e340d781fd042a06ec045889b0fa1102602f82f101e203a41d9c39b00150e8e68a83011b410d466b283011a190c3630b838d136d0c2e00f817b154103c6013860501e10a9e05e8a9483ef042c3b6409981321d9202fc5f712460c341cd83b307060dec185841100be04346608cc519360bf401383a303e208844798801252a2924650410d835a06a428b405f8822120c2fb89230c1a0e0c1d9873f06f60c2c013856b021a367468a8da11242017c34a8d930c761664331827503e62c020cec1fd0ef10436208848307060dec18580270ad600540868d3505f6203c4fe8ce8821b1044186838306f60c2c00a8483004e15ac490819d101e04344fe8cee833b0e241c1819d18de15d4485419d89061674400840904b5043600a8483004e15ac0d5877f021a017c40787510e4a07dc384819d0f6e10e40ad815d021601844f1419d890606743f4880103e2254c1a882a70fe117de1c1837b0616009c2b58483035a069c6b48d81082234442fb8301002a203c6688053028635b401184390fd20b5c0f8492381c60c321d9c3b3061905ae0b58d688a9328844a943b381c60e0c1bd830b08220ecc2fb89211246326c2a48d14921b264c4864923835a06a449185171951248e0d681a91246145c66249238736009c0d681a9021a07cc04283a303e208844798801116322c44a948f38ad6120c0d681a70f6e205c64a805301590e8e24180270ad61fa43db881713723252086c483004e15ac0d582850f321fa43f387b7252205745cd810d022e1db44f189e9074613044f345f7882235a4652854980a2)))) (q (q (ReplayFast.packedGroup 6 0x48c33f889b0d76041419e8222920b1e541d9800500220e7476d86251d6e10a43118eee92071a3413847958766211400880150f2a389c7688edb00a23b1473886230c4a3bbc75b838517891e563ca8011002a389241ac6231c511e5642282a1035a0a6c1d98005258601bc28582c3020a136410681f30f2a075c110813b0a0e20d4479c0111d9d226e00292c3054213dc037810484e30a4c138812904dd211600b880d80223a123e4c051000a13ae3ad86070bfe13ac40644298d0a14a41e684290eb50efe2bc883f10aa0efa3dfc80515f601da263c2b30a150ece00b83b300220e7426387bf1cf5131e1cb800b01c6131a1d9c011076602f496988451d661f247458385119d1f261d980bd25a6004442287c900763992422c62500223b621c2c29307091f2642283b3017a4b4c00887c91c992256114879490f3352c44a43b380220ecc07080e310f10ece1d9889a919f188c75c489ba5a6004444d4845908a218c00880df25a6226e3ec8eb0908b02f49698011108a3ad244ac1ad053a01da43cce8f1d960d0c3128eb090c70e6c97048598c4a3b6a424c2fd13c120de70d86251c411fc631386251db91f7e1cc89728f7741cc82f828720dd062e964871b03151e762ef8abe8eff05e43bec50702750f161e284b7080d150e343828985120e1415f8afd04e6150c0e8475f8a521d3626b84d389a616ce9648a990bba16cc4a2808a8e67186c3704239865608e2394c5dd0946022a392c5e105ad163631e8862875b18f40c383ad0b1a108238ac3990e511c262f086a48dc705ec2888a848d8f041419885c48c5f10ec31746c384fa004c0fe88788d830ae4162816081ab093c06a46a587622f0425182d08d3b0f2c1e684a3024919e621e85c3072a002c0e28071066a05da338c63d10b119b61e68383026e05241fd466b858e00c455f813a8cc70c443ad465383a60fb231ac7950c330b0c1af813487a718641e98a808c3325a486442e5828e135426981030202149c19a85b905460b9409f46178dc6040a30ac56b14210e1e1c083870545184e88f827d23d5183630690690a564782306c5290a5a414a249cae3020111ce006870a85bf094416f8076862b0cac1aa83148257124c095884908e5122e307855b079a122a302c375070208aa2fbcbe104820dd411545f587d20f2a2f8c5dd091117be12886a28b93152c1cf88c68b330bf48d6459187463c3c100909c8673013c246833900fd15d62ab912304023caa2abc1ff03fa3d8a2a6c1410dee19ec35d454386560d5c03b410d838a070c1358f33021915060e681cf0386070417ac35b05e914661b38193011a1e920c5d2af047e062a28bc44b01e113e600880151c29131e73f80bd1cf1120e252808a88e314bc9644467a0ce409413e903688c74104817827d211911861eb8e891d160f4c74843d78ce20f5c1ee91508873045c82144298abe134a208c57905f61a921c5c1fd00260e2a207ca2d033110261bc830882d31e740b443f58fd21edc0ad424d849a19da1e7c3b923260c0485743b985fa0bec87843a383fa07fc78e438d81c613d40134389a5922a642ee808a8707037c0a3813686f70c042a641e383c2078c03b43519cce3b0473e8ec514e23a32193c67f09e6009a18ed2b103dd0c3631e899a804f134c013866c85eb009c5cc42dd804e1d7a16bc0270cd50b460138b0c854f009c30c4265804e155a123c027048d09860138936847f009c38a4239804e0b72105c0270ef9075e0138afe835b009c4b641ab804e1cca0d4c02705e9069e0138b548313009c1054187804e13e20c1c02704c905ae01388ce82c3009c4834143804e244a09fc02712fd04c601381308253009c2fa4125804e04a2086c0270bdd042e013826081e3009c11f402d804e00b2077c027031102fe0138186814b009c09f408d804e03ba045c027014901de013807680d700441dc405f88920b2a013c239004e1b1c02f8027011a184c3028389035a0e340d582bf039e1d5c29c81250a860792030c4490c76197202fc0270d8e1642013c05f004e022c228806b028636640308cb519ba005405f80f107a2288a078c4831b322a2401340bf9b32120c078805f00d6050c0308cdd003e009c0458451196a00543b292e502f6184c30b83fb190602e4085406180be01ac0a1810d07a2288c03084831b32009c2128b7300be022c228806b035206ac6348015139e136428c810118e6038c05f411b8776288418d410d821a120c6cc8027084a2dcc02f808b08a201ac0a18c6900c20fd2086c1ab071a017c013808b08a201ac0a189cb03a636642128483021a000400f83a7192a20a42ba87d7046e333a086c05f004e022c2288d99084a26b400b80150aea3282078c1ad035603c463780471b32017c013808b08a2326c00a848300d6050c5b18cca8217221c04b40f19b32120c013842516e63492045cd9900be183430b802708ce184c1e78605063901ae02f80271b320f3c30b860d00d6119c02886c080d703c4013806b090636642128575011503c60d681ab12ce03c402389c881e3259c0358d99004e120c21281ad03560134045cc7916e636aa035c05f004e11446cc806b002a32ea035c4830046009c6cc8425135a366430b861307e6288c2074061864e120a02fc0271b320f3c306861708c61eec2e4846080bb1a3427b82970d75) (q (ReplayFast.packedGroup 6 0x4b2237fc6ff230615f48b746ff8af215ec8bd46f783a22344438837905911bbe00c83de8ce70ddc0f2449d893a19cc1e546bb83fe212235ac62323551aa606f904287bf000c3b6929707bd197e31191d2835706ac3324659801e392a31bc0131ded152e2a589930fa917662a588ed0fa916c636081ce86330c6414245a98162010452d443d800a4b245a180b0820f10f4083424b81f60a649848bc080eb092c03a8ac88ac3161404543db8d6a1aec2b08ae886c31fc413940a981520f6a0a2c6ff028a0d843a445a7844e0a443df4569858e04ea2adc42f16e5152e0ea800f0371141627e86ee875b01441d6448b8aca122a194c0110c6d05c60b881c482d30ca40b444f987d21412257c0df163101a60028068895b0e6432c44a581c624da22bc0e10a8510de00b84f88813002431043f5854204a21acc01707510d261aa89fe8667129457a432b81c210da177c5b50e5100be133845d042200bc4c685ef266e05c2174c4b3008223fa10fc7db039905c60e082cb0762087c2f7866481e700740798348815f001405a80af05d205c455142e9800a1e5455342df817a20e2079c62521c6189400682df1f06214441d802501e610942258441242903ce1db800507620b2c2af80f300fe12cc1fc42df817a471a12fcb7d237d091e17d83f503e108e649081fd03fe3bf2109c2fb0ed1035e06b804683671564259808a827f421c87991d1007648e206cc5210115035e045855d01b2035c127813e834718949244169836616c40b44171895e0ec2090c67d0c7218843d881a30cfa1cdc359863907320e5c1ca839b04be0b7c123850702420de40b8412185d219f411c81210dc21bdc303821285bf18e438b425f8e5a12ac2b442478f62068c123835902e30a5c0b842478cfa1cdc3d886b30346002419986410d221bec14b82a106124b9c1bc82150242015c123843d08ae040435486e105dd091e1cd8009072e0b7c123819f0ab62acc09a80f711a6097c47b890111e21d3c2ec85a684bf076446b825f11a90b7e46f88e311ba236c12fc54b073e1022123c8e111de23ec47a88eb11fa067c2ec87510b4d068e45b888f07320e6c0d181210b6a4bfa0d1c67d0e6e1acc45b86390cbe12b444786a900121ec417481a30b521c5c1958355048e0b7c0e641a3895a18e439b867d02761c5c195825f03451aa62ad81210b6a176c04545a98cfa1cdc359888f0b520e6c1cb855b156604822d4c5a90d521c72396c56507e51c76447839b073222dc38e85b50b251c7645b86390e6e197c25687b10e3a0cac0d146a9852e1ec22d4c7370cfa1acc3d882e90bfe1b8437b44098b52139c354872c8347102433b402781c213d43468026818f068c15f80c68e67176c29f86070b2d0b061cb82c10d0e1ccc31043c58ee220ac42083c506e10a4616282b900ed0a2e145829100ed24de14b84f70205248e31e858f0835248677a82011f7d247678a8f671e7a3d8c5388f2a86cf11243d2855f0595046622483670232243a392c7250799246e3f788550561245634284d692270a1418083f4921f0b2c1d884a505a1196602886590015242e02780cd0ea924261cb834300151a9623d847505a21a94483c10b05951d160a38046816302bc3a280b091db003c4b245d18f0a49fc03383ab02be29ea2e4c5d10b91234e46981d911d917263a789b28b4f125c2d385c8920b3dc40ff8f2c9207039c34682bd11e7031c13748cf8c02183c29c489b8886022a1d6c63d163e196c95784a507591ec633e87b0824319f431c8120908b0dac063c7f1018d20d623a871a8fe30cac9988afb0d7110de14784368fb3148c276808a8c6710b431984048f93111c221847b02162a9404546b9932a01da2a7c61b0d7100a62a780288f2b129425980ae8e130a9418d441f88ee107a314c3cd160e0f2a2e3c689071916fe0a381348b77352c06f82bd05260432282c9db0e120f2a135c30f04d510a62dd808a876716fc2824223852e2702003c011002a389442285c7070a10a411183b3000e00443ca87c90fb239a47308e6509ba25442168e6d131a059c13a8e750aee18a23ecc011108a171c1c28e950f9210a4111884511e62e3451f47c980220ecc0288ec28f2b0ecc02880110f821e541d9804f044600443128e3b1cd611bc5794795885200443ec45c780221fc421482230766211400880150b8e233c21483b300221e543e480510c463b4c7638b7d1ce51f26008801510691e5642283b3000a004400a87951c2e137c1498541038a04340ed82bb057a050c564850a8f2b21141d9800500221e5426f8293035a0aec08645c79d96388475980511d7e39ac5238b7d1dae3a44149898c8853004476c83b3000a21144818011073a171c3128e8b08521e563118e988b8f0ecc0028011073a171c3128e650852188c73945c784a62414422889b03ba1e541d9800500220e7417d86230c4a242448385c708523ad22e3c04f000a0e747728e431d7210b43e4852b0932396c285817b02de01c42e38acc920f211417d81db03ba004413a829d04b6241c03b490985f6076c4c6887904ea096c483c7fd24de224c1628eea920b0ecc3ca8051000a00441ce86230c4a3b1c2148eae913715044224837839e2a340e64795802200541d98e21000a0e743ca842910691e560088015106d088e42283b3000a1e5448282a109ee) (ReplayFast.packedGroup 6 0xaf41ab49af803604b2472c63f0469227e00789b289a71a240c74113a17e227c4728847136e427c8668295017a150c25a807b21aa134c0ca811289a702f42a18805169e065c089d0f70aee134c01e8017203204b417e8ad5022604544d744d3872e005c05e90b5201e15dc096801f09a626f646888410d2526de84f90d5136e21cc42f90ea936f239484f8847017a150c439845f140642c2377c27d001e1bba4dac01b076526ce289801b06d9239647290dc852b0e5c1638294935b036436c49ab8036195a472c84701c623924b4c2fd0caf195c510876891cb0fc4439c89f21991b8629686e084df039434582bd04de21ca2f5c0d30bd5211e2fc90f4819f1a241958077019e0df62c389cc819f148c28d808b12d2089c067837c887f09f45a4843e8e6743d431390cc84af005c17e8733054a095c3fc87fd252e49bc0dc886514d51cce0e781d103a608841f692ad14d5194e13e8652877b0aac00f896086d3005c21781fd138e07bc1b483bc8d2b07bc58986948b2f061c359452788ba0b2a28fc27d09ba4a9a1b8c4dd06e103d627980f4875f09d4472430396a20e542958303055903d6074868d09ea1dac07a87330a3e149c2cb860904c616e41d7884707f113ce074868d16a213d43b5826301ea148c2cb42ef89e60bba2e5c507110104ae2e5812a933314ac387436984ea0da246bc04f25951b9e4cc83cc89a73e9c9388f10831f14ac0c780e709a519d613a88d6826b04d437381388cd7050c54f429583a2037c14a85350cea002c05585e50cd526a634389388d3b1a741d8476f85424b0c0c89309020d05b615092c30a0605b20ccd2a1028e1dbc06f804f0c6a04d42998198934f0afc34381cf15fa13e40f282ed0db5269614886da93430a8496181910086041a480c395028e4a8406f85030596211c081833502ed041e2818107059523960a388e48dc31a1416386e0899f25f405d4129852604a2172c0e709ea0b92177c4cf137e1d2417792c889e714a4291851b09e624044fd808a8e1f19fc07384d30e1d26664b483ca930303a434688f38a56134c0c7475f8d1a23ca1b5c5290a3104a61b5812901890fc6342875e86bb13642b5897081531dbc1c1835d01524b221f7c3f107dd09be3f8826e8853128c21441778b8601c40bb497f8d121eb2068c0d103c201124b8c52b01ce13424b6cffb242a11bc8f949698a36069a4b3c1fd161525662f0808a92a707fc0fe8f44881f15dc2be90aa85530aa48b64137881e04da3d7c3eb01150b8e36c82e30dc11d5699b81708b8b0cf42e246758a6a04ea2fac4b10f49176e31d866088ef11dc3aa447587620b2c5dc855f07f10f1e2fa89db08f611d41e382d1075d15863d286748a331a34074874c89db014428c44d789da158404584210bb6001426b45b58fb20b2c27484ed079a0f943d7808a8607248c27a80e30b6a1774181495181921d0419b81c4929b253417d830122d9253685482fd21a124de2b384928847186c2114929a3de0c04863492389ea038c26844cf89e619fc26743f389560fca490c2ab0f31244690191fb0e4647fa3ecc9110a46146c44d8475078e1f641d749118e36148c28d889b0fb20b2a429c24910a506ce01a87de8163014c05881b30795240633f8b910b8226fa47ec4550761036629780d88d5f1abc0824131859604c45e043ef87de022a241c89b09da248c24183b081bb02c406e8aa306f22a6a44dc4471135106e31d805f089220d411f841b078e1e922edc5db0bc2106a20fc053083d23ee22983ef07610e2e420838a91ef1a141c648f5820e0712478c3e9032123be180864e8b130804456415195b629cc0a88bf88ac316242b048d991b20c0417e90a691d7075418e48e38c4642f2470cea30c463aaa1c8cf7f0c463de20a7c0a1029e0e4246fc0150032270a46ec8dd0026003473c48dd9e52003c70c48db802e004473f42eb80320baa46bc1ff130206d22fdc00500ee17ec0d64763801e1d8a46ac1db03ba01da469c1db03ba06b414f8076831749d40c548d183fa1f5c3b989108aa3057c0424339819a0ce20fac57705fa07d417e8577135e1b2c2a848cba0b6137482a488b852e222a1ded2b311961f5426c883f148a1d721b8c3bd0ee20dc20d5c60f0c0206aa09fc13f23290d961b2855f011506d60ff81b490cf007c1d94849944e0d62415c3eb079612a402447db8c463e423d8c2451f211d4e3118f74876713742898998848b188c7c1423d9e86189479e404b828e2c440ef804a813b040c07f89450765012e0258045013a091411e4751860a1c620d0c27d0d7505660cf81a102b11a6e3a887530d350f161e2839f06e11e9e05b80848e731f543f488668e5710bc395871303a61fa40e6822110351cae217872b046d14e64d592b2882b1d943b8883b071720a439c436188aa0eba1abc36104dd0c261ab86050611093e2ac8538840b0de4127407f83c6073203ec07d00fe07cc494418b8716219411b4183856601da01ac00508964abc32d8183006a1e9c4a283e508fa11ec102808a8307060c20a818a8f2b0014957865b163e0d942af875588fe022a238c499000a0f2c238810b01160f2420e474f8402220a3a4c3e70a360f32396c57709ca1fa4400854914d51ca65be8fba8e3b2df4897424f849e1d5238bc00f0026385a24cc3e71549065624c81950bca))) (q (ReplayFast.packedGroup 6 0x3cea2eac5d51d56005471445d5801a00447ac43d98cbe0f6407ac0e301e90f6632f83d91772013400391d487b3197c1ec804d0baa19e40038eaa8cf301341fe800d00223d640f381952182250401e88d902f62daa2eac2ab0baa19e473186b3800e0132351c6231d4519e6026801111c5197e026865f2056005c007904d09f2395a32fc65f2216013432f866d001e13e474a466da216005c8ad465f8d46013433c800f0cbe19b427c8ef28cdb13e4026800f0cd9197e1fe865f0d660fa4089817b05fe15f444392d08d6701340078eea8cbf0ff432f46798cf21a8e8a683fd02261754155914a8cbf0aac32f425584aa445a33cc01723aa005c1fe81130baa0aac8e9466d8c463b7a32fc1130bab05ec17f85d48c5b188c8ab45d58afa258a2e8c65f238d118e08283e18386250c0e240c5a05e21a4814404d818a04a4026435d8d1a03a41ab82bb0a32148c28d832b06fa078c415808a818b013407483f1130203145bb804d01d20fc41fe835d02250316062804c86bb16b42d2435386a63d1207ac4f90e9203d212bc67f117613dc14d82a107c2153a07acd4b09ea2d44983867902010136120804d0b4a171c12b83970d124c5407a408f906210cc036808f1451095e1cb8689262a4904143924881eb134c34480f5003e2dda07ac62323a603d492a404d848216942ea801904ae2a440268bb91d21095e2ea8019003e095c1ae83fd08c6067e156852b153212242f28303033d118e00f8623209e13e4516435d87fa01343368bb906063a8a12bc5d5003e18b412b801906b90f6658881df05fa0f621aec6230dd9095e12b899916ed095e12b85d10fde20fc311914f06ba424212bc3fd0c46095c15684691162044a12bd02f08c6095a316c62d009919b65dc8e528c5b0e7400c801f1772394c29580e70dea1d6c2ff862b8ace04da2e8c6230ba117562ea862b1522461c315c76d0c5620043f4862312d2218487e462b8eda20043f4896910c243a22eac04d1522188c4b4925e8ba3453c4bc92608153002c29580a8807318ac31680388b7f20043f482fd10b90d7629583cd055a0f44234835906ba101a2dbc63f0c4116b628c88450a0e1c220dbc1ff036d158630d86da89d30afc4d4448389d2120a26bc4e909ad05162ea8144833f2a640cf410d89be04320ccc2c7033115361cb878a829f057c0a742438892176a102c243040909c60708270894b17f425244af81c612ba083c107258513be3518560894f17044a8428981c20a22245c5ff091510de4d0837287b71124455438f87362e8219ec43711b90cc606f85be858314d4160422381c2088a170c0e111150a2e00a85d084ff0bb42a6419f81be19b20c6c19f0319090607183f0842b0bfc413858283ef286c8a740f583d61052062c0e90ebe0a9428c890307fa141c089907906363fea026c1f707fa03a43af82bb0a32148c28d83f112061a3407a83cb0912249c50c84a9094e25043ae821505c209fc02681e103c60a2c062833107b50856074875f05760acc28c85230a360fc4481868d042a23940c492d30cca015439f833d01090856074875f05761a3447282150c0a08ac12085ac842b07344278381049216b207ac5190a3603a43af83f115d2148c34680f505c20fac04584a509de1aca07ac21501d21d7c15d82b30a32148c28d83f112061a341fe80f507d62394045834d8312098c252866481eb03a43af82bb0a32146c1f8868d07fa03d41a688e4842b17bc10f4189871e062410a824100fd12962db82650eb90d361fd8609094a0734427824907020d32252c3fb0c1218141158241069b1cfc57642e185c212920fbc3fd230e07dc29592c908d2044c41b88b1228a074c17d852b0e1e0d3492748b18b062d1c41e8221252222c20fbd18707fa044c83c81f71463038c1f885a483ef0bec0fb924a945b396c00c8fa294570aac4b34a2783fa06ea511c01f207d288618081f68e371c6c718801f1c911c6e00c801b1f3111e623c871a897325bc25c4a1d85f6044a50bc01307dd26161468f7c905f15e417d8a17105e26144b14a1190aa2a2a501c1fd160127fe8c6888f232927ee1468f7293db0a347b849e9809e4a824e8c771108210bc4e88692837709f40dd49e7802e004c7a849e396d207fc54b40ef89ea03bc22a80be895f13d425746b58d6a468a1c3c381070e225a1c1c52b07050df6344837c93ab49bc53e49cfa48221a492449c9907e0d3a4e3c275096d0d1615784d9059610941a249c58d061b724e0c03b20fd0236046865a9357444401d902292ef3edc00a8ef49203446400a8f368d5f112499b44b789b212dc35747958b1e1a243b5441f8896107c3ca434784fa0bec0ddc347037521960298118903f136409091fa8f5b005c4bb452594e2479a28ec50302410fce1f98084895f27ec05f43ef83fa207a177c2ef0e9214a417141cb879618a42f0860f0911044e089887282ef074c0e5411387de427c25788470226149480c851d02ee43da292c9a721610fbe84f84af108e044c43986830dba0fbc28ec4f91cdd0fbe00790eb03fe40644c981b78faa1fa40db886516d10d8634184f50f5a1dac292851d0b0e02941f78360895f12bc42340e581ca150a257c29510e505de17e800f135505260c8850301be4bdc48082cb09560fe43038149095e124c0b78176936f143c1b649b381ca) (q (ReplayFast.packedGroup 6 0x141c28d811b04ca11a40d24047821201fc5dc803f01c61f7c02383cd0eb6352c05f404780fe0424071803f0fbe2ee402385070a3609942fc800702362ad42348829034b0f2c3ee83d10c122dc4249404780fe04245dc803f01c6352c12b87df0de6011c1e6875b017f4c24303855f0925011e08480e3007e065412388d9007a1f7c96985f30a0e146c13280bf034a130c24981010c12057c3ee846911c605ec08d8ad915ba1b1402341a5872e18844e6863b0832104c045873b11c612741e5817b09662b6456e8ad515ae25ac5668adb122e15542e685a10c86069205fc585017d09969809306848f096401f420b8d1227c4961837309ee048c3868aaa831f007c17e859d03131da44008548807f063c01f8241244901fe03f810b031200fc03f82ef2449062603f818f02171f642da83cd259211ec085407f8416062403f836b2009082e0c4859e83c31f7c31b418980fe06240f0820b1206427c2d6902a841703a41f887df142624020f0c18900fe031c48181e1002e082c87a85ad2111082e0f080171206031c16985ad0bf107860748903018e0784860904f0b5a004c3ef8f5883c3240c82680e903c216b447141e180261f7c7aa418980fe26040c4418f807e034a0c4c03f225e044c03f803f076e031c28c81891fda18348dc80170b59062601f8feb00fe146434680e906ae0a94283803f031e005c18d8188833f48b4311921a831f188c8d841858c46492a077d22501a7188c90a407f80fe038c1f8840080ff03bc069839700fe40ac29580e715320ab4005847b082e25c4278820a80ff03bc069807f096a20941f887df030a063c00b811f0f61063e82690bf1eaa26640ce91d0830b422c87b8f9313320bec00981fd03764972077c0ef1f8203bc069807f200e038c1f887df200a28ac77f411f83fa22141528b0a81df034c03f80ef023e445c07183f10fbe452c79a80151269047e03f80d301de047c00b80e3003e0fc4001870b252e4a441c9827d030a113487a418585fe203c4fb856b0246496a08fc0e307e21f7c8e988d91eaa0aac0fe879881df038c1f8914d23aa497c87b801705f6247a069c0e3022601fc01f80d301de1d349648a990cfe121c2f884d109b244bc01f80ef079a0f447f591b5002e0d6441491750ffe1f5c5c7839304fa119c1c18ec481df0edc295819e81a70fc401f912f01de141c3a692c9153219fc2f884d109b23fac89780ef0a0e0f341e8801f01a62ad43b6882906b2454c4bc91b681df3fac00f80d306361db415287e903a208840778b7522f503be155922481a7005c8da407f84b2038c1cb807f001502fe260849280ff0154071807e813746d40f5921c80ff01fc12c803f01363fac08986890e9a063c1f88507007e1bdc832831b054a029657d81cf0ce62b1204dc25902261a240c7807f007e41947f586890e9a148c28d850702f6007c18d8761054a2bac0e8811d061204f42f580bf014a099438c407f87e21a24479803f04b21a243a6811f00fe061427b85230a360964344839706fa022c1f580d30bd60f2c02480f9143207840429315042e228c196871880ff00fc12c80ef0226047c344874d0a46141c05f84d50ad60fac06985eb01360f2c4cb813d08be11a4336807f03a2088483282fb164501fe283803f076e0a941648375054604140af807f033f18340c4c62320c1047e00391b4813703bc1f580d30bd60f2c4cb8049027a28640f0866d013607441108605042e1544123409b854a0b2404d837502be2c92077cfd5002e3eea04dd06500ff00040bd8651023d00fe04d80e9007e4b4c1fe8054809b0f9447e403f87fa026c01f80ef09e5011e000817b164e055a01fc03f013603a4346804d07e209c400388e1001e04ca01fc09b0252026c34680e906ae0acc15d85190a46146c1fe819f12be0e0c1f88397007e1d744e6808b07d6034c1e585b7008e10a40c480f9010900fe04d868d01d20d5c15d85190a460ff44a08ae104c616e42cd892702020a3c1e5803f00fe0bd4042419f86ba026a0cdc7090cf1026e120809a8267203488b40ef81c603ba04dc19f095e18b45dc804d0cda038c316819f06fa1a2402683fd0e9a134c28d852301160fac1e584a90946011c4cb813d0266044c2d280e30e9a141c04d904d000205ec08e8aeb0ff61e2a04dc01720560f2c234800102f604743cf92e5013608840e882c926620bec5c383a1159504ce0cd813306ea075a316c827033e134c02686b30dda18b438746ed8d66038c0cf8689009a0e5c3a693150a0e20ac3768287209520ae8e980010556238c0bd82fb1189196632c892c8f170bec4fb91d285df1a14177419f8482067a1ecd11b001e3ab2054c39701ce02a20cfc3d907fa067a008c78b002e004473b478ba1fe003c74443d98f1603d43c58bb907b2209e02680071fb11e2e3c584f907b23f041ec804d002e3f6231bc977002e18da3c5c3d9009a197c1fe875f0e92079e5a881e708aa2504045852312451d7e0038fb7001e38ca32fc65f001e004c708465f9c5e003477a43d98cbe2ee41ec46eda09e004472d43d987b2197c07a804d000e41321ecc65f17720f6432f804d0dda3a6c00880f522bd1c3e8ae80111d311c2600880151c2d1bb61ec865f0dda03d402683fd000e429c0ca817b0afa079c01e88d912822b52376c04d000e03d433cce89001a) (ReplayFast.packedGroup 6 0x640c5424583fa0912177ced90593188c77542af807e0ff4156cb7d0225098e0138ff282af0d0c8df4097804e3d4442f8f7a807f00fc013913a807f0ff4089803f012e26444c98824807f00fc1fe8113012e003c405883703a60bec18e899103fa264c01381570f860aba0abc02701cf3e7c7f782950e5d025e1fe8253004a098a01fc3fd0226094c0128027007e0d0c75091150e8e2a0a049c4250eca1ecc972817b101e055c1ff815f0f4e025a01fc02722760ff40898253004a009c07388db0e56217c4c8876d007e024c2ce82ad055f3c1c14a8390855b0ff4089825301ce2644013802511b61db404988ed051a3fca049c2fb13221edc398872b07fa094c0128027072e387c768888f1daa15f4458815d01260a3471c403f804e3b342ce906f052a00fc91b42a390da0a9403c4263804e3b3a033c1fd00262344499843b10fa1e24033864c84af051c3a283cb09522b920b4c45f243d019e0b4806681870fa401389db01860f2a122c01311421b0a120c2a108c5030e2f086290c1e030a0d2c1fd03dd00960128bb9022505362bb842f031e28944d8412d898a2242047c01f156a2d2400188410fd21e1404740d782c6202416380430c9100fe311803e8187157430380d6804b13e4061802522e903d63a98f6e8187009406180f5236200ec830829501a6486207ac025018646d401d80f5052a419207ac0250975030e01280272419009627c8bb90186009407a812d017a0a342bc910b137a3d1a096c0c3015103d6061915a8197005437440c396fa2ee401280e7004e0d0c17d883703a6009c89d80c3130902c6013913916ca3dea01fc027226e217c9174025977200fc01380250dfe02c405480cb052a03d48878fb5203e2cd43dc8a6f102d03d614a8017025a288c7e740cb804a1002054c0272301009601f80b116fa009c7f9802700f600943f1913f05fe02a414a8195204e05ec01e8ad48153009c4cf4025804e01ec01280a9052a005c06582ff032a00f456a88b10126195a065c027123241d2012c0270afa03d414a9075002e007c3b292e50e161ed45a487e902f615bc0128a07085e109c1ff83bb012e08c4065879305f622b496a814d02ad03d6013923f0c4648ca058c027007e20cc07385d122b60a5459a87b91fb2475417f8817209900fe0d2803f01620a5407a910b007640aa0d2c03f016203d400b829516fa3f3c1cb903f003e2ad415788c109ba27fa07ac0f5007d04a63dc881681eb2df48ad403f804e44ec058802723020a5401380e7002e00fc4608ff3156a41c201fc027002e0a541cb803f111e3fcc838843f2471039e01391be816302a45be84008153009c318403f938248d2013c0270a5600fc49d80e7016202a401340e78606009a058c02701ce14ac27540478aca0b8a013c241008e009c05840cf854a0d5a058c12901ea011c05880f5048a069402380e90d1a00fc14685d5019e044c12b8ec7226641a47ba801b07dd095e844825722863cdc2ad8e8684af095c180857d0dca3e42122c1a5223203d4755904f0036003c02380e90d1a00fc14683ef1eb104a60948046834b011c0948a1301ea011c05882a3034a011c07a801701d21a34156826300360fbc122426384c63892156c03f072e235a151d04d008e03a4346803f01ea1a8c00d800f07de188c1468f5284c70da40694205844e08140e640cf81d21a3401f851926720d5c15980ce816300fc2f9847d0a321f7430480b081eb098c02380e90d1a00fc28c88450eb21fb407a851b0a460acc15d86090699098e02380e90d1a00fc15180f500a611f42c2826308390a8e074868d007e0e5c28c88450eb203d415982bb0c12129403b85b70b0e1d420c7c015031d091e07192f684170bf417d901c821700544e840478416042c2578046841700fc105805308fa266c49d81e70c36148c0588585083a098c12381eb0ba1091e92a86232481082e20082d3007e082c151922521ea474c92f883705f622c42be8469048e4b241e58f910a36148c02785a885470a8c5dc85f905f627dc4008623238e167476c42a38556082c08982fb13ee200401f87990ef607cc31180d30442450492591c70dee005c389811f084a12347c1420b872e1a2410593150546489487a91d32492495417d842d088a2dcc775420b841600fc08982fb055a48948e9925b2296067400b897913261c4c3bc8f9114163baa156c2ab13ee1fe494b877b0442188c0e69141248e194c8e3420b872e082c22f82a3244a474c92a885f22950a8e31180d3050e4902147d03110363c3212bd22d24a23e5c2ad8ef281eb03d43a641e78c76266a07ac5230a3600fc3d786e680ff01fc7434047807e1d2407184f901ea079c1328046848f1a4c41e88410f6a4a4453b418f885e4a1c349411b932606da03fc85f1dc9011e37b85e9044e08a435c8896807f00fc094807e807f28c401f810b0236011c0c780e705a5063e08d8047007e01fc0c782d2834b188c83c418f8a562a6415686f517720fec23d862a808f0904023411b8d0a14a403f8a53079a1b6454c8bb909160fea05fc0fd07c1011e123807f1772011c8e98007017e43f4859818f1ce502fe03f8bb9007e011c8e98007017e00140f592550c7608d41c784cd079a2d8c21040bf80fe2ee401f804723a61f7c05f83cd0eb6181c2af8936817f001c55a88290212))))) (q (q (q (ReplayFast.packedGroup 6 0x47c8c0411580fa155204fc5430b2d01f604f807d051a27f40898115002e052c0d3857b03ca1c040a688bd166a0f443dc87d70ee618cc2bd830116ea056c11081d9039a229438381d3115206e442a8275096e08720f2c54301dd069e2a1819f0e563e4a0a5c09f022a01f44fe828d0296005c0d382af029a3d1a0d3d175023e27ea0a5c1130aa200ec2ce8295055e067a08ac07d13fa1f8c089828d013e16a42a181f706322cd43dc83010296088443a815d034e3cdc8178587022a0dba0d3d02b0b363cd20a5cb750ee62cd4897407d834e150c4fe807b013e12740f28113045a15ec180814b24e2477430f88e900fa26cc1ab831506aa0c3c19784c6845b189c2bd80170a8601cc1c192710c3e26cc84441e5834e480c2a184ea836b0efc40041a793fa01ec04f803d0e86069c50f8113129a23a40da92711eca005c08f86e522c106d68f1916d0dca00ec7b589e920b9069e04f874313fa00f403d81a7022615ec18088e924e2005c0da8f730a2a3d1a0dac3c1023e45d20d3c9fd0147044c8cc8515244d027e04f822d051a27f4089807b09e6028c8ea91b5166a1dcc18081a51ea9028e089828d0a8611e427c81e505660af415d81a7036a2cd43b9878f0af611e414680a2836b044c2bd80a304422dd43f480d305de264c83440a3843e021c0e68871158e0e04124830f06022d744978bf503fa07fc05141a789f2044c146819f0af222f459a93090ee6069c110828f10363e5c44f8e2a834f2cd43eb88bd07ce087c23c828d039a21c40e98ac707020924466889708d212040d3827510de0b440da81010b8a170c33284af0a264962279c09f045a27f43f18319222e150c0898b350ee61ee445e84f903ca0acc15e81f726121e3c27c847902260a340e68ac7119a1204168810102be1286180815a863327f4897422d813e27f4116811300f6150c18c881123aa1ad42a184a111ae0e0a250c61f136614f4279851111f10c662a187c30632052e2a183832402052c180857b002606943f487b710aa1db40ae821d02f20454283857320b10e0e2a180ef07821d9a18cc4eb240508b62b7809f8b5a0e0c4fe807b0b66044c012828d007a027c0bec301004a05f4532831882fb1c5c79f8e8d22e207f4475409f82260bfc2bd828d0a362df44c885070f6e05740bc809f1e9e16dc290409f8a36264442a89570a8a0bfc2bd87b702b616ac0af815d0ba6056428392c9010e4bdc25b8a7d0156027c10f887104ea15fc4978bf5045a0c240be84a113110e0e2d689fd0b6a16cc089857b060216e42e685cf0baa454479e81fd034a2cdc3f4842510aa0e0c16545d587823d1a2e7c3010af6458479f91530026069497b80730fd240dc42a8031058e0874053877c8b9b45d48b483c10c4e3d221e0c301002606941e087e88b730c042bd89910f6e20fc42a815d02b6056410e895702f216ac28384d90b7215a42e785150b062e94212848f0b9a0b2c7a645cf8af60c040ae85cf0a22045c4b38f5c8b9f3c144e383088b73264442a821d12ae0c042bd87b702b616ac0af815d02f2056441f85b90a2a160c5d2848f1eca17362a285070ba605e44b3819d054a045c463813b19fd16e62dc8f5d13aa06922dcc5070a22143c8348f750b6f04ec15289668b6716b44fe85b30b6b00f403d804f0f86002c46c881111d116ce089919905f63e4c0098b1c8b5b1d0c4fe85a9822644bc5be910a8b3f43fc84a851b22351676835872b1e19166e28985868b2f130c2a184a48b0f10bc4d845858c4e3e5a2b7c543093b2bdc3674445888a4412065d1551e82127441480ca8aab2bdc88f4551a21e3d2c395917a8a4341147a785211d3d1526009811e8a6b005c0098f5483c73c2c08f908a808b078c022452d8e0a45a2295c5430c6114a68b7905f0e8e3af2291c03f230114860fe890c8a3708744648851054a49bc446451990a249bc4494417907e26421e0c83f10aa1db41e0858280fb49c402780cd11d201f499884168a2b0efc4c844f38c4e413a278c625249513ae313925e89af155c30143f187320fc2269c11f1ef90c4e26c831284d7068c11741e5839e074457d81e504520dfc4ca826a89a318948e244cd8b3a24ca262c3010721130e4f791ec8983006c0c544bb8a86068e31381a2895f421483e89311cb912a6011818a894b189c91d44a3a35a1aec8d2449da2aa23447a043a787a60e9a23fc0530c0211fc553448d850e44f2062c0c52049122e1cb92cc81bb11f402984f903660372067c681019d121e15e80a510e9120e23e84f9036602ba233d12710d2448a231c01b0689113641a83e9089a0f2a022c045260201da10fc21f04a21fb2226c3e90e49111601f9128887f0f2c16c87dc88532df48994139858e04e220dc2910a421b7a04cc0190131064e20d81930b66017a09cc56902724c040eb441d8cf61bc42cb43eb85fe205a1afc52d006220242b4835f07d51066938833c874314b401883a10f3a15a220bc32f061d0ffe110851487e318ec38843eb8c0a078a1d0c52d12290e4e152877e8133003404c43919472003495e438f889218ec344815309ae1804241438389b2255a1bec67f07190466002811886d711244df4369854a088a1aec4d902a50d3606f82c70c910cb61329301058e173c404431d9c7e007c72b416381be058c29a82c70cc50c260fe89e08607) (q (ReplayFast.packedGroup 6 0xabc196834d060a3b0c90e878d20c90c1675f8f6f20c2003c26042ed93220a8c4c99062859f0104022830d055e03ba142c17f008a08f44d3910a847b0114020830d173e451a116c22d220507de5a78260831b284c214417f8082011418681798e3a044a0b2c01705090486009800f1c3d028e0519072819b189451b40a3a0de21a482f4045819a01140518543045d045e15f81d1039e0c142b082ed0b4d028e05180cd81c20112051c4bb008b010c0519169014605940228041001208f2022c165014605e408b8b170c4e1adc0848023232e20148ba918d03ee07fc0c6800f1d2a03343ac890b008a088419c81ed084a04843f441178082002431e93230e09028e0b280bd000a021c0518117059e36148cf811305f615e441789910f6e20fc42a815b02ba11041a7881d02fe12f2167c113132220fc42a82b392ea4772154c167045d045e0f380a382ca02f400480410c7a4c8c051811702321ad208bc16501460024020863d264602f435a816501460024020863d2646045c20f858d0e66247417d801309ad028e0208117014602f400480410c7a4c8c08c828e8147002431e9323017a028c147c62723a5028e004863d2646163431380a321e9045e05e800515ee444484b832505f60a3c88e8579105e0a9444c81d1022e088497c428f8012010431e88652646107c893857512410a160078ea082cb05948f481650f210936468842f080508f60b38704845b4424143910c8433004c2198121036d07de8c68f47002610cc0c583c3116505960b2916902ca27620c6c76d036d05e657b910082cb01044fe811302ca07dc10c818d0d061b742bc82fb1132264407685070f6e21540ae84bd02f215a4116803b234d08b64659042824320fc22040ed8af2048426c80ed097a10944288435116d08664fe81f723b906360fb822e82cb07dc4fe8041022605948ee818d0af20bec4c888990f6e20fc42a850702ba110425e8179084a13642b482cb0432469401d9056843321b45588438831b15e489182fb113229fc2838f2b0f8626ac8888569085a05e42084165a3ba119c10c8579010e0bec4c8820b0dca1edc41f88550076056c0ae84411562207425e85ab0ba6109c6d88545031a0d8c0b242198f8615d42bc82fb13222c043db885504ea207425b84bc8417469443491aa83ef27f40f3c1130a2a28ea0d3c017001e3a7a0bec1fd1ef9052e8e88a271ea9028e313925b14e2495203ec3db049a0182020c07d01c201f402080a302fa069c0fb81e7004a052c105915522de1eb4747872b1e82037c81c89930036283c3f48a070f66109450086ff0229082e01f8343235d07de50491be834f44141a19114814701f4070804100fa05f405184f9088a037c08985230a51065e22e878082fb0104021c79123d1010603e804302fa010407080bd1022037c0cb80250226069c8199153002226bc74441a793222df474f89932089065e05e911321fe1cb488d404180fa038403e804308fa0f2c49d850703ce05f405e819701be10f4020915b033f146c85f4041817a23648af90c3239e0a8c18380411d59065e05e859e82fb01f4070819f00fa010c0518479034e065c157812f169e044c130817c832f069c0cf807d0086028c23c80ef01be2d3c402849901160f24089803d032e15ec13082d1059611642e185c10432103427081fd1209069e03e8043014616a20cfc07d0086028c0cf89a7244e0abc8cc419f81c2067a087c10f05dd067e0cf812f855e1002051c47908fa24ec24183cb08e21564097409f84a602f454e8b750fd221542e58756808701f4070809f00fa02f400280870086028c8d68d8522a216648cf85770226264441788a70f6e20fc42a815d02b61014203881d02ff174c1a585ab091e069a051c07d017a044c41980bd102602f44c8851510aa12fc2888a788087082c051809f0e8601f40fb8ab700f600f40219168821f003c23140438602229c4c884d90f6e20fc42a8bc10596057410e8425174a05fc4c9810f1d5e27ac02183068417028c04f81f713b201f428a899110aa08742888bae83ef027c08940a38146480a0d3c1170a8a0632051c09f014504560028301050a0b3c0ad409f80fa038404f874300fa02f408a81a711b2456c02b80bd000a0b7c85b857b1322229c3db885502b608740af854503ca114458a8e9d13261aa20f2c5ab234a128c0d0827b0f8a139a0d3c115013e1d0c43292af09b2069c0f2894d2152459c4ab81ff0f45079655792af09b207fc4fa8957063e0a120d3c09f022a4abc26c88a710e5045603e80bd23aa466404f8865255e1d0c27891fd21a229c42819206813f1d0c03e80bd013e04540d39151214e3cec2bd801300e627720d3c0bd0a923d5208ac74310ca069c296823d22d2004c4a98115110a0b1c81f41a7813e1d0c2a48f65034e3c7c785857b142226420d3c0df00f9027e03e80bd23aa00f43a1807d10ca086404f91991f26004c0fe81a7110a0a943cc894d022a082a0d3c1fd0026275a04fc2a901be14f404f920303fa0454848820b0a1e2d6a08ac0130951027e2c28f6a80fb01f404f828d13fa069c08a41d98a4648320d3c52b0296148c8b785491ed9052e908803f2305045603e913a813f01f44fe8113022a027c01e807b029649c491e8301034e287c47441a780f60c04474857d0fa5052e91e8f7d0026) (ReplayFast.packedGroup 6 0x1fe7ec88152005018e03181b30b1a197c10f80a5054a01fc0f986af047101fe43f879905f63eba01fc02703b2049c012807f007e03142228ebd034e006408b845f1486482a08bc027007e009475e822d088901fe0ec8127004a045c099845f055a01fc00c9113000e1db411e407f9cf239f4741800710d210b403f8a0702c6007c7234133824e00940998019055a444c0038771222610ac8984133804a0ab473e411783b2049c0128117040a117c0998112822f009408b820591da08f20a5c3dd09b22b9c1754117855e045a099cb7d034e18447604127804e049c89d8127004e1f7c4f38f7d03fa04cc338923882670d1c86e4127824e04cc33887df222e452479a84dd002a2b4455a902b01ae0bca099c671222e04cc8a48e8509ba006456941278ce2049a09fd0bf1e3e019c8754127840a1f7c09388151eaa004c435814a824f1f7c01391d11f1e07f409f814716f6095c1c3861707a2272c26c81d3024d081610c88ed10020294152825d05f6081422f87df11da1f542c8892b21c508163ef820484331f7c05282a5043219c47744219902a1b0c70c41d9804e076401f8219241908b6377920e8433009c03181b30b1a44ec01382190dde48e210cce691c3e067476841d980c607640bc822d043108f64c88112845b23b440080a5054a287412e4219855e3b0a0ecc0630366163405282a504320764742800d1e69076600781d884330294152858d0366081474280190eda27e484f420583b21bbc476880115e209720eccee90d863892052c0a503a106a60078278811b001458f844b011a10820c1c0050c7a20d40d4847b0e4a0d94483417f817a46a2097cfdd017a3f4a08dc017001e3a7208bc0271d3e3af440a8ec480c71134012403789b20414081815f027a018c1cf8036821f007c00d8e34812f025c4ec40b1885e0a2a04bc04101c62bdc058809700820e6c938811313221a84069c62500263e0a058c041008a1b8404dc62520f1025e020839b137101e6013822e808b0104013826a8083010402280110c7201e404b848b0c61025e0208045061a076403cc041002218e4022854d00820044022845f061a01e404b80b101360abc186864108be1a0c04d80bd0e560a341a940b1808a025c03c8041002204bc186845f013745d440a9222812f01040228011012e026c4e282af22b5026e022812f012f0104022830d0022034c4e291b480f305fc8854011808201141868079012e1a0c40280110136043c129854309162bf415f87ad000a045c0e881cf04da08840e98275132a1bac0dc80770faa0cd44f1920b237a02c45998712821f00440208045061a043c905803f22fd043e0228041061a01e400880c5012e1a0c04d8025052a217c75e84cd20bd03168d7803f22a9026e14484448023011404b80410d0601e4186801101360a2405e91b3055a456204dc09b00f201141cb8041061a025c2a18025083200440628295021e1cac14682af1e89043e0128ec120c6006c0c589ec813701e40228041061a025c2a1801123660abc8ac4011808201141868079012e0a54062810f01360e5c991868300220afc08b81d1039e09b411081d30ce9004605e802502262df4008903302363a22087c0c5008a025c020810f10be0c342a18025052a0a340c18e8d099a40da0c1c295061a1bec40a81831c9e387401d806683071bec15180671ee5043e0878079008a0e5c020830d012e150c0128419018a0a540db81831d12264c8194183855e0112087c079008a010418691b4818b011403c8041061a043c0629146821f02f488980e1055a43fa062c0c5021e10b403c8045072e010418680970a86009420c8295140e05fc73b801b203d043e03c9116818b0114020830d225d025e03c8041008a0c341cb80c5047a043c90591bd055e1cac8bf88d7012d043e11e80c500f20104022830d241a217c14391c0818b01e408780c5017a4732062c045051a011406980c500f2043c8e6872b1f15043e02280c500f2034c42f85d081a70104022830d01dd03168a38041008a0c3403c912f10d2446405e842d018a00943ac868b26720d5c1958182818b01e488c804500820c34897807f01a608b413780c516e6450a069c041008a0c3415640798082011418680d3021e081401f8219134e00948bf8e8f001e01e40db82c7132640e210cc0d30c6108160698041008a0c34906410f81a60104022830d088a44a489c89a70919034e022810f134e0814157918d040a011414280d3021e269c15780df09f2086438b81b7059e3a543c6903e859f3a444c9903a843301140fbc47903ed0816022810f0082269c186917500820114142830d243a011427c8041061a3b0c0228041061a0a8c089410f808a034c27c800500820a14186821904de044c1028871044203bc167810f20fd0b3e2bc81ff16d214dc3f48469107e215496484410a0e12e210cc12f01dd034e0208045050a0c343e182cf01a6269c24c8025065a0d340208045061a0094183871712a608648c2903d1d2622bc495421980820114186802504323d0c70b878d1e0108660228041061a08640894307a2e63a348b8878d206d034e0208045061a0a143e184f9059e100413780d304de1a2c4e78b770fb60bbc00d8a1681a7034c90c921f1d8e1e3483443058026003c70e42cf8f8601040228285061a094c01282cf0932))) (q (ReplayFast.packedGroup 6 0x1fa044c05107324b8203fc039007e0bec0409203016e1f7c044929510021ff43db926f00fe11442a9856b022901fe044827d094602f403f40b7a4064abc26c88a7008502a64039294811305fc8f54081807e00e490185491ec9019e950904280c711243c0405f8ace0fe201cc0631f9e018c01380d70072017c012806722fa45bc747808922aa0f7400c800f03aa045c26585d9140e09a417584d903e609d421280b7027a040c0028080811300940138e8f0032003c0ea916f09961d943b181f30f6645fc22e826707a209a405b808502be044c20784a080cf018c06b803900be019c00c800f03f645d2033c0d700c600e402f80251d1a3a442bb86231d32044c14a8b35060204a4724405f804e052c8c0403981ae018c013803f00720e7402f8025011245f48b780cb07ba3a3a02fc063004e460401f806301ae00e47a38017073a07f44428401058e019c05483f1231900e6013805f004a1c5c044917d1e823a3c05c80190071022604480ba807307f449587cf0fa21e0c937803903da08840e6887101aa0944124892481130064012871703f645c479f81fd0995017e8ad821f00be254c0998e950e2e132c0444133826610020b1c857105221220a5c1b322b603b605e87de81af00fc8cc8063807e018c06b82af1fd6009c07680170686047c3ef8efe81db087c17e80ed014a0a943cc8967029606cc7ec414b8472017c77b40ed8b4a04cc7ec40d780c600fc8034063807e018c06b82fd01da003c00c88ed031103b61578063004a3b0a06bc025004e0abc90d8ec90bb2003c0ea86ef04ea132c91581fd03fe3ddc910819723760d0c0a5811680c700fc0138063002e0d0c0b180ed0fbe134c01383430fbe005c08f8f830fb6035c78f803b03c503b60138343002e029415282fd023e097440088ed01d9058e0138343002e48f492587df1f2607f42658eed21ee0bec01d81270a72422c1d7870280c7009c031819902c618c409991be82c70bf410f81630266471c0ce863b07e2474413e824513c23d540f9899c833b365c17e91cd03fe1aec3cc827b054a074457d8ac50c0a4cc410b8b5f16c219a4141819e8333029415282fd04ba1e644b3880103fe23b47708ea709da3892031c21f23aa492c0d9805f1f26495c122806324ba23c4776416389f21742099c83513b6036422383c6825b0bfc2bd821d025a0972097c01902c504b61c9815c81db1f7c7124063801e080c265405f872e18ec224805f00c20b542ed403f80c600fc88540c5801a023a031c063007e45a2054d03f003e290c8ad4063872e00fc03180a9018a3f1442f8fcd0c724c8c2b840c587fa0094718800f1f9615c44e284991f9a0cb4498834d252e1c6c00140a9807e02a4031803f07fa03140d48112818b0ff405dc0251d29022638b8e9106063d0a033c017232a40fc00f8b2a80c700fc8ba823b080200fe031803f2249018e01f8fe300ce00fc031808901c647a2044c113132220fc42a80bd23ba25d48d3407f8a4a47aa031c03f00ce01fc0448063022608bc4c891a7002e2d248f4835f20b102260968113045e1a0c36e91fb14e247fa031c08900c6046c0898eb500322e3c5318829234e47cc0ff881f0175022609680638226018c75a407f80ce00fc8ee807f0112044c17d80ed0af2469c28f91fe8113469c00b808880ff00fc033807f23ba031422e82cb09b2044c2bc889d0979031601f806700fe47741ca8089001e3ad408982fb0af2264411787b70332205c82c40898d32044a03fc067007e01fc06280891ebe0e6c7ae82a90339022601f80c500fe019c04491e90736223c097408983fa04fc8ee8739110a1e245a48133085e093403280890ed904b619391e8818b019c062407f80ce00fc03f812d1ec906767a6813f0aae3d8c4348f69110a290c163801f1e0504b60fe812d0cfa04fc0ce86390e6e2214152898f0f31067609f819c8267082c1639042825b04bc7b38f4d04fa04fc7b081330c461fe44268f690d0604b4190412f827e062c00f81fd027e091444291f520b6188c163920480ff019c01f807f1eca0e54097419d82260bec26b412f8026062c00f81fd0026223c44291dd23f6416443482c7240103161ca80550015019e01f80671f72031409780e31fb904be1cc863d018a4c8c7f384b5025e04647f080df1f3a1b547d440c5873203144b98ef882f3163c09140c5802605e47f283990df616344478fd3018a3f820bcc1790fbe3be20bcc01303fa06ec17d8fa880cf00fc03383990c7a4c8c3674067873218f44f88067007e01fc1cc863d264602340ce825902f2005c8d0419d817a1ad20bcc3990c7a4c8c12c861323da0ef45c2407f807e01fa033c03f00ce449208bc019099d019e08b87df0b1a0e6401f817907321a4437d888f216e3c5403390ca82f30bec44784d7002e469a0b1c0b904d1045e01f8116827f005c0098f4c82673d847a684dd0929049e0fe87d50fd2200411b81e904ba074c1ff41178fbe01fe8ff90cd033a3d92031c019001e0d048ff403f807e045c031807e822f00fc0318027022e05e4222411780c6009408b845f055e037c76182ed0225045e03182af004a488c3778ec280c7009c11d81830686174201fc03f00c601fa062c61100cd01fe1578fea80c700fc0138ff3007e3f0401f86fb00c607843ef807f0d22117c8008611027d) (q (ReplayFast.packedGroup 6 0x210442b82b280c300a434586dd04de269c03080a300c7007c3b681b724690186031806120f1018e5bb806182262ad459a80ee807f08cc014403980c217d403e402980722bdc01f8063007202dc06a803900e600a40468089016e004c069811300d20df427a85270c4a035c17f809481af493c538924480d30edc0344073811201ca034c68910c60df427a876b06c20b944bf858b00d214fa05dc51104390236044803903ce1e42044c0b7005200e404680eb01ae0edc05d808901d902ee47d80ba81db004c7c986251f0206841be8f8481d71e5406bc0890a69023601c80b7011a035600b8838811b023401c80d308960b2c26c86250f22492c45390e281a700e406980b6811b0e6431e9323007202dc0468017051d023631e80b7002600e406a808d0ecd03563ef8766819711bc0108771078a261a05bc0b700c502ee1c7836b0f4a0d9c224807d15f216f439f8243070213ba05bc03f00720edc473899110e501ce51d803880cf1cfc32e406393b200e2028c97d167500a601c89d9007200a4007806300a2197c3af80671c6e01cc720819706fa38f471c8ac1077e1fa2039c2fb14e24a5471e88010a4e0efc27a8e3880cf0bec3af865f001e13b471e8a71158239043f3837d075a02ea031c029001e1f1c01c40518052003c00b803900a20bec031806706fa069c091846f0ad64aec9688627044205ec75580310cb1019e03381650a2a069a033c073032e003c033846f016e0bec0ff9285084a1e02033c00f0f81018e00780170fee018c17d800f0026032c06b9295100220fc06a800f00260c142e380671c55035e71380d589ea149a065c00f06a211bc06586850c4e3bbc5388ee481973b8456087e913061daa031c2fb001e005c0398063019605940d38ea9036a4a52065c2fb072a117416584d90196059c06a8ed11d7a3b5494a882100cd035606a846f089e1b4c13e8ef081ab3b2418b8ec48197032c3138ed28197189c7638b3f1ddd018e0318351016f145476640738242145418240638c8229c456083511da21fa423789c880a30144031837d01120cf2031c05105f6003c009801700e6032c06a80b700c6388a065c3990196223c75240cb875a1474711407380a20bec00b8ac10fce01cc06a80bb816e003c00981211c56140c2bd8627157a19ec7144073801e005c2c687f680a3003c009801700e601445388ea7001e3b842248b5080a33aa47138051048d01ce05d82fb001e005c03980cb01ab0cf40b283d90dc61c5432c40cb801e004c065827d1dc213b422481211c560c4c16540cb9c4e13b477140bb801e01cc1cc800f0026005c05d8ea50c4e059c75540bb9dc218f41cc84ed0c4e4c8c714407394e22162014c03f007200a40398112805300e401480d5017600841db87711052032c07580d7149903ae1e983a706b210941ae40cb804205e406580d785fa189c20581ff01d5032e1be90c28177035406580388053035486e80390052035405d80210ee220a43b6880307aa02f43138b3b1266035c075d0f507e243aa06bc0210fbe062c79040bb8042398c00192970e164a441cc849b148639c4736888f0176152473a40d580e600e2014c039005201cc0658503255e0b2c21284490746220c2658f1a819700841ef827d21e501ce4738990805339bc1ce88e70fd2032c28182cb089200a45608ecc8053140c16584490d22008447387e9073a0edc1ef8277005205245608e548053008438587a102f600a403940cb91ce20043ea849b1da2035438a80ca81ab389c17d81268197008438587b50f420f7c13e82771cb205ec597802985b614442b680290239030630d838c8177398c73480ed1c25020600e8e2c80cf11bc2c1403f876a00e601c91250072442c013803901021114089872900720204089803f007a019c17f802700f61f8c22280bb052a063205dc113032a2b540bd8b7d204902060408039004e06cc0288909222d02a624c808a810300e4040802500ce3f04013913b09f2095484f82fd0c9e146c81588230a0e051c964847b026d020601c8fc10072019c7428027003244ec79a909f001a11cc17d864f0f6a4a44951902b104604b2033c039007e453201cc03900ce45a203fc031058e04d2033c0391fc602041cd803f0072019c054807f25c22534089805500ae02562be89910f6e20fc0ad815d0b06060404a8a6b169a0dec3f386cb0e9619bc45f870725aa0302054d1e305fa044c071899101de1edc34283a120a6007c40b876d0ad6005c26a84f5233d0206040803923d1020603f803900ce47740fa811305fa15dc453899111321edc41f854502ba056c0ac8407012a06042d5846b0b920dea03fc03f0072480a033c081011201fc040805100ae0e6401c803f01521f7c05b80670c762c3c2a980eb0ee9019e05d806723ce46845c28ac3218d019e05e91a500ce42dc0ff817b040e15ec48988c30a8a079205dd1ef017a46b2054c07f0102014401c803f016e046c05d80a9161e154c2ee80d501da3ac400c82fd019503562ee85991d3a0064065c40b0caa1652054c0bb0236032c07691e71d620bf405440cb823616648d28e9d015307fc05440bba3de03b48d640b788961e02054c019081501fe01f80390102480c03f80b70c76154c2b5894d219e09f44f080a903e61c8437e40b7a406433c0d090ca80ff0204028839925c2) (ReplayFast.packedGroup 6 0x4d601384908267070c0e2820f11a9034e14d88d301a504be46a8143128d02be2df8577015d04b62bb84e50b7d0176170829701c2017427b86c6816307f40d280b10fc104862bb8120825727648b4412986b61b6a061c2010866000c3b2860b10ee49bc41d864b018601b2093c8cf049e0b5a01cc44900720b2c19d8170824315ec86a411d838a214c0e1411ba3ba29448f441178c8a216c20540dd9472080421d80dc822b09d458040eb81d6225a087c70b0eca0bf45064107853a08340e240ed885e1e6a075c69f0a15039600a89c281bb0a2c3f040d78fde20fc00a842f0c2a1a4a06acb3522e900963ef802481a705840e040cf89f629d2065c63d0a2d0326293845d0422263407e8082815311e45a780a8818f3f849388f62818704ac202403f8a064b0c0c883730f020a840b680c9007d02de17e8a38815f20fc42a840512de0a0204fc47d13fa13e40d9809f015e178c49d409f872a014c950809e814b044437c40a38e7a2fe204fc83501b9025e26f84e8812b009c3144093801a04ba048c839234d02362ff841c811320d4238407d804e242203cc023021d01a6150810680c7025c00f4045808a007a008c011003d01860138342801f06bc00740418082007a01fc56504fd00a622c85010595007e014845705e6003e014800f018e068c014800f018e01e2007c01f1fe600a4007806900c2007c03e400f80c6018400f803f001e005c3e9811308de0084946857d247901ce0f9809280d3189c030c01f005201a403080e520e1018600f8061247501a6034801f007e003c906801700e6044a034c01f23d2018400f803f001e00a4031826f20e601a42a18a8f0111018e014800f003e018400b806324762a3c2a1408990be41ba039ca21247901a6137905e80c327cc00fc00f017a00a42a185a5001e005c00f80cb001e018405e85430051018601f80ee803f003c05e80290a8600a4007808900d2023400f80610052003c0448069011a007c05e802900e61a041ab82bd211101ce00b80910e0201cc848409180e6423200fc0bd002e007c05b9201002e24fc92f408d801e02f40148543011901a6044800f017a00fc014809100d2150c9169069057a0d5c3408095014a044a034c091013e1a1c00f8091017a005c034809f802e48b44778112812302f4048826f0a8641a2048c68b017a005c00f8ab51696215c41488910122027c04a4091817a005c5a584dd1676212c34d83ab097a02442868509092e16846d287cd07de1f9204fc54302d2478204ac5432451022631380888123005c3b88162811300fc0898029001e00fc04480950d7e08bc35f800f017a00a40518090812b005c00f85130766027c0894089801e00a404486bf0129022634580bd002e007c5a5808880c348040729058807f00fc0308ff280fb2554072923a80c3018401f800f002e00a483882bd110a1c540be4061807e003c00b8029019e189c030801f247a43740fc830100fa07f4061880e80c3007c00b868b0c7a48ec15f8409266a018468740cf807e003c01489f323d214ac0f5923b246a18ec24540c387ee3df205bc68700d30afc034409f91de0c6c1b4925c807f027c00780bd005200fc2a184e2807f003c05e80290a8600fc04f800f0052030c00b88b5004222e405b8857136e12f484484dd057a088c92d40c3802e1444010836d116a02de2bd84ea813f003c05e80290a86027c2d240a589ba0c0428c8956813f00a4007808d013e01cc16940a38d020d5c15e82d28123005c0518b2b09ba246c3f480a5060215ec5ba809126510296039908a814701cc843409f845e007c00b876524de000c94b8ab51052215c05e82b1127a027c05280b70d02028c1f787df1f1902de414801710ae0ac405e818b0fbe3e52052c01f002e1d949378003252e24f455a882910ae0ac45df856b014a1a0405190ea814b005c929818b0aa63e3a04fc8ef013e498492c8681014718ec11a409f91de144c18d80cf24b902360078029011a025613782d2811b1a2c05e8017003e2d2c044822f003e2cac92a845f24b5022605e88670a260224152831b219a43cc22f90ea81134cd43f88d0e80d301a4584400f801e00a422b81a280fb008491a82f9247901a6139806184ea0bc4034400f801e00a41178253159e150a007c02908ae17440308029134e003c039807d134e0bba030c0611fc601847ec80610052269c2d2407d81860fa44ed81b3039501a63b49277044205da030c06900c201f4044802901ca480c8ee905914424332044c07d00d200a48d380e520b2007c04484ed0d5647ea044c18b1ec901f6117806980d20184014825300fa1a1c24582c1057e150c57e89a703a2088403d81131022065431f80a5158a181432085af067e4cc44d2826d12721ab40448949013e4142044c17b0776203c1858b03028a2c1203ec06900c218c4039807d00e6022203ed089003e01f492f408985a6007c0c2807d83f603ba034c0690ba201a4014868705820afc0e881cf158a074c998826d04ea49dc00f904c80e700a42438875057a16bc30281d7066101a601489a70c6200a44d3806900e60b4a034c069005101ce01489a70366042400f80c3014a01cc0c58f9080e70a94289831b0bf101a627c848680c300fc03091a7005217441cb81670e6a07fc8e6406180c200a48f4806904de4162034c113156a)))) (q (q (ReplayFast.packedGroup 6 0x10c25a80411772068c3128ed90086050c00883b701e61ddc26c8bc1059612ac1fc80bb09b22f042ac8043096a01040888607059612ac2a081db0012059c11d848508ca0b1443c40bb8c4a492c021801101e612d4020802b021e00440218511110202ec0a183b7096a3c6c030813682870b7c02140db817a0242015c0e1230e010c05e80e122b6189401540898d3a0f942a081db008612d40088109023a0222015c02b159e1a741f28043096a01042a081db0022042407080050c46036c3488143032602248bc41438c461c9c02184b500822ee400880e1030600d40238e99074a46448ce8f490036131206dc043096a01042a081dd01c2036c023919681b7004408480e1011a45da015cacf01c2100434e83e5008612d4020854103b603c45dc8011021203840a1801b162e0d142bc800d1e8e07dc7e780db032a00aa0a1c043096a01045dc80e11d29038e31390e68087038c02140d98a9647e2046c4370edd010e021808d02ae2dba046c08d0c621264020854103ba047437c81db0d3a0f945dc80110212025c34189a5028a26b2046c631093201042a081dd023a1be40ed81d30d3a0f941e88bb91d9e050c05480d90dbe0b142fd808c828701042a08bb90022042431880970286051440288d4828b140414e8130828717f402085410d3a0f940e983d104c2023604680931ef904760208011021201a206fd3090aba0f32065c1bd039e0bd40e6408d802203840a2401181be004202cc0591cd501f611585f7029d018600280cb00f901667488b7d1d7d00a65368bdf17ea24bc4f58bf700b20f8a00bc47d061a10fa008c09b002e004482180bd1705005e00884db00c24132008c0cd0052005c046811d0f76005c8328143011a00a40ad90830022294431190e082b7047404682872111050e08e808d0052005c0709037207a0a1c820408d811a0476070903f028604748384143802e419208ec029002202bc845408d811a0104341854103b6077434e80690d9a26940a680f1005221e414e811d054e1c62034cbb900d206442b38264826323d416541258bca178c96440f18d3a0f941f383c9026100a6078802905a5022610f869d0012059c07086cd024a116404441258d3a1b340048167059605c4330820f0c362692044c0a901b2056c16286de8053026c0048167005204bc01f82c501121a740a186cd01b21b7a078c041008b23dc0224089802e414c070903520ba02bc5c24017802e0b4a03ec0890081005e00b811900fa0336013808d8136416203ec0090f5201f40208017008e3c2c044c0050896022432d407d802e010426d80571772011c04680cd01e2109409285ff0222049c36f82a502ca0804842807d21010596585908a824b111c002889b08ee11fc2ef85e308460b8a078c047000a03c41d882cb08ea186c2af88cf05c5033615a88050cf60a6c03b8667053e071415385031555023600b8041008e2ee426d80cd024a110c253808d04ca01a2040c165010104963c08016819b005c5dc8005019a10941d8808985b211d2023c005106a1a7404487c9024a11ec16580f1030e186c02386d8819b033403e87f320b503368428fa50e9e397203ec07d150e415a03ec72304024b1c05b4017a09a005c05e8a2f00c229a45c04017802e413405e800501c2033403e8b82819b40e40139034802f1f2c05e80cd002e007407080630c4a274c72940178f9605e40bb80e1002e2e5c0314017802e001c5dc8a6082f303340bbc0bd0f9505b605e85d082d32ee47514165810e008403c80191c99058e2eb826a82bf008400c8e9c82bb0f7446f41598c4e12941b8924c82ab1e5c1b8894e829f076c0e0414b80820e6c0a5414d8d060b14323414b82ce01120a3c2ef01261ec20a1c3e508a60ec2074c0e9004e150c13540a1829e02845258155149d05065c680ba826f144410e90d4826749c41cd812d9772010204bd30104ca4c24552409583be16c40df40678eb6285404a4039892200e48018133003e025c096806706ea034a033c0392006007c10f813300ce15040ed812d026e263410881ab0b4a1a9c35689a4826f179c3ee84890bfe25643ad4133803e117c01f4131871208fc098412d8072400c22f90071dfe3f64131814d1fd5025e01c900307e21692033cbb9003d00e600f849100ce279431d8691043e052c013854103ba2a7c0a1803905760b1434740398922074400f8691012e007c248806713ca15040de814b0c0a077401c8bb9095a1a44013868f052a3f3c0968fdb1c663e6c0878ef6825b01840754067807212440a586910b4a007c10f8bb900ce0ae4162814711aa050c09984c9066e186c3328137143217842ff82e280cf007c0e781dd039e24e403386d102820f32033cafb03a224e430d8605043e04b436f83cb0a5e249c50c8066825b087c00f8bb903a218144d286df0836186c19983fb026e182403340398922052c00f869100720564096415b803e15040ed81dd0d3a17bc36683e50cd6050c30d8755045611644d685ec82b3007c0178054825b007c0a58691007204b47e78097812e1692096c397003e002c0178bb9004e094c06f812d1f3e051471c412d803e401c0968fea829718e41cb93230b49051e00f81cd06b608ac10481c0828b3fdc77d810f1f9104be6a58143025e070209bcb9d0795043e006801b021d020603c80811f39) (q (ReplayFast.packedGroup 6 0x38c17d89f72491010e00782531772018a00bc625001d004e4dd800f804e005c7b28047002e004c013800f1e9a009c7b0862311ee3da2007c00f008a00bc2e380270c7e010a022c0450027004c00b80271ec9004e009800f004e274c8664013873602f40138013026a3ad4066839b017a009c03c8007219a47cc17d8a6300e62dca007c017001e009c1cd801f017a3caa00bc00f004e005c3448053002a01740a582592246447408287730b12425a02ec053002e1a240668027018e02c40ef91dd00ba006c75a40c784b2005a058c053004e005c5dc839d0d12015c0e6822123ba035c09b87e90a8d028e113822900ed014e01391a70b8e005e0139203004e033400780172249011601391a6802f2ee40794013804e4772007c027001e0bec17e90d1035e044a007c01304fa09d40078045002e009c1cd805304b202c4051810f1ece3d34091888f0ad6031c2ab86c88163096401391a7004e0e6c06e80b123b6223c8ef4053802609d40078045027e009c1cd80d90016014c08f91ad0162478a06cc0271eca043c00740a3804e0e6c05e8f5c802701140668027002604ec18480d904b620043fc87fd252e49bc0078a6b132608840e681d307da3d340518e9c81b3003c0138f6b0146036475d413b84a6004c013894c821f0e6c05e40138026003c022813f0736223c0878309027504fe013839b017a04fa09dc323002e009c1cd80c6821f09640d78a1c8027009c087801303fa280c44282a510fe433a087c027001e0e6c08780bd1ecd043e022800f0736043c15281cf03a2074c11080bd0275044e12c81128277009c09f81b90fa249bc2a38f14821f01140d7800f004e043c051813f09fe21fc0e98575039a052c1108b4d1ed5043e02281af001e0334013839b021e3ad400d813a808b06bc022413b84fa258209cc63b0d2d04de85b90111cca3c542ad90c882670aec35840e185760382098c2b7058601da090ca3b23b9027601f809c823b0e540054005800a090204ec005013902c600280b081af001406b40eb800a03aa06ec00501b9046600281b0818f00140634025800a009201bc005006d01fe002807e8223001409c410f800a1062086c0050519042e00284b68213001420a4105800a0e2a081c0050c310406002856881ff001424940f5800a4b4a078c0050c690386002810c81bf00144a540db800a0b9a064c0050ac50316002850a8187001428240bd800a49c205dc00513f9028e0028132813f00141884097800a040a044c00509a9021e002813a810700140804069800a03fa030c0050209002e002800a80bb00140854047800a1f7a021c39b02c500fe06f9306806b0ddc0a6402b8a3a00fa00bc087001d004600282e104460fd4020839b00ba49c400f40098f860016004862300c2011c00b80350306001402184b500822ee4004802b00220b243d8810f24bd011e0048623008e0014030802b00862df487a4047800a03ba01ec98d0a9e1af44f88740802f010c0b68005807a010c25a804100c22ee401580bd0022001485f8b7d149246d43db823b002e47547ec857b07d500f602184b5008201842a0811d008e022401e869d0d9a0f9434189ad03b6269400881091772025c0a2403d81064874034808300c203c402184b5008200ac00880e1244e488c17e810f0e463dcc083803d0242028a041c061008600ac0418b7d21ed020e02184b5008202bc015406980d2010c25a8041177200ac0578eec80d3010c25a804117723b0a004c043017a01a404f8bb90012020c0b48ebf008e3b72041c009013e01a40308043005602f40088083239248640c1803524a2043c7c340838012010c05e8083236208ec8e5802b05fa002402180bd2362027c0308bb9096a004400290bd002e29242bd88191fad020e008801b0012027c030854103b600ac02184b50d3a04741f286cd008e022490990d505f60e440418f6e808f011c030408384c2041c29782910dbd00261fe809f00c22ee402180e100b20184021802b16fa01a48738061008600ac5be80bd217a0184021802b16fa002478d809f0a82076c0ee84b5000a1a74057811d009a1b348748683029a26b44d2816108b605d40414009813e0184021802b017a0044004810f0176059c04491ca81770034008801b00c2010c0158b7d0176438406280c2813f010c25a804080d3010c25a804101b6010c03080bd0a82074c088811900d2472c90d869d006a0f447c48093013e3ffa034c01101b6044408c801b00c215040ee8bb900560aac02186bf017a0424002813723621a74078930900d243545c68a4905f61db43de877b001a136411080f5059604c40e880c90f560d2438c413780c2010c05e8183238d04660308bb9008602f40b48edf03063afa088c111008600ac52885f8822301840158043017a2df485e40db8056010c00882ab0a26232487140618176036c08891f9008612d402080bd234600ac0088bb91d6602bc08791d900c23d82088c043096a02ec06d8041017a468c0158011022247dc86482fb14a227dc8ec87fd00c204649378f61147247c2088c0bb01b6010c25a8041017a468c015823b23b2294486440db8c46044405d920301b602ec021802b096a4804020823b23ba294486640db81b6010a088c043017a024402184b5008202ec0158011015e47740308bb91eca03ce0878eb48177) (ReplayFast.packedGroup 6 0x16400a90d51f5600645958a0721ca10b452f90e0802b2df44c889651fd1000e0078041177200140118003002a1002011c00f0082137c00885bb0526027200ac00f00ae000c00a8041000a0e1414a819b1f9e1c6c74a80230eda010c3f482c5025e00ac0ed8373039a088403691591656463a011c00f230100560078041056a00542008295100a00aa00ac00f008216ec013802a8007003c02b80f5000a00dc14a86310ba200fc17780030b4a02ec0778b7d108d000e00a80190172010c3b280030ee20a943c382cd15a2008c4b0403f801e012c0204037801e01045dc800f0082015c01f802b03b62bec0e682a504422a4a015c00f008204bc015803700ed00fe002803f100a02ec16982ef0ba203bc00d80ec8087073c0e981d1044202644448092807f003c002805706ee00fc02182c503a208841ba8041043e094c07582750542032c32380350c36132402282fb05fa0ee446c90e91f66057473a404593be07c2021c00f00ce181c4a280fe8057003c020837f04364ba2014c00f00820a6c150803f012d007e00780190036039a00bc2fb0402045406e401380360142002c0050013003c0964005802609ac0078013001201040028d4b070a005c15a8805017604740978077053a0f840628031014e21cc0808507003e1e444ec88991475007e007811b22d10016281802b0009005e00780410026352c00480a5003e00a400b803115f6027c1fc8609096212ac021812f00f9010e0078041059600c41ba80f1006a04a439f80fb0c36197410d81c4802f003c01480411a96029400b8013024e1b7a014c00f0082352c00482c5058e04bc0148037853a010a014c00f00820b1414888d5029e032c0e1401f802e0ec45e084fb1136002402a811c802f003c00980411a9618042ff83f90322029400b82c70a661b7a00bc00f002e01046a580130bfe18041fc8191014a0ec4062829d003e00a436f800f00820a44065814e8053003c00985ff0c020fe40c880410f4a0e141d8823b094e352c06283950bc600a4209800a8053003c55980410476188436b87f110e600bc4a6891102a1007e00780411a9602943008009072a0724097816706f20b1436d861b001e010433b80cb153d005e0078041002617fc30083f9076210945e0838500120e5405f80fd02ce1e9401c81c503e600a47b280170f121fa44a681ee802f071c75a4013801203d400b801300aa003c34e83e50082033c2a08805169e02a414a88d505a205cc08c4013801e01042a081db0d3a0f9406780f5002600dc240816b01560b4448781d10b860464030829d0261004e00780170d3a0f9402080cf0a8203d400492c9003e14ec04582d10596170c030829d0026235200fc00f25921a741f280410a82352c00481250a6200dc00f80a304520a74097804387c2031201bc0090f62003c34e83d1008215040e982ef0126169200bc00f008215040e9869d07ca0f44067800901761a9496480170a5e051c2d2401785a2226c1654009802e0114004826a805f003c31289d90f22026c0a0924a8053003c31289d90f22492c0578a3a8013003c1c28d4b009202340528045001200bc5dc8107073a011c08e803704ea092c06580430382053c04189a311aa0a4426c84fb15be00d43f8807b10e61b7c05088cf11fe0fe401489d90f22113c51d4029801e01ec50f894d005101260228009005e2ee40838715029209ac4048111006201fc46a8533044200d4024845505960ec407c84b3010a07cc0f687e90242003c439897b0f2247ac8f78929140a1a548f3404980be0b5a022c1070a82013446a826115be011429882c3010d011600485410d3a0ba406780f51a962ee401b80cb00862f0c08c404381fa01c41654037838a01bc062402785260382011c275006d007e05980b5009e2b1a00bc009003d003e0748027001e005c8b4400f804e003c370826a802f276400786e10345004e44a8054801f010c3428253001e018c009802700460e3400b800703be025458881cf132a032c14e82c5008a01da00bc01700861a141c691c6808b0b740688049019203dc1f94023804623dc0214023808a004c023800f0c4a014c02186850736004c05e80cd0046016c7fc81091fd1016e007862500a60e6c00980bd004e22e4420896d248210c490a40538086094c0078063002600bc5dc8839000e016a022c839001d004e0098253001e018c021839b0d0a18845dc8007008a03047534045801e004c00689ba8087068c007401380ba010c00780cd0d421fa4009804500a618942c490bc80a713440074045801e29540078045019a1a843f480130b12014c3ca90d480a7003c06686a10fd2004c2c480b714990116009800f14aa033400784b500461d9441d80030f0a1a8443d87e9016e0804219808f147201b42c488311086019420282f708da168c11882250b021fac3fa404380ba011400780cd00461894001927f0026189c02180530d0a01cc75f862f242501ce00780cd00461894084924080bb003c313800f0c4a492402dc00f019a008c312839b02ce25a492540458026010c00780cd0046189435087e9004e011402d8ed701ca16241e9405b801e0334011800324fe18bc1ea86250086189c02986850eca1ecc12983a906521364212808902a615ac1e790e100b6102a029d2430c5e3b72022c00f0272033431286a11002))) (q (ReplayFast.packedGroup 5 0x1c00a8623177a3ae200aceb3136a47da009c011070a0562000c00f0082000438a81070017003c02085bb0012000c002809104d621cc003811110120b1c018850703a6077446a87bf0442040c248813d0016084c23082eb1d29002e0078003001200640108eb11d2a22647574001801e00240018041000a005430385ff003e008c00580010102011c15a80bd009e164c30e861f1a9621e413880a315be2014998802503a202d40778029054a11a400990cd0e3e0854901402386fe0a740b780c48017003c00a801f0082002c01381ac8017003c00a801f0082008c0054027801e0104011c29304ea009a005c00f00820ddc00480c500460714037800a8047003c00a801f0082187c9988133004e09d40e281f30065007e00786070082034c15084fd06ea037c061861f0079005600780090006010400a80db0046077446a801f05424b0c52f80c500de01d4016802e806700240018005012221cc0038a63025500be00781f30012000c0208005012209ac00386c103a21db4110895a805b020456f80a30159007e0078041002a036c01188d50012000c002801f04ea0a4c0138081100a09aa013c005000600240128007004e004c4ae802b800621ca009c00f206a11847459163002645aa013c00f0012001c00180050c4a00a4013846122fa01448c44029801e0552013c02712ba405a013c00f12ba436c735806b21c9009600180050121008e0e6800f0082001400a8373003e0a6406d80a30382003c001800901020884020829305320014016809104d621cc00380350eda00bc3f4894d03e1007e0078097093e01a200ac00904c9000e007804100060054588803304420a9400f80251e8e1dec17d8f1e803f003c0208293105900560018015003e0a543d8401f801e000c00a80231ef2388400f80071e12006c3b88b2b15a23e1426c80288047003c00f8007002a000c3d88e251efa0a54785801b177a2cac26c80291f1d007e00a8003000a3d5200ac0050046011c00a800f22b642fc12f91b4802b011c08680150c46009c00f802b006e0a5418e801900363e8201bc03716fa3fb400c8ec6806f3ec400c8e728057003c00f8041004e00543118007008e1db4595877113222b4486a84d9140e10b401590f914be43ba015c295005243ca00fc00f004e001c086802b003e1db44c890dc8057003c7674027801e0054311810d000a008c0158037004e460201bc023216100ae38d82951fa2006474c4027800e011c00280230ee2035200ac00f000e011c0868005004600548b890ad22fa3f2c13c8e90802b003c003810d002a436c7f7880b1d9500560078041000e011c08680050046) (q (ReplayFast.packedGroup 3 0xac00480071015005e00580bb005600040018ef90072005c7f0400b801e000c8f48021005600040048003000a15e4005801900223cf474583d7031d002e0078021000600ac0008041000a0bec00d8f4d00763c0c0058991113a226414e87b702162d0200dc00f00560bec010857900060024020800514fe008c74e91a5001a04bc08b83750036002c8214023805615e420b86928043003c015800100060104002919f23ae3d7400891610076005c82991db00160dd4097401f801a262a00cc00f000601040029151070a1ad200ac00322d10046007800300820e142dd90590986003c02083850022000c8ff84dd0012) (ReplayFast.packedGroup 2 0x78009004a001c00186250082004c00089d900050006001862500560004004800500163d4c751801d05f6007a005c0030c4a002476c8003003a00240038b1b0055000e001801900220052001c00f0056010400580bb00020024001800505f6005c74e8f4d1fa600340af8116802f00240018eb5002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41384 : (runProg 6 (evenMask 217) (s41384,get4 s41384 0) p41384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h55 h57 h66 h67 h74 h77 h83 h85 h114 h116 h119 h127
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s41384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R (R Z7163 u55 55) u119 119),(R u1 Z3 1)⟩,⟨(R u21 Z1105 21),Z5019,(R (R Z7792 u55 55) u119 119),(R u21 Z1105 21)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5749 u127 127),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2474 112),Z6688,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3826,Z7389,(R Z296 u66 66)⟩,⟨(R Z1328 u10 10),(R Z5164 u127 127),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2021,Z6004,Z2021,Z2021⟩,⟨(R u113 Z2928 113),(R Z6800 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4732 u127 127),Z7513,(R u74 (R Z507 u66 66) 74)⟩,⟨(R u21 Z1486 21),Z5304,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u74 Z2180 74),(R Z6272 u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3115,Z6921,Z3115,Z3115⟩⟩,⟨⟨Z738,Z4937,(R (R Z7714 u55 55) u119 119),Z738⟩,⟨(R u96 Z1649 96),Z5537,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2318,Z6530,Z2318,Z2318⟩,⟨Z3351,(R Z7022 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,Z7310,(R u1 Z101 1)⟩,⟨Z1148,(R Z5053 u127 127),Z7811,Z1148⟩,⟨Z1922,Z5809,Z1922,Z1922⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z6725 u116 116),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z334,Z3866,(R Z7408 u77 77),Z334⟩,⟨(R u74 Z1353 74),Z5199,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2050 48),Z6046,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6841,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z538 u9 9),Z4799,(R Z7533 u116 116),(R Z538 u9 9)⟩,⟨(R u32 Z1531 32),Z5360,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2223,(R Z6323 u77 77),Z2223,Z2223⟩,⟨Z3158,(R Z6943 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4955,Z7734,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1725,(R Z5597 u127 127),Z1725,Z1725⟩,⟨(R u48 Z2350 48),Z6566,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,(R (R Z7064 u55 55) u119 119),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z186,Z3670,Z7351,Z186⟩,⟨(R u96 Z1229 96),(R Z5072 u127 127),(R (R (R Z7833 u55 55) u116 116) u119 119),(R u96 Z1229 96)⟩,⟨Z1950,(R Z5862 u127 127),Z1950,Z1950⟩,⟨Z2734,Z6745,Z2734,Z2734⟩⟩,⟨⟨Z360,Z3884,(R Z7451 u77 77),Z360⟩,⟨Z1402,Z5242,Z1402,Z1402⟩,⟨Z2110,Z6090,Z2110,Z2110⟩,⟨(R u51 Z3004 51),Z6858,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z588 u10 10),Z4898,(R (R (R Z7553 u55 55) u116 116) u119 119),(R Z588 u10 10)⟩,⟨(R u32 Z1573 32),(R Z5389 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2241,Z6360,Z2241,Z2241⟩,⟨Z3208,Z6985,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4979,Z7752,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1783,Z5665,Z1783,Z1783⟩,⟨(R u112 Z2388 112),(R Z6606 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R (R Z7091 u55 55) u119 119),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z267,Z3716,(R Z7371 u116 116),Z267⟩,⟨Z1284,Z5127,Z7852,Z1284⟩,⟨Z1971,Z5942,Z1971,Z1971⟩,⟨(R Z2783 u114 114),(R Z6782 u77 77),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4232,(R (R Z7474 u77 77) u116 116),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1445 96),Z5269,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2158 u10 10),Z6150,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3051 u115 115) u127 127),(R (R Z6874 u55 55) u119 119),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z679,Z4921,Z7697,Z679⟩,⟨(R Z1624 u127 127),(R Z5463 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2280 112),Z6390,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3319,(R Z7003 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u83 Z1021 83),Z5002,Z7774,(R u83 Z1021 83)⟩,⟨Z1843,Z5714,Z1843,Z1843⟩,⟨(R u112 Z2432 112),Z6646,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3517,Z7140,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,Z7171,(R u65 Z32 65)⟩,⟨Z1134,Z5029,(R Z7797 u116 116),Z1134⟩,⟨Z1899,(R Z5760 u127 127),Z1899,Z1899⟩,⟨(R u112 Z2478 112),(R (R Z6698 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z307,Z3830,(R (R Z7393 u55 55) u119 119),Z307⟩,⟨(R u74 Z1336 74),Z5183,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2027 u119 119),Z6012,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2936 113),Z6829,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z512,Z4751,Z7517,Z512⟩,⟨(R (R Z1513 u77 77) u85 85),Z5308,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2193,Z6284,Z2193,Z2193⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6926 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z742,Z4941,(R Z7720 u116 116),Z742⟩,⟨(R u96 Z1653 96),Z5544,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2332,Z6538,Z2332,Z2332⟩,⟨Z3378,(R Z7026 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z152,Z3641,Z7315,Z152⟩,⟨(R u83 Z1191 83),Z5057,Z7815,(R u83 Z1191 83)⟩,⟨Z1927,Z5814,Z1927,Z1927⟩,⟨(R u51 Z2633 51),Z6729,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z341,Z3871,(R Z7435 u77 77),Z341⟩,⟨Z1372,Z5211,Z1372,Z1372⟩,⟨(R u112 Z2065 112),Z6062,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2982,Z6845,Z2982,Z2982⟩⟩,⟨⟨Z544,Z4816,Z7539,Z544⟩,⟨(R u32 Z1535 32),Z5368,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2229,(R Z6330 u77 77),Z2229,Z2229⟩,⟨Z3175,Z6949,Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4966,Z7738,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z5624 u127 127),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z6574,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3436,(R Z7073 u77 77),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3680,(R Z7356 u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),(R Z5087 u127 127),(R (R (R Z7838 u55 55) u116 116) u119 119),(R u96 Z1238 96)⟩,⟨Z1956,Z5866,Z1956,Z1956⟩,⟨Z2754,Z6768,Z2754,Z2754⟩⟩,⟨⟨Z378,Z4060,(R (R Z7455 u77 77) u116 116),Z378⟩,⟨Z1409,(R Z5257 u127 127),Z1409,Z1409⟩,⟨Z2122,Z6108,Z2122,Z2122⟩,⟨(R u51 Z3016 51),Z6862,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u74 Z595 74),Z4904,(R (R Z7561 u55 55) u119 119),(R u74 Z595 74)⟩,⟨(R u32 Z1577 32),Z5405,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2249 48),Z6370,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3235 u55 55),Z6990,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z4986,(R Z7757 u116 116),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R Z1813 u67 67),(R Z5679 u127 127),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2402 48),(R (R Z6614 u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,Z7121,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z275,Z3758,Z7375,Z275⟩,⟨Z1296,Z5139,Z1296,Z1296⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨Z2853,(R Z6786 u77 77),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z452 65),Z4536,(R (R Z7478 u77 77) u116 116),(R u65 Z452 65)⟩,⟨(R u96 Z1452 96),Z5274,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2164,Z6158,Z2164,Z2164⟩,⟨Z3068,(R (R Z6878 u55 55) u119 119),Z3068,Z3068⟩⟩,⟨⟨(R Z694 u10 10),Z4925,(R (R Z7701 u55 55) u119 119),(R Z694 u10 10)⟩,⟨(R u32 Z1632 32),(R Z5487 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2287 112),Z6494,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,Z7007,Z3323,Z3323⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5006,(R (R Z7778 u55 55) u119 119),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1848,Z5722,Z1848,Z1848⟩,⟨(R u48 Z2457 48),(R Z6656 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3524,(R Z7146 u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7298 u77 77),(R u1 Z39 1)⟩,⟨Z1140,Z5034,Z7802,Z1140⟩,⟨Z1906,(R Z5782 u127 127),Z1906,Z1906⟩,⟨(R u112 Z2482 112),Z6713,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z317,Z3849,Z7397,Z317⟩,⟨Z1340,(R Z5189 u127 127),Z1340,Z1340⟩,⟨(R u48 Z2035 48),Z6024,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,(R Z6833 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z522,Z4763,Z7522,Z522⟩,⟨(R (R Z1517 u77 77) u85 85),Z5340,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2204,(R Z6306 u77 77),Z2204,Z2204⟩,⟨Z3150,(R Z6935 u77 77),Z3150,Z3150⟩⟩,⟨⟨Z749,Z4945,Z7725,Z749⟩,⟨(R u96 Z1657 96),(R Z5558 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2342,(R Z6548 u116 116),Z2342,Z2342⟩,⟨Z3392,(R (R Z7032 u55 55) u119 119),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z159,Z3656,Z7319,Z159⟩,⟨(R u32 Z1209 32),Z5063,(R (R (R Z7819 u55 55) u116 116) u119 119),(R u32 Z1209 32)⟩,⟨Z1932,Z5835,Z1932,Z1932⟩,⟨(R u51 Z2638 51),Z6737,(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3875,(R (R (R Z7440 u55 55) u77 77) u119 119),(R Z349 u67 67)⟩,⟨(R Z1385 u19 19),Z5218,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u112 Z2073 112),Z6074,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,Z6849,Z2991,Z2991⟩⟩,⟨⟨Z554,(R Z4858 u127 127),Z7543,Z554⟩,⟨(R u96 Z1549 96),Z5373,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2233,(R (R (R Z6335 u55 55) u77 77) u119 119),Z2233,Z2233⟩,⟨Z3181,(R Z6953 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z894,Z4970,(R Z7742 u116 116),Z894⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5646 u127 127),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2364 48),Z6583,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3443,(R Z7080 u77 77),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3701,Z7361,(R u65 Z227 65)⟩,⟨(R u96 Z1245 96),Z5100,(R Z7842 u116 116),(R u96 Z1245 96)⟩,⟨Z1960,(R Z5870 u127 127),Z1960,Z1960⟩,⟨Z2769,Z6772,Z2769,Z2769⟩⟩,⟨⟨Z391,Z4100,(R Z7460 u77 77),Z391⟩,⟨(R u32 Z1420 32),Z5261,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2131,Z6126,Z2131,Z2131⟩,⟨Z3028,Z6866,Z3028,Z3028⟩⟩,⟨⟨Z622,Z4908,Z7688,Z622⟩,⟨(R u32 Z1581 32),(R Z5417 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2259 48),Z6376,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6994,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4993,(R (R Z7763 u55 55) u119 119),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨(R u48 Z2407 48),Z6628,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3491,Z7126,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z282,Z3762,(R (R Z7379 u55 55) u119 119),Z282⟩,⟨(R Z1305 u81 81),Z5145,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z1995,Z5974,Z1995,Z1995⟩,⟨Z2866,(R Z6790 u77 77),Z2866,Z2866⟩⟩,⟨⟨(R u74 Z491 74),Z4616,(R Z7482 u77 77),(R u74 Z491 74)⟩,⟨Z1466,Z5280,Z1466,Z1466⟩,⟨(R u74 Z2169 74),Z6168,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3081,Z6882,Z3081,Z3081⟩⟩,⟨⟨(R u74 Z715 74),Z4929,(R Z7706 u116 116),(R u74 Z715 74)⟩,⟨(R u32 Z1638 32),Z5499,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2305,Z6506,Z2305,Z2305⟩,⟨Z3327,Z7011,Z3327,Z3327⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z5011 u127 127),(R Z7782 u116 116),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨(R u48 Z2465 48),(R (R (R Z6660 u55 55) u116 116) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3531,Z7153,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3617,(R (R (R Z7303 u55 55) u77 77) u119 119),(R u1 Z89 1)⟩,⟨(R Z1144 u85 85),Z5044,(R Z7806 u116 116),(R Z1144 u85 85)⟩,⟨Z1913,Z5797,Z1913,Z1913⟩,⟨(R u112 Z2487 112),Z6721,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3861,(R Z7403 u77 77),(R Z323 u5 5)⟩,⟨(R u74 Z1347 74),Z5195,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2044 48),Z6040,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z6837,Z2965,Z2965⟩⟩,⟨⟨Z532,Z4774,Z7529,Z532⟩,⟨(R u32 Z1521 32),Z5353,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2214,(R Z6314 u77 77),Z2214,Z2214⟩,⟨(R Z3154 u127 127),(R Z6939 u77 77),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R Z774 u77 77),Z4949,(R (R Z7729 u55 55) u119 119),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5583 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2346 u77 77),(R (R Z6554 u55 55) u119 119),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3397,Z7057,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z164,Z3663,Z7346,Z164⟩,⟨(R u32 Z1216 32),Z5068,(R (R Z7827 u55 55) u119 119),(R u32 Z1216 32)⟩,⟨Z1941,(R Z5852 u127 127),Z1941,Z1941⟩,⟨(R u113 Z2712 113),Z6741,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z354,Z3879,(R Z7445 u77 77),Z354⟩,⟨(R u83 Z1395 83),Z5225,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6084,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2996 u114 114),Z6854,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z562 u67 67),(R Z4893 u127 127),Z7547,(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),Z5377,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2237,(R Z6344 u77 77),Z2237,Z2237⟩,⟨Z3190,Z6958,Z3190,Z3190⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4974,Z7746,(R (R Z907 u17 17) u50 50)⟩,⟨(R u51 Z1773 51),Z5658,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2378 112),Z6592,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3449,Z7086,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z261,Z3708,(R (R Z7366 u55 55) u119 119),Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5107,Z7848,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1967,(R Z5895 u77 77),Z1967,Z1967⟩,⟨Z2776,Z6776,Z2776,Z2776⟩⟩,⟨⟨Z403,Z4172,(R Z7467 u77 77),Z403⟩,⟨(R u32 Z1431 32),Z5265,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2136,Z6142,Z2136,Z2136⟩,⟨(R (R Z3046 u115 115) u127 127),(R (R (R Z6870 u55 55) u116 116) u119 119),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4912,Z7692,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5455,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2273 112),Z6384,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6999,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1015,Z4997,(R Z7770 u116 116),Z1015⟩,⟨Z1831,(R Z5707 u127 127),Z1831,Z1831⟩,⟨(R u48 Z2411 48),Z6636,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3509,(R (R Z7133 u55 55) u119 119),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z289,Z3813,(R (R (R Z7384 u55 55) u116 116) u119 119),Z289⟩,⟨Z1311,(R Z5156 u127 127),Z1311,Z1311⟩,⟨Z2010,Z5994,Z2010,Z2010⟩,⟨(R Z2892 u116 116),Z6796,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u74 Z498 74),Z4676,(R Z7486 u77 77),(R u74 Z498 74)⟩,⟨(R u21 Z1480 21),Z5293,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2176,Z6252,Z2176,Z2176⟩,⟨(R Z3104 u116 116),Z6892,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z724,Z4933,Z7710,Z724⟩,⟨(R u96 Z1645 96),Z5506,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2313,(R (R Z6520 u55 55) u119 119),Z2313,Z2313⟩,⟨Z3335,(R Z7016 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1099 21),Z5015,(R Z7786 u116 116),(R u21 Z1099 21)⟩,⟨(R Z1869 u116 116),Z5745,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2469 48),(R (R Z6674 u55 55) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3553,(R Z7158 u116 116),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3561,(R (R Z7167 u55 55) u119 119),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1114,(R Z5020 u127 127),(R (R Z7793 u55 55) u119 119),Z1114⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5750,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2475 112),(R (R Z6692 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3827,Z7390,(R Z298 u66 66)⟩,⟨(R Z1330 u10 10),Z5173,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2024 u119 119),(R Z6006 u116 116),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u113 Z2930 113),Z6801,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4736,Z7514,(R u74 (R Z509 u66 66) 74)⟩,⟨Z1489,Z5305,Z1489,Z1489⟩,⟨(R u74 Z2182 74),Z6276,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3121,Z6923,Z3121,Z3121⟩⟩,⟨⟨Z739,Z4938,Z7717,Z739⟩,⟨(R u96 Z1650 96),(R Z5541 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2319,Z6532,Z2319,Z2319⟩,⟨Z3352,(R (R (R Z7023 u55 55) u116 116) u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,Z7311,(R u1 Z103 1)⟩,⟨(R u21 Z1162 21),Z5054,(R (R Z7812 u55 55) u119 119),(R u21 Z1162 21)⟩,⟨Z1923,(R Z5810 u127 127),Z1923,Z1923⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6726,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z335,Z3868,(R Z7409 u77 77),Z335⟩,⟨Z1355,Z5201,Z1355,Z1355⟩,⟨(R u112 Z2058 112),Z6048,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2976,(R Z6842 u116 116),Z2976,Z2976⟩⟩,⟨⟨Z539,Z4805,Z7534,Z539⟩,⟨(R u32 Z1532 32),(R Z5362 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,(R Z6324 u77 77),Z2226,Z2226⟩,⟨Z3163,(R Z6944 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4956,(R Z7735 u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1730,Z5603,Z1730,Z1730⟩,⟨(R u48 Z2351 48),Z6568,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,Z7066,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z187,Z3672,Z7353,Z187⟩,⟨(R u96 Z1232 96),Z5077,(R Z7835 u116 116),(R u96 Z1232 96)⟩,⟨Z1951,Z5863,Z1951,Z1951⟩,⟨Z2748,Z6746,Z2748,Z2748⟩⟩,⟨⟨Z366,Z3885,(R Z7452 u77 77),Z366⟩,⟨(R u83 Z1403 83),Z5247,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2112,Z6092,Z2112,Z2112⟩,⟨Z3005,(R (R Z6859 u55 55) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z590,(R Z4900 u127 127),(R Z7555 u116 116),Z590⟩,⟨(R u32 Z1574 32),Z5394,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2242,Z6362,Z2242,Z2242⟩,⟨Z3210,(R Z6986 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4981,Z7753,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u51 Z1785 51),Z5666,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2389 112),(R Z6608 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,Z7092,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3733,Z7372,(R Z269 u5 5)⟩,⟨Z1286,Z5133,Z1286,Z1286⟩,⟨Z1972,Z5946,Z1972,Z1972⟩,⟨(R Z2785 u114 114),(R Z6783 u77 77),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4248,(R (R (R (R Z7475 u55 55) u77 77) u116 116) u119 119),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1446 96),Z5270,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2159 u10 10),Z6152,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3052,Z6875,Z3052,Z3052⟩⟩,⟨⟨Z680,Z4922,Z7698,Z680⟩,⟨(R u32 Z1627 32),(R Z5472 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2281 112),Z6394,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,Z7004,Z3320,Z3320⟩⟩,⟨⟨(R u83 Z1023 83),Z5003,Z7775,(R u83 Z1023 83)⟩,⟨Z1844,Z5715,Z1844,Z1844⟩,⟨(R u112 Z2434 112),Z6648,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3519,(R (R Z7141 u55 55) u119 119),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3578,Z7172,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1137,Z5030,Z7798,Z1137⟩,⟨Z1900,Z5771,Z1900,Z1900⟩,⟨(R u112 Z2479 112),(R (R Z6700 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z308,Z3831,(R (R Z7394 u55 55) u119 119),Z308⟩,⟨Z1337,Z5184,Z1337,Z1337⟩,⟨(R Z2028 u119 119),(R (R Z6014 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2937 113),Z6830,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z517,Z4754,(R (R Z7518 u55 55) u119 119),Z517⟩,⟨(R Z1514 u85 85),(R Z5309 u127 127),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2198,Z6288,Z2198,Z2198⟩,⟨Z3138,(R (R Z6928 u55 55) u119 119),Z3138,Z3138⟩⟩,⟨⟨Z743,Z4942,(R Z7722 u116 116),Z743⟩,⟨(R u96 Z1654 96),Z5545,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2333,Z6542,Z2333,Z2333⟩,⟨Z3384,(R (R Z7027 u55 55) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z153,Z3651,(R (R Z7316 u55 55) u119 119),Z153⟩,⟨(R (R Z1198 u85 85) u119 119),Z5058,Z7816,(R (R Z1198 u85 85) u119 119)⟩,⟨Z1929,(R Z5815 u127 127),Z1929,Z1929⟩,⟨(R u51 Z2634 51),Z6730,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z342,Z3872,(R Z7437 u77 77),Z342⟩,⟨Z1376,Z5212,Z1376,Z1376⟩,⟨(R u112 Z2067 112),Z6064,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,Z6846,Z2984,Z2984⟩⟩,⟨⟨Z545,Z4817,(R Z7540 u116 116),Z545⟩,⟨(R u96 Z1546 96),Z5369,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2230,(R Z6332 u77 77),Z2230,Z2230⟩,⟨Z3176,Z6950,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4967,Z7739,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5643,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),(R Z6578 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3437,(R (R Z7076 u77 77) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3684,Z7357,(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z5091,(R (R (R Z7839 u55 55) u116 116) u119 119),(R u96 Z1241 96)⟩,⟨Z1957,(R Z5867 u127 127),Z1957,Z1957⟩,⟨(R (R Z2757 u50 50) u53 53),Z6769,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z4068,(R Z7456 u77 77),Z379⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨Z2125,(R Z6110 u77 77),Z2125,Z2125⟩,⟨(R u51 Z3017 51),(R Z6863 u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u74 Z605 74),Z4905,(R (R Z7562 u55 55) u119 119),(R u74 Z605 74)⟩,⟨(R u32 Z1578 32),Z5410,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2253 48),Z6371,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u55 55),Z6991,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4988,(R Z7758 u116 116),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5686 u127 127),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),(R (R Z6616 u55 55) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3465,(R Z7122 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z276,Z3759,Z7376,Z276⟩,⟨(R Z1301 u81 81),Z5141,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z1981,Z5956,Z1981,Z1981⟩,⟨Z2856,(R (R Z6787 u77 77) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u74 Z486 74),Z4568,(R (R (R Z7479 u55 55) u77 77) u119 119),(R u74 Z486 74)⟩,⟨(R u96 Z1456 96),Z5275,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2166 74),Z6160,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3075,(R (R Z6879 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z695,Z4926,Z7702,Z695⟩,⟨(R u32 Z1633 32),Z5489,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2295,Z6496,Z2295,Z2295⟩,⟨Z3324,Z7008,Z3324,Z3324⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5007,Z7779,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1851,Z5723,Z1851,Z1851⟩,⟨(R u48 Z2461 48),(R (R (R Z6657 u55 55) u116 116) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,(R (R Z7148 u55 55) u119 119),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3614,(R Z7299 u77 77),(R u1 Z41 1)⟩,⟨Z1141,(R Z5035 u127 127),(R Z7803 u116 116),Z1141⟩,⟨Z1907,(R Z5785 u127 127),Z1907,Z1907⟩,⟨(R u112 Z2483 112),(R Z6716 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z318,Z3854,(R Z7400 u77 77),Z318⟩,⟨(R u74 Z1341 74),(R Z5191 u127 127),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2038 48),Z6026,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,Z6834,Z2958,Z2958⟩⟩,⟨⟨Z529,(R Z4767 u127 127),Z7523,Z529⟩,⟨(R (R Z1518 u77 77) u85 85),Z5342,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2205,(R Z6308 u77 77),Z2205,Z2205⟩,⟨Z3151,(R Z6936 u77 77),Z3151,Z3151⟩⟩,⟨⟨(R Z771 u77 77),Z4946,Z7726,(R Z771 u77 77)⟩,⟨(R u96 Z1658 96),Z5578,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2343 u77 77),Z6550,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3393,(R (R Z7033 u55 55) u119 119),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z160,Z3658,Z7343,Z160⟩,⟨(R u32 Z1210 32),Z5064,(R Z7822 u116 116),(R u32 Z1210 32)⟩,⟨Z1934,(R Z5837 u127 127),Z1934,Z1934⟩,⟨Z2645,Z6738,Z2645,Z2645⟩⟩,⟨⟨(R Z351 u67 67),Z3876,(R Z7442 u77 77),(R Z351 u67 67)⟩,⟨(R u83 Z1388 83),Z5220,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u112 Z2074 112),Z6076,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2993 u114 114),(R Z6850 u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z557,Z4860,Z7544,Z557⟩,⟨(R u96 Z1556 96),Z5374,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2234,(R (R (R Z6336 u55 55) u77 77) u119 119),Z2234,Z2234⟩,⟨Z3182,Z6954,Z3182,Z3182⟩⟩,⟨⟨(R Z904 u17 17),Z4971,Z7743,(R Z904 u17 17)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z5649 u127 127),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2375 112),Z6584,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3445,(R Z7081 u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3703,Z7362,(R u65 Z233 65)⟩,⟨Z1254,(R Z5101 u127 127),(R (R Z7843 u55 55) u119 119),Z1254⟩,⟨Z1962,(R Z5871 u127 127),Z1962,Z1962⟩,⟨Z2770,(R Z6773 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z392,Z4152,(R Z7463 u77 77),Z392⟩,⟨(R u32 Z1425 32),Z5262,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2133,Z6132,Z2133,Z2133⟩,⟨Z3029,Z6867,Z3029,Z3029⟩⟩,⟨⟨Z628,Z4909,Z7689,Z628⟩,⟨(R u32 Z1582 32),Z5422,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2260 48),(R Z6378 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6995 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z989,Z4994,(R (R Z7764 u55 55) u119 119),Z989⟩,⟨Z1821,(R Z5701 u127 127),Z1821,Z1821⟩,⟨(R u48 Z2408 48),(R Z6630 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3493,Z7128,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z283,Z3763,Z7381,Z283⟩,⟨(R Z1306 u81 81),Z5146,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2002 u55 55),Z5986,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z6791 u77 77),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4620 u127 127),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u74 Z492 74)⟩,⟨(R u21 Z1474 21),Z5281,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2170,(R Z6236 u77 77),Z2170,Z2170⟩,⟨(R Z3100 u116 116),Z6883,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z716 74),Z4930,Z7707,(R u74 Z716 74)⟩,⟨(R u32 Z1642 32),Z5501,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2310,(R Z6510 u116 116),Z2310,Z2310⟩,⟨Z3328,(R (R Z7012 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z1095,Z5012,(R (R (R Z7783 u55 55) u116 116) u119 119),Z1095⟩,⟨(R Z1865 u116 116),Z5738,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2466 48),(R Z6664 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3533,(R (R Z7154 u55 55) u119 119),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3618,(R Z7304 u77 77),(R u1 Z90 1)⟩,⟨(R Z1145 u85 85),(R Z5046 u127 127),(R Z7807 u116 116),(R Z1145 u85 85)⟩,⟨Z1918,(R Z5801 u127 127),Z1918,Z1918⟩,⟨(R u113 Z2515 113),Z6722,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z326 u5 5),Z3862,(R Z7404 u77 77),(R Z326 u5 5)⟩,⟨Z1348,Z5196,Z1348,Z1348⟩,⟨(R u48 Z2045 48),(R Z6042 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6838,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z533 u9 9),Z4775,Z7530,(R Z533 u9 9)⟩,⟨(R u32 Z1522 32),Z5355,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,(R Z6318 u77 77),Z2217,Z2217⟩,⟨(R Z3155 u127 127),(R (R Z6940 u77 77) u116 116),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z775,Z4950,Z7731,Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5584,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2347 u77 77),(R (R Z6556 u55 55) u119 119),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3399,Z7058,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z165,Z3665,(R Z7347 u116 116),Z165⟩,⟨(R u32 Z1218 32),Z5069,(R (R Z7828 u55 55) u119 119),(R u32 Z1218 32)⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z6742 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z3880,(R Z7446 u77 77),Z356⟩,⟨(R u83 Z1397 83),Z5230,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6086 u55 55) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z6855,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z564 u67 67),Z4895,(R (R Z7548 u55 55) u119 119),(R Z564 u67 67)⟩,⟨(R u96 Z1560 96),Z5379,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2238,(R Z6346 u77 77),Z2238,Z2238⟩,⟨Z3205,Z6982,Z3205,Z3205⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4976,Z7747,(R (R Z908 u17 17) u50 50)⟩,⟨Z1774,Z5659,Z1774,Z1774⟩,⟨(R u112 Z2385 112),Z6594,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,Z7087,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z262,Z3710,Z7367,Z262⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5110,(R (R Z7849 u55 55) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1968,Z5926,Z1968,Z1968⟩,⟨Z2780,Z6777,Z2780,Z2780⟩⟩,⟨⟨Z404,Z4216,(R (R Z7468 u77 77) u116 116),Z404⟩,⟨(R u32 Z1432 32),Z5266,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2138,Z6144,Z2138,Z2138⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z6871 u116 116),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4913,(R (R Z7693 u55 55) u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z5458,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2274 112),(R (R Z6385 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7000,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u83 Z1016 83),Z4999,Z7771,(R u83 Z1016 83)⟩,⟨Z1833,Z5710,Z1833,Z1833⟩,⟨(R u112 Z2428 112),(R (R Z6638 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3510,Z7136,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z293,Z3816,(R Z7385 u116 116),Z293⟩,⟨Z1312,Z5160,Z1312,Z1312⟩,⟨Z2014,Z5996,Z2014,Z2014⟩,⟨(R u113 Z2921 113),Z6797,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z501 74),Z4688,(R Z7487 u77 77),(R u74 Z501 74)⟩,⟨(R u21 Z1483 21),(R Z5297 u127 127),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u74 Z2177 74),Z6254,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3105,Z6894,Z3105,Z3105⟩⟩,⟨⟨Z735,Z4934,Z7711,Z735⟩,⟨(R u96 Z1646 96),(R Z5507 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2314,Z6524,Z2314,Z2314⟩,⟨Z3337,Z7017,Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1100 21),Z5016,(R (R Z7787 u55 55) u119 119),(R u21 Z1100 21)⟩,⟨(R Z1870 u116 116),(R Z5746 u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2471 48),(R (R Z6676 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3555,(R (R (R Z7159 u55 55) u116 116) u119 119),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R (R Z7168 u55 55) u119 119),(R u65 Z28 65)⟩,⟨Z1121,Z5021,Z7794,Z1121⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5751 u127 127),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2476 112),(R (R Z6694 u55 55) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3828,Z7391,(R Z299 u66 66)⟩,⟨(R Z1333 u10 10),(R Z5177 u127 127),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2025,(R Z6008 u116 116),Z2025,Z2025⟩,⟨(R u113 Z2933 113),(R (R Z6802 u55 55) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4742,Z7515,(R u74 (R Z510 u66 66) 74)⟩,⟨Z1499,(R Z5306 u127 127),Z1499,Z1499⟩,⟨Z2183,(R (R Z6278 u55 55) u119 119),Z2183,Z2183⟩,⟨(R (R Z3127 u53 53) u57 57),Z6924,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z740,Z4939,(R Z7718 u116 116),Z740⟩,⟨(R u96 Z1651 96),Z5542,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2326,Z6535,Z2326,Z2326⟩,⟨Z3372,(R Z7024 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z7312,Z141⟩,⟨(R (R Z1173 u19 19) u55 55),(R Z5055 u127 127),(R (R Z7813 u55 55) u119 119),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1924,Z5811,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z6727 u55 55) u119 119),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z336,Z3869,(R Z7410 u77 77),Z336⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨(R u112 Z2061 112),Z6058,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,Z6843,Z2978,Z2978⟩⟩,⟨⟨Z541,Z4809,(R (R Z7535 u55 55) u119 119),Z541⟩,⟨(R u32 Z1533 32),Z5363,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2227,(R (R Z6326 u77 77) u116 116),Z2227,Z2227⟩,⟨Z3165,(R Z6945 u77 77),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4957,Z7736,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5610,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2352 48),Z6569,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,Z7067,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3675,Z7354,(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5078,(R Z7836 u116 116),(R u96 Z1235 96)⟩,⟨Z1954,Z5864,Z1954,Z1954⟩,⟨Z2749,(R Z6764 u77 77),Z2749,Z2749⟩⟩,⟨⟨Z372,Z3886,(R Z7453 u77 77),Z372⟩,⟨(R u83 Z1404 83),Z5248,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2116,Z6098,Z2116,Z2116⟩,⟨Z3006,Z6860,Z3006,Z3006⟩⟩,⟨⟨(R Z591 u10 10),Z4901,(R Z7556 u116 116),(R Z591 u10 10)⟩,⟨(R u32 Z1575 32),Z5397,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2243 48),Z6364,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3233 u55 55),Z6987,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4983,(R Z7754 u116 116),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1787 u33 33),Z5669,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2390 112),Z6610,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3458,Z7118,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3735,(R (R Z7373 u55 55) u119 119),(R Z270 u5 5)⟩,⟨Z1287,(R Z5137 u127 127),Z1287,Z1287⟩,⟨Z1974,Z5950,Z1974,Z1974⟩,⟨(R Z2786 u114 114),(R Z6784 u77 77),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u65 Z446 65),Z4384,(R (R Z7476 u77 77) u116 116),(R u65 Z446 65)⟩,⟨(R u96 Z1450 96),Z5271,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2161 u10 10),(R (R Z6154 u55 55) u119 119),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3054,Z6876,Z3054,Z3054⟩⟩,⟨⟨(R Z692 u10 10),Z4923,(R Z7699 u116 116),(R Z692 u10 10)⟩,⟨(R u32 Z1628 32),Z5476,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2285 112),Z6398,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,(R (R Z7005 u55 55) u119 119),Z3321,Z3321⟩⟩,⟨⟨(R Z1041 u116 116),Z5004,(R Z7776 u116 116),(R Z1041 u116 116)⟩,⟨Z1845,Z5720,Z1845,Z1845⟩,⟨(R u112 Z2436 112),Z6650,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,Z7142,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3579,(R Z7293 u77 77),(R u1 Z36 1)⟩,⟨Z1138,Z5031,(R (R Z7799 u55 55) u119 119),Z1138⟩,⟨Z1901,Z5776,Z1901,Z1901⟩,⟨(R u112 Z2480 112),Z6708,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z309,Z3842,Z7395,Z309⟩,⟨Z1338,Z5185,Z1338,Z1338⟩,⟨(R Z2029 u119 119),(R (R Z6016 u55 55) u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2939 113),Z6831,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z518,Z4757,Z7520,Z518⟩,⟨(R Z1515 u77 77),Z5310,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2202,(R Z6294 u77 77),Z2202,Z2202⟩,⟨Z3139,Z6931,Z3139,Z3139⟩⟩,⟨⟨Z744,Z4943,(R (R Z7723 u55 55) u119 119),Z744⟩,⟨(R u96 Z1655 96),Z5546,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2335,Z6544,Z2335,Z2335⟩,⟨Z3385,Z7029,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z154,Z3653,Z7317,Z154⟩,⟨Z1201,Z5060,Z7817,Z1201⟩,⟨Z1930,(R Z5816 u127 127),Z1930,Z1930⟩,⟨(R u51 Z2635 51),Z6732,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨(R Z347 u67 67),Z3873,(R (R Z7438 u77 77) u116 116),(R Z347 u67 67)⟩,⟨Z1379,Z5213,Z1379,Z1379⟩,⟨(R u112 Z2070 112),Z6066,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,Z6847,Z2985,Z2985⟩⟩,⟨⟨Z548,(R Z4848 u127 127),Z7541,Z548⟩,⟨(R u96 Z1547 96),Z5371,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2231,(R (R (R Z6333 u55 55) u77 77) u119 119),Z2231,Z2231⟩,⟨Z3179,Z6951,Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4968,Z7740,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z5644,Z1749,Z1749⟩,⟨(R u48 Z2362 48),(R Z6580 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3439,(R (R (R Z7078 u55 55) u77 77) u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3697,(R (R Z7358 u55 55) u119 119),(R Z192 u67 67)⟩,⟨(R u96 Z1242 96),Z5093,(R Z7840 u116 116),(R u96 Z1242 96)⟩,⟨Z1958,(R Z5868 u127 127),Z1958,Z1958⟩,⟨(R (R Z2759 u50 50) u53 53),Z6770,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z4076,(R (R (R Z7457 u55 55) u77 77) u119 119),Z380⟩,⟨(R u32 Z1414 32),Z5259,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2128,(R Z6112 u77 77),Z2128,Z2128⟩,⟨Z3018,Z6864,Z3018,Z3018⟩⟩,⟨⟨Z616,Z4906,(R (R Z7563 u55 55) u119 119),Z616⟩,⟨(R u32 Z1579 32),(R Z5411 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2254 48),Z6372,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,Z6992,Z3264,Z3264⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4991,(R (R Z7759 u55 55) u119 119),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5692 u127 127),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),Z6620,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3488,Z7123,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z277,Z3760,(R Z7377 u116 116),Z277⟩,⟨(R Z1302 u81 81),Z5143,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1988,Z5958,Z1988,Z1988⟩,⟨(R Z2864 u55 55),(R Z6788 u77 77),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u74 Z488 74),Z4584,(R Z7480 u77 77),(R u74 Z488 74)⟩,⟨(R u96 Z1457 96),(R Z5276 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2167,Z6164,Z2167,Z2167⟩,⟨Z3077,(R (R Z6880 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨(R Z697 u10 10),Z4927,Z7704,(R Z697 u10 10)⟩,⟨(R u32 Z1635 32),(R Z5493 u127 127),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2302,Z6498,Z2302,Z2302⟩,⟨Z3325,Z7009,Z3325,Z3325⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5009,Z7780,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1853,(R Z5724 u127 127),Z1853,Z1853⟩,⟨(R u48 Z2462 48),(R (R (R Z6658 u55 55) u116 116) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3528,Z7150,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7300 u77 77),(R u1 Z42 1)⟩,⟨(R Z1142 u85 85),Z5036,(R (R (R Z7804 u55 55) u116 116) u119 119),(R Z1142 u85 85)⟩,⟨Z1911,(R Z5787 u127 127),Z1911,Z1911⟩,⟨(R u112 Z2484 112),Z6717,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3859,(R Z7401 u77 77),Z320⟩,⟨Z1342,(R Z5192 u127 127),Z1342,Z1342⟩,⟨(R u48 Z2039 48),Z6030,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,(R (R Z6835 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨Z530,Z4769,Z7524,Z530⟩,⟨Z1519,Z5344,Z1519,Z1519⟩,⟨Z2208,(R Z6310 u77 77),Z2208,Z2208⟩,⟨(R Z3152 u127 127),(R Z6937 u77 77),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R Z772 u77 77),Z4947,(R (R Z7727 u55 55) u119 119),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5579,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2344 u77 77),Z6552,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3394,Z7034,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z161,Z3660,Z7344,Z161⟩,⟨(R u32 Z1212 32),Z5065,(R (R Z7823 u55 55) u119 119),(R u32 Z1212 32)⟩,⟨Z1936,(R Z5846 u127 127),Z1936,Z1936⟩,⟨Z2646,Z6739,Z2646,Z2646⟩⟩,⟨⟨(R Z352 u67 67),Z3877,(R Z7443 u77 77),(R Z352 u67 67)⟩,⟨Z1390,(R Z5221 u127 127),Z1390,Z1390⟩,⟨Z2083,(R Z6078 u116 116),Z2083,Z2083⟩,⟨(R Z2994 u114 114),(R (R Z6852 u55 55) u119 119),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z559 u67 67),Z4868,Z7545,(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),Z5375,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2235,(R Z6338 u77 77),Z2235,Z2235⟩,⟨Z3184,(R (R Z6955 u55 55) u119 119),Z3184,Z3184⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4972,(R (R Z7744 u55 55) u119 119),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5652 u127 127),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2376 112),(R (R Z6586 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3446,Z7084,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3704,Z7363,(R (R Z244 u77 77) u85 85)⟩,⟨Z1255,Z5104,(R (R Z7844 u55 55) u119 119),Z1255⟩,⟨Z1963,(R Z5872 u127 127),Z1963,Z1963⟩,⟨Z2774,Z6774,Z2774,Z2774⟩⟩,⟨⟨Z400,Z4156,(R (R (R Z7464 u55 55) u77 77) u119 119),Z400⟩,⟨(R u32 Z1426 32),Z5263,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2134,Z6134,Z2134,Z2134⟩,⟨Z3035,Z6868,Z3035,Z3035⟩⟩,⟨⟨Z634,Z4910,Z7690,Z634⟩,⟨(R u96 Z1599 96),(R Z5442 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2261 48),(R Z6380 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6997 u55 55) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1005,Z4995,(R (R Z7765 u55 55) u119 119),Z1005⟩,⟨Z1822,(R Z5704 u127 127),Z1822,Z1822⟩,⟨(R u48 Z2409 48),(R Z6632 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3495,Z7129,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z287,Z3764,Z7382,Z287⟩,⟨Z1307,(R Z5147 u127 127),Z1307,Z1307⟩,⟨Z2004,Z5990,Z2004,Z2004⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z6792 u77 77),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨(R u74 Z495 74),Z4652,(R (R (R Z7484 u55 55) u77 77) u119 119),(R u74 Z495 74)⟩,⟨Z1476,Z5283,Z1476,Z1476⟩,⟨(R u74 Z2171 74),Z6240,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3101,Z6887,Z3101,Z3101⟩⟩,⟨⟨Z717,Z4931,(R (R Z7708 u55 55) u119 119),Z717⟩,⟨(R u96 Z1643 96),(R Z5502 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2311,(R Z6512 u116 116),Z2311,Z2311⟩,⟨Z3331,Z7014,Z3331,Z3331⟩⟩,⟨⟨(R u21 Z1096 21),Z5013,(R Z7784 u116 116),(R u21 Z1096 21)⟩,⟨Z1866,Z5743,Z1866,Z1866⟩,⟨(R u48 Z2467 48),(R Z6668 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3538,Z7156,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3619,(R Z7306 u77 77),(R u1 Z92 1)⟩,⟨(R Z1146 u85 85),(R Z5050 u127 127),(R (R Z7808 u55 55) u119 119),(R Z1146 u85 85)⟩,⟨Z1919,Z5807,Z1919,Z1919⟩,⟨(R u113 Z2516 113),Z6723,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z3863,(R Z7406 u77 77),Z329⟩,⟨(R u74 Z1350 74),Z5197,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2047 48),(R Z6043 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6839,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z534 u9 9),Z4779,Z7531,(R Z534 u9 9)⟩,⟨(R u32 Z1523 32),Z5356,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2218,(R Z6320 u77 77),Z2218,Z2218⟩,⟨Z3156,(R Z6941 u77 77),Z3156,Z3156⟩⟩,⟨⟨Z777,(R Z4951 u127 127),Z7732,Z777⟩,⟨Z1712,(R Z5586 u127 127),Z1712,Z1712⟩,⟨Z2348,Z6558,Z2348,Z2348⟩,⟨Z3424,Z7059,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z184,Z3666,Z7348,Z184⟩,⟨(R u32 Z1219 32),Z5070,(R (R Z7829 u55 55) u119 119),(R u32 Z1219 32)⟩,⟨Z1946,(R Z5859 u127 127),Z1946,Z1946⟩,⟨(R u113 Z2724 113),Z6743,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z357,Z3881,(R (R Z7447 u77 77) u116 116),Z357⟩,⟨(R u83 Z1400 83),Z5236,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6087 u55 55) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),Z6856,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z565,Z4896,Z7550,Z565⟩,⟨(R u96 Z1561 96),Z5380,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2239,(R Z6348 u77 77),Z2239,Z2239⟩,⟨Z3206,Z6983,Z3206,Z3206⟩⟩,⟨⟨Z920,Z4977,Z7749,Z920⟩,⟨(R u51 Z1775 51),Z5661,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2386 112),Z6602,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,Z7088,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z263,Z3712,Z7369,Z263⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5114 u127 127),(R (R Z7850 u55 55) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1969,(R Z5930 u116 116),Z1969,Z1969⟩,⟨(R Z2781 u114 114),Z6778,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z405,Z4220,(R (R (R Z7470 u55 55) u77 77) u119 119),Z405⟩,⟨(R u96 Z1440 96),(R Z5267 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2144,(R Z6146 u116 116),Z2144,Z2144⟩,⟨(R Z3049 u115 115),(R Z6872 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4916,Z7695,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z5459,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2275 112),(R (R Z6386 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3317,Z7001,Z3317,Z3317⟩⟩,⟨⟨(R u83 Z1017 83),Z5000,(R (R Z7772 u55 55) u119 119),(R u83 Z1017 83)⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨(R u112 Z2429 112),(R (R Z6640 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3512,Z7138,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3817,(R Z7387 u116 116),(R Z294 u66 66)⟩,⟨Z1316,Z5161,Z1316,Z1316⟩,⟨Z2016,Z5998,Z2016,Z2016⟩,⟨(R u113 Z2924 113),Z6798,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4692 u127 127),(R Z7488 u77 77),(R u74 Z504 74)⟩,⟨(R u21 Z1484 21),Z5298,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u74 Z2178 74),Z6256,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3108,Z6896,Z3108,Z3108⟩⟩,⟨⟨Z736,Z4935,(R Z7712 u116 116),Z736⟩,⟨(R u96 Z1647 96),(R Z5508 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2315,Z6526,Z2315,Z2315⟩,⟨Z3339,(R (R Z7018 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1101 21),Z5017,Z7790,(R u21 Z1101 21)⟩,⟨Z1871,Z5747,Z1871,Z1871⟩,⟨(R u112 Z2472 112),Z6680,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3557,(R Z7160 u116 116),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3566,(R (R Z7169 u55 55) u119 119),(R u65 Z30 65)⟩,⟨Z1133,(R Z5028 u127 127),Z7795,Z1133⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5752 u127 127),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R (R Z6696 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z300,Z3829,(R (R Z7392 u55 55) u119 119),Z300⟩,⟨Z1335,Z5178,Z1335,Z1335⟩,⟨(R Z2026 u119 119),Z6010,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2934 113),Z6804,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4750 u127 127),(R Z7516 u116 116),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1505,Z5307,Z1505,Z1505⟩,⟨Z2189,(R (R Z6280 u55 55) u119 119),Z2189,Z2189⟩,⟨(R (R Z3130 u53 53) u57 57),Z6925,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z741,Z4940,(R (R (R Z7719 u55 55) u116 116) u119 119),Z741⟩,⟨(R u96 Z1652 96),Z5543,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2327,Z6536,Z2327,Z2327⟩,⟨Z3375,(R Z7025 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z146,Z3639,Z7313,Z146⟩,⟨(R u83 Z1180 83),(R Z5056 u127 127),(R (R Z7814 u55 55) u119 119),(R u83 Z1180 83)⟩,⟨Z1925,(R Z5813 u127 127),Z1925,Z1925⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6728,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z340,Z3870,(R Z7434 u77 77),Z340⟩,⟨Z1363,Z5205,Z1363,Z1363⟩,⟨(R u112 Z2064 112),Z6060,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,(R (R Z6844 u55 55) u119 119),Z2979,Z2979⟩⟩,⟨⟨Z542,(R Z4812 u127 127),Z7537,Z542⟩,⟨(R u32 Z1534 32),Z5365,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2228,(R (R Z6328 u77 77) u116 116),Z2228,Z2228⟩,⟨Z3167,Z6948,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4965 u127 127),(R (R Z7737 u55 55) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5611,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2359 48),Z6570,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3434,(R Z7071 u77 77),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3677,Z7355,(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5083,(R (R (R Z7837 u55 55) u116 116) u119 119),(R u96 Z1236 96)⟩,⟨Z1955,(R Z5865 u127 127),Z1955,Z1955⟩,⟨Z2750,Z6765,Z2750,Z2750⟩⟩,⟨⟨Z377,Z4056,(R Z7454 u77 77),Z377⟩,⟨(R u83 Z1406 83),Z5253,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2121,Z6100,Z2121,Z2121⟩,⟨Z3009,Z6861,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z593 74),(R Z4903 u127 127),(R (R Z7557 u55 55) u119 119),(R u74 Z593 74)⟩,⟨(R u32 Z1576 32),Z5403,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2248 48),Z6366,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,(R (R Z6988 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u83 Z967 83),Z4985,(R (R (R Z7755 u55 55) u116 116) u119 119),(R u83 Z967 83)⟩,⟨Z1796,(R Z5671 u127 127),Z1796,Z1796⟩,⟨Z2401,Z6612,Z2401,Z2401⟩,⟨Z3460,Z7120,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3756,Z7374,(R Z272 u5 5)⟩,⟨Z1292,Z5138,Z1292,Z1292⟩,⟨Z1976,Z5951,Z1976,Z1976⟩,⟨Z2852,(R Z6785 u77 77),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z447 65),(R Z4512 u127 127),(R (R Z7477 u77 77) u116 116),(R u65 Z447 65)⟩,⟨(R u96 Z1451 96),Z5272,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2162 u10 10),(R (R Z6156 u55 55) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3055,Z6877,Z3055,Z3055⟩⟩,⟨⟨(R Z693 u10 10),Z4924,Z7700,(R Z693 u10 10)⟩,⟨(R u32 Z1629 32),(R Z5480 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2286 112),Z6400,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3322,Z7006,Z3322,Z3322⟩⟩,⟨⟨(R u21 Z1044 21),Z5005,Z7777,(R u21 Z1044 21)⟩,⟨Z1846,Z5721,Z1846,Z1846⟩,⟨(R u48 Z2456 48),Z6652,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3522,Z7143,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7296 u77 77),(R u1 Z38 1)⟩,⟨Z1139,Z5033,Z7800,Z1139⟩,⟨Z1905,(R Z5778 u127 127),Z1905,Z1905⟩,⟨(R u112 Z2481 112),Z6712,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3848,Z7396,Z310⟩,⟨(R u74 Z1339 74),(R Z5186 u127 127),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2032 48),Z6020,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2942,Z6832,Z2942,Z2942⟩⟩,⟨⟨Z519,Z4760,Z7521,Z519⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5312 u127 127),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2203,(R Z6296 u77 77),Z2203,Z2203⟩,⟨Z3141,(R Z6932 u77 77),Z3141,Z3141⟩⟩,⟨⟨Z747,Z4944,Z7724,Z747⟩,⟨(R u96 Z1656 96),Z5548,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2338,(R Z6546 u116 116),Z2338,Z2338⟩,⟨Z3388,(R (R Z7031 u55 55) u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z158,Z3654,Z7318,Z158⟩,⟨(R u32 Z1203 32),Z5062,(R Z7818 u116 116),(R u32 Z1203 32)⟩,⟨Z1931,(R Z5834 u127 127),Z1931,Z1931⟩,⟨(R u51 Z2637 51),Z6734,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R Z348 u67 67),Z3874,(R Z7439 u77 77),(R Z348 u67 67)⟩,⟨(R Z1381 u19 19),Z5217,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u112 Z2071 112),Z6070,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,Z6848,Z2988,Z2988⟩⟩,⟨⟨Z551,Z4854,(R (R Z7542 u55 55) u119 119),Z551⟩,⟨(R u96 Z1548 96),(R Z5372 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2232,(R (R (R Z6334 u55 55) u77 77) u119 119),Z2232,Z2232⟩,⟨Z3180,Z6952,Z3180,Z3180⟩⟩,⟨⟨Z883,Z4969,Z7741,Z883⟩,⟨(R Z1759 u114 114),Z5645,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2363 48),Z6582,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3441,(R Z7079 u77 77),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3699,Z7360,(R u65 Z221 65)⟩,⟨(R u96 Z1244 96),Z5097,(R Z7841 u116 116),(R u96 Z1244 96)⟩,⟨Z1959,Z5869,Z1959,Z1959⟩,⟨Z2763,Z6771,Z2763,Z2763⟩⟩,⟨⟨Z389,Z4084,(R Z7458 u77 77),Z389⟩,⟨(R u32 Z1419 32),Z5260,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2130,Z6114,Z2130,Z2130⟩,⟨(R u51 Z3019 51),(R (R Z6865 u55 55) u119 119),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z621,Z4907,Z7566,Z621⟩,⟨(R u32 Z1580 32),(R Z5414 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2255 48),Z6374,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6993,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4992,Z7762,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5697 u127 127),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z6626,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3489,(R (R Z7124 u55 55) u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z281,Z3761,Z7378,Z281⟩,⟨(R Z1304 u81 81),Z5144,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1990,(R Z5970 u77 77),Z1990,Z1990⟩,⟨(R Z2865 u55 55),(R (R (R Z6789 u55 55) u77 77) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 Z489 74),Z4600,(R Z7481 u77 77),(R u74 Z489 74)⟩,⟨(R u96 Z1458 96),Z5277,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2168,Z6166,Z2168,Z2168⟩,⟨Z3078,Z6881,Z3078,Z3078⟩⟩,⟨⟨(R u74 Z714 74),Z4928,Z7705,(R u74 Z714 74)⟩,⟨(R u32 Z1636 32),(R Z5498 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2304,Z6504,Z2304,Z2304⟩,⟨Z3326,(R Z7010 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5010,Z7781,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1857,Z5727,Z1857,Z1857⟩,⟨(R u48 Z2463 48),(R (R (R Z6659 u55 55) u116 116) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3530,(R Z7152 u116 116),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3616,(R (R Z7301 u77 77) u116 116),(R u1 Z45 1)⟩,⟨(R Z1143 u85 85),Z5042,(R Z7805 u116 116),(R Z1143 u85 85)⟩,⟨Z1912,(R Z5788 u127 127),Z1912,Z1912⟩,⟨(R u112 Z2485 112),Z6720,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3860,(R Z7402 u77 77),(R Z322 u5 5)⟩,⟨(R u74 Z1343 74),Z5193,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2041 48),Z6032,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z6836,Z2962,Z2962⟩⟩,⟨⟨Z531,Z4773,(R (R Z7527 u55 55) u119 119),Z531⟩,⟨(R u32 Z1520 32),Z5346,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2209,(R Z6312 u77 77),Z2209,Z2209⟩,⟨(R Z3153 u127 127),(R Z6938 u77 77),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z773 u77 77),Z4948,(R (R Z7728 u55 55) u119 119),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5580 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2345 u77 77),(R (R Z6553 u55 55) u119 119),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3395,Z7036,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z163,Z3661,Z7345,Z163⟩,⟨(R u32 Z1215 32),Z5066,Z7825,(R u32 Z1215 32)⟩,⟨Z1937,(R Z5849 u127 127),Z1937,Z1937⟩,⟨Z2648,Z6740,Z2648,Z2648⟩⟩,⟨⟨Z353,Z3878,(R Z7444 u77 77),Z353⟩,⟨(R u83 Z1394 83),Z5224,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2084,(R Z6080 u116 116),Z2084,Z2084⟩,⟨Z2995,Z6853,Z2995,Z2995⟩⟩,⟨⟨(R Z560 u67 67),(R Z4875 u127 127),(R Z7546 u116 116),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),Z5376,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2236,(R Z6340 u77 77),Z2236,Z2236⟩,⟨Z3189,Z6957,Z3189,Z3189⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4973,Z7745,(R (R Z906 u17 17) u50 50)⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨(R u112 Z2377 112),(R (R Z6588 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3447,Z7085,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z247,Z3706,Z7365,Z247⟩,⟨(R (R Z1275 u9 9) u17 17),Z5106,(R (R Z7845 u55 55) u119 119),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1966,Z5879,Z1966,Z1966⟩,⟨Z2775,(R (R Z6775 u55 55) u119 119),Z2775,Z2775⟩⟩,⟨⟨Z401,Z4164,(R Z7465 u77 77),Z401⟩,⟨(R u32 Z1430 32),Z5264,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2135,Z6138,Z2135,Z2135⟩,⟨Z3041,(R Z6869 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4911,(R Z7691 u116 116),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),(R Z5453 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2269 112),Z6382,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6998,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1010 u19 19),Z4996,Z7769,(R Z1010 u19 19)⟩,⟨Z1828,(R Z5706 u127 127),Z1828,Z1828⟩,⟨(R u48 Z2410 48),Z6634,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3496,(R Z7131 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z288,Z3810,(R Z7383 u116 116),Z288⟩,⟨Z1309,Z5152,Z1309,Z1309⟩,⟨Z2007,Z5992,Z2007,Z2007⟩,⟨(R (R Z2891 u116 116) u119 119),Z6795,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R u74 Z497 74),Z4668,(R (R (R Z7485 u55 55) u77 77) u119 119),(R u74 Z497 74)⟩,⟨(R u21 Z1477 21),(R Z5284 u127 127),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u74 Z2172 74),Z6250,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3103 u116 116),Z6891,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z721 u77 77),Z4932,Z7709,(R Z721 u77 77)⟩,⟨(R u96 Z1644 96),(R Z5505 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2312,Z6516,Z2312,Z2312⟩,⟨Z3333,Z7015,Z3333,Z3333⟩⟩,⟨⟨(R u21 Z1098 21),Z5014,(R Z7785 u116 116),(R u21 Z1098 21)⟩,⟨(R Z1868 u116 116),Z5744,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2468 48),(R Z6672 u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3540,Z7157,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3620,Z7309,(R u1 Z99 1)⟩,⟨Z1147,Z5051,Z7810,Z1147⟩,⟨Z1920,Z5808,Z1920,Z1920⟩,⟨(R u113 Z2518 113),Z6724,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z330,Z3864,(R (R (R Z7407 u55 55) u77 77) u119 119),Z330⟩,⟨Z1351,Z5198,Z1351,Z1351⟩,⟨(R u48 Z2048 48),(R Z6044 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6840,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),(R Z4783 u127 127),Z7532,(R Z536 u9 9)⟩,⟨(R u32 Z1530 32),Z5358,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2219,(R Z6322 u77 77),Z2219,Z2219⟩,⟨(R Z3157 u127 127),(R (R (R Z6942 u55 55) u77 77) u119 119),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4952,Z7733,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z5588,Z1723,Z1723⟩,⟨(R u48 Z2349 48),Z6560,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3425,Z7061,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z185,Z3668,(R (R Z7349 u55 55) u119 119),Z185⟩,⟨(R u32 Z1221 32),Z5071,Z7832,(R u32 Z1221 32)⟩,⟨Z1948,Z5860,Z1948,Z1948⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z6744 u55 55) u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z359,Z3882,(R (R (R Z7449 u55 55) u77 77) u119 119),Z359⟩,⟨(R u83 Z1401 83),Z5237,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6088 u55 55) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2999,(R Z6857 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z574,(R Z4897 u127 127),Z7551,Z574⟩,⟨Z1572,(R Z5381 u127 127),Z1572,Z1572⟩,⟨Z2240,Z6358,Z2240,Z2240⟩,⟨Z3207,Z6984,Z3207,Z3207⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z4978 u127 127),(R (R Z7750 u55 55) u119 119),(R (R Z930 u66 66) u81 81)⟩,⟨(R u51 Z1782 51),(R Z5662 u127 127),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2387 112),Z6604,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,Z7090,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z264,Z3715,Z7370,Z264⟩,⟨Z1281,Z5122,(R (R Z7851 u55 55) u119 119),Z1281⟩,⟨Z1970,Z5934,Z1970,Z1970⟩,⟨(R Z2782 u114 114),(R Z6779 u77 77),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4228,(R Z7472 u77 77),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1444 96),Z5268,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2153,(R Z6148 u116 116),Z2153,Z2153⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z6873 u116 116),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z671,(R Z4920 u127 127),Z7696,Z671⟩,⟨(R u96 Z1606 96),Z5460,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2279 112),(R (R Z6388 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3318,Z7002,Z3318,Z3318⟩⟩,⟨⟨(R u83 Z1018 83),(R Z5001 u127 127),Z7773,(R u83 Z1018 83)⟩,⟨Z1839,Z5712,Z1839,Z1839⟩,⟨(R u112 Z2431 112),Z6644,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3515,(R Z7139 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3823,(R (R Z7388 u55 55) u119 119),(R Z295 u66 66)⟩,⟨Z1325,Z5163,Z1325,Z1325⟩,⟨Z2018,Z6002,Z2018,Z2018⟩,⟨(R u113 Z2927 113),Z6799,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4720 u127 127),Z7512,(R u74 (R Z506 u66 66) 74)⟩,⟨Z1485,Z5303,Z1485,Z1485⟩,⟨Z2179,Z6259,Z2179,Z2179⟩,⟨Z3109,(R (R Z6897 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z737,(R Z4936 u127 127),Z7713,Z737⟩,⟨(R u96 Z1648 96),Z5511,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2316,Z6528,Z2316,Z2316⟩,⟨Z3341,Z7020,Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1102 21),Z5018,(R (R Z7791 u55 55) u119 119),(R u21 Z1102 21)⟩,⟨Z1873,Z5748,Z1873,Z1873⟩,⟨(R u112 Z2473 112),Z6684,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3559,(R Z7162 u116 116),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41384 ok41384)
