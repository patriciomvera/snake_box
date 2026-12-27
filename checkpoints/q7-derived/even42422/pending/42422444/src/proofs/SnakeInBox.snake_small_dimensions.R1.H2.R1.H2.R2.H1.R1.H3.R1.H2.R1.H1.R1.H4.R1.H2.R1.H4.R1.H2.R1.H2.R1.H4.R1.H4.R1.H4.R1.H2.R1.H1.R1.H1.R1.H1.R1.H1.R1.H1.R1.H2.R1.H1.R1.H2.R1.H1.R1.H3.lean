import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30986 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3342715) (lf 286731) (lf 286731)) (node (lf 89464347826477860678582280) (lf 6862891436130552741904) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15906480331) (lf 1157552656979132428) (lf 15906480331) (lf 15906480331)) (node (lf 1135043461982863572) (lf 11006148628) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 113810124972175) (lf 918817891968114712) (lf 113810124972175) (lf 113810124972175)) (node (lf 1378131176279400482) (lf 9150296715071022415900) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1777877) (lf 17248337958) (lf 1777877) (lf 1777877)) (node (lf 14093889002893577470046) (lf 82471291338774) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 963870386419851410) (lf 810740296400142376) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001394393243) (lf 9371783745845017919518) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523604059) (lf 1125974681820758024) (lf 8523604059) (lf 8523604059)) (node (lf 3244315) (lf 1044925281423130660) (lf 3244315) (lf 3244315))) (node (node (lf 52231030431771) (lf 1144014371850010678) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 9372062982216054931510) (lf 2105535) (lf 2105535)) (node (lf 1941613) (lf 108861046964236) (lf 1941613) (lf 1941613)) (node (lf 3260747) (lf 9224471024023693590598) (lf 3260747) (lf 3260747)))) (node (node (node (lf 92369178460297) (lf 734170311808974864) (lf 92369178460297) (lf 92369178460297)) (node (lf 8560118009301034107016) (lf 9371765723749927010320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300559) (lf 1157559254183215118) (lf 114912858300559) (lf 114912858300559)) (node (lf 113643749955257345633878072) (lf 108856349179924) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 44531361882121) (lf 711654507528044572) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152768102564) (lf 8043600157037493141532) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973401685) (lf 15838576673) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 747682203894595610) (lf 2105585) (lf 2105585))) (node (node (lf 32437539397643) (lf 918828887084204067) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094009373) (lf 9371864816135868874792) (lf 4094009373) (lf 4094009373)) (node (lf 14966972575) (lf 9002749773083725561864) (lf 14966972575) (lf 14966972575)) (node (lf 3227941) (lf 1044926380934758438) (lf 3227941) (lf 3227941))) (node (node (lf 8191075032088930599054) (lf 1080976068271767587) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 1135039063399415980) (lf 9529622542) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3359067))) (node (node (node (lf 24740957921293) (lf 918823943845543952) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 6641539518842936737816) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 10805493780) (lf 7583965263) (lf 7583965263)) (node (lf 69827243499579) (lf 1099008059235991572) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1237139) (lf 1080949679992627228) (lf 1237139) (lf 1237139)) (node (lf 104465954168998) (lf 9150566931048665137180) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711884953) (lf 141303619682354) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 7453376403172240179226) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 927837185984806947) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 7527109346167288709164) (lf 8523341883) (lf 8523341883)) (node (lf 1777873) (lf 1044909887320375304) (lf 1777873) (lf 1777873)) (node (lf 3506477) (lf 134153975529546) (lf 3506477) (lf 3506477))) (node (node (lf 417827) (lf 981901273039798339) (lf 417827) (lf 417827)) (node (lf 1908953) (lf 88520082333708) (lf 1908953) (lf 1908953)) (node (lf 139653681889454) (lf 9529868302) (lf 139653681889454) (lf 139653681889454)) (lf 3309923))) (node (node (node (lf 918828891648401546) (lf 734172511369134104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288702993) (lf 9371765728147973521432) (lf 3288702993) (lf 3288702993)) (node (lf 16309215445) (lf 1062938033081122842) (lf 16309215445) (lf 16309215445)) (node (lf 2072701) (lf 738672810179985430) (lf 2072701) (lf 2072701))) (node (node (lf 1252030385236410391) (lf 918823944785068062) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639145) (lf 6862999530218191224862) (lf 12416639145) (lf 12416639145)) (node (lf 16846119067) (lf 141303082827884) (lf 16846119067) (lf 16846119067)) (node (lf 3522833) (lf 11006263332) (lf 3522833) (lf 3522833))) (node (node (lf 51129237069837) (lf 1080962877555081268) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 9372080992216517935150) (lf 17114325151) (lf 17114325151)) (node (lf 197920146923560) (lf 6124994649384040972300) (lf 197920146923560) (lf 197920146923560)) (node (lf 3350935) (lf 1126008766681628722) (lf 3350935) (lf 3350935))) (node (node (lf 10846928735012546469922) (lf 1135039058432458864) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 120410282221707) (lf 88519813808136) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867093) (lf 9224434964440348983310) (lf 68727597867093) (lf 68727597867093)) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 9371648630159615164432) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432077) (lf 88520082243596) (lf 14027432077) (lf 14027432077)) (node (lf 1135043461982617780) (lf 1125990074983677972) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 113811198828687) (lf 954846689523949592) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524299827) (lf 8043537106642709839900) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 1125991177113255974) (lf 1761367) (lf 1761367)) (node (lf 17114816735) (lf 891795197510860822) (lf 17114816735) (lf 17114816735))) (node (node (lf 84628054252200188107210772) (lf 927833893154439208) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 8043708244528061857822) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376054815) (lf 7453160220494521352200) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 11140481062) (lf 3440925) (lf 3440925))) (node (node (lf 86440483642843358226989070) (lf 963872585778118714) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105533) (lf 9371864826031473524794) (lf 2105533) (lf 2105533)) (node (lf 62129722466349) (lf 134149814779916) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391821) (lf 1126029657402949740) (lf 3391821) (lf 3391821)))) (node (node (node (lf 5033271307) (lf 711647908310794256) (lf 5033271307) (lf 5033271307)) (node (lf 90673421238059478307602444) (lf 9371864802941729341456) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 91270269943828) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410180968664) (lf 137447141163028) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 82209907429036952849072140) (lf 810737553593761820) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 7822257242551085383708) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 17248977012) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 108861986488346) (lf 3227907) (lf 3227907))) (node (node (lf 50029859659787) (lf 981879282807103532) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107373) (lf 6715425585324827770924) (lf 12685107373) (lf 12685107373)) (node (lf 778321) (lf 747672308289945608) (lf 778321) (lf 778321)) (node (lf 3162407) (lf 15838576690) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 1135019264605519907) (lf 1318945) (lf 1318945)) (node (lf 1468220762757849154) (lf 9372026966613175435342) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114734827) (lf 82472901722126) (lf 17114734827) (lf 17114734827)) (lf 3318163))) (node (node (node (lf 9887652997286160605194) (lf 954842291477438480) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879702695) (lf 6346436649659320827928) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 10805755926) (lf 7583965201) (lf 7583965201)) (node (lf 140204713140443) (lf 6125012669280108625942) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 46732801155093) (lf 1134996726765027356) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 9372080982320913285148) (lf 1515577) (lf 1515577)) (node (lf 67626072629275) (lf 909835985037639750) (lf 67626072629275) (lf 67626072629275)) (node (lf 3227913) (lf 9224263834251578359834) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 1116988373153112110) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 7600977387255553949740) (lf 4228243487) (lf 4228243487)) (node (lf 1712289) (lf 8560199052099731406856) (lf 1712289) (lf 1712289)) (node (lf 3506479) (lf 137454523727976) (lf 3506479) (lf 3506479))) (node (node (lf 29140078370853) (lf 1144030862041055299) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766020744) (lf 134151224172660) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 111225898279994892218925104) (lf 129751902421006) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309929))) (node (node (node (lf 25839664226315) (lf 711652308504789016) (lf 25839664226315) (lf 25839664226315)) (node (lf 7583703057) (lf 9372080980121890029592) (lf 7583703057) (lf 7583703057)) (node (lf 16309248215) (lf 747687708901818404) (lf 16309248215) (lf 16309248215)) (node (lf 114852675792889672658419804) (lf 8560036930209727168534) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 87421443301523) (lf 954852741804097566) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 7600878300367170224158) (lf 12416622745) (lf 12416622745)) (node (lf 6241869901) (lf 76974940848136) (lf 6241869901) (lf 6241869901)) (node (lf 3293461) (lf 134151425392676) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280076) (lf 1144013272338382900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056831) (lf 8043618184630142189620) (lf 1056831) (lf 1056831)) (node (lf 16712016041) (lf 9002686724887965515788) (lf 16712016041) (lf 16712016041)) (node (lf 3473729) (lf 127551268519986) (lf 3473729) (lf 3473729))) (node (node (lf 100617059377319) (lf 1135043453861691459) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053955576194228362) (lf 88520081440780) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1675407239156768820) (lf 82466727706644) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3277175)))) (node (node (node (node (lf 1188972293469110281) (lf 3359103) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 101716168319113) (lf 7526983229984559317008) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 141296773791758) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 91267384262676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 927837191354318991) (lf 1080953530968047640) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987297813) (lf 8043555121041219354652) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384967) (lf 13288128545) (lf 14564384967) (lf 14564384967)) (node (lf 2105473) (lf 9224281846451064619030) (lf 2105473) (lf 2105473))) (node (node (lf 972865490711134344) (lf 1080956280485314600) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1548349) (lf 9298140884738121613342) (lf 1548349) (lf 1548349)) (node (lf 14967070935) (lf 84671522357256) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 129753513033766) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614550765582) (lf 1116994973108994106) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 8855419042361449857082) (lf 1450145) (lf 1450145)) (node (lf 132507057873101) (lf 7453376395475658784780) (lf 132507057873101) (lf 132507057873101)) (lf 3408207))) (node (node (node (lf 9597722763) (lf 774698303698001936) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 6198808653873847435288) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197967) (lf 2105364) (lf 13893197967) (lf 13893197967)) (node (lf 9445854496202495295672) (lf 1098987168514752532) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 114908697059469) (lf 918823944650850332) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633258023) (lf 9297996768450533867548) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777879) (lf 16778215457) (lf 1777879) (lf 1777879)) (node (lf 3293443) (lf 134150754304026) (lf 3293443) (lf 3293443))) (node (node (lf 10404368998033204142090) (lf 1116987276527599660) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 761937) (lf 108860778528776) (lf 761937) (lf 761937)) (node (lf 3326247) (lf 111063962566726) (lf 3326247) (lf 3326247))) (node (node (lf 270353) (lf 981897979403911246) (lf 270353) (lf 270353)) (node (lf 1777863) (lf 9372026971011221946454) (lf 1777863) (lf 1777863)) (node (lf 17114685647) (lf 675618017350172686) (lf 17114685647) (lf 17114685647)) (lf 3473761))) (node (node (node (lf 112710479093899) (lf 1080953530431176720) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745419407) (lf 6641602569237720039448) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 747686059164614682) (lf 14027448465) (lf 14027448465)) (node (lf 140204578857179) (lf 8559982887014198624278) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1243039680132481045) (lf 783713199668355102) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120639543) (lf 8043537107742221467678) (lf 8120639543) (lf 8120639543)) (node (lf 12765696388745191309338) (lf 108862456643654) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3162383) (lf 9003056027753991962650) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539944263818) (lf 837768491234181172) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 194620672196642) (lf 1044909888260341768) (lf 194620672196642) (lf 194620672196642)) (node (lf 3309875) (lf 16375529588) (lf 3309875) (lf 3309875))) (node (node (lf 1315079681447600162) (lf 1144031964036055126) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 43435877294091) (lf 141296371138568) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175145169) (lf 1098956382189010958) (lf 16175145169) (lf 16175145169)) (lf 3375473))) (node (node (node (lf 25840603750411) (lf 783715955561054232) (lf 25840603750411) (lf 25840603750411)) (node (lf 16174686383) (lf 6641539521041959993372) (lf 16174686383) (lf 16174686383)) (node (lf 119861130461330) (lf 1044925284308811812) (lf 119861130461330) (lf 119861130461330)) (node (lf 114852675792886373586534460) (lf 111060741341206) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118208171548823) (lf 1116982328389730334) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622809) (lf 7527109338470707314718) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 693629111150739464) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 1044925280483164196) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228684) (lf 918834390481076278) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 466993) (lf 8043618185729653817398) (lf 466993) (lf 466993)) (node (lf 7315742795) (lf 6125057699778824273932) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 137447141720114) (lf 3162439) (lf 3162439))) (node (node (lf 1384489) (lf 5756068777307456864272) (lf 1384489) (lf 1384489)) (node (lf 51132458688525) (lf 1157509776025010188) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905641320629) (lf 747682203089190932) (lf 136905641320629) (lf 136905641320629)) (lf 3424633)))) (node (node (node (node (lf 92919001391241) (lf 3473791) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123428) (lf 7895981161854204739600) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100948774286038799349235726) (lf 17248141326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528440393817) (lf 15838576660) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 26939175854093) (lf 1134990677303123992) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859460773) (lf 8043564128240474112028) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430036119) (lf 13557309514) (lf 14430036119) (lf 14430036119)) (node (lf 1056881) (lf 9002749782979330211866) (lf 1056881) (lf 1056881))) (node (node (lf 1269787) (lf 810742501865848876) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 6641602578033813061672) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 693629117324804104) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 891803990382493734) (lf 3490079) (lf 3490079))) (node (node (lf 122606218076303) (lf 1144016570873266234) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 9298239979323086733370) (lf 581699) (lf 581699)) (node (lf 139104396091565) (lf 8707908114877520871436) (lf 139104396091565) (lf 139104396091565)) (lf 3539285))) (node (node (node (lf 13624270987) (lf 810737552788455440) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693858444) (lf 7526974227183351070744) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972559) (lf 111061479538708) (lf 14966972559) (lf 14966972559)) (node (lf 69827377979451) (lf 1062960569982205972) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 963859940924637212) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93694038668630720082395158) (lf 9371864809538799108124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885013) (lf 108862456250418) (lf 16711885013) (lf 16711885013)) (node (lf 3416479) (lf 1044919782925025306) (lf 3416479) (lf 3416479))) (node (node (lf 120407194837147) (lf 1135001672419401772) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091037) (lf 9150395803058917769260) (lf 16980091037) (lf 16980091037)) (node (lf 1827033) (lf 9127772168) (lf 1827033) (lf 1827033)) (node (lf 3522857) (lf 13288521798) (lf 3522857) (lf 3522857))) (node (node (lf 1319057) (lf 1135020364117164067) (lf 1319057) (lf 1319057)) (node (lf 14027382921) (lf 9372081016405773746266) (lf 14027382921) (lf 14027382921)) (node (lf 139654084772046) (lf 90169483231246) (lf 139654084772046) (lf 139654084772046)) (lf 3162467))) (node (node (node (lf 112711552868493) (lf 1134986279256350736) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719401) (lf 6715425574329711493144) (lf 3288719401) (lf 3288719401)) (node (lf 1974481) (lf 891801247240732698) (lf 1974481) (lf 1974481)) (node (lf 9372081034555501002938) (lf 90170020102166) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 30238650343447) (lf 810734798842003486) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 8043555122140730982430) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356811) (lf 1157559260223012968) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408145) (lf 91270471270436) (lf 3408145) (lf 3408145))) (node (node (lf 15944730714125) (lf 954862087988478004) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 9298276000423524368428) (lf 12819292319) (lf 12819292319)) (node (lf 16242262178) (lf 693631310173995020) (lf 16242262178) (lf 16242262178)) (node (lf 3359031) (lf 1044943972181000242) (lf 3359031) (lf 3359031))) (node (node (lf 98967322140834) (lf 1144034163059310682) (lf 98967322140834) (lf 98967322140834)) (node (lf 99740291233317385788735498) (lf 909815644542287880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 9002920913168100835342) (lf 16846332147) (lf 16846332147)) (lf 3482023))) (node (node (node (lf 9961593105863934074890) (lf 819738699561877528) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11879653521) (lf 7822131141761518780444) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 1157559255659610148) (lf 1744981) (lf 1744981)) (node (lf 1153060609606975676) (lf 137449020801046) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 819742003801809042) (lf 774711505823563816) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 67624193450011) (lf 8043618172535514284062) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369885) (lf 891787497707831304) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 7453376408669798318116) (lf 3424537) (lf 3424537))) (node (node (lf 34636696870935) (lf 981884785264377910) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 7896134305132256542774) (lf 1564861) (lf 1564861)) (node (lf 15906726091) (lf 9224110704167666089996) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 909835984299442246) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241161) (lf 7526956208386795044880) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285802504204) (lf 9395511308) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104933028053) (lf 1044919782924828692) (lf 139104933028053) (lf 139104933028053)) (lf 3539321))))) (node (node (node (node (node (lf 141841429446666) (lf 3375485) (lf 141841429446666) (lf 141841429446666)) (node (lf 89464347826477860678565896) (lf 7600761199080276983824) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13758980237) (lf 1157554856002420748) (lf 13758980237) (lf 13758980237)) (node (lf 1135043461982863540) (lf 891802890870751252) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 113811198713999) (lf 927831143637172248) (lf 113811198713999) (lf 113811198713999)) (node (lf 1378133375302656034) (lf 9297870667660967264284) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16443449557) (lf 141298384650278) (lf 16443449557) (lf 16443449557)) (node (lf 115457138711704186634616894) (lf 1125982378402398230) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1253401) (lf 819747502097350696) (lf 1253401) (lf 1253401)) (node (lf 138001528610971) (lf 8043699237328807100446) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087583) (lf 6051207670890045292552) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 9003074047650059616292) (lf 3277083) (lf 3277083))) (node (node (lf 34636696838159) (lf 918836589504331834) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 9372080996614564446262) (lf 1548473) (lf 1548473)) (node (lf 68727060930667) (lf 111060070252556) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293515) (lf 9224416983027188301898) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 684626312694005776) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 8043618164838932889616) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 88520216461326) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641238713) (lf 129749620244500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 44533509398537) (lf 756694358065217564) (lf 44533509398537) (lf 44533509398537)) (node (lf 134153036538020) (lf 9371765730346996776988) (lf 134153036538020) (lf 134153036538020)) (node (lf 8120901719) (lf 15839010924) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 7305658335394219212826) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442059) (lf 918828892922937388) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107757) (lf 9372026945722454507560) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 738665113598590984) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 13288128562) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627843104918) (lf 1080976071694614604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762757849154) (lf 9298276018015710412876) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1080994218401956012) (lf 78068681179150) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3391835))) (node (node (node (lf 42333143965709) (lf 927820693310300176) (lf 42333143965709) (lf 42333143965709)) (node (lf 1360121175547961358) (lf 6862900447727854010392) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465169) (lf 17247944724) (lf 5436465169) (lf 5436465169)) (node (lf 13946297033705294348346) (lf 134148338384916) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1269907) (lf 1116982328255512604) (lf 1269907) (lf 1269907)) (node (lf 104465954168982) (lf 9298140883638609985564) (lf 104465954168982) (lf 104465954168982)) (node (lf 1794139) (lf 10805493810) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 8560181047596826542106) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820755) (lf 927837191689322542) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309039) (lf 8043618180232095678508) (lf 4228309039) (lf 4228309039)) (node (lf 2105561) (lf 1098953083654127624) (lf 2105561) (lf 2105561)) (node (lf 3522861) (lf 13556957258) (lf 3522861) (lf 3522861))) (node (node (lf 1351843) (lf 1117009266760155220) (lf 1351843) (lf 1351843)) (node (lf 1777801) (lf 88520216551438) (lf 1777801) (lf 1777801)) (node (lf 1974385) (lf 108861181181966) (lf 1974385) (lf 1974385)) (lf 3342691))) (node (node (node (lf 918828892453707914) (lf 702645109250031640) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703085) (lf 8043618169236979400728) (lf 7583703085) (lf 7583703085)) (node (lf 14430150803) (lf 1157554856941944858) (lf 14430150803) (lf 14430150803)) (node (lf 68727732084845) (lf 9224110709665224228886) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1252047977422454807) (lf 927828389891694622) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639129) (lf 7896017198347805163550) (lf 12416639129) (lf 12416639129)) (node (lf 138003407790235) (lf 1126029660020228204) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178773) (lf 108862657576996) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569877) (lf 1116991674574110772) (lf 51131384569877) (lf 51131384569877)) (node (lf 516157) (lf 7896026217641687826484) (lf 516157) (lf 516157)) (node (lf 16712081641) (lf 82472767504396) (lf 16712081641) (lf 16712081641)) (node (lf 3375425) (lf 1044946171204288562) (lf 3375425) (lf 3375425))) (node (node (lf 1324083581899038754) (lf 1144046257687216240) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 129207314768011) (lf 1125988426656464904) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727597867061) (lf 738672804676943892) (lf 68727597867061) (lf 68727597867061)) (lf 3309941)))) (node (node (node (node (lf 10872832138) (lf 3473789) (lf 10872832138) (lf 10872832138)) (node (lf 128104447402149) (lf 6346391609265000529936) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 1125988426924900364) (lf 130306155323533) (lf 130306155323533)) (node (lf 69827109511255) (lf 11140382740) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 783713206245908618) (lf 963859940656201752) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 29140480991253) (lf 6641602571436743295004) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 409633) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114816703) (lf 8560199059796312801302) (lf 17114816703) (lf 17114816703))) (node (node (lf 84628054252200188107210760) (lf 954855490918711336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261210) (lf 8043735266125826129950) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604047) (lf 8559964864919107715080) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 108862791794726) (lf 3473693) (lf 3473693))) (node (node (lf 86441664234464075638292494) (lf 981886984287633466) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515697) (lf 8043708259921224646714) (lf 1515697) (lf 1515697)) (node (lf 68726792233005) (lf 9396207628) (lf 68726792233005) (lf 68726792233005)) (lf 3457357))) (node (node (node (lf 1812062219) (lf 734173610343907344) (lf 1812062219) (lf 1812062219)) (node (lf 97318390243469) (lf 9372026932528314974224) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 141298384551956) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410180968632) (lf 909835981346619412) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 82209907429036952849072136) (lf 819744752848519196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638307680295) (lf 8043618171436002656284) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901657) (lf 966689) (lf 8120901657) (lf 8120901657)) (node (lf 3252619) (lf 111061009776666) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 1080958476085461027) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 6862999537914772619308) (lf 12685107357) (lf 12685107357)) (node (lf 1056863) (lf 8560036922513145774088) (lf 1056863) (lf 1056863)) (node (lf 3211559) (lf 16375513138) (lf 3211559) (lf 3211559))) (node (node (lf 270367) (lf 1135019267223158860) (lf 270367) (lf 270367)) (node (lf 14430101703) (lf 9372081009808703979598) (lf 14430101703) (lf 14430101703)) (node (lf 17114734799) (lf 675618012786769934) (lf 17114734799) (lf 17114734799)) (lf 3375457))) (node (node (node (lf 9887797112474236461066) (lf 963859940119330832) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879702671) (lf 6420223625954293252120) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 17248206870) (lf 14027448525) (lf 14027448525)) (node (lf 140204713140411) (lf 84672461881366) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 46732801187861) (lf 1134992876326379548) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 6715371534432717832222) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955624935450) (lf 1157536168196784198) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293449) (lf 8560199061995336056858) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 819754099167117364) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341871) (lf 8043699245025388494892) (lf 8523341871) (lf 8523341871)) (node (lf 1153043564894748832) (lf 9002920909869565952008) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3162419) (lf 134156257230956) (lf 3162419) (lf 3162419))) (node (node (lf 10773132750418941878306) (lf 1080981569252753494) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1663051) (lf 137449759055994) (lf 1663051) (lf 1663051)) (node (lf 16175177961) (lf 134149948997646) (lf 16175177961) (lf 16175177961)) (lf 3342697))) (node (node (node (lf 25840603766799) (lf 756694357796782104) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 6198817663272125448220) (lf 11879702701) (lf 11879702701)) (node (lf 14698602643) (lf 11006148641) (lf 14698602643) (lf 14698602643)) (node (lf 114852675792889672658419772) (lf 747680009434742806) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100615582834835) (lf 963859941058854942) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622837) (lf 7896026205547059920926) (lf 16711622837) (lf 16711622837)) (node (lf 8389369947) (lf 8707493781512778776584) (lf 8389369947) (lf 8389369947)) (node (lf 3326229) (lf 11006820388) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 1144013269854871604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499769) (lf 9371864822732938641460) (lf 499769) (lf 499769)) (node (lf 136355549880488) (lf 6051225687487578062860) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506497) (lf 1099008059235991602) (lf 3506497) (lf 3506497))) (node (node (lf 95668787273890) (lf 1144050655733727352) (lf 95668787273890) (lf 95668787273890)) (node (lf 1053962173263995018) (lf 76974471151628) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1675405039931916340) (lf 909809593067159572) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3342711)))) (node (node (node (node (lf 145137145610249) (lf 3383707) (lf 145137145610249) (lf 145137145610249)) (node (lf 128105521160357) (lf 8043492064049366286352) (lf 128105521160357) (lf 128105521160357)) (node (lf 43435743043599) (lf 725164211931660302) (lf 43435743043599) (lf 43435743043599)) (node (lf 1684412239320891446) (lf 409620) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 927837191354310794) (lf 1116982327987077144) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93091568025198314593337380) (lf 9297933718055750565916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384919) (lf 13288874054) (lf 14564384919) (lf 14564384919)) (node (lf 1056895) (lf 1098960780370280470) (lf 1056895) (lf 1056895))) (node (node (lf 972878685320454294) (lf 1116985077504344104) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124085) (lf 9371927861033094037534) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 693629112761401352) (lf 14967070927) (lf 14967070927)) (node (lf 3408159) (lf 134151559610406) (lf 3408159) (lf 3408159))) (node (node (lf 87421577519247) (lf 1116994970222878778) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105521) (lf 9150566947541339553850) (lf 2105521) (lf 2105521)) (node (lf 139104127639757) (lf 8707754992490189996044) (lf 139104127639757) (lf 139104127639757)) (lf 3457359))) (node (node (node (lf 10403029131) (lf 774708755769425936) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 6346382606463792283672) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 10804936724) (lf 14966972615) (lf 14966972615)) (node (lf 2056315) (lf 108859570569236) (lf 2056315) (lf 2056315))) (node (node (lf 114910844559503) (lf 927831143905607708) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633258007) (lf 9371783744745506291740) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885015) (lf 16778535034) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 10335731738) (lf 3318163) (lf 3318163))) (node (node (lf 10404369013426366930954) (lf 1116987273641484332) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091061) (lf 7896017206044386557996) (lf 16980091061) (lf 16980091061)) (node (lf 1056857) (lf 111059801817096) (lf 1056857) (lf 1056857)) (node (lf 3424553) (lf 127556637229126) (lf 3424553) (lf 3424553))) (node (node (lf 1319071) (lf 1080977171206242382) (lf 1319071) (lf 1319071)) (node (lf 1908935) (lf 9372081014206750490710) (lf 1908935) (lf 1908935)) (node (lf 17114685615) (lf 6051225688587089690638) (lf 17114685615) (lf 17114685615)) (lf 3490145))) (node (node (node (lf 112711552835723) (lf 1080943082922860560) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819226767) (lf 7527046284777389129752) (lf 12819226767) (lf 12819226767)) (node (lf 1712333) (lf 10335035418) (lf 1712333) (lf 1712333)) (node (lf 140204578660539) (lf 8707556839604143472662) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1243039680132513813) (lf 783715955963707422) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825639465) (lf 6641602572536254922782) (lf 3825639465) (lf 3825639465)) (node (lf 14967070923) (lf 1126008769299300422) (lf 14967070923) (lf 14967070923)) (node (lf 3211535) (lf 1044919783864991770) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 918833290969448500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 9298113870836938735660) (lf 12819325087) (lf 12819325087)) (node (lf 1990891) (lf 1125974681821560840) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 137455329034356) (lf 3326259) (lf 3326259))) (node (node (lf 99517413531813) (lf 1080983768276009050) (lf 99517413531813) (lf 99517413531813)) (node (lf 99739700883462732043010058) (lf 9127075848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175145137) (lf 7453376396575170412558) (lf 16175145137) (lf 16175145137)) (lf 3408241))) (node (node (node (lf 43433863667727) (lf 810737553325326360) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686313) (lf 6862900449926877265948) (lf 11879686313) (lf 11879686313)) (node (lf 133055269994642) (lf 1157552658589745188) (lf 133055269994642) (lf 133055269994642)) (node (lf 139105067245805) (lf 129752439291926) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 118209782161559) (lf 1116979577060089886) (lf 118209782161559) (lf 118209782161559)) (node (lf 9150418326558640242840) (lf 7600896314765679738910) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241820701) (lf 738665108095533064) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 1062939679261081636) (lf 3326231) (lf 3326231))) (node (node (lf 103364831715468) (lf 927841589735833654) (lf 103364831715468) (lf 103364831715468)) (node (lf 1056825) (lf 9297996782744185028662) (lf 1056825) (lf 1056825)) (node (lf 8255266891) (lf 90169349013516) (lf 8255266891) (lf 8255266891)) (node (lf 3211591) (lf 8560199086184591867974) (lf 3211591) (lf 3211591))) (node (node (lf 22542605918217) (lf 5829855753602429288464) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 738678858970333196) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664576213) (lf 10334978068) (lf 139104664576213) (lf 139104664576213)) (lf 3449251)))) (node (node (node (node (lf 10268844169) (lf 3506559) (lf 10268844169) (lf 10268844169)) (node (lf 8560081976655523119240) (lf 9371720687753653223440) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322848423588720623630) (lf 909815644944941070) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 66528440393785) (lf 16375513108) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 44531361898509) (lf 1144003925751349272) (lf 44531361898509) (lf 44531361898509)) (node (lf 103366442524836) (lf 6862999529118679597084) (lf 103366442524836) (lf 103366442524836)) (node (lf 122609976533143) (lf 17248632906) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105599) (lf 738675009203240986) (lf 2105599) (lf 2105599))) (node (node (lf 17044376608779) (lf 810742495423397932) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094074925) (lf 7896026211044618059816) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 9224065665972369047560) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 1044926379994791974) (lf 3522847) (lf 3522847))) (node (node (lf 122608365592731) (lf 927853684363739212) (lf 122608365592731) (lf 122608365592731)) (node (lf 614467) (lf 9372026955618059157562) (lf 614467) (lf 614467)) (node (lf 132507057627309) (lf 9003074034455920082956) (lf 132507057627309) (lf 132507057627309)) (lf 3359063))) (node (node (node (lf 13624369291) (lf 810727102260609040) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877965025420) (lf 8043483061248158040088) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8191291231262545068174) (lf 141302814277652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727732002875) (lf 1098989367538040852) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 7674638256168252850312) (lf 963856087936163868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 8043708243428550230044) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 111061479538738) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 1098962979258777626) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 810743601377476654) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 9297969755648862617644) (lf 4228341815) (lf 4228341815)) (node (lf 1827025) (lf 137448081276936) (lf 1827025) (lf 1827025)) (node (lf 3375405) (lf 137452242026566) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 1135020366734786638) (lf 1335331) (lf 1335331)) (node (lf 15637995657) (lf 9372063014101892137072) (lf 15637995657) (lf 15637995657)) (node (lf 139654084772014) (lf 8560027918612425900046) (lf 139654084772014) (lf 139654084772014)) (lf 3195235))) (node (node (node (lf 112711552966797) (lf 1134996725959720976) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719377) (lf 7896017195049270280216) (lf 3288719377) (lf 3288719377)) (node (lf 1712273) (lf 909815645750247450) (lf 1712273) (lf 1712273)) (node (lf 9372081034554964132026) (lf 7305649325995941199894) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 47830836387863) (lf 819744752982736926) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 6862972508620426952734) (lf 8120639529) (lf 8120639529)) (node (lf 122610245001371) (lf 127551268519969) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440913) (lf 747687701452734500) (lf 3440913) (lf 3440913))) (node (node (lf 33537051025429) (lf 963869287243235380) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 9372080991117006307372) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 738667307118788620) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 1062958370958917682) (lf 3359035) (lf 3359035))) (node (node (lf 98967590576290) (lf 1117024659922944112) (lf 98967590576290) (lf 98967590576290)) (node (lf 120410416455883) (lf 1157552656710696968) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007283) (lf 909805197973864462) (lf 2007283) (lf 2007283)) (lf 3506545))) (node (node (node (lf 9961593105864873598986) (lf 837759151089598488) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16174686377) (lf 7895918118056491204636) (lf 16174686377) (lf 16174686377)) (node (lf 1531274456747122708) (lf 90170758971428) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1153060609606910140) (lf 891795194289471510) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 963857191877664914) (lf 774711499381112872) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 67623924949019) (lf 8855274911780210950174) (lf 67623924949019) (lf 67623924949019)) (node (lf 1826911) (lf 1044909887320129544) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 9002902910864219226148) (lf 3473689) (lf 3473689))) (node (node (lf 52228882915351) (lf 1080963977066709046) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 9371873831031705026614) (lf 1564857) (lf 1564857)) (node (lf 2056427) (lf 91268860657676) (lf 2056427) (lf 2056427)) (node (lf 3342663) (lf 9224281872839343685702) (lf 3342663) (lf 3342663))) (node (node (lf 26940786647049) (lf 7600743184681767469072) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432139) (lf 10805673996) (lf 14027432139) (lf 14027432139)) (node (lf 139104933028021) (lf 1098962979258581012) (lf 139104933028021) (lf 139104933028021)) (lf 3187075))))) (node (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 7895909104260166680592) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871693) (lf 1098966829160628236) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117027414004367540) (lf 1062939679260966932) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 96217938911371) (lf 927825091357073432) (lf 96217938911371) (lf 96217938911371)) (node (lf 1378133375436873762) (lf 9371657643955939688476) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 2007253) (lf 1044926383820439590) (lf 2007253) (lf 2007253)) (node (lf 14093889002893577273406) (lf 7453376400973216923670) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 13745439023113) (lf 837761900606865448) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466222637210) (lf 9371864810638310735902) (lf 104466222637210) (lf 104466222637210)) (node (lf 6376054863) (lf 6124994647185017716744) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 1098968476951674916) (lf 3375389) (lf 3375389))) (node (node (lf 52228882882575) (lf 927843788759089210) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548465) (lf 8043699252721969889338) (lf 1548465) (lf 1548465)) (node (lf 68727060930637) (lf 127552744914956) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342667) (lf 1126010965705277514) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1006739467) (lf 734172510832263184) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 7600977371862391160848) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448463) (lf 1125988427059118094) (lf 14027448463) (lf 14027448463)) (node (lf 136905641107641) (lf 134148203626516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82208726765350394861289480) (lf 774708756574732316) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1098981675520925860) (lf 7527109337371195686940) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 17248911468) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 747682208457998362) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 927836092177694764) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 9372080988917983051816) (lf 8389107741) (lf 8389107741)) (node (lf 778333) (lf 9224110701968642834440) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 13556596786) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140627843104910) (lf 1117004868713644108) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179225630400578) (lf 9372062994310682837068) (lf 179225630400578) (lf 179225630400578)) (node (lf 1135037413930401964) (lf 891790796242714638) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3490139))) (node (node (node (lf 42334217707533) (lf 927831143100301328) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142112670088899641358) (lf 7600770210677578252312) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965261) (lf 137449758998548) (lf 7583965261) (lf 7583965261)) (node (lf 140204713140467) (lf 1126034055449444372) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 29139004497941) (lf 1116978477548462108) (lf 29139004497941) (lf 29139004497941)) (node (lf 101167352037526) (lf 9371927859933582409756) (lf 101167352037526) (lf 101167352037526)) (node (lf 67626206978075) (lf 909835981346619425) (lf 67626206978075) (lf 67626206978075)) (node (lf 3178761) (lf 8707755000186771390490) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776331) (lf 963865988708352046) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309023) (lf 9297996777246626889772) (lf 4228309023) (lf 4228309023)) (node (lf 1777825) (lf 74774709944328) (lf 1777825) (lf 1777825)) (node (lf 3359023) (lf 137452510462026) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 1135023665269669972) (lf 1368227) (lf 1368227)) (node (lf 1908873) (lf 141302814277665) (lf 1908873) (lf 1908873)) (node (lf 13577380161132188794928) (lf 111060204470286) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3178857))) (node (node (node (lf 918828892453732493) (lf 711652306357305368) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288670225) (lf 9371864807339775852568) (lf 3288670225) (lf 3288670225)) (node (lf 16309248213) (lf 1157559254988521498) (lf 16309248213) (lf 16309248213)) (node (lf 68727329366109) (lf 91269531746326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1252047979033067543) (lf 927831144039825438) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 8043591150937750011934) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331803290) (lf 1157562559026380908) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195157) (lf 111061680865316) (lf 3195157) (lf 3195157))) (node (node (lf 85835946946058649289785356) (lf 1116991671687995444) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516153) (lf 9297978767246163886132) (lf 516153) (lf 516153)) (node (lf 136905372803241) (lf 675616913275142156) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 111058593857586) (lf 3408193) (lf 3408193))) (node (node (lf 1324087979945549858) (lf 1135043453861691427) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1053962173398221003) (lf 725157614727577612) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528305913909) (lf 747680004065902612) (lf 66528305913909) (lf 66528305913909)) (lf 3211639)))) (node (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 6715326490739862650896) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480269) (lf 1157562552583929868) (lf 15906480269) (lf 15906480269)) (node (lf 69827109511223) (lf 1044926379994693652) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927828394321764490) (lf 981874339165716504) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987412517) (lf 6862963500321660567580) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 1318962) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114587327) (lf 9002920917566147346454) (lf 17114587327) (lf 17114587327))) (node (node (lf 84628054252200188107194376) (lf 963862690173468712) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 137451571470490) (lf 8855419026968287068190) (lf 137451571470490) (lf 137451571470490)) (node (lf 6375989279) (lf 675614718815289352) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 111061815083046) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550798358) (lf 981886979388497978) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 8043735281518988918842) (lf 1515681) (lf 1515681)) (node (lf 13429788191944845393964) (lf 137448349712396) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3490125))) (node (node (node (lf 5033287691) (lf 711647910458277904) (lf 5033287691) (lf 5033287691)) (node (lf 130304007577765) (lf 9372080975723843518480) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 270356) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410180837560) (lf 1044943972181000212) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 82209907429036952849055752) (lf 837759151358033948) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65425170161715) (lf 8855274910680699322396) (lf 65425170161715) (lf 65425170161715)) (node (lf 12691900403601495457816) (lf 1319030) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3260675) (lf 127553684439066) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707979) (lf 1080958479508570156) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 7527082324569524437036) (lf 16980091067) (lf 16980091067)) (node (lf 778273) (lf 747672312853348360) (lf 778273) (lf 778273)) (node (lf 3260711) (lf 966706) (lf 3260711) (lf 3260711))) (node (node (lf 270365) (lf 1144026466477916236) (lf 270365) (lf 270365)) (node (lf 14362984647) (lf 9372026969911710318676) (lf 14362984647) (lf 14362984647)) (node (lf 17114734767) (lf 7453160223793056235534) (lf 17114734767) (lf 17114734767)) (lf 3408225))) (node (node (node (lf 9887797121270329483274) (lf 981874338628845584) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015105872015) (lf 6715371531134182948888) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712335) (lf 1157554856673509398) (lf 1712335) (lf 1712335)) (node (lf 139105067229403) (lf 7305604289999667413014) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1243022086335823893) (lf 1144000075715338268) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655849) (lf 6862945487022662680606) (lf 3825655849) (lf 3825655849)) (node (lf 12765696389844770185242) (lf 1157552660871446598) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3195149) (lf 9002920919765170602010) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 819754092724666420) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341855) (lf 9298077842039919706156) (lf 8523341855) (lf 8523341855)) (node (lf 876611) (lf 909801899438981128) (lf 876611) (lf 876611)) (node (lf 3195187) (lf 15838658668) (lf 3195187) (lf 3195187))) (node (node (lf 1315075283132653602) (lf 1117010366271782998) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 50033081294923) (lf 1157502079175065608) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177937) (lf 9530425358) (lf 16175177937) (lf 16175177937)) (lf 3244397))) (node (node (node (lf 43432789811215) (lf 774708756306296856) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702697) (lf 6346391615862070296604) (lf 11879702697) (lf 11879702697)) (node (lf 16309248147) (lf 11007172644) (lf 16309248147) (lf 16309248147)) (node (lf 114852675792889672658288700) (lf 10066739222) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118207768879251) (lf 981874339568369694) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524441) (lf 8043600158137004769310) (lf 12416524441) (lf 12416524441)) (node (lf 6241869853) (lf 6124958618387998687240) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 137449960325156) (lf 3162391) (lf 3162391))) (node (node (lf 87971467575436) (lf 837769597188259894) (lf 87971467575436) (lf 87971467575436)) (node (lf 499761) (lf 9372026952319524274228) (lf 499761) (lf 499761)) (node (lf 1925227) (lf 84671790792716) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 1126029657402867762) (lf 3522881) (lf 3522881))) (node (node (lf 100066833784994) (lf 1144050653250650179) (lf 100066833784994) (lf 100066833784994)) (node (lf 1053962173398212746) (lf 141296639574028) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1675407238955171892) (lf 1098960780235292692) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3375481)))) (node (node (node (node (lf 145138219352073) (lf 3408255) (lf 145138219352073) (lf 145138219352073)) (node (lf 128105521160329) (lf 6641602564839673528336) (lf 128105521160329) (lf 128105521160329)) (node (lf 52232104534031) (lf 9529729038) (lf 52232104534031) (lf 52232104534031)) (node (lf 2039929) (lf 13288128532) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1116976278525206552) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 9371720694350722990108) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14967038151) (lf 17248600134) (lf 14967038151) (lf 14967038151)) (node (lf 1056893) (lf 90170288537626) (lf 1056893) (lf 1056893))) (node (node (lf 7969822190145161576584) (lf 1134999476013858856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124077) (lf 9372026940224896368670) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 8559982879317617229832) (lf 17114587355) (lf 17114587355)) (node (lf 3440927) (lf 11141038118) (lf 3440927) (lf 3440927))) (node (node (lf 105014032031895) (lf 1135009371618508858) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105505) (lf 9298140900131284402234) (lf 2105505) (lf 2105505)) (node (lf 139104127639725) (lf 9002902897670079692812) (lf 139104127639725) (lf 139104127639725)) (lf 3391829))) (node (node (node (lf 13624254603) (lf 783705503086960656) (lf 13624254603) (lf 13624254603)) (node (lf 846773498580074636) (lf 6715317487938654404632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 17247387668) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827377979499) (lf 1126008766681628692) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 6493974569610265067656) (lf 954852741669879836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 65425170161703) (lf 7600977378459460927516) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384921) (lf 16778272890) (lf 14564384921) (lf 14564384921)) (node (lf 3326211) (lf 137449289236506) (lf 3326211) (lf 3326211))) (node (node (lf 87421711769747) (lf 1135001672419213347) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 8043591158634331406380) (lf 12684992669) (lf 12684992669)) (node (lf 1056849) (lf 127552476479496) (lf 1056849) (lf 1056849)) (node (lf 3457321) (lf 129755660517446) (lf 3457321) (lf 3457321))) (node (node (lf 1319069) (lf 1117005968225271886) (lf 1319069) (lf 1319069)) (node (lf 1630345) (lf 9372026973210245202010) (lf 1630345) (lf 1630345)) (node (lf 15772278959) (lf 84671925010446) (lf 15772278959) (lf 15772278959)) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 1116982327450206224) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780697969049742) (lf 7822194189957278826520) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 10805788698) (lf 16174948557) (lf 16174948557)) (node (lf 9372081034555501134042) (lf 693636813906198550) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10182981059645553180693) (lf 783713201077731358) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 3825639449) (lf 6862963501421172195358) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 111061479899210) (lf 16846151899) (lf 16846151899)) (node (lf 3244303) (lf 9224416956638909235226) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 918833285130903604) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325179) (lf 9298140892434703007788) (lf 17114325179) (lf 17114325179)) (node (lf 1925283) (lf 6051171644292049518604) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 16778215542) (lf 3391797) (lf 3391797))) (node (node (lf 810742502202319010) (lf 1117012562409111619) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99740291179273090748661770) (lf 10805641224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16174948529) (lf 8560199055398266290190) (lf 16174948529) (lf 16174948529)) (lf 3441009))) (node (node (node (lf 9961448981879765196810) (lf 810731500307120152) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11879686289) (lf 7526983236581629083676) (lf 11879686289) (lf 11879686289)) (node (lf 133055538430098) (lf 1157554857613033508) (lf 133055538430098) (lf 133055538430098)) (node (lf 1153060609606975724) (lf 134150485868566) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 100615985488019) (lf 1134996726899245086) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 7822257243650597011486) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 747672307484491784) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 90167872733220) (lf 3375385) (lf 3375385))) (node (node (lf 1302559) (lf 954863187500105782) (lf 1302559) (lf 1302559)) (node (lf 401441) (lf 9371783759039157452854) (lf 401441) (lf 401441)) (node (lf 1941739) (lf 8560027917512914272268) (lf 1941739) (lf 1941739)) (node (lf 3227975) (lf 8707773038774536716358) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241189) (lf 6198790635077291409424) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802504266) (lf 1157515273583230988) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104664576181) (lf 84665750994964) (lf 139104664576181) (lf 139104664576181)) (lf 3473785)))) (node (node (node (node (lf 11342585993) (lf 3539327) (lf 11342585993) (lf 11342585993)) (node (lf 8560118005452542083208) (lf 7600878292670588829712) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12322848423588720590862) (lf 1062938032275816462) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 113643749955258445950812216) (lf 966676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175854089) (lf 1143997876692082712) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098981675520925860) (lf 8043591149838238384156) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917878962077846) (lf 15570108449) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2105597) (lf 9224110711864247484442) (lf 2105597) (lf 2105597))) (node (node (lf 32437673631771) (lf 837764099630121004) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 9371765736944066543656) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 6125057697579801018376) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 1062940778772709414) (lf 3178789) (lf 3178789))) (node (node (lf 122606218043535) (lf 963882481382768716) (lf 122606218043535) (lf 122606218043535)) (node (lf 1745101) (lf 9372080998813587701818) (lf 1745101) (lf 1745101)) (node (lf 139104127393965) (lf 1062926485793112076) (lf 139104127393965) (lf 139104127393965)) (lf 3424599))) (node (node (node (lf 1155085) (lf 819744752043212816) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 6198817661073102192664) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 141303082745876) (lf 1712209) (lf 1712209)) (node (lf 68727731871803) (lf 111058593857556) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252833928) (lf 981874339434151964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 8043735265026314502172) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040025) (lf 141302814277682) (lf 2040025) (lf 2040025)) (node (lf 3482023) (lf 84670314594330) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 819750800632234030) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341807) (lf 9371756731943835041836) (lf 4228341807) (lf 4228341807)) (node (lf 2105567) (lf 891787497708077064) (lf 2105567) (lf 2105567)) (node (lf 3391789) (lf 127556905664586) (lf 3391789) (lf 3391789))) (node (node (lf 303139) (lf 1144027565989544014) (lf 303139) (lf 303139)) (node (lf 1908945) (lf 9372081028500401651824) (lf 1908945) (lf 1908945)) (node (lf 131957100495022) (lf 91268994875406) (lf 131957100495022) (lf 131957100495022)) (lf 3228003))) (node (node (node (lf 774704907479523466) (lf 1134986279256612880) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583703087) (lf 7896026202248525037592) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 1157536165243994138) (lf 16174948497) (lf 16174948497)) (node (lf 9298289549712696230074) (lf 8560027923010472411158) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 47832447000599) (lf 837759151492251678) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 8043564129339985739806) (lf 8120639513) (lf 8120639513)) (node (lf 16846119115) (lf 1157559260491448428) (lf 16846119115) (lf 16846119115)) (node (lf 3457297) (lf 8707610890496253411364) (lf 3457297) (lf 3457297))) (node (node (lf 51129237069845) (lf 981883685752750132) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 8043618181331607306286) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642281) (lf 9395404812) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 1098987168514752562) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 1117024657037197379) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 1157554855733985288) (lf 113813212455051) (lf 113813212455051)) (node (lf 2056435) (lf 9224281842053018107918) (lf 2056435) (lf 2056435)) (lf 3539313))) (node (node (node (lf 87420906365067) (lf 837753098071392280) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686353) (lf 8043492070646436053020) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230484) (lf 11140382753) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1153060609204256956) (lf 909809593067388950) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 963870386017198226) (lf 783718705078321192) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94905178124558541550665754) (lf 9150422816960100646942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087639) (lf 1098953083653881864) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 9224281854147646013476) (lf 3490073) (lf 3490073))) (node (node (lf 34636696870927) (lf 1116992774085738550) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 9371900852629469298742) (lf 1564849) (lf 1564849)) (node (lf 1925323) (lf 8707610877302113878028) (lf 1925323) (lf 1925323)) (node (lf 3195211) (lf 9003056051943247773766) (lf 3195211) (lf 3195211))) (node (node (lf 57727112224777) (lf 8043465042451602014224) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323595) (lf 17248124940) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905641074869) (lf 84670314397716) (lf 136905641074869) (lf 136905641074869)) (lf 3219847))))) (node (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 101716168335525) (lf 8043483056850111528976) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906513101) (lf 1157559254048997388) (lf 15906513101) (lf 15906513101)) (node (lf 1135041812513849524) (lf 90167872618516) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 113811198697611) (lf 954852741401444376) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 6862945485923151052828) (lf 1482805) (lf 1482805)) (node (lf 16443449557) (lf 1157554857747251238) (lf 16443449557) (lf 16443449557)) (node (lf 14093889002893308837950) (lf 9002902903167637831702) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 48929945329673) (lf 918826693899681832) (lf 48929945329673) (lf 48929945329673)) (node (lf 137451705696443) (lf 7896134291938117009438) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523604055) (lf 675614714251886600) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 1125990074984349732) (lf 3391773) (lf 3391773))) (node (node (lf 52231030431767) (lf 954865381221621818) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548449) (lf 8855355991966666555450) (lf 1548449) (lf 1548449)) (node (lf 68727060930605) (lf 129751768203276) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375437) (lf 1126027458379694184) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1812045835) (lf 702640711203520528) (lf 1812045835) (lf 1812045835)) (node (lf 11068532865974057410572) (lf 7896125277042280857616) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122609439695047) (lf 141298250317844) (lf 122609439695047) (lf 122609439695047)) (node (lf 136904835801273) (lf 7919255572) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 82209907356971112272592904) (lf 774704902311346204) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 7600896313666168111132) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 16375513121) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 10335174682) (lf 3219847) (lf 3219847))) (node (node (lf 32437673615371) (lf 963864889196724268) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107381) (lf 6641611587432091074604) (lf 12685107381) (lf 12685107381)) (node (lf 778329) (lf 91268592222216) (lf 778329) (lf 778329)) (node (lf 3326245) (lf 15570108466) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627843072142) (lf 1117004865827602499) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167271490) (lf 9372081008709192351820) (lf 179226167271490) (lf 179226167271490)) (node (lf 1135039063399170220) (lf 1098956382188765198) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3539291))) (node (node (node (lf 42334217805837) (lf 954852740864573456) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 8043492068447412797464) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 10066599958) (lf 5436448785) (lf 5436448785)) (node (lf 140204713140459) (lf 137447141720084) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 46731190542357) (lf 1134992876326117404) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465886920854) (lf 9372026939125384740892) (lf 104465886920854) (lf 104465886920854)) (node (lf 67626341195803) (lf 909835987185123398) (lf 67626341195803) (lf 67626341195803)) (node (lf 3211529) (lf 9002902905366661087258) (lf 3211529) (lf 3211529))) (node (node (lf 120407194820747) (lf 981880387217866798) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341879) (lf 9371783753541599313964) (lf 8523341879) (lf 8523341879)) (node (lf 2105553) (lf 7453376393276635529224) (lf 2105553) (lf 2105553)) (node (lf 3457327) (lf 129757942218856) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 1135023662652096579) (lf 1351717) (lf 1351717)) (node (lf 15638077577) (lf 141303082745889) (lf 15638077577) (lf 15638077577)) (node (lf 13577380161131920359472) (lf 127552879132686) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3211625))) (node (node (node (lf 1171471) (lf 734173610880778264) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 9372026936926361485336) (lf 7583703081) (lf 7583703081)) (node (lf 14698586259) (lf 88521021767706) (lf 14698586259) (lf 14698586259)) (node (lf 68727329366077) (lf 7453232285785140805654) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1252047979033116695) (lf 927828389891956766) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622761) (lf 6863008537417445982238) (lf 12416622761) (lf 12416622761)) (node (lf 6241869909) (lf 134151224082548) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 129753378816036) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280084) (lf 1135006073083625524) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 9371765743541136310324) (lf 516145) (lf 516145)) (node (lf 16175145129) (lf 8707538819708075819020) (lf 16175145129) (lf 16175145129)) (node (lf 3440961) (lf 1126010965704917042) (lf 3440961) (lf 3440961))) (node (node (lf 1324087980348203042) (lf 1135043456478969976) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 981897982156300426) (lf 1157503178955145228) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727329169461) (lf 10066509844) (lf 68727329169461) (lf 68727329169461)) (lf 3252619)))) (node (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 6862900443329807499280) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062963875027697804) (lf 88520215658510) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528440148023) (lf 1098969576328445972) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837190414786698) (lf 981868287690825752) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 64324987412501) (lf 7600833263271384809500) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856315822102) (lf 2105394) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1153061709118423230) (lf 909809596020375574) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 119307280507017) (lf 981877088682983464) (lf 119307280507017) (lf 119307280507017)) (node (lf 137451705688218) (lf 9150566932148176764958) (lf 137451705688218) (lf 137451705688218)) (node (lf 8523603999) (lf 6125012661583527231496) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 127554489745446) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614550798350) (lf 1080966176089964602) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 8043744288718243676218) (lf 2105529) (lf 2105529)) (node (lf 139104396091627) (lf 1062926485121548300) (lf 139104396091627) (lf 139104396091627)) (lf 3359055))) (node (node (node (lf 5033385995) (lf 756694357259911184) (lf 5033385995) (lf 5033385995)) (node (lf 103915460010125) (lf 5829873772398985314328) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 1318932) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153058409375531192) (lf 1062958370958917652) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 79724190736521) (lf 837755297094647836) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 9150422815860589019164) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 2105462) (lf 14564384981) (lf 14564384981)) (node (lf 3285391) (lf 129752707727386) (lf 3285391) (lf 3285391))) (node (node (lf 10404224882845128286218) (lf 1080958476085649452) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058221) (lf 7600869300864496861228) (lf 12685058221) (lf 12685058221)) (node (lf 761945) (lf 9127215112) (lf 761945) (lf 761945)) (node (lf 3309863) (lf 16778215474) (lf 3309863) (lf 3309863))) (node (node (lf 270361) (lf 963883580894396494) (lf 270361) (lf 270361)) (node (lf 1712327) (lf 9372081013107238862932) (lf 1712327) (lf 1712327)) (node (lf 16174932143) (lf 8559964868217642598414) (lf 16174932143) (lf 16174932143)) (lf 3440993))) (node (node (node (lf 95118293049483) (lf 1080943082922598416) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819226791) (lf 7895963151853741735960) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 141297311465494) (lf 16174948559) (lf 16174948559)) (node (lf 139105067163867) (lf 7453178242589612261398) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1243039678521868309) (lf 756694358199435294) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3825655833) (lf 7895963155152276619294) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357895706) (lf 1062958374515998790) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 909811795043631130) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539944263826) (lf 837768497676632116) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325111) (lf 9371864818334892130348) (lf 12819325111) (lf 12819325111)) (node (lf 876579) (lf 9224281838754483224584) (lf 876579) (lf 876579)) (node (lf 3277107) (lf 137454792163436) (lf 3277107) (lf 3277107))) (node (node (lf 1315079681179164706) (lf 1117010363385823299) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 58829174317131) (lf 725157614459142152) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177905) (lf 137448483930126) (lf 16175177905) (lf 16175177905)) (lf 3285391))) (node (node (node (lf 43433863553039) (lf 774702703288090648) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 6420178592157042720796) (lf 11879702673) (lf 11879702673)) (node (lf 133055538446548) (lf 17248321572) (lf 133055538446548) (lf 133055538446548)) (node (lf 114852675792889672121417788) (lf 108861718052886) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100615985504407) (lf 981871586225709086) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622825) (lf 9371765731446508404766) (lf 16711622825) (lf 16711622825)) (node (lf 6241820749) (lf 78074452492296) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 891802890870865956) (lf 3211543) (lf 3211543))) (node (node (lf 103364831715482) (lf 837769590745808950) (lf 103364831715482) (lf 103364831715482)) (node (lf 499745) (lf 9372080995515052818484) (lf 499745) (lf 499745)) (node (lf 8255283307) (lf 693631311784656908) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 134148338384946) (lf 3547567) (lf 3547567))) (node (node (lf 100067236438178) (lf 1144052854756982908) (lf 100067236438178) (lf 100067236438178)) (node (lf 1679437) (lf 1157507577001721868) (lf 1679437) (lf 1679437)) (node (lf 139104933028083) (lf 82471291109396) (lf 139104933028083) (lf 139104933028083)) (lf 3408249)))) (node (node (node (node (lf 145138219417609) (lf 3441023) (lf 145138219417609) (lf 145138219417609)) (node (lf 6789194545579406164104) (lf 7600833256674315042832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322848423588720623686) (lf 10805690382) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 66528440393833) (lf 13556596756) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9346855575561) (lf 1134996726496591896) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 6862972507520915324956) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038103) (lf 13556596769) (lf 14967038103) (lf 14967038103)) (node (lf 1056889) (lf 7305649328194964455450) (lf 1056889) (lf 1056889))) (node (node (lf 972878685320454280) (lf 1144006675268616232) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 9372080983420424912926) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 9002704737087451774984) (lf 14967070879) (lf 14967070879)) (node (lf 3473695) (lf 137450094542886) (lf 3473695) (lf 3473695))) (node (node (lf 122606218076311) (lf 1135009369000796218) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445588753034933305504) (lf 9371927876426256826426) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104396091597) (lf 9224263826554996965388) (lf 139104396091597) (lf 139104396091597)) (lf 3424597))) (node (node (node (lf 10403045515) (lf 783715955024183312) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877965025444) (lf 6862891440528599253016) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893165199) (lf 141300532297748) (lf 13893165199) (lf 13893165199)) (node (lf 69827377979483) (lf 1044946171204288532) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674566190327676371080) (lf 954848888547205148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 8043699236229295472668) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777877) (lf 17249026170) (lf 1777877) (lf 1777877)) (node (lf 3350935) (lf 891797393312727066) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 1135001675037114412) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 8855247897879028072492) (lf 16980091053) (lf 16980091053)) (node (lf 106390194915959185433296928) (lf 129751499767816) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506473) (lf 134153707094086) (lf 3506473) (lf 3506473))) (node (node (lf 1319065) (lf 1117005965339246659) (lf 1319065) (lf 1319065)) (node (lf 15638077639) (lf 9298276025712291807322) (lf 15638077639) (lf 15638077639)) (node (lf 17114456239) (lf 6125057700878335901710) (lf 17114456239) (lf 17114456239)) (lf 3539297))) (node (node (node (lf 112710479126669) (lf 1116971880478695440) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 8043555118842196099096) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 17248239642) (lf 14027432081) (lf 14027432081)) (node (lf 9372081034555501134010) (lf 6125057705276382412822) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1237015) (lf 810737553727979550) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 7527046288075924013086) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 1157554862176436328) (lf 14967070875) (lf 14967070875)) (node (lf 3375377) (lf 1125984577426210842) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 927840490224205876) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9372026947921477763116) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 78074720927756) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 909835981346619442) (lf 3424565) (lf 3424565))) (node (node (lf 94569275629730) (lf 1135026963804553306) (lf 94569275629730) (lf 94569275629730)) (node (lf 99740291233316286277107722) (lf 17248092168) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9445818463007429755056) (lf 8707773007988211138574) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3457393))) (node (node (node (lf 9961593097067841052682) (lf 819744752580083736) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16174686381) (lf 7600770212876601507868) (lf 16174686381) (lf 16174686381)) (node (lf 133055538446482) (lf 1098968479837356068) (lf 133055538446482) (lf 133055538446482)) (node (lf 9445872513900345131196) (lf 10067296278) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782210711) (lf 1144003926154002462) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064487963) (lf 7896044219945569435678) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241755165) (lf 74770146295816) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 1125990074983792676) (lf 3408153) (lf 3408153))) (node (node (lf 17044242358287) (lf 963870386754863158) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 9371864823832450269238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16846266603) (lf 8707601870102859120652) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 9002920943954426413126) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 6346364587667236257808) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 747686058225090572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 134706483601589) (lf 891797393312530452) (lf 134706483601589) (lf 134706483601589)) (lf 3506553)))) (node (node (node (node (lf 11342651529) (lf 94568939282476) (lf 11342651529) (lf 11342651529)) (node (lf 8560118009301034123400) (lf 7896026197850478526480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448523) (lf 1098966829294845966) (lf 14027448523) (lf 14027448523)) (node (lf 113643749955258445145505848) (lf 16778215444) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 26939175837705) (lf 734173611149213724) (lf 26939175837705) (lf 26939175837705)) (node (lf 134153036562613) (lf 6863008536317934354460) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777753) (lf 17248878696) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 91269800181786) (lf 2105593) (lf 2105593))) (node (node (lf 50029859676187) (lf 837764093187670060) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 8043618178033072422952) (lf 8389107765) (lf 8389107765)) (node (lf 17114587343) (lf 738665109035188232) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 7453376409769309945894) (lf 3195173) (lf 3195173))) (node (node (lf 7010483411371519295630) (lf 981896879892283468) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1736908) (lf 9298239989218691383372) (lf 1736908) (lf 1736908)) (node (lf 1135039063399416012) (lf 1125976880844816396) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3211609))) (node (node (node (lf 15944059559947) (lf 837759150552727568) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709976289488437388) (lf 6346391613663047041048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465229) (lf 141303619682324) (lf 5436465229) (lf 5436465229)) (node (lf 69827243630651) (lf 1126010965704917012) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10403111059) (lf 981870486714081308) (lf 10403111059) (lf 10403111059)) (node (lf 855785096552431766) (lf 8855419025868775440412) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777817) (lf 141303082745906) (lf 1777817) (lf 1777817)) (node (lf 3514795) (lf 1125984577425653786) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558603) (lf 837765199141748782) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341791) (lf 9371765739143089799212) (lf 4228341791) (lf 4228341791)) (node (lf 1826977) (lf 909801896485994504) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 129755928952906) (lf 3457325) (lf 3457325))) (node (node (lf 319523) (lf 963886879429279828) (lf 319523) (lf 319523)) (node (lf 1712265) (lf 9372081032898448162936) (lf 1712265) (lf 1712265)) (node (lf 139654084542638) (lf 8560036925811680657422) (lf 139654084542638) (lf 139654084542638)) (lf 3260771))) (node (node (node (lf 918820095555379338) (lf 1144003925214478352) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288703017) (lf 9150404799263056248856) (lf 3288703017) (lf 3288703017)) (node (lf 14698602709) (lf 1157552657918656538) (lf 14698602709) (lf 14698602709)) (node (lf 9372076526007534436538) (lf 9002749780780306956310) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 47832447049751) (lf 837756396606275614) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 6715425577628246376478) (lf 12416639157) (lf 12416639157)) (node (lf 14698504347) (lf 129753177571436) (lf 14698504347) (lf 14698504347)) (node (lf 3490065) (lf 747687706016137252) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025421) (lf 981883680853614644) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 9372026949020989390894) (lf 17114325167) (lf 17114325167)) (node (lf 197919610052648) (lf 891789696731086860) (lf 197919610052648) (lf 197919610052648)) (node (lf 3522875) (lf 108859570569266) (lf 3522875) (lf 3522875))) (node (node (lf 30239724216359) (lf 1135039055815114787) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 1157559253780561928) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 1044913186795225102) (lf 2007157) (lf 2007157)) (lf 3178869))) (node (node (node (lf 96217938927759) (lf 918823944382414872) (lf 96217938927759) (lf 96217938927759)) (node (lf 32439284441139) (lf 8855148809891132719132) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262711230484) (lf 11141390374) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2089087) (lf 1098960780235522070) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419859607) (lf 810740302842593320) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11585104751533025091610) (lf 9297996769550045495326) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6376087631) (lf 74774709698568) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 8707908128071660404772) (lf 3522841) (lf 3522841))) (node (node (lf 52228882915343) (lf 1135007172595253302) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 9372026953419035902006) (lf 1564833) (lf 1564833)) (node (lf 16846250187) (lf 9395650572) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 9003074066341757288518) (lf 3244363) (lf 3244363))) (node (node (lf 89464347826477860678582308) (lf 5829873768000938803216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114912724082829) (lf 909815644810723340) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104664330421) (lf 1125984577425457172) (lf 139104664330421) (lf 139104664330421)) (lf 3277179))))))
set_option maxRecDepth 524288 in
private def p30986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13e4192853702d20ddc0c3811903462bba02cc7f120fa01623f8c69b0d3e2e042a18395071e41c202cc69b0d3e2e045be84a70d3a2e0c2f086a116fe41ec2c28b770b0e2cfc63c869107260e2431087f10d761b6c83c8bdb20d62f7c51082690c12016411f81d30ad541e634d869f17022df4253869d1706178434886210fea1af439a87f10d761b6c3508b7f20f616145bb8587167e31e41c9838920fe016411f83c5038e3364101860903a62c7202cc03d00b228840d89078a0f731e483d508185b60b7458e801f14c141fe1338269163a0074510507d98f21a6c3508b7f0d3a2e0c1ce8b770b0a41ee5ee83c519ad41e622480aca0ef09a422485c8a0eb0c7c33850739546016c0b9507185b60b7458e8a6120c7007c08b50558fde3306403880498f31a8434e8c790b3e168466085810d361a7c5c08b7f17061a441ca838920c62c7416d826720e641c431087ef0fe21ae435d88050faa172429884490ce22884192805920a941c6350869d18f2167c34d869f1702129c838507398f21a8434e859f0d361a7c5c08b830bc241c61ce8b7ca0df41ac510800f20db045c530506b8a8e0e541c98059017941a682f8b66a0c71a8434e8c790b421a6c34f8b81170626041c7906320cf176c2ac50639fee41845b34cc18d4231e434e8cc10b3e0e7482cc69d0d362e0c34f90591701417e0e982a48dff1b0437f4cc18d421a7463c859f0b421a6c5bf869f1702157458e838f07120e7430481d3053531e6660855320be31e2660c38f0712418c66090658bbe0a7a621cc430c2e30ea660d0650d421a746605065a0c6154c2c0869b0d3e2e043508b7f0d3a2e0c3488395071205cc55184f9064a19c440286b90fa632a4300839d0b4e2ddc0e98445163a099c2ae85c8a0c7154c34d869f17021a745c18b670c0641862f18ca896f72dec2868aee998308cc20685a698f31a6c34f8b810d3a2e0c1c78389054a2d9c2f18c79187e0a2c660505f8d3a1a7c1c783890536180a82ec80b0d7a1e2c1fc505b8ff61ee282ccb7d0bc232a282bc395071205ca82ac1731545414e34d8543072a0e3c1c480bf053e044c61f8b67018a2982828cc210d36151c1ca839317be02ec04b8a20a09f1774183504d873600b41ea504b8d421a742ba859ea0930c1c0aa4fbf802a1ca4362c7fb0d891cc63988fbf074d411e24c83aca08b030c821c0370015410614881d0a07f1a6c28f854a828b0d4c0a281a4a07b1594318501fa03a407a549d03d06320c54549503d951a0c8c558503b8d2e128c27e85369fe73fcc0b550198a7a1a6c80c413f870214f40d2413b827e04ec00550398066018281bc331206b06d40b750338a6e3f8c40887aaa0630cc40da813d02dd40be0da832b069e0e5a7c5c38b06f63e2a816c5d90ab10546135823a829f0544002814ea0571134289901b0a960f6c814c4b7073d175e35084590bad409e35085d6a04b0f6c21d50238eca0dda80dc44d2036152a810c47108e61774272501f83de085a802d00506ed40760e181c5042d406e1d8843aa03310ec2be85ba9c230abc70850178066017280ac4a31fe5404e36087b69f8707a415f46ef9f861bba808c6bb0fe13fce29b8707100e1eb20b2cff302c9403e403873ca01b06d402d8170a017201c3ca47b38d7e1ecc29b50098646401e27a858b04520fe43a0878d8f6a1e32802c7631023204c40850038ffa1bba800c4bd0c5d1c063f387009fff15dc2d24ffd8ad218c25fac5770b452fce139832f03a62fd45f983969ff709cc19781d304693fe60db8fed0a860e5a3abc16b052a1c243f987569fef074c197829c833f06cc0cf4ff58aee15627f9c70d06ee1afc3b54a3d836606dc51e4ff1991e32341cb4c8198fe32041cb4fef8ae23862618cc2f18620e5a08ac1b7097e04527f6c1b702293fae0d98353033d3fa63f386d48d0f1a4c28386868eb7204c3ad4fe78af615627f2c6930a161a1a7f1c6930d0d3f8640387069fbf1a642e38fdd86ee1f5c3ec87688f37204c3cd478f90261e3a7edc72b03c51eee3dd85509fb31cb4378c7cf0de13f5e29e83950702050c7eac0c103453f4e3a783a48ef31ea43bc46b78d6e1cc27dfc6b70ef51b4e3fe86d283cf06fc7df81e69f3f06fc7cf4fd1873206fc350869f0ad607c41d281e30e9f1de43d4872e8d4f1a94353874e8ee70e643a7c77307491abe3a786af0d5b1ab40014fcf8af63f36350869b0b711dfe3f3877e8d471a8c00147278d6e1c9a7e2c6a10d3a3f127e5c403073d3f26350869d07260e2401a84030b3e08dc0314fc7871e0e2414f4fa580063e940e846e38ff61b8a099c02702b204ca395c5510e561ff43dd4fc58802167a7e1c7fd0e993f060df82b11f6315447d882849f7f1cac353874d05093ef60ac80d29f773e543a6428185021d34353872b03c91efe3df85509f731d2c7dbc7fb0e393ed614682829f670a3c2a882831f631efc7d7c7cf0e9d1aa63f386a89f5b02bc018808e8f071ea43c146ab87ae1dfc3558fab8d52000a7d4cf990ef93e9e1cd85509f3b3e7439546b38aa21f04358c6b30d62000a7d2c71d0ff61a8a7d1c03100153e861d48f9f8ee63e7635386a58d4a000a7cdc7bb1f331ff43b94f978f7a15427cac7fd0e55332e1cc839b19953e4e0df8c809f23327c0fa8c6e9f1f06fc0f34f8d83820a027c5c1c504a9) (ReplayFast.packedGroup 6 0x1a6c350869d177a1a7c5dd838f07122e962ef85e3053e2db214ac39507120a525d0c395071e150c0894b898f6a1bf25bfc03900152df6350869b04a216ea5bdc0f31fd92dae192816a969f178c83a43a38aba0e8a59fca650f552c8629b8b058df21fcc3d746bd8d7a1b7255cc7d114cb204c3884a29821a2ddc0b547e58e9a1ff43f247f1841207623aac033027d0a060df82808e7f1a8434e869b0e7e1d545de41d9838607623abc69f0d3a1a6c5df860f17651d562c48b5a8e7f1a8434d85850b162d5a09ac13516f61a6c3508ba10d3a2e9c39f85870fe22d3a39fcb7b197e04d463a869b16fa2dac1458c3c841b1a8434f820d0ad51cf636086e08e770e4c09a869b16f61a745d386a117420e2411f8b4f0b0e32921d1c00f17b50a4e1d182299f36154209ac69f0d362e943508ba1026a2c842ae8c9f0d3e1a842b5813596fe00f40e3869b0d3a2e9c3508ba10526003400e8a29036209a422480ad0db21ae439e813516d6074c5a78587064608a209ac69b0526007c532801d14521a7c5d2869d174e178c09a42938d361a7c5d2869d174e0e3c1c482930bbe178c14f8b6a85272dfc01e81c70d3e1a6c5d2869d174e151c2a1839507260e3c1498a29017600c439d8ab900c613e419281d316d60b5c39f80c5167d1cfe0d687568e77151c1c983950176019c5bf803d038e2dec34d869d174e1a845d086910a860e3c1c48055169e098c2c38323178e2f74114873b0e7e1b0c35e87111016045c61e816f0ce2299408281190a4a31340c5819316090a4e5bf83950712025414981d300ca018414ac03302dd0a4e34d8543072a0e3c5b58b3f026b1a7c34d8ba505ae1a745d3831f16fe071c4d68395071e0e241c08295018a2ae40b78033026a1ae43aa82930276002c5c480bf04fe30861618050826b1a7c34d8ba505ae1a745d3831f0d422e8413481b1135a1a443b283770276002c5c48135067e2c1214ac69f0d362e9425582d70d3a2e9c18f86a11742112413481b116fe00f40e386910a7a0e541c082950eaa1ae436c86f70eca02a4084837700ce035c0c181a716092dfe5bd8393071208ec34d869f174a1a845d08b7f0aba2c8463c8a2916f61a745d3839507122d3c2c38c030082308263cc547072a0e4c00e80bc984305cc55c4b818d421a7c105856a96ff2e045bd869f0d420e3c1c08b7f197e15ac670820b1842321a5bfc69b0d3a2e9c5bd86a117420e4c1c48b7e98cb0aac7ef4c2185820ac40284b8187122dec1c9869b0d422e8434e8ba719ae2dfe2c3823b169d1ee63dc855096f71a7c34d8ba50d422e8434e85a716f62dfc7fd856b1642157464f4b7f8d3a1a6c34f8ba5174e2dac5c0906094431a743508a210b4d2dee34e86a10b4e08cc5bd8b7f19522e06350869f0d3a180c2a9859e96ff1a7435085a704662df61c7838905352dee34f869b174a1a745d3838f0712177c2f182a516d52dde38388070ded2d9e35e87d6967f045c5324b1d871e0e24551c5df054928861c9838904691fc61c98389046d016e061800a80b3071c152405383a608da028c54700b200342a1805b0792156c34d86a116fe01445bb84450d3a2e0c2c284f50d3e2e04348838f0712014c01e83f90f121e2c35c86bd0fa6202c2e4836d04c6099c3388b3f163a177c2f1906880b731e434d86a116fe1a745c1805116ee16145e3844509ea0164006869f170226043488393071e0ecc66b855d163a087c0f78053007a0fe402d87890d721eb43e985370fe2288413485c48fe31a6c2a38395072602ec041807f16f5014e34d805116ee01640068547072a0e4c05e9059144101461ce869b0d422dfc0288b1d00b2003434e8b830a860e541c780530b0e41bc59f40538d3a1a6c5c1869f17022df42f08c790fe23372028c059001a31e434d89810a860e541c7838900a60e745be8c3d022e29840638105154631340b9805102de2bbe05f800a8fe31a7c34e81878bb6180202dc059001a1a6c34f8b810a860e541c784ab20d9014e34d86a116fe1a745c18587167e1fc402c800d0d3e2e043488543072a0e3c1c4839d16fa178425384f100a6156c31087ef0d721e5423f811714c2031c83940538d3a1a6c5c1839d16fa13c434f8b81094e17843508b7f00b200342c38b3f20d6288422481b118f22604348839507260e3c1c48221043e074c0f78b670c120c7c128823b18424144029805b00162a8c82980cb18ca04fc7f9817f15dd016663c869b0d3e2e043508b7f0d3a2e0c1c9838f00b2156c2ae8b1d030e2f7411085870b0a2cfc5bb81d3073a2d9c30485e317bd061e34d86a116fe1a7c5c080590aba2c7434e8b8320fe007c00e8a61144206bc224818716ee13d42c29059007a02b436c86b90f120fe282cc69b0d422dfc34e8b830b0a31e4601804320f5061e34d86a116fe1a7c5c080590aba2c7400e8a21003e2984840907f030e0e748389059167e010483dd057154541e601d800aa0b31a6c3508b7f0d3e2e042ae8b1d18f21a741c98389047e41640e98608a0e31a7434d8b830d3e2e045be85e118f21a845bf83930712300c60385870c122cfc0e9823e830f1a6c3508b7f08921a7c5c084ab035e1a745c1803d015a1b6436d86dd0d721aec35e87070e7a1be43b487b10216061c551805b167e161c1918226830f035c34e869b17061a4429e83950702)) (q (ReplayFast.packedGroup 6 0x6b41c9838f07120e0436b87050156059c00681051ff2299a383c69d0d361a845de8707173618f438847078e0e1cee1c48381060d1c46293811907961a7434d86a1177a0c9427c869f17761a441c78389099e1e843618803174a19b2383c4c30d3a1a6c2bf85dd0ca9149e04280d70d421a6c29e8395071e0e040d18b1505ae0f766108a6685af021406b8ba0828b05140c4c11314cd051634d86a1070214f404280d7072a068c58a80db08be2ec2043c32509f219b482a861c810b1a7434d86a1177a0c9427c869f17761a441c78389010a1ae44028087028a16045a7867115462db20a2c13b17fa051434d86a102760e241c98087047e2d5c1128c6e828b1a6c3508087010a1ae4402869d177a0c9427c869f17761a445a78671163a2db2043c0850d72201434e869b0d422ef419284f90d3e2eec348838f0712021c2c08b4f0ce241945b64087810e021435c87950d3a1a6c3508bbd09f204ec4f1869f17760e4c1c48145073a2eb42f084a708fe031c533801f0476075a0a2c13502760e4c1c4813f028a300a09fc13b0d421a6c1c98389008e04fa0a2c23b0e7d04fe11d8b5681d700dc57740878d361a8434e8bbd010a1ae4075869f1776178c0438b6c81db0e745d640878d421a6c0438bad0a8e0e4c1ca813b017a28ac3c4869d177a13e42a1838f022e299c1ce81350086111c07683f881d71a8434d80850d72021c5d6854707260e5409d80bd14562014383869d177a0c9427c86910a860e3c33880eb022e299c0628b6d073a04d402180ed8e7e2f340e9800f164503ae34d86a10a8e0e4c1ca813b017a28ac34e8bbd09f206b45b580430315021e34d86a10f2a1a745de84f90d3e2eec2f084a708fe1a8434d8543072a0e3c063811714cd021634e869b0d422ef419281ad02761a7c5dd8547072a0e4c37b87ef01da2db40428a6709560b740858109001a031c05e8bad1456003c5918087038e074c5ab804104c20e7409a8447200d021e3488393071e0e2415282210bbe156c31040858a860e541c7811302761a6c3508547072a0e4c0428a2b003602f2042c69b0d3e1a845dd808505b60b5c59140858d361a840768b6d027e2ec43b281ad0d3a1a6c3508bbd064a1a443f7818906ee1eb41ca838f0a86045c34d869f0d422eec25189e30d220e24042800b01d60a7c2ef861c810b1a6c34f86a11776128c34e8bbd09f206b409d86910a8e14f40428b150a120d2429b8b5f088e110c39d8ba9010e0f741da843a810b1a8434d853d072a03bc028833b06862e6c5af808502890b5e1ca838f0a86418a09fc69b0d421d9434e8bbd064a06b434f8bbb0d2203c40798b1500a20b441a283770a860e541c7813f022d062609d86a10d3609941308b231ff62d5a09fc6a10d36006c00f8a2b04ca2c8a076c7650e261bdc34e869b0d422ef419281ad02761a7c5dd86910a8e0e541c982d7027a299c076852709462ec45d080f101e62c54028834506ee064403380b9145604fc350869b0a860e3c1b3826501322c8c0c8801f162a03c47f6413f8d361a8434f8bbb01da128c5d885270dee04f453382d70eca1c4c34e8bbd064a06b409d869117de03c40798b1500a20d141bb819104ca0274591801f179903b634d86a10d3e2eec37b813d14ce1b640d68543072a0e3c07680cb022e2eb4006813f003628ac388818901591c4609d844703170e7439d41898d421a6c132801f164504fe1ca838f0d361a8434f8bbb0dee04f4533854301da044c16b869d177a178c34887ef0c3a1d943898325035a04ec2a3839302b2062c5d880f101e62c54028834503120ddc0338099027d062e3d687130d3a1a6c3508bbd09f206b409d869f17761a442a383950726183c02880ef162a142429b818b00ce026c09fc0b9145503ae34d869f0d4203ac5dd40ed8d361a7c3508bbb0d3a2ef42f186f7027a299c143813f0e2230fa075c0ed01d62ec430780508e231a7434f8609072a0e3c2a18117073a1a6c35081350086006c515413f82762fb209ec2d7035a12ac062810882771a7434d86a1177a1a7c5dd803d027e299c0d784ab05ba335c5b68ce118ea338434d86a10eaa2c5409f8a67035e278c1ca838902de0464019813b1faa002c5cd8803027a0cfc3618bb50e22140c0c64fd58d3a1a6c3508bbd0d3e2eec66b8b6d0bc60c7c4f18691006604ec0058b9b027a2ed4275863d0cd9338634d86a10eaa2c5409f8a67071e0e0406b8c2181b2308266ec1af09f203145b54c43988630fa39ac7d90e6928a60d78a2899af0e3c1c4829f197f1a7c34e8485030d321e05f8c3d8066002a3b3c37702161d9c37cc7f30df11d563aa869b0d42278c61e800a98eb2b1c27c80c516d62ddc0844c4d8ece0dda5efcbdf020a30fa3aac39500621d5261ec0c30a7a0e541c08fd497bb1a8434d8547203216fa5edc1af021a02b45e3c6f90fe61b6a14ac403087504fe5d080c11742035c01e86a10d36278c1ca83890702002c0188033006a0a5409f8ac7162a2f1c5ee805101e62ec42848bdb0d3a1a6c3508bbd064a13e40d6869107120e040b487050e1a1b0c35f8711101a0634336833f0c660c2c5cd4bdd8d3a1a6c3508bbd064a13e40d686910a7a0d145ee81690e0a1c3436186bf0e2220340c6866d0a0618cc2728bb497bb1a6c350838907022f6e08e830517351d664098758978f) (ReplayFast.packedGroup 6 0x3b636080ec82df030c65f869d0d360e542a1838f0712045c0c1816f053e1f5c5344151997e336434e869b071e0e2461d829f197a0a3c5b7413f82a20ecc09f81510d3a1a6c34f8bbf00a20e4c1c781850aba2c941da8220830b32fc66c8c730d3a1a6c1c783891411058e16d8202827f054434e869b072a151c1c9813f145a0ed405d413f82a20ed40a8813f02c60ecc0c1ccbf0d3a1a6c34f8c43177d058e34e869b072a0e3c2a1811714d202540a8869f177e01440c283b303060e8a09fc69b0d3a0e541c78543022e29a40e3838902e61bf456480c7018a2ebc5b7813f00860e745d3413f8d3a1a6c1c78381179a003c592839d17e604fa0a8c69d0d360e542a3854307260e3c1c48163017628b414a811702e629a456486fd018e2ebc1ce8ba7008604fc5ee904b02a11bf65f68bd1012e304214ac69d0d3627bc1ca853d07021bf414a8b168e7f100c01a805e8dfb1a7434d81850a8e0e4c1ca8163017628b42a1853d071e045c53483c90dfa003c5928183182230dc035806d16c22eac7e8843b0b6a30ac5c08fc88dfb058c34d869d0a8e0e4c1ca80bb030a150c34f838f022e29a41e486a117a2060c2b54295834e321c0d241858d3a1a6c4f7839507121e520b1c69d0d361a7c5df89ef00a20e541c4800d052a15745928a85003e00745348a2d035e0b7425584490dfa02b45ed86df0dc21b743da876f0fb21dac3db86fb0216058c3ca8183997e1a7434d838f07122b2406380c5175e2dbc1ce82a503a601920b1c69d0d3614f41c0839501ae069c58b869107122f9c0b98183030a2b241bb81630a6d1bf634d869d00a21a7c5df82950aba2c9400e8a2d003e29a4542800d072a0e2401e8a950dfa05cc5648041018a2d6c0e98b6e8dfb00f402884490d3a1a6c34f8bbf14d212ac16e81af197e1a4408686fd0f6a1f6c2e2905715921cfc0218b5b174e074c1ce8b6f175e179461f4a95807a014434d869d0d3e2efc14a855d164a007c53487f5197e1a7434d838f071230fc1528c2716de0a3461a47f5997e1a7434d8395071e0e240b982a50faf2b240628b6e852b0f1414a4739818e13cc5144295950a014434e869b0d220e542a3853d07261ce42e38449088211145168bab174e0a5405c4739997e3364542800d0d3a1a6c34f8bbf071e0e243eb87dd0fb21dbc39c87f514d2007c59282db0406071c504cc3b054a0a445b747f58df61fd45e28ccd0d3a1a6c34f8bbf0d22150c29e82dd0956187c085848d01ae2822542c0510d3a1a6c1338269164a00745164a6796de17945d74a2b8fb628863da86de943709a422480a8941312745d947118d3a1a6c1c783810e21016e0b9816f00661a7434d89ef00b50e8e1d18b24900b0e745d7471185861c423cac16f0ecb00cc02d47118e222e0a3abc4f916d61c6c3384755893203ea09fc6a10d3a04fc09a473f80a21a7434d858700822b22388c69d0d361d5c3888bb28e372034386c7b50e191c4606e8c4e831306245628ab302562a120c4c1891602047c5cb47079802317c0ac8c3a8daf0e7430046c398ae32dc17d8c8e81db1a7434d80ec8d831a7434d853d09ca15dc2ee86568d7f203c0c786b98d821c6a1eec0390a8e0e541c9840f02760ed405e413b8d421a7409a85a70e7e04ea16bc55d05b6062e7ee85c88313049408e8b12828b15e47e2413b8d360e4c1c48c03047604ec5048047143504ee021804515290146350869b072a0e2409d805102e62b1a076c5770cb5021609c808c80a304ec34d86a10a8e0e541c9838f07120e0404280d700a202f47fc8a2b14ce03b409a8043179a04145f6413f8b4e1cfc60140ed8d361a7c3508bbb0d3a2ef409f85e101d904fe65f869b0d420e4c1c08389071e021406b80511ff22f7c53340518d361a8409d800d03122eb40c581ad0d3a1a6c3508bbd09f20c940068189175a051409f816902760e4c1c4804716ae08ec09d869b0d4206b434e8bbd09f20c940068189175a051409f8169008e2d5c1f782d714ce1a7c5dd84ab05ba13440628b6d07ba177c04280d713c61a441c783810b02288433881d3100a1ae43f7861d058601440f682b3056e320a1eec69d0d361a845de84f9064a00340c48bad028a0b5c533869f177612ac16e84d1018a3f1c5b6413f8d361a840068189175a0b5c533869d177a13e419281450d3e2eec25582dd09a203145b6838f0712419438686bf101a1a6c350800d03122eb434e8bbd09f20c9409d86910ce204fc2428c06827f04ec1ee85470b02103c09f81348d7731741f98bf089a306b42684145810a035c350869b0a8614f41ca838f070204640d18b15023e05145da418987ba021406b869d0d361a845de832509f21a7c5dd86910a8614f41ca838f0702178425386c30232068c58a811f176a1394319866d10121aec3cb847d018e0622361c69b0d3e1a845dd869d177a021406b832509f2150c1ca838f0312149e25381ad05ba031c268c10d16ee059a1eec5270d421a6c2688bb5007602141ee86a10d361b0a1eec0d70d421a6c2a18395071e0e047eb811307ba2c52361c9e300151346350869b0e0e021406b853d09fe2ea41c083950a062c540d3869d177a13e42938119079614a40338081145602245af825b0dae1b0c3d084d10c66130c061803b02ae054c1c483068daf021406b869d0d361a845de832509f2))) (q (q (ReplayFast.packedGroup 6 0x3eac367804c900f3ee40e847fd865208ea3fdc7b310351fd67cc83a68fe7070c81646ef9f1a1bbc07247e788260ea23f0c5c50fbf2d9c3d542d784ce0b5a3ecc1ad1fe505960d681648f9f07047d940878d2a021a09fc1af027d1d5e0d687568e7312a439c452789e6149a3e6c03b162d1f1e25487f48dc31a643704185835e0612360c6950d811f1634b8b4e8f6b06b45b547a98d3e40f23d2c2e11f851dbe34f8ffc8c431a5c310461f8d2e187a0b4c1ad02d1059e0d6816682d706b40b546838d261a0a342c6930d091a063498680814b06c405240a78362029a30ec6970c3919ae34a866a839b06f40e643a787320e9a0e7c1bd039d072e0de81ca815b06c405640a9836202a22e4c6990b9104360d7810c821306bc084410b835e042a336c6950cd919c634a86708cd31a54334466f8d2a19ba1eac39b07a90f5e1cd83d687a70e6c1e943d987360f622e2c6990b891d7e3b7875e8e871dbc3a1470f8ede1c3a3b0c7b50f491c663da871880071d8400147538ec21d4a379c7610de51bae3b086ea8dd31ea437446cb8f521b2a3c9c7d90f251e2e3ec878a8e8f1f643a3479d8fe61e723cbc7f30f2d1e8e40387a28f13201c3c4475d900e1d723d0c8130f411f063e787e08e071f3c38146e78f9e1b9a3dbc7e70f991b3e3f386ce895b1ff425647b18ffa1f1a363c7fd0d8d1ebe3fd87de8f5b1fec3e245518f82154229bc7b70a6d1eae3d885368f3f1ebc29b476b8f5a14da3b4c7ab0a6d12b63cf84ac86ef1dac1bb46b58ed20dda001c6b5000506360d5818c831f06ac0c740ab836202aa5bbc1c11f690a0e0e0828283cb06fc0f241e1837e07820f1c1bf03c50ea61cc83a8832306ac0c847078a3a1c1a398c5130e611b7e34e86de96df1a7c80047958d3a1e5237ec1b90df903b60db80ec943706c450d429589da0a525b6c69920ed2d860de904096bf0b9c7fb40bd837202f205bc1b9016d02d60dc80b4817706e405d40b9837202e20b6c1b502d905c60da8170834f06cc0d341a38366068a08bc1b7022d04460db8110822706dc08941eb838a07aa33ec69d0cf918c634f863083db07140f641ef838a07ba317c69f0c5d18b634f862c8c571a7c31546298d3e18a20ebc1c303ad07560e181d483b7070c0ed41a1836606820d2c1b303491a3e34d868e8cf71a7433d46798d3a19e233bc69d0ced19d634e867496b70cd480647338fe61cca3b6c3770a6e404c3b647638ec60dda5abc3770ede1db25aac19301192d2e21b83ac968300c40578060967f02bc0464b258ae615bc79f4a85806e2a12591c39916451d164098744964706fc0a8471d837a1c72575c48d0751287e575806d143d1aa601586a8963b185c3094b1789be0fb258ac69d0d36137432a47778c261ddc3f4c7cf0fd107460de81d08fff1f3c3ff428583820a123b9c7fd0ee50e961cc83a48e3b07442a8905b0e392c1629e80c309c92bbe1cc8fd31f1d2b260e08fb08487090c38c87b50e912b1e05f819302012b161cc8fa08c7718ec31f805a956700740464aa38e56079254ac48d05662de2542c19301251f0e3e1855094d3190431e805a941318dc5a246bb87961aec2648a0894cf2d043208b4a8d771aec6314a2d968618e45aa4a09981a0fcc67247bd8f7a3e9a4f7c1bf1fb52016036806f15b91b562a88f9b07491aa60bb807b00061aa436a47f5835a031c16c810c8faf17cc2ac4795867219ea398c44b20491c46229854a8b8f1a642e34707836e03c40d346fd88b602e2370c25d0b891b7e2ff86788dbb1a7417585fb0c5905ce0da81728d830c9433746bf89d61a5428181ab063218f4095833f0d7e19ba348c53b081d0f762588519089a152a1d1c5750b810e5629b8b3f03210a560d68317024a059a0c2c4a501b604220c1c1b1008613dc0b5416f851a0a44710413f85ba12ac29b8b05021103b625a811280b704fc033869d0d36014434883950a8e150c1c9838f071203b42ad805b006200dc01c8171159206b41e280bd145a060c2c090770fb61ed436f8a1b00862e9c0b7811714d2031c40241838a8e0e4c1c4823b081e04ea0b7c13f00b600c45f68cbf187e1a7434d803707120e540b88ac90d3e2efc2a3854307260e3c05e811717a228b4534800f008601045928ba716b60e747fd8a6680b71a7434d89ef00b6002a0a8c73103c9016e02d80ed197e1a7434d869f177e0e542a1838f071230fc1e2811714d205445d785e50305016e076869d0d360e542a1838f07120f1408b8a6902a22ebc063805b1591054623180c10e2103b609f8067197e1a7434d869f177e01442a38543071e0e24076816f175e129c0a8855d164a0f2400e801f001a2a145168a690362112405582dd0dba1f6437d810d0192060e14f8b6e82df05440b780ed027e019c34e869b0d3e2efc4f780510a8e150c2ae8b2507920e7400e800d150a2e9c0058a2d088a06c405586e10ede1edc231846717662ee4274903a82df03b409f80670d3a1a6c34f8bbf00a20e542a38543071200c401b8171159206b40b7855d164a0f2400e800d150a007c5168a6908920b7425580ab0dba1f6437d810d018e03143fa8baf16de0e740e9813a82df1a7434d813f00620e241ca803702e21c1c56440ed827e1a7434d89ef072a0e4c1c48381076a05bc7d1800b006e00e40b88305173a1b0c076823b07b9) (ReplayFast.packedGroup 6 0x2454488858711f12b2e1a686849547143c1a6876c94cf204434249e5956e2c0c08e8b848e77119c1cf420d818613840a6413b841a04ec65b430b94da2b640928ad482770c2c09d453d8186068a1c7c16914361af4385430b8bba418a106c13b0766083209acc3f026908a60df8aa2841b05146528cbf193e326c2b9839b0d3e1a743318caf0c2e27943dd87bf0f621f042b085e903e20a1c0ec81450d3e1a741c98389046e31bc0e48b58827708a464f813b19361a8434f869b0ad607c41858241041a10442dc856d18b90c2e350869b041a10442df420d99360c2c29e838f041a051464a8ca5196e315c1d28571005e13245dd453d82760774350869b0a8e14f41c98381087609542df46bb8b8e28ac055438f8452327c1c9813b03ba1a8434f838f0ad60f1410b430b827608a4350869b1f9e15ec2dd82410822327c7e88c94841b070c822413b8a8e14f41c9838f07120e0458d843b027615ec5be8c80827732dc1068b050d421a7c565856b0a8e14f458d843b028a0e4c1c48fd7038a2e0463c82371f46410c0a28547081e18cc64d869d0a7a0e241c0830b09ca05c409d8a670d7628b2106c393071e0e241c08c810a8e14f458d843b16fa15ec565820d0e752c1656585470a7a2c6c21d8c191fae08345be857b0e7732dc0608bd70e762c140048c9b0a860e4c1c783890702312c7f6904518ae1b0c61884c9020a298a60ccacb0a8e14f458d843b07260e3c1c48381190205140e28b811f46418258dc229193e0e4c1c78389070232043508c9b07361a6c5c085bf1f9a09442b68c951832104c7fc4151837e123415b8150959708a464f4a4d95962c6c06d8a4ca0d740d402f5069806e2d5263ccfa318f141965ca811d15853e5e7db81ce9f2700bc1ec4f918f7e332e7d78f8c941318cc0a2869d07260e241c083eb007600d4185823b145a29a45044c3f80a2161402d4bfd8072024a5d1c03b09be0faa5cfd0410b752c0631b8b00969b00d420183e89373199c3b642298ab61a8434d8ccb1936416465f8b4d192a2e8c2dc857b17fa0fbc5cf8cb70ae21a743318c1908260e944dc822897fb15c45fe8c190ee7104c3b9904c97fb1a6c35085b90af616fc12085710ab609447c98393071e0e241c08cb71902198c7cb89ef0f6e07c47c88c3f0b192e8e64a8b4d193641642b88ccb0ab6151c29e841108762e7c1f78ffb00021b525cfc031028a151c2a1839307120f24057806100be08dc0e1904520692d3665f90591936332c0a28547081e2d342088c950ae22e7c5fe80291ff52d36350869b0b7e16e4120857b169a2e7e1f98bfc969b156c2a38543079215c45a68663196d2d361c98389028a08ec350869f0d3a0e3c1c08ba3169a2e7c2ae906120aa27bc64042938c160a4a831c57b20a21a8434d857b0b721a8434d8393070210dc2bd82550b7541866528c6f044a2ff282dc3230ed932fe65f8ca8a0b30514652505783ea078a82ac20903ad414e14881cea0a307142ac504b8d6e1f2a0a2c145196e15dc2ee869b0d3a195c1c483810caa138418246ab87361aaa621c1f118853f562ba8558828b051464d857307363f54350869b0aea16e4208904b04a230640169051191f07046475051828a326c2b986a10d3a1ef41f7859ea09710441c9838104aa3e4c21b855120763252820c6a10d360e4c1c08255086216e258ac5dd162940f6350869b085216e281dc7790749409601586b0a03303d40d1501383861562806ccc10ed5401e1578ac8902700944095005839a400638f8f9503c93ff63d885609f3b3e740f24ffb87aa1dce3b9877c9ff331bc0de86d49fef08240f54ff38aee1fca7edc579006a10141f44fd787260e3c1c4838119013f56350869b0aea16ea7e9c5750b713f262bc83e89f8f0b943174fc5866a08ea7e1c35d03493ee62ee84e1018611d27dac3571f670b8c1604fb1812602347d4c26f01793e9e25a81169f4333048114f9b854e07b279fc6cf1f55388615881e49b570d4c1824d0784d6075a672c4e101862f9a670c38507160a7a66cc2730475335e1938304999b0acc1424cbd89c2197a641c1a3012531d6197826b072d31ce2ec85ff0cb9318e1588f8c8bd3185c2f44c5f88aa409a62ec39b13dd313e25d811298870a1c0ec4bdd856207940f88bdc8fd31fa43964bdd97ba076261fc22303ad30ee10581ea986f40143424c358bae09ec13b81d6985716f413e808e8427084c613c29703b1308624483a89823197c32a832d0cf93036172862c975b0fbc5d64c0788260e92163c46f09120e9a162c2c706f60b12601c2b7091a184a600c2b7056236aa5f9c2b11a0d2fc6258849c97df13542a54bed890a0e7a5f3c5dd08ed2f7e15d81ec97bb0a1c7c647bd87aa1dfc3de4bd18af640b25e6c14d036a152a5e2c3130ed9196e16e876c8cb3196c2a98658977f07cc0e64bbd8e320dda5ddcfa907b12ee63c987aa976b12cc3164bb3851a07425d8c28d1f192ebe16082e301f52eb626183d68ff71fec34241d5841207522f5c6170bd52eae20983d51f520ea25d4c10501ca1bc43564ba78d622e963a88f8c86070c041814ba1852e081c0ec4b9d851e3e32181c303072d1916322855897370ce40b94b978fde33043364249849208140f54b8388262b125bcc44f04f6409a5b5c1fd03992d3e12881ea962f170c2de4813812e)) (q (ReplayFast.packedGroup 6 0x3a9c6bf84c907e60f5a03ec35b01a606ec03e8523001603d429e4c758da20d6c12880911283148c3474783995e070479189df01a6094461d81eb03e21b44000854f0ef21b2c3c18c75074a005401c80370062104404a8f251d4e35fc04889411e5230d41f985bd07ae15ec2648f2e92830d640dd85750746156463c85dd0d1d20d62be843107d120a6259862881a7277c6578c5701a6055e10490551fee07b40ec824f1281034e65788350382370479189df18ae20a40eb81db040a3f240698f250afa00d420188651699034e14381c10a9e104c3b983a507de1dc4032839f0dc6055c23c80d31c2520a60e08dc1195e08ac7e481c11a5e07044ef8caf045e08ac7e78ff1049e326c73681ef054e0d644148f2d082232fc64a4fd18d8a005265fc1c1197d3f3e65789df040e3f3c0ec4835995e277c41a81d9196e3f3c12481c113be3fc412781ea9f9f277c421c2df03d920d60e08f231b8235fc65789df18ae210c697809703e20814103820b002a3c9c36586c50f921dc42af83a5180e170c2088f250afa16f412788349087082482a8ff704920764127884300a13f360f880149f93116c05d4c9b857a07ba64ac48d19352c160f6835712830b7c02848439086238e17181ec90871bf4010483583d201340a2483186c2148c0d241d583aa0b7c5824829906a238c4188828906b250441a8073108525060358831128131be10582e503d9277e0e081bf1e11268628a86530d1d24d632c865f0bb219f2495c5b90b8209c481349218a2212c415048d1895e0a82432c39f07d612dc289844d054121661d6884f8a223252418c06f00da23421ead00d0cd901ee0ed82e703ad01361c28caf038206fc78488c71a5e24d46e089a11e5201ec1118337045e35fc05a809710b207b400081f1041601342eb8585109d01ee0e08caf037e3c244638d2f126a37044d08f2913be384c198833312563c9c03d841107060e1462b83d5196e07c4418809500da01740328005006a3c942098f23075a114c25881170542147463788649063070469780150d961f242af85c31242102405d88310b0e21621eac1c11e5237046978d7f016a025c1ea88310b0e175c42749df83b632ba4d0c9df038224d46e08575195e06fc78482311256231c2d085a50b8607040df8f091e4e34bc0f681f10abe1f2420686cb1afe025c00a4935838206fc3688f08918f082465b46d184a207ba1eac935118e010442c407b838206fc78481ed038232bc4d083d51afe08bc03d43d5838232bc0df8f09041234bc0f8824104a2370404b86d080f7070465781db0662384c0e08caf037e3c241048d2f03e200042a781ef048209446e086d1012a025c6bf806500ba0fbc00280351e4a0f543be86c70da6005c03d817518dd32fe0828e12996f075c19781d88b4f32bc11880010382153c3ba877f13be16842d3857907de0f5479249df995e08c44d4c33303b526860e081bf03de3c22495c20b03d9248649589a11242161c4d4492b925616242c28934925724ac2c589de995f06f40e08ee08da3000403c80150d8a1b42654c105002d3296289851908ed327e26e8be699370ea45e680e4992b12c41c441418656050481a4c8f87620a8263cc5210a46170263ac7790d960e9400a8411012a023a637c1c10206041407c8e6c98bb082c0eb4c5783823232628c1b9036e315a614cc5102b230a262bc2090041312e183814a82a30e640a84c3f8666165c36f839e9863168460cc3330cf115362a7854d0d492fbe28e81a0979b1bcc3bd4b798a320a82366c5bb0b822de40f5404d809a005436386cc976f13741f5414986a6145c0a481a2973315cc26483d8970f06fc1578f9c970300c40578b4100be2df619a9034810716e404185ba84c7161c1314b47896618ba3b7c2ef0edd2d16807822684c7098c2e24b158a3628b2534c091011e147407b8359006e068a516c35b0d1d28262008fc88e630cdc2ce867a8e23130417881168dab07e42b0904b03c91b0e25884bf01f91a8626081128d3f19ec2bd869da05a19f234dc4c10c6118ee26e85dd07d6001423a454b86be16e22a3c5cb0b79150e031805f04ea02ea1eec5cb0b4501460288c74872f01445e6439380a22fba181c05106050e260288710870301441ee430f80a240aa186c051205d0a8e028901a854301442a5414580a20e5a09dc30d06f20c3a09ac2a307060a8202dc03b06090146028813b0afe2c52028ccaf16fa154c09d903d192a3f341cc9059196e014431d8a6908221a7c34e85db1952323c36186630f76137c02d8f99176e182c1d4405187120e041838cb720b204d4028813b16fa154c3508fcd0d3a2e6431b8b9107b62e1c2c58730826b04d409d8b7d0aa63f34208903d196e41642b78c6f192a06f41cc86d4826b05146528135044604ec5be85530d421a6c2dd9041170240f42a3854320aa0f2209ac135196e2df42a9813b028a1a741c98389070228b439884c31412100c11d8307168928b609a8cb70c6e1cc609d8b7d0aa632dc398839f08ca2822398c13b16fa154c7e68431207a32dc0a2869d07260e241c08731080608ec1838a2c826b04ec34d814507260e241c0805b026a161c201823b060e2d1a5ebd06516212e7e08f8ab096fb2df409d86a10d3615640e28b9e96fb15f409d4b1b88220e92582c20903d92b660f881d895ab) (ReplayFast.packedGroup 6 0x6cc5618ae5148e06a48438317211a2c345ab8799101e0e1c847867d0bbe17fc58584f308ff031c23f508f8cca0c5c08e8293036606d41c38391171e2c44360866d0bc6161c5728053061542362a483910c69422e086908982b202b2843c1b30d321a5c5869073161d2b0e0d98665023a23b41c38ac30d2a1a7c5884ac38cca06cc08e8a470372284c0628317035206d45ab83770f321c340c189e515862f8e1ce8b0a958713cc23d48e3801e0994471810c8ccb06d43328be31585421601e80aca0ff00341e44be3836a0e1c33d867d117a2f42560c53f06fe410a332c1b3036a29f419f81b9140e291c330831917c62b0416e84ab0cca196483f855b210a096c1348a990b5a2afa842c4ab05ba1a540da838d03520e1c5ab87f90c42177c2f1829f153941fe16e8695036a06e450381a90a920e448138abf04d22d5c1bb8a211712203c0da8293036641fc335866f0bc213d455e9083873a279283fc1b5072215248138abf101e06e4503844909560b7434a88bf036629f41498c57035216142c189e520fe19b429b85e10bc605fc0bd87c3143604243758fbca0ff06d4278907e8ccb1a540da81b9140e06cc53e82930a7e06a42a4839106fe338c34781890a1e19942ad9027157e09a461b4665836606d453e850f0d2a06e450381a921062afc134844916ae1db43fc86650c41420e0d981b514fa143c34a81b9140e06a43428817103620748088b570c42096c3328a990f6616bc2218abaa0ff0e7455e4be38cc2291c2a2838d20fe19645f1862ea10317f455e4be3852606d40dc8a07078a2f8c0078569151141fe33085450a7e0e341bf868f0c5a15ec2ec865c852714fc1bf86330d1e0a4a3cfc79f0f3a123a83ec1b90366283c1348afa955f06cc0da8afd023e2aba5cfc1b3036a2e7a83dc1b90366283c224844315f616ac5794a37836606d40db8a37023e290a83bca1b02b2042283acac1023a2c3a5c7c11d09f22c42523c1b3036a06dc523811d14750a4e1c386330cf606e40d981b50a920e440c4906d20c6288c149826904ca2e4458f86358ace409a149c1b515560e1c319867b172a13e419281b315f2143c1a68693035215241c8907506ee2d5c40e87f91fc641dc5c890270ab60a4c2b18b92852706d455583870c6619ec5ca84f90c6a06cc57c850f036e298c0dc8a23131a1a4c62b81a90c1612ac5c787b30c42110c331829317160eac667507783522d5c3ee81b714c606e45118545071a1124151876d0ab612ac3178b92a0eb06dc5318545071a0b6416e8b1f172615a431750738a920e442b29026a0e302ac837c6bd0d692ef606c82cf177a0642836c1b3036a190431c8bd6a0c706cc0da8637173f2e7c57f50619ff21dec1d241318e0204c282cc2e920ab12ec08b504b827205c2821cbd10d1d410607b903d8a3a068a817c2eb0bfa18c2815c02b0005121e24382a0a03710041f54ff9837e000a7fbc44d07593fc619b826b04693fae1f5844b07d93f5e2bb85d90ce61972383c707096a03c41bd8112987f08cc2b0840d0b4630fc2d24fcf8472248a7e4c0c30f9a137c683c55308ed0f9e20183e6982315fc6084cbf892611c2657c57d07d93256504851307d52c1e1c681b306fe06dc16080f8948b06cc0db8a4501ba2c1a215c1b9036610ac0464a6994d206e40da84df18aa31d6013873f17f5312e64c802d182d29a60d981b5070e0dfc0118a69178f030c1068c4a8eab06cc0db80c10ea929a664c802f18a9277e0b3818d14ca1c12471c6f91899231e287834d031d210e192866c8fe7003c5ea4783867a0dda357c6af05091b7e0358be48d930b9c42145a78aa60cbc19985a48ac308cc0ed423d8ad60bac2f8829e847308e41c2823c8a9f0b7c0ec453d804212c422d82a0854709a422485c6849b0b74255810b178e02aa123c06b06920642117c2e104da07a410f422b8a46069a0eacfeb06a6069424b81bb8a2e11da07ac231045a051203ec22b045e0512000c9df000207ac6578d0700f9034e2118435191d013619986de800300044ef80d3009a07bc07a83ad0b7a16fc2bd8b14809b277c127804c81a7277c65780d3040a082c2eb81c1195e277c06982091a5e00042e181f104163c9c2af87c90d96005404a8575202606ec1d681d51afe025c6e0825114d21b420eac40d08c20e7a0ddc00101eb315c214843708660a8a069c9df03d609c403ec9df03d607b41ab8caf038232dc07a81d8800332bc4ef800101a601f41268ff680fb01f4657800113be082446381bb03d901f665789df0002034c03e81d5048e3fda0eaccaf13be000410480d303aa09340f541d5995e277c000820901a607047f881d5047602bc471802080fb32bc4ef88c7000101364ef807d03d201320ddccaf038201f40eb81d9045a03d616f8ff080fb277c65781c1040a081c7f84001838234bc4ef80d31e4632bc62b86d104a209240f58c3b03e2081c79387830f92157c2b085c300023ca42ba85bd0b7610441ad83a50b4e0512000c1c1195e277c069825118763c9c368858100021b342de851f06b63cb434786170fe63caa000c1c11e46034c0dd80010af615f47978f2500fa10441d287750efe03d45cc800b01863a9a03ec1c10afa3c942bd8f2f13be034c12881eb03e21b442df8c75012a0054364877f01ea01f404940f5800207042a780370062)))) (q (q (q (ReplayFast.packedGroup 6 0x6d41c386930d2a06248478afe8c8f06cc0be8053146e15141c684a915ea186c317823f20fa06cc57d85330372283c2ad8569159a003c0568a210fb6171a30dc1b30372283c0da8a73008616a61ce8af0847f15241c8823e8a6706cc0dc8a0f0a920e4422485328407014c0d981b502fa29cc27681a90a920e443d9876b101a1cdc7f0900b040614ce57d823f8ac6409a101c053036606d40be8a7309da06e45078a37052615141c6838704d214cc2ef867d0c622e7c2ad86c10b0a161c578830b04060e7457a4203836606e450781b514e60e1c1c880c70bce1ed4570803d047e071c0e98acd001e0b641014533836606d4539838710862bfc33e85f908ff11fc57a424789d2139c552839d155105f60dc81b500a6047c5008533155a112413481b3048e0624349817d0a0628dc1498545071a06a41c386851032206c5b385c70ab616cc33d8b9f09d61ecc2558aaf0b5218c22d9c3870af624d22d4c5df102a330440d81a9036a13ac33687b3063e12a454d85fd155114ce0d981b5048e0624349817d00a6047c4568503146e0a4c2a48391204e156c0bd8685173e196440b881b103a13ac67190110a66158c5574533837206d450081a905ba12ac31087b30cce110c5ab8aa704b616bc54b424782fa06e40da8053023e28044568503052615141c681b30352091c55685ad0b5616a40bd8a97154e02445878b9f04b601ac2218c1d184a1a545e88c230c5a307c55786190c3626e2123c17d036a014c08f88ad0a8a14fc1c6837f0a66091c4718aae848f06e40da811f14022a5c035844904d21a6445781290a0628dc62b81a9095616cc3d987690e921f6c53282450b8e091c2ae80d91f3916ce0da838709d62ac42d9867a8a6714cc02945b38c8e2c3a299c1b9036a047c50088ad0a0628dc2d985b7154e01b4587853315862aba299c4ab0a652c3e0da88ad070e13ac2738ab115522b063eb867c8a6706e40da8a01089209a434c8545035215243d987690a6e1f6c3c7873d0b8e1074055855b07ab0e8483f417d837206d4029811f140222b451b81b306ce0d340be817906920d140c48a97153e16b484a8aad155e1124126800f21262a1a029c1b3036a14cc57c805317220f5434ec34d069206242d68b5c87ab06d42998aab03662be44c58053172205ec832832509f206dc53183d5172612ac16e869d0372288c14981a9158206242878685103620743d98b570886096c565cb8b0b5e2d72560c1b9144606cc57c81a90b5a16ac5ae8b8b04b61434221876c8db7143c5654665972e18820bdc3870d3d014e0db853314c60f545c984ab05ba1a740da8aab0372288c0d98af903520e1c1c8826908920604832867d02f6057418e832102b6057c5b48b4317b6003c0298b1e82f7262c0d98af9036a0d34560818882bb05ec22482690eda0ddc0ae816114422e2450d8177021105ee134817a830309a425582dd064a19940bdc18102fe05ec1bb8a21171241da332c32509f2112413484ab05ba1db429b817d02f21cf450d8159027d0f5634e8533131606dc53181b50372288c0d98af9052615141c690710cca0b6416782d5163e2dc45b49073212a2e440c484490a1e18b40db8a63036a2aac0d98af90352177c2fe85fb171a419427984a907a91a76299898b03662be414981b5070e1a4c34a8bcb03124194323869c8ccb14cc84390710cca06dc53181b5155606e451181b315f20a4c2a2838d03520e1c1c88377204631345108b8919821ccc5878b1f001e1f1c5c686db0cfa18c4832855b0ac613e436082031722071c2248587015a2d0c01e823e961f14cc84390710cca06e4511829320e62c3c2248b90a10f262c0d98af9036a0d341a28189212a2dc2838c1b50a662aac0d98af9070e0c741928b6921324192587c1b714c606d455581b315f215140d4837720462e24660876f0db62e3427984a9018e1db40bd81088db7177c2fc906509f219b2332c1b9144609941348b1f20e62e42299c293037206cc0d48a470cca047418b8a130db614cc29784a909562c2c58787351786410c5ab826504d2421c56850438a8a06cc16c82d515a22b942fe876e978715141c681b3101e18b42ef85f921212b0e2a2853f071a0dfc471d0430c591cd60d988ed036a0cec1a08aed212a062236dc1b30cca047447681b914260c5c5238293071a06a40da838715862b44007826505b2426c0c48bc3161a1a6422488e306762bb484a8b0f0aba1cd45ed80ad018a1b6c57290110e6618840b185df00b11cd616c8265001e06cc0da8387072200f402081590616043411f86fb038e1cd40b148e385b20994007837711c628848444bc3837206cc50981a90b5616b4584809115ba110c402833d178641c284dca4705b206e40d9811d14260994007831703521a4c1a088e316ae0ddc0ac881d144202b42948684958706cc332811d148e0a4c56182cf05ba0b545768b0f15ca41cc84b8b0ca13317ec33e5097836604740dc8a13062e15141c686dd0c5e30345c78b110ab6177c336880b16ce0a8a84ac5450a7e0dfc8218c0c9587199408e81b315860cf419d8add15da424e0f4838d06fe0b02847cac10cf92b0e332811d037206cc5098ac304d2421e8468b0c9587199408e908703660c5c149854503522d5c4078ac315ca423c587876f0bbe17ec5c790918cda2c42847c665023a) (ReplayFast.packedGroup 6 0x15dc4c5831d8bba15620afc15f0b6217845c6839d0be9057e2ef81b914460c745a1826102be2e442a2838d0d3d17d62ef81b914460c745a1826102be2e442a2838d170a17d42d8869f8ac618c22fac1b91446111c18e8b43008209842ef838d070e178c5b482a5038e402218ec5df0372288c2a2838d070e056c32d81cb04ca09a458f8b910f5216c42f1905f16d1072e0ad865b0372288c0d98af900a6057c5c8859b170a111c02181cb0d7a02a4035806d1595072e0dc8a2300a6056c32d815f1722166c5c28043036e298c1c683870e1633745b482a504662fea0afc6950372288c0db8a6303662be402c80530b0215141c681a9030211242d88631210e156c5b687db0fba288434f876f163d056e08d81b9144606dc53180530b3216745c88b85008613dc0ad870b02d6057c0628b6882bf0e341c3829e82b706e4511844904d2014c2c08b670b89046e02c81b315f2046c0dc8a23036e298c029836b06da0c840af831d02b60c945a18b69172a16645c885f5001e072c58f85df16bd17d60dc8a23089206dc53180530b0215140568bdb144212a425587db171a16c42e4855b205d072e5a180530b2a2da40dc8a23036e298c4c5898d18ae003c58f86b103a61c940e585590bea31da40cc671088e40320c5c2690892062a3f0c1b50372281c555805900a609841348a910b321cda2f9c1b7036a28ec2f985f5157a2a740648c328fbf165c83147b588921f7c5b64799888e010c3b5878907ed058e0d981b500b2014c7eb87b508fa047c33381890a021a4c0dc8a0f09da28dc2ef81a90bf217ec57a8ae10952031c16a816288fb01643da8a3700a63f5c2ef8581037206cc0d481b5140229cc333850303121a4c3f085f90bf62aa454d84e709520b540648163988a132461c847d0af2058c3cc900b17d21bfc3b580a102191f860d981b514e60d342818b9f20c613ac3f086688f6b014c7eb85df00b216040d981b5024a04ac33381890c8214041a087b515060c6433587e194ce200a3dac1b3036e06d451785f90bf629e453887498192311239bc1b3036a2afc08e8b0c8d3f003c16c80ad02be2d5a340c545071a18bc2e580528ccf14fc1bf868e8b6301642d88b928cb701640d981b517ad191e7dd81e48c373ef437186a28b67047454e45b1836606d483a45a980b206cc0da8b7115ce047c54f4583806a0faa299c5770c89105e2ba85cb0b750ea62188cae852706e40d98007011908fe13485c4840709a422487e082fb12ac32d417b8af2058e01a840507d504b6096863d0c722c4a096cb0115f101660d981b5029e3152029c1b3036a053c62a8545071a06e40d981a9036a0e1c0db829300a605f40958125145e27fc02c8a7f0d3209a42248163025a06242d983410cf61a14541881510322044275831919822d9c3b4866d0b8e12ac2ef855b0c622a02096c05302fa04ac0928163036a06cc02c8a7f025a0a4c0bd853f06fe1a3c2bd81b5037206cc4ff84490d32227c4508c5703520e1c358902d0cfa2a0c27583190aa21dac2c18cc10cdd05ee0da81b3036e28bc44f84ab15862a020b1c17d00a604ac09281b3036a14040c484ff14ee16dc2d8889f09fa29ec450812d05260eac2d48b1519a607bc1d48f9f19110166029817d024a04ac0d981b500b2140427f81890b5629da02cc05302fa04ac0928417040606cc0da889f02f62a0c18c84eb0d2a0a4c0d487b3101a1cdc33685df036606d444f85490722409c0bd8a830ab606e44ff81b7145e0e341c3823f211a2a0453585e3001e09940b1805914e1105e0d981b7036a28bc255823f1501080e0be81b300a604ac09281b5113e05ec54183190d2a06e44ff81b7145e0a4c0d48529088629dc2d585af047e06245378a810682096c16e8c3682fb014c14981b9036606a40da8387146e05f45398a0f11ba199c1018aaf05ba105c294844908862bec57985ab0b5e1a7c0c48adb173e0d2c12d8325186d105e0298a3704062abc25582dd0cce06cc0da817d14e613b40dc8a0f052606a420b81890a021ecc29b881b0a661a141b38665001e4234566453380a628dc1018aaf095606a40d981b502fa29cc2768667082e062428087b30fb6203440d81b9141e0a4c1c38afb054616cc34286810cf60d8c30b866d173d105e3338053146e080c55784ab036606d40be8a7309da06a432385370e7a1ecc3fb82dd11ba06e4507854907221d245798417204e16b42ad817b15b618845cf825b00de1784054861b15e9105e0d9817d0e922bcc3338053146e080c55784ab036a29cc27681a90c8e14dc3b4878f0f661f6c16e81230372283c46f8c570a8a152457d907d0a661714332800d07920e8420b85710d651d263338053146e080c55784ab036606d40be8a7309da06a432385370f661f6c16e81230372283c46f8c570a8a0e342a483910b5616dc57d907d0a66171c2e2855d159a199400683c9043e1ac421481ef0ea20a9c14285510ae232ea332c6ff0e7a422a323c053036605f446e853f06fe13f427f8af715e616c41d5868f0b53151429f8387093a1774060865d158211d2299c55b02fa06cc57d8053146e080c55784ab05ba06d453984ed11ba06e4507829302f60a8c5cf87d3064a330433286c10bc216142d48af48407199c0d9817d11ba014c0da85330c8e080c2808ac30311199e0d9817d11ba)) (q (ReplayFast.packedGroup 6 0xa942f98558824f06d4052812d036629f40dc8a0700d62a640368abb0b6e2aac02c8189024e05fc19f8a670de905860d981b500b202940ad812d14fa06e4503806b153201b455d85b703121a4c0bb8aab067e06dc51d8545071a06a40c082d50b62058462686f9021612a431685f915790b5625582dd0ecd060609381b5014a06cc53e81b9140e04b402c817f02b62aac19f81b7147622f402981a9001e2a2416a85b10d2e0b743b1881105f215dc34286450311049e0da80a5036629f402c8aab024e22fc62b8180825b06d40528aab00b206cc53e8127117e315c09681818c66199c0c4863f0d6504b60da80a5155601640d98a7d024e06dc51d81b9140e22fc62b812d001e2a24358872503020c541898a91039a2a740e98c6c830306dc0da80a51476056c0dc8a07025a003c54482d50b620b7434b8aab036629f419f88bd00a606a41bb87630e32204417c85770c8a06d40528aab036629f419f81b7147601641c681a906fe06242878191177a035c0c042f9836a029455581b314fa0cfc02c86670312143c34242d5836e06d40528a3b00a615143b78fd70bf617e454e8749157904b60ad812d036a029455581b314fa0cfc0dc8a0700a615141c681a90156288416a85b10c5a058436e8fd7153a2f2c189837685ab06d40dc80a5140e04b40d98a7d036e28ec1c6837f049a035c06c818185862a820b0c1b7036a029451d82d502ba2a720adc1b5014a196c0ad84f1157a06cc02c84f52105056e32d815b02bf18cc29f837f036606d402c865b014a2aac31c868f0311056e0da80a515560c6434a812d036629f419f81b7147622f402c80530b0215141c681a90cde20344078b57059e0b7416a8aa10b622a7484a81890a1e1ecc25490810c5904b60da80a5155606cc53e833f036e28ec0dc8a0700b2014c2c08545035214d429884470892110c4f287371576166c2cb865b152604b4337880f16ae0b6416782dd15122a842d885651f8d04b602c81b3036a18e408dc5ab0311029602c80530b02315c0dc81b30236291c08e8a1311de04b40af815b06ca0be419e87350b6212ac0b0865b171e1b04404880b101e1be435e8181021a1994085815908861aa4052418180b2046c08e81b30372284c523812d02be056c029858105f205845c7865b0d82202c5b3833d15ba0cec576800d001e2b44117855b0ace2db439b416180b2046c523811d025a057c0ad87350b6212ac0d981b50682062419e8add06762bb40dc8a13062e014c2c081a902c21cdc224818106161674581804309ee0dcc3ed8a210f1a1ecc05483f7082a16dc5844373837206cc50981cb889208fa0c0c4490082089c3a0900f14421f4c05685c9001a003c2ad822f15a105860d981b9142606d42cb8599160601940218bfa82bf06e40d98059023604745098053036a1a6434a87371622165c2cc8b0300ca010c5e0412d837206cc02c811b023a284c12d826915ba1cdc2d681b90366016408d811d142609a439b8053036a098418585990cb619640968cb282b706cc02c811b023a23b418b8a47035206d41c3815b0a5e12a42558b0b0b622b0c821818916ae2f0c319906d0bf219e20adc1b300b2046c08e88ed148e06d40ad82cf05ba0b5457685b115ca42540c4815d20da1a0484b873682bb151436e415b8366016408d811d062e06a40da86b516ae408c3c58b67101e056c0ae815f0eda13dc2798be313c9057e02c811b023a06cc0dc8a13062e014c2c085250b8a1cdc0af865b0cde04b42d585ad100a2c220afc1b90366016408d811d1426014c2c081b50b32165c1858b0300820fe20aec1a902360c5c811815b0d6a2d9c35e81b90366016408e8a1300a616040da80a90082010c18589e50b3608fc39b415b837206cc02c811b023a284c18b80530b0206d4223844913ca1cdc2cd830b00822d1208dc05900a60e340dc81b3035206d41bf81b715f2298c511811b06e617d42d886970956056c7eb866703120d34287815d1722057c5c585af16ba096c03586b5177a1d1c2d4824503ba0b020afc1a900b206cc57c81b9144606dc53185f50b621a5c2558373023606d4029815b1fae199c0c4834d02ba2e44287815f0b02110c036816104c22d0c2cc865b09f21ecc406867082c31ad43b686bd02c202a20adc1b714c617d42d884ab0d2e0dcc08d81b9144606cc57c898b00b2014c0d481b5070e056c5c8818102ba2e541a686790a6606220adc1b315f201640da869d0bea16c434b837302be046c0dc8a2300a616040d481b502b62d5c0e5880f1686010460280650b2e196c27c867082b706dc53185f50b6212ac34b815f023606e451181b315f201640298581035206d4130825b16862d740ad859b0b5a196c5c2818909f219c4223850f201917d61b9815f023606e4511805900a616042a2838d0352421c2fa8bc90c62156c0c58563172117d602c908706e6057c08d81b9144606dc53181b315f2014c2c081a9036a3f5c33381890d261a045c8826902ba2d5c29784a9101e2e3433885f917290dce0af811b0372288c0db8a6303662be44c5805900a616040d481b506e60b3c16e82d50b5216c45b490950312143c2fa85fb0bfa196c5c684f90952031c3388757101a010402187b316862794224859b172117d60db8a6305ba16c416785a90a8a30320afc053070e177c0af8b950cf2) (ReplayFast.packedGroup 6 0x48e0528059013a028c09281b3036e06d40958a2f05ba12ac0dc89ff0d2e014c2c081a90c8214041a08123150613ac18c866f101a203c3d98b57088e11241308a7514fe166c18541238146027402c8125036606d4095812309d2139c53a839d14f1048e0298059013a028c092812b02360d042808641014a06cc0db81b5145e12ac34b81a90ff5046e0da81b9036627fc223844914ea165c53f40a3813a06cc0da805900a6046c7eb80a3023e237433381890a0206e450784ed0bbe029451b84ab0d2e16040d4812307de111c02187990f6613244068c0b0cd201942ed8b9f0b2a1562091c09d00b2028c08f81b3036a014c08d8fd711ba199c0c485010372283c09184ed0bbe029451b82dd09561a5c2c08af1024e04a42cd859106160c840208a29018a2b8439c85590bee2bd2094c1b30372283c0d48afb20fa11240af412783662bc446f81b9141e12ac62b800f0d6204b43f7839d201611fa051c09d036a091c04e8059036606d45398c570372280451b8127025222bc358800f00a6046c7eb866703120d3428185df014a0b7425586970b0206a4051812d0fee1fe43d98b57088e11245528aad0b36165c549412d8f920b74255869703521884101855e814706d40dc8a0100b2027451b8127001e2a1c0d98a7300a6046c7eb866703120d3428180a509561a5c2c081a904d2098412d80a3155a2a3454b87690f66159c2cc8759101a2e7c3e28160824f06cc0da805900a6046c7eb8667031202745398503037228042ef80a5146e0b7425586970b0206a4093815b155a04b41b68261151a166c2cc8aa510322e7a096c1b5035228dc0dc8a01036629cc281815b155a0d34096844702c61f7c552415b84d21124096412780b2014c08d8fd7013a1314659411b80b2027408d8127023e06d4123411b837206d404e8059024e047c500811b155a140c0528a3709561a5c0ad805282c306d404e8059023e22bc09480a5146e0b7462b838d0722003410f822f0d6207742d4875101b20a0c15c411b837206d404e8059024e047c5008503014a28dc16e84ab0d2e014c2c081b30352060408d8a8702c21eac3d9878b101a0a94546826102fe2a942cb8179173e2a4c31b876d03120d242d68a96854b06040da8581071a0e1c2cc8b9f0f8a417c54d417f837206d4500804507f105e60c08581036a166c2cb8a930cde2e7a0b0c09d00b2049c08f81b5037228040528a3705ba1a5c02981b3088e110c5528aa70b362a342d5826103120d340b081628237014c02c809d023e06040dc81b51402140c0528a3705ba12ac34b81b3035205fc2238443154a2a9c2cb8b9f02f218dc08d4179823e06d40dc8a01035228dc281818102fe111c5528597173e166c549800f04ca16040b1866f02f2202437c810a830306d427584e9173e165c552417f801e0994096c12d0a6e1cf40554163837206d45008581035214c42238aa50b36165c5498b9f16ae203c3374127836606e4507805900a606d4093907d04c2096c1858adb0b362bc422385ad02c5049e04e81b3036a29cc27681b9141e029402c8a3705ba1a5c02985810352049c0c4816102c6111c224844315e22bec579859b0b2e16bc1858b9f15b60c84337834b1f41058e02c809d036606d40c481610a0229cc27680a5146e12ac34b80530b0206a41c387b3101a1b045cf86790aee177432f4161870e18cc33c906282bf199429b4127813a06cc0da8a7309da06e450780a500b228dc16e84ab0d2e014c2c081a9024e057c2ad85cb0f6a2bea0afc1b3036a29cc0dc8a0f0a8a06a42a4815b15f616ac83d85ad15e61da429b8adb0f1e199403783d5083905761d083c882b716040d48202824f06cc02c809d146e029402985810a5213fc27e8af315ee049c2d58afb036606d453981b9141e0b7425585450a920eac11f87dd20fe1992093c1b30a5216042ad81270b92172c57d41278366131c0da8a7309da23742c083870fa633043608b9f0a6619e2052c09d00b215140d980a5023e049457e815b0ede027402c80a5023e06cc0928afd09da014c2c081b50bbe3f5c333816303122e7c2809063064a19c44018811024e0d9c34241278bbe029402c809d024a047c0d98afd02c62e7c19284ed00a61604338880b16ce056c0dc8a0f0a8a0e34317855b0aca049c2e48afa82b7027402c80a5023e06cc0928afd036e290c0dc8a0f09da014c2c081b5159a003c0ad85df1fae199c0b18189173e418c192867110121be43e38af50bfa2b840628c4482b7016404e80a5024a06cc08f8afd0a8a0e3431641278892158c57d40a5813a016405281b3036a2abc0958a80814b02742a2838d08fa18b204ec0590a8a0e340dc81b5014a2aac503812704ca09a45448737013a16c42b2862e813b014c052812700b206d455581b9140e09a439b809d04ca2a2412d8a9906e206cc53e81b714760dfc255815b0216035c06c87a51541056e05281270fc2196c0da81b9140e0984548805300b22aac13487370b362adc27a836d0b021bdc660815f0cdd04b60bb817f1642042a04ec1b50372281c1328a8904b62a641308a91071a0e44006809f013a159c110821f046609445f24127836606d40528a7d036e28ec0dc8a07155622f402c8053071a0e1c0ad812d02ee05841b5831505ee0c4c5488a9d0b2a05742d884ab024e042c0078a8903a6))) (q (q (ReplayFast.packedGroup 6 0x6b45514a6f850e09fc5374aa3835e033a52cc1ab035e03823ffcfaf0ffe0a0c52c8642954315bc79a4a9d9e7615cc7984a9b8ce6167a54cc0291ad919960bd8405046619942b04a9784f202ea549c5731cf10a0614381f105012a4617082c0951b15cc70f4a898aee40b2543c6730c0d2a0e0128d62950304140724a7f94fe1f123eec7dd1f1929fe0e086b094fb2c947a746af83821aba53dc2fb1e9d16460e0859094f339941598f1494c70acc53145958b2a073a2c8c5910f8529de30083330535055e628815694e713241eb4a719876082c0ec8b0503ad29be56c81e480a31b24028472b83821cac157839718860792535c6070c021db61758b46837f06fc3b644c78afa131a533c5711e89298e72a82af1d4929663308a5894b70bec776431d8afe0c7252cc2870c0d291e1478efa948707d40e74a41855e2e9a51bc327053d288e15b8e268d5f0abc3574a13851e0e5a205c40b0541283e0618ec08eaf00bc79244358706044a0dec1bd0d621d5a211c43508460a82503c1fd0e4a073a500c51d011927961be8236937310cc1d644e389c60faa4d0c5711c2d250612a85bc926b0d5c12a48ef85f63cea45fc353207922f62098bbb0fcd21960608de690b3030473a484381863b2a40cc0c31bf1202606180c11ca1201606180c11ca5048609082829007030c6f947778eee048a400c41118411fee3a081f50e523edc0e747f981863a7a3fbc0251b651fbe70982911e551fa61488f6a8c37009c0de82910c351f8673680bf1d4d1f7e1128b608fbb1b8c3a547d7851a151a3e3c28d0516386a03bc6d300ed1f163a882828f6f07cc3dad001039d1ea627183ec839f0a2c0e747a585161e6615781f30edf40040e7476d80561aca3b3ceb50ade3aba3acc39920491d5e14585468e8307d43a04749873240aa3a1c1f11c411d0615781e48e6f07ac0f782e104411cd677881f91db51c860fa90528def0a2c1cb40d1851e034237ac75310011b760fe853386ca14ca360c4b502211aa634f80208d430d740d1469f897e044a34ed03500b91a6e28984e48d0300bc6da427d84ee09f40304415882a3712334c1b503720172333cdc50ae237221d5c1ab075516360e8858d0f6e1c82332d03100c5196e3f28b1c8cb31dec1d343ff87fe0a82322cb7d00c117ee1a785fa8b6719142d98a71024a2b922d9c12b0b65191654d8b69023e2b8231fc32b206918ee24884b708e518861f68feb16f117ee1a881ee8bef0d742e045f596c62b7c06d8a588be7145c0d045b18b622b8c06c8a5a8b930b8c08945b181be037452045a980be0cd4030454f8a9e369c1458dd08b2b332c39145918e4e1d4c29a454f851a0a446d1454d851a14d22a3c7250ea214d60e781f11f363e32299c725039d14be25c86288a530adc0f287e9163913c621483ac898f10a4262c3ed10b20fa223fc035083e0ffc1f4447d8d8a1dc41d344479f1a07cc7cb874a88570c843e144158ae6373a1fbc3f70ae615bc6eb43f79bba15c46f043e79b9e15bc6e443d584e209520bec1af02f90eae3498aa2872f07047c842d5835e0b520c5c1b103150dce0168b8286e300cc1cb42d78d2e0b5a051c33b01450db60e0902a86d70ebc647436790ca0fa21b2c1bd0d610d8e0168baa827f1a5c09f412784d2049a190c3991ff10c2e170854e85f3100464a42f783863f3a165c0250a990ae61cc8aea854b13e4421421d8af2406a10dc21d0716086a123c03507cd08fe2ba8546845715fc5db4227805e2e62101c57f0c7506a627c86c083130d5c3d2418186b241020bfc039085505e61b0894082c70d84115416185e21a6a0afc2f10d41056e1aa89a0825b172c2b5412986fa0e2c15f4127889202a4515823e824712341d3411b84d60952052c23303ad028e18982cb0d690276136835703d2095202cc38b070a0a6a029c1b3036a014c2c08059013a028c092812b0246062408d80a50a4a14a427f8a77024e2a0c18c866f10162d9c0da81b9036627fc2d5823f14fd049e0d981b500b2048c0c4809d014604ac0928053113e14cc333411b8c66199a052c1b3036a01640918189014a02740518125036e04ac51784ab037227fc34b80530b0206a40938363067a29bc094811b150619bc40687b3089216b453f411b80a6029434b8059013a028c092812b036606dc0da8a2f0956049c1b18123031204a40ad874306ce06e44ff85810352046c3d58b6702be29d40b0812d06150586022822682bf046c2c081b3036a057a094c1b3036a227c1c384eb09d2139c5418a7514f2164c29987d70cf1049e0d981b500b2029404e80a3024a06dc0958a2f095606e44ff869700a6160409387dd02520c2c18a826102b614c427584e9150629d40afc5970b8a29fa0adc80f0b0206cc0d481b50a6e19bc08d8a82825306d40dc81b313fe06a40948537088e112453a859b14fd04a60d981b502b5049e0528059013a028c09281b3036e06d40958a2f05ba06e44ff869700a606a4094830b024e056e27584e91506167453a412780b206d40d9809d014604ac0d480a50d2e04940dc89ff036e28bc16e8129061612ac0298581024e2a0c096c599040629fa094c31504c22d5a093c0a500b202740518125036606dc0da812b145e0b7425581b913fe1a5c029858103520c643378b57101a09a413087b314fe0c2c223859b14e9) (ReplayFast.packedGroup 6 0x312203cc5b5189200140d981b701f612241208c4b171a16c462887f50efa305c64c800508261f9c3ba8fe900f22f5404b8bfb046600cc5b18ca318aa130c2b88f9282bb15142a4815c8b6b0e341bf80d7058632346568c4b171a16c462881b7056616d424489fb17b230e40828879170527ee244839b185e2e0c5ea45b5971a16c46288c4b0b6a324c1598c510a8a0e340db81ef075a07b42db820b0c5e27ec617810517a927ee52f8a5d0c1629822dac0d70a8a14fc0dc81b30a920e8421d849d0b6a27ec2098cd50566123450f49fb8a8a035c29f83a1093a06e40db8a4515d22a545f08c670066302404b89fb01b228722dac399179e308c159848d1706303a2d8c5b50b6231fa2dac5b5000a2c1a2d8cc49071a0dfc15f8b990a8a14fc5c8849d171a2e642da8005036606dc5dd81d903e216c45718bc119260544673828f18812f0665c815119852ef615782b719852eee0dc81b703a600842a2854907912e465c685b51732070c29f83870a920e441bf8bbb023610ec11f823b00662e3c5c88fe6977716d45c68387072200dc0188b8f175208ea36ac6170da92e4e06d8ac495832e5c5c745b5958206e40d9808b011a16d45c94bb7829a0c125c9cb97171e17745c9477f8efe2df2560cb9906fe312c1c68387072232646408c171926104c5604b9997322e3c5d5c5dd0af62e4a5d4c5dd17292e9e2ba901297330dfc5cc806702362e3429f838707222e5c019823b0aea404c2ee868f060e16ec029859b08ca0e7a5cccb99182e2e7e0dc81b3086e02325ccc037182d2e5e0d981b5070e0dfc5e34b958aee404a5c9d013171b06e40da8387072208dc11a8b8d00be001c5c94ae982ee29160d98a4515d12e4e0198b8f0aee15645c8c5dd171f14fc2728b78971b0e1c1c88b8b846e103411a46a787320e6c663400180021a9a215c00108552e26000902a970b00047d2475980021d623a4c0010e912b0e0008ac28d670004359437380020dca355c0010d551ef600087bc970700045d446a580021a92351c0010d452df60008faa8d5b000435647c380021f0a3dfc0010f7d1ee600087b88aa300042a847bb80021eea001c00100052b160008ac496f707f40fc8c68902700044094b7980a60e1c1bf83068d6300043584b6d837206cc128808a96d3130c17a805296c7151429f81b3070e15241bf805306e20c125afc30500a52d76139821e968f12ec0884b45963e044a5a1cbcd074d2c860f6826d03dd2c7e25a84bb08e52c7613c80bc9627074c3034b1186f6158c3174b0f86f60de414d4b0d86b203f40d04b0b81fa068a0c3c187053d2c26325868e960b192c0bc47a3879a13a43b584cf8f46133a3eec07f0fb9296601a800a90f721ec005427584ea08d23f8c8dd0015015e22b8057081d1f760f582be809f09cc7e24049854e322c58287dd0092311c616828b18d61fc40ec8c7d03e22964378872d03c901263ee8b05191600040d681b1018230b41458c6b0386002c0ed80230446013c3b2803b17f2325c024839b1e7d013e3ee8c8b185a0a2c63580c10386002c582828f194e076c0ec81af035a06c40d58b09009e27fc00c8a2e809f0cd402781709613030407b8ae28fbb0a9c3ee8c8a960b322c15382870fbb30b40d781ad0fba0332581c33102e52a8e3718aa296030b8c5bd4aff8692063a2fac24f193516c62d885f495fb14541504afb87b6139257cc41114112bde1c2903495eb176c23a4af39f1a1d347cc812295e30d5c138814495db12f43144aeb8b962b962d1859f066e19e2571c5db090a11ca56fc4af0c4107460e88ade95c312bc28882a0810b021402f4adf838a00242ab8c7f0bd62b6a56ec2f10c5d2b6e004855708e52b66258847283a312140e84a7986b20b023e0cfeb207e0fb23d7c32705351d2e28d865e83a307140e88f0903863b64789828d18fe155c00480070aaa17ac1ce845f07d60e0409a8f0d12ae25741e689528bd70e7c427847483a3155c00481d108e517a617d8f1683a312dc23c85e9038a070c76c8f131e120a3463f82a103a20f147878a79054e1f043a587af0bd63c5253cc1c518fe17a425b82a11e12070c76c8f13051a2b6453c813512952b662ab80090376040253cc1c514f23c22568c51508ed07461ce81c51e12070c76c8f13051a07443a587c1054e29e400481c5000e155408080fd0a42145c82c895707da25744a983cd1e19074623c81c503863b647898f09051a15547db87af03a217b411186610b4a3c442c5813512a51f060e28f0903862ec476c471d87f60fa22f4c1c51e12070c76c8f13051a001c2aa844d08a6116c1f48f0d073617a478885710e3a088c11280611af517a60e2855508a611641de8f0f1e26168c2cf82230cc207140e18ed91e120a340e887230f8217a478a4acd838a002a55bcab71ab92b2e0128d72917b00b445e4ac387321ac20c5c69903152b061cc9060957f213c1cf4abd838a1d92340c02d0d010be62bc82f889c700ec27147a980761ea223fc57d08fd2aee0128dca956f00946d04ab189b60fb2557c035098d0a060ed828103ad2ab61948304955719cc32a4aa9805636f2520c1c50deb15fc81641c183822902321c2830dea190a553c1c516fd2a963398ffe8ccb001433244e38afe138a3d4c57f0f511f963038601050e18547c687e50c251d6e3ad82fe9547)) (q (ReplayFast.packedGroup 6 0x15cc6598cad01fe138402940ff94c20bd46668c8c80f302441b1839b00061e1403c800507de0f5c261839d13f5024602d81b3036a083403c817f01220d8c1cc80030f0a0fbc5bc84c314663262048c05b036606d409784c3057101e60488c1717f606dc048805b0d9e03fc2a2853f0a9201e421d89f906fe01b424e8a6113f204c406d81b9036a1c020dbcbfb076a2f541d0812f09860dc403c838714c2025c0988105185d04c60dc81b7026227fc38143878122305a1b8c05b09c62de2048c05b036606d401b82b906e2130c0dc81b3070e1044048824117f601e40dc81b713f2282c530812f07320d8c358872f00b600dc5b680d91f1e31fa1c3c079037206dc5fd89f9141604bc530836317250dfe0da8a250eea01140218a8e86e316d402d412f825e0d8e534805b036606d401182b9818605320aec73f152904be0978c930912016c53083b506c600cc01d8079075a104415c80db17f627e41f7815d07361dfa15cc05b06c600ec03c8033037206cc0da81b706e228bc4f982b9147d0dc624483ad0822016c1b1803b00f200cc0db81b9076a29840da80df06e2208c4f889f700061a943c286c717f6004c02383d317b10dc602d803700760eb4208807900662fec0db83b501fe0e340da837f06e20b0c51a4371836e010c020886f0efe16c21b1c363070e298406e80db076a12241d980ff071a06e40d9839106fe087c15f8a0d0fe611a21b1cb9f06c60ecc1b88387838a002c061805a86e301e41c8837f04aa06dc0dc83b500b60e340da8391043e405c0eb8a17146227d45248a4b147a010436f4363891213c215cc04117f504be097817f8d9e016a097c12f00b606cc0da817f006e08320bfc12f189605fc02d8a6109c230e40298c330736310417a82938d621d44666417f80f204bc02d829307361a9c1da80c309c205fa149cc93076a29846258bd5191a2e0c1598cac82ff29840ae8292825f04bc649817f19310a4e02d85450a7e06e40d981b50a9206dc1b88a3b13fa295c0208bfe82ff0e1c1bf817f060e014a0bfcc4b0736000c3c28cb30ae60f641eb841107de0eb422f839e825f1d5402dc05b171e32b40bf8c9314c231542468659036a06e463a405b80b604ba110c57f193e137400283ec825f05fc35382210b2a0fbc2068293057204bc60d8c1d005e15c4359412f857205fc3538b890f0a04bc66a8cd119be104c2b8904c825f29840bf86a7057200ac3588751025e2e243c2877b06c6331c667857107ae04946668cb886c7048c53042b982fe29846338c5918b63184609848d0ae20d8a149c03100f219a2110c17f0d4e298444f85dd0442319c62c8c5b091a2b1435284131f320a4c609422182fe1a9c44f8a6114061ab437386a51f320884242847900f2048c6048ce71882186c7de8c7b050e076a149ca61057210441498fe6940705fc649489f94723152110c22100a60e1c1bf83048e77177423742218a8a03fc29f817f093a408400485dd0a92280c39d417f870e0dfc5af853f14a605fc27285dd076608842ac4469949e2932110c17f06fe03fc1c682c3076a29841c881c3000e071444f901d00f219a450b8a1d177a240a0bfc4dd02fe294c1bf80ff071a0b0c1da853f0a920e4434784290b8216e412a83b3075a07b48138469174e0882529c57d0a7e15ec2724a4f949e298250bca1717a9293653081b3036e2932527ca4f01be037451e4a4f94c206cc0db8a4f01b22b3a44fca61036606d40db88ab10c2036444f4a39804e2fea519c3d70ae632ca3bfc77f07a528462b78550941704c4381804313ff011c4fb4703837206d40db8131146601144f8412f94c21ab4381812e8b2b06e40da859493f327fc5054131836a06dc51c81b9036e294c02089f8825f05dc0978b69026127fe0dc81b3036a27fc53a8041142127fe0dc81b3036a011c02289fe906b00e441a4a0b837206cc0da8ad714da010c5054a25837206d45128b4900822ad2098c17702622df2367c0c31581012e02586cf16f92b060d981b5158116d606184df0b692b0626f803b02992a5603c901694c303fc6244a5f88222b12522c0270d61289e36286a2943f07cc7df81e4943b30a45fb474f9f1e1d3c1d34879873221e40f14a19878a08622dac1b3036a16d250bca1716f6321250bc1f303f231c2502c073158921e6358872e8e03281450c8047144d04ce099870116f9016e1c3837f09ba014c182805b172d1d5601b8b9681ff1d5407f8c928feb1ac45d2459580f2019202dc38706fe016a1f1c7f50e990c26145859481ff03040d981b701fe0c2422f80fa861303041c681b3070e0dfc0db8053060e177407c8a17058103fe06089fb01820c241c6837f07c60b040d981b701fe122432cc3990cb10f8e2a480c1036606dc0e280fb08d2414450e83e3172e00cc01d839f1faa103a1f1c53f10f20f8c2724a1d836e06cc06080fb08d2285e2bd905094073fd420749fb870e0dfc029904f08e90c260d981b5070e0dfc0118a6900a6053423a85dd061121e60608acc8fcf07cc299477d96ee1ac43a84659800619623bac1b9036a285c0238a0280f32e340e18079175641145c745b5806e05322d8cc1b17b2204c5ff415d97b2041461c407980f22eac56040798b620e341bf807902ba0b0c0f7415d80f216c45c68c3b18a205743aa8c9280f301e42da8c930eaa) (ReplayFast.packedGroup 6 0x71400381c3046e16642c0867311220c1c43d827f06760c4c45a818b03fa1cd21a1c82104ca06c40e182c907060e2c44b8695063e13d41d5886d046e08d42c0803d0ce2202c40786bd16ae02a41a180671f1621c21d5c3ef000e15540e18223039201142c580610b4a35da130c3171406188c31285df038a070c17782eb05ca0b241c1838b108e240c47f8909105e110c50e823511f20c6c13083ab120e011427385f9122a28342c58d7d1b1e0ac46ce44e791fe242c0b984a9019213bc4518beb0fb10eae229815d07920e741d6890b061e147428d84a9121e233c48b84e707552876177884712120c5c41784431406188c3128a1d101a241a50ec03d05de20bc17588ff05ca240c0d785df000e070c164838307160dec1f78061046e28342fc86730b32242c1838911095213bc482869904d228ba506c581141a2452423ca1d062e280c31186250bbe001c0e182eb05ca0b241c1838b06f6003c41e8839108a289401e880d1082018421f82370b02211c2fc885b141b0c7c27a8a0c908f20e40d785570c0e211c3398599095213bc1838851107e1a641338a2f86762f12406c4531019289641c8557038a070c11a883303921cd413f883f060a0c1c3d48a251082114c1ce8a87081d289641981c503860fbc55285d710a2162477f81f91db9287618b8620942f25e44ae827f13151886501862305de0bac17282c9070628942fc8621120623fc4858a17019233da310c1c3116a188450b8a1d12ea032467d81f519e5188645a81c5129620e44ab862112b2110c1328d2d19ea12a415980c7021622a437d81730d7a4212512c557090a181a50bc1c3143a0ac450b8d22943b07140e18d1d051633d245ac1c3116918860e1894b11fe188415881f51a45285e14582b119fd18860e2862093bf07d467a48b5916a347a4ebc2fb1a75195628d8654916b071469481f51a810c5e50186230c4a0e2c18b8457017a203645a880c93370abc1588dee91eb03146f348b582ba155428d840d125520361d683c88d7f240c06e890c8a6314c44bb80d911d514c606d80dd11b5107606480c511690c5e50186230c4a177c2ab8009000e155417582e505e20e0c1c5837b08b6057405e80bb079200f403383a1075a0e7c288851d0a3617e432a830702aa24ac81a8581062e14c420e888d10ce1afc43d453192ba235c35f894e883b0c7c47a8791083a19c4405880d0f161c3466e88b1116610fc1fc441d8a6213d420e899a91eb0c7c6608fe10ce2337427a88b0862f25fc4b3889713ae23d44ca88c909da0d1406c8317023a03144ef4a03890a280a506d05d0ce1282e0e1803d046a05cc436804710c1280e31282f105de008422d89ff924205724fec1c51521227e284850f13a118ee0e1829a8a7f0024003813b06a214fa2cac3d50b710216003863b1e7227d40428489036a1964014802d005e362c6e68eb3113e057424b851d167e165244fc1b5000e14ec22d8b55093902162ab8009000e11dc4fe844d08a6116c44f8029005a00bc6c58dcd010a3aca44fc557001211dc4fe8459089a18ec79c81c31dd607442aa85bd077e090444f8d3893fb27d40e18eeb1c3a3cb4145839b02ba083426b8f551d660bec0178a7e93eb155c00489f48c77155c00488d113fa18ec0ae49fd9fee0ee424c85948f7b0fbc3de45959a72070c7758f2d1c3a0a2c0e881c5058a39dc15781051296165443b49fb8aae002423b49f984da09524fbc6490b3d27d625b8ad889ab13542aa820d036e17342cf86490b7127ce226843302b927c600481c501f63ed408049c587361aca490c557001211cc288847491a3155c0048495075a144c23b489f83e621e2437c1c50386003400788ff0ad2086a427c1c50386159c10d47f38196032443047e993ce27142f289668f83155c0e1813505d229da3d1c009000e262c08f87f08f072c340d2477f865a0c1a3bacef31e060a3c70242f78b0208941f982f68eab0a44709432983860ca411a4599866e070c2cc8277046d1cfe39f828b0fd11cfe711828d1c811c6e21f83cd08351c0e3808e94854b1c6c15247019ada0894757401f803e407236fc0410086248a367c00d02151a9e27f843f0f4501660e180588cd307146f68e0f055e3892310cd2b1aa20ac46a045eb85b6157430f45b584ba1e0a2d8c2690155165617481148a930eb47fb851302b915160038fe680b703ec08084bb00b514fe0a6832b060d039e7c78fd901cd14f619c9034898f131c68f8d21051e33ca263c4c71a860a4467b44c7851a0a2c67e44c58d3611da243c5db090a014a234c5dd1fe9108e5928a6714f9102e4b9800a80a711cc02985ea80a3014c02843ff80a623421ecc05315e10f5e0298ade87a7014c3e043a980a618821c9c05315f90e460298ae0871b014c205438980a629c21c3c05309890e06029842286ff014c1ff437180a62aba1b5c053098d0d9e029848681a7014c069407d80a601f207ac05301e90d8e029853c861f014c427430380a62afa15cc05312410a86029836a845b014c1b3420d80a60e4a0dcc053060506de0298388836b014c1c041b380a60c3a0bfc053207d057602982a0828b014c0a2413188020e7a097c039075103fe349834718990246116827b03ad01e607d805b85c6045a029c05b036a06e40ae805b012200ec64c805b06c60e6c358875100f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c00d8a508e670cdc196833316560cfc1c883ff166a146c59e83958c821a1205cc333066e1104599832d16560cfc19c8a8b023a1a5c1c1831102ce02e459886bf094e03b406b87d5072a285205cc333066e1104599832d16560cfc19c8a8b023a1a5c1c18311072212bc1ff8b350a362cf405c84ab14a203b406b884681730cdc19683331656190419f833915160474188838501721a12220c337065a0ccc595833f06722a2c08e8697035a0c441c284a3102a1c4c5328fe10b9205a43b4803d0886110421f8a15166e2cb439980bc8b930ccc19b8339151613cc59884b7066e0ccc19c8a8b09da2cd42e4815c902b063c0c6806700da036c50a8a51003602ea05cc1ad102a206c7f087190f6605a40c78443007a019c05c45c9866e0cb41998b2b067e0ce4545811d0a2214545998b3d0c163f9440d8719031a035c06f80db16521724528485f8c161a0a423c18d0e263f845328697035a05a44238769095629441ce8117165a006c0218a14908f10fc1ce8b2c901f17e4316480d81ae0cdc196833316560cfc0c687131fc20ce4545831109ee05a4021880b88b628523fbc11d024a2b4c59a851703491f5619b833308f21afc3e8c383097e1cd600d81168e67165c1e28c5e8d3f2cac19f811d0706063406b869e817302e450a46bf8d7e29440638b308d7f032c0628a54815701ac12d80aa872b06ac221806d0a1a0e52178c2f109823fb21a9c353034d1aee29181a28d2b18443414445888a1712338c1af09561eca313c4b30a36238a2d8c3551611112622485b08c4b3b8c79a82251b0118860f581ed03b2075c028c35700a1171e2e58fd2843b28240d9821c875712040ae431f8afa100c11642ef856e123407242e5804e1fda010c0090aae00846528021040312f40adc44d02b903fe1598e10814707141d588b4804300840ad8aec8043158c05182f105ca0084313815d0cda03fc1e282010c422fcc686420180420b94313815d05de25ea051c55b01fe028c17282c9063e25cc2b1897b04ce110410087330faa171a18fc31f0042189c0ae80ff05ca0bc41c583c50c4919b600480f90a3a03f2312c009038a02ec69483ab1a0a067407c431f8042189c18f815c8c4307141d582b71a8903fe010815b097a057407f8629063f158c18f84ef800e155404685230b710c7e2aa8f8b0b7903fe07f82ef8b8618842ab80090aaa2b442dc40ff8a72056c07f862883ff206c38c88c681ff13ec1c58021001a02ec03382ef0146056c0e182e505e20b241c1855b09de21dc44188910c4a226c34983470cda219c0d585cb0cfa08dc44b886d063e072412f80ff0ec61ccc4088a6503fe3f9415b81908cdb155c00481bb8a3a06ea277c2ef02b60b94178856309dd189600385230b5a024a277c5570012070c4bd862101fa272c06e84e70c222b444f142ef801a0084051815b05d60b94178838b10e621bc41c80bb097a0574576855b05de158c4b042ef89f6255c439894b0aaa170c13384410c42256c06e85bd00ce01fc46b85c7068a2ae40c840218c4a0bc417582ef004213bc172894b0a8210f4051815b08b6116441c896104ca19c4336855b0c5119c641c8957038a001c49d808f03be01bc676466d9f16019c35d402188b60082312c0a305ca0bc431281d103e6070c77082b11dd5189643b800f08b620f2311c5550ba216f2310c5550a5b146c2dc44ef82b6070c26343f18aaa16e2051c2ef05e213bc22684bd05d623fc172815b0c520fc42ad853b10d606bc48180090aaa0e0c1bd83b70ba216f424e89111f1603e434c845b032620bc1828269054624145b380a287e3156c484843d10d606bc2aa890d0a0a12942e885bd12223e2c34c845b08a6019c417890704d20a8c3e887db0f1e28843d9841b07e202a2277c4bd05d60bbc47f82f110d60b94481815b0aae00240e1815d09de03f448686bf09ce1844568891689df12f40ad862905de0bc417282eb11fe13bc0ae85550a36158c2dc44ef90d6240c00481c302ba05fc2908519122e03e4298890d0c22139e7408e61051a3a4a1d5c2b3055e34b218cc1c50386342c68181f51a0909860fe8e6882b7056c50186230c4a09840ae843307910986226815a831711340bf415b8aae0bbc175837b031613ec0ad89090a16141427f8917121a243c347864908be181a0adc625031613ec0ae852d0a5614942ef82eb05ca0b241bd82611296255c28584ff12d22574347815b0c9218cc4a7896706760c64336880f16ae116c132883884c3188c50182e505de062c31284fb02ba0dec16482f105d6177c13083ab08b618821d5c1c50386003c18b83430a1613fc22d883d10be213413f815b107d0d0e22d8844862f1cd40f981fd1e350986296852b0a4a13ec00481c5000e070c43b887310d6220c28584ff11362234347815b0c9218cc43d889704fe0cec18988b50cda1cd440781fb16ad062e0e182f107060e2c18b82611042220c221818b10fe0d0c5c5886c86870bc4130831711062084221818b10fe0bac2ab8343073a181a1a1c2ef05e2098443582eb10e6072418b88831042110c0c5887f1406188c31283830bf2221c40681c302e621843f980411ab5062e178882105de21ac175887305ca21dc50186230bbe001c0e182c907060e2c1bd83ef068617e44438a0b031621b403081c902e61fcc6ad418b8012) (ReplayFast.packedGroup 6 0x27c04d852b08a6113422c8b2d165e2cdc02181830a16141427f82690e162cf45998b350d7a19243138a1b162a2ce40338b2905a2028419d816481372a2c04d8b3109e602b434c80a6815b10f405687d8813f2a2c05386bf0706150408b800d02260de41888b2b0136027c056c04308a62cb204fc2690d322cc4279853b087a06b404f80ad0a6e1b647f08169023204740508ad301e203a459990210a0a1084597409b966213cc2a084a70952128459c8a511666114c22d8459165a285459b80b90b92047404d8ad281731c2c5b382a30ab618ba04cc3370666018c04c80a788b22cda04fc70f0e7a05a40538067014102660318453066e0ccc04f8b3500c6026427f844d165d026619b8333165a0cb459583391516027c59a812509da1a64031843d035a0c4405c8b3901322b4c0b08a15008604fc0b490151665058622d8062827f1a640d6804302d20e3c7f080670ed61c1c2558a508173018c2a083830bf20ef4318409f80c60ce419b83331516027c59c813f0c922cf42298b2d09ee02e422f8b32827f018c22983370666027c19c8a8b165a13dc22f833706662ce4031853b06f22ccc05c868f167902e6251869900c610f419c833706662a2c0d6832d16560d0430585072065027e2e18333066e24642fc809f0cea02e42ba85a28173164c2328558813f0cdc199891902f9018e199833706722a2c1c1806309e62cc404f8b39015712e4407409f866e0ccc19c8a8b00c613b459a84f3166214942208ad30a2e0eaa04dc0f101d9018e19c833706662a2c1968b2b07060c440318a15013e057423d813f02ce05a40218b2d0136003408b839d0d7d026e1888333066e0cb45958339151606b40318a15013e057423d813f02d200fc04d84fb01722cf4291817f15a62cbc19f818f08861c5c35e844901562cdc2d68b2681730c441998337065a2cac19c8a8b035a018c50a809f02ba11ec09f8169007e010c596809b09f61a4c0c285170a260c3c5698b2f1666231c05c84430e2e299459c87690d7a128425284491662294459b85f90ac605820c2c333066e0cb459583391516027c0ae847b09f62cd432084cd066e0cb41998b2b06821d840b5c81b0d09026e0ae84fb1236026c0b58ad30a2e148c28e8b35167a2ccc1a08641099a1e9c3b0875f10360bf434a87f482d7057427d833f00da2cbc0da817f0a262ccc59e8b350d26190426687a70f421d8435c8769103606342458682827f2cac545815d08f613ec38288110f4205ac0c28ad300da2cbc0bf8513027d061627d85170a462cd459e8341072905ae38287a114ca2cac545847b09f6193456985170a4604fe59a8b3d0c82133204fc333066e018c50a833915160cb45958311070a0de429c849f097a12c425f852716722ccc52882dd027e019c04f8a29021a010c37d8b2d0d7a112459b85970782409a09fc0a102ce1c2437c8109030a035c0d38ad2814304643fb409f86660cdc25f8a51097a2ce416e869709622ccc19c8a8b0a4e127c29c81ad065a2cac1c18311070a0de4033816b0086027c0508b2d033e059c14a8119023a2cd456981a301ae04fc2828507165e2cf43248afa833f1c243868fe10df20ddc3b58185067a14145698b2701122cba0b5c4bf14a2003c58c800d097a2ce416e84b11666149c24f816b0e0a1c2438587450df21af40848a1b01ba2cdc5948567045e087c59381dd067a096c122406386720cdc1998a8b035a0cb45958311070a0de43e88a5100c614e424f84bd0962149c59c8b330d2e0b740cf800d017a02ec01e816b0e121c3438786f9030a2b4c03f8081164e2cbc19e85b50a0a0ddc59b853704b210fc58c8b2d0ace165c62f419f85ba1a5c2688a290232047401e87f715a602f403f81a3003a2c9c06b8b19067a096416a406386660cdc3e88a5106722a2c1968311070a057403186fd017a019c006801d16320b642d9819f0d7d16ce5958a8b08f613440b384a50e0a2ccc53285b288f704740928ad30a2e2cd20cfc33706660e1403180bd003a003437e815d0fa22944196833907060de4242839d078a2cb43188b390d2e12ac0cf843f08722cba0cfcb1905b2019c27d8a8b035a1da429b8a650dfe16cc0858b3301ae037406d8b290fba2b4a031c15d06660cdc3e88a5106722a2c188803d08f6003400e80af16320b6439c8b31033e00cc1ce8062833f0cdc199831106722a2c39c8b31065a2cac1bc87f702d21c14384881114ca1be43278ad30a3a067c59980d7094a042a327c4fb066e0cb41998b2b067e063406d8733166511ee3e88385017600c401e8333066e294419c8a8b0622018c1ce8b310d7e12a40b587090f2e11ea2d9c4fb165614742888ad30b66193619f818e8b9305a40b380430d7e1cd450a4527896e12fc35f4441866e0ccc04c80b9165e0ce454584f309da2cc459a8513075505f6327864d0ab1026619b833306722a2c29d8541013213dc0db8b2c813310f419b832d06662cac19c8a8b023a1a5c0d68383013229943b484a309562ccc528845301da20345964099887a2cac19f811d0d2e06b40c780991fc21dac2518b33036a116c597806d14290266595833f023a063c21e8697062205a434f8a5102fa026440540b9866e0cb41998b2b067e0ce4545811d06220e142208b330b9202e4382881114ca063c033806d142a02ec00687331662)) (q (ReplayFast.packedGroup 6 0x1c603889f11cda071403889f1058a25dc0b58f8b01fe0364089888a80e305ac07f89451b8201c407f8a05128905ae39c806701fe27441a6889f0c661d5c463871902d51ce6003873914be024a39cc185038a27c4162897703a20adc736471388ba16e21a3c0851d1d0b3e15781d0833f12fc2a441858012021464f8f42821308345f340ff838a070c31988eb11ee067c16288db068e18440c288170df21ce43ae80ff10ce14c425282cf0212042c7358e6103e60a2c46788d705ce1eba07fc8f70e2623a40cf875d11d6071416288db0c221c2446b8e7711d6071416288db0c22070c1578edf051603fa3aec8eb038a0b1446d86111e591ce647588f7038a067c16288db0c221c4c47485570012001c2aa86570fe21ce429888670e12235c13f8f2c8e73002400387f1038a0b1446d81c31d0209fc46b84418bfe04d20cfc71311d223dc47585070aae00242aa863301ae27c408080fb11a60b8c25d834b0b1e195c40788f10c16128c220819e8e27155c004847908e5163e0e287388777163c1dd82f085ff0634389875d05fd162e2c4858b13c11dd60e1873f0ee91e761e387108f2f10940ae477789ea13dc46445ef84be17ba3b9c7a3024a047447647718d321a5c4ed47698f8218123b0c65d0a2a195a39cc34f05811a7e15987e485d70bac34f832f0e711cd60ba84890a62037c43b46f38a220572315c62b0de63802175c5770ce616842ec86010d3e0bac39a86951fae0d5419385cf02891cd62ec85770ce6180434f82eb0e6a17642bb8aa50ce6168422a86010ebf14543a2c4bd02b91cf67448e8f082636c2263c6110882131a39ac657064e1cd239cc5d90ce6180417587359fe60a6a399c28d044a1c3e4038b7689af135c0ae470d8afe13741f2470b880240a2384c2e9189d199601a81c30cca002a383d03b0bf51b6629d857d0db11c1617681148dff0e6435946a1811a1a8404746fd800a121a379c1f303fa3832263c611098d1b66216892a8dab12f4010862e8d9b03140638958854b1b1415246c984f60862362c02101311a1e4cd8de88247048c3bc85fa8c5733ec4ef8cf28bdf1a4c61b452f8bf214ba2c7c4c115b915ee0f981f51a69131e1a386868883110424741c98392131c6ba81f91ae10a96362862b0bde15642c79027070a15ec15246c58716409c2c785590bde2bb2152c6790cf617bc7ea4169854a05a235fc1b709b21a4235dc02913891ae61fd815c8d3f176454346958bb215dc5554683890a2bd22fdc3990aa1138e19385fb1642138a328c49502b904ce01381328c9f11b42ac46458c8a017a271c6c9028911f61cf83a588a6103a0d6cfb9018613b427140d5889a116c046404b88420fa2024c04907320e945fc80d5182a00941cf83ef035a06c402540d5874a2fe40248399035a06c41cf83ef08fa002406a804a88fb0e7c1f780530aae177482280d516fe32c462984a7192d0e9602483a508fa3f2c1df83c3192e0574016802f124230548228c5288fb0124000847d1f96325a000c399000111f623e8c6b074a0f1464e8411082630547d68251048231f40fa887888fb0e94024839903860e7c7e583ef081a325c65085710ee630548228fa318a603040178c4719163fec2088fad04a21cac63e4049809231ac0e18c2d08f20e6423e83a5004603540058bf90186314c1ce802b1702305223ecaa30d45035601180270016030c6294049890a329c6168479074a06bc0d6829101aa1b9c391905300920f1464e404983e201240fa81ed18f90e965e981af035a06c41d28479185a193c06743a58ca2311c060847d091211cc2ee8cb1074a2fe47e5839f192e0fbc2b987730d0630521d2c651188e030423e848908e617746588399035e06c400986c70d961b143528a110ee2008c0148ca1074a2be464b447d835e06c423e46839f46155c0294651835e06ac3288b4301c519462468caa863f00d418f464f80261b1c372464d8d86057223ec47d002518c636286ec8c4f1bcc3f545c98a2213922dac24f0d9a0d6c0f745b38bb618122d8c2b315e5169630b848d05661dda032c0650b4a40e429e40e7856e039a2c9ca8510022b1a14fc2c306f20a7a2a2c413005a1ef41cf4537805a2b0a295c26b046e3f6c11a45278a2e3f0a03bc025012e01dc352437784be0c6c1bb4109859e037408445258a26112c0ae450b897a18b227cc379070a0952279c1d703e232a2276c4df08060fec01d848102ba134428e85211f9113460aa814d065605ca0bdc17b1fb6144c202844d07560e7a266c26d042e0dec12a44a98c2e3ff43dd44a78ae6132435540b584f202d2250c3ad0762126c0ae448b843a11ee200883488831e7440b43958206004a1b5c5a703b50d06328815d067b11642dc4325829a0d4c0a942fd8b7a05942dc42d985621b5216ac5731ea50a761c2838b05390a8e74784991ef10a561eb847484d3137423a422f86c21aea0cfc50710bd06162838694830708ec5ca823482fb146c2d8416989f20c940b44167868a14340c840ff933603fc6f2416586be1a3a0b0c28b051e3a6209fc59f1fe2168a074c02f004e360a05cc1f3015b0ac43da40a79bee393474b8ec31d6e1fec75140a18a8a0daa04fc32d0289026e1518a2b089102662b18b6e80c70cdc1998063101602640318333066e246419c8a8b065a2cac1c1831106f2) (ReplayFast.packedGroup 6 0x6c404d80210ee201c41b080a907060e2c2a0843d0012001c0e181cb0fb62d9c51080b307de06a4033842505a2128c6728be709aa192411b806102e21ddc3d58505124a26cc0228a1a85a30e0c1c581c31396286c01e8045046a249a0d4c07106c2026c1c581c50aaa061612a81848167072c04d83830716155c0048555038602cc2298923046e0b442cf40b38fa633040388361015202cc04d83830c66114c0d44263826e19720d4c223000e15544d180610b4619f44d58587064606a433788b109d6412c4cf41cb85b602cc04d83830716070c13189cb0396160411b867d08a6249c2c5899c84c70b6c29d80b301360e0c1c585410aae070c251831104c60dbc11b81830b020e340e589a286df114c4914263870610f41b781cb04c6160433e845313550dbe22989a286230b6c04d80210ee201c41b080a901660e0c1c5831106de0fbc1c1838b03860dd40e585850b0208dc33e893686eb0e0c1c58555038624b44e989f7046d0dbe1f780070aaa088c02280610b4619f42c58d8686230fbc0d8843d0aaa13f427487ab0f160c4411180450b4619f42c583f88623070c1888581046e19f41a1c92d0b0a24da188c4e9087a155c0e5892d030600f41fc42db813600843b8807106c214ec05480b307060e2c2a0843d0aae15540e186331096214442a84a3062220cc11b81830b020e342cf88410c92213427e84e905b61f6c22286e106ea20dc7c585b70686019c3f242db804221542518771087a1ecc338836f10420b8c17687a705b620ba188c02110aa21441c1843d0aaa088c188885b0cfa114c2d143118386161c19182630fa6330433585e3026a20e2054c45d015102ce2ab800901660b4632484768167026c010853b00e20d842ab80090c060b7c1748ce51615026e29d807106c200240e282c1013633944188b0b01661e743ea42ab84d60aaa15ac5d10ad609b4155c44d0c45099e2e885410aaa18b42b587d5089a09b42de40a98aaa1144054807f0b7909660048007160a19240a9409b80e2026c6728830815307142aa845104de16f204dc5410c5e1f640e2807106c20b0421e81c300ce10940598219028a0c443ee85ad00fe02a44bb89cd121a272c42582d104b2157427a81b1013502a63b887f7091e25f44da89db10aa141405482aa81373f7c04d82ad062d02a60d88267059a26d421e8453134a02a435a82b503a102a635e879316ce02a420d83f303950aae2f581d10362099c16681c303ea07e477a8449055641ba2f5c1c503861fea247c43d05b6123c4b985eb13650b6e16d81c5107a2144307855d04ce336c7908c651ed1123e229848e8bd7183c27ac1c503862002247c1c50386123c4b888071345123e0d88505094610f431987e510161924247860f12f61ebc4bf448f89461e7c24784f50f3627843f685ea901707140e1897913a6201e30788018aba1fee7908f0103e6026a3fbc771087a18cc4898909122220bc25185050362114c48387af122a1f94324890e8fcb1c6c2748bb88fbb10940038555011e11742de40b3884a001c05947d98a7601c41b087d88167092c059808e8fb3035c67281a28fab17440e281c30ad60f1c10b47af89ea1a642c2900d0cdd1b2636488d300de20aa364c07300da20da2b2c021038a070c2b286c88ca7155434581450baa061622685bc80e301c40c24433800e022c228809282d7113438e407180e200240e2816b0f5e04020b5c3191fee10cc0388557001207141628ce517ce11cc32987d50e6a12343ec87dd02d63adc46d896d023a22aa3eec2b311b625b4455811d1d511f6681a8383189d1f563ea81d1056239b23eac1c5058a001c46d87d512e616dc228893d107a022c0358da88fab236c0e287d91b5201cc3ea47d9800e03523eac06d127a20f41af826f84de09523e8ce7f05623a4a3e0c3c102b90c660048be713ea0832130c1c5063209843e047358e6a14c4433426183e609823e0c1c503860c6472b81f91cb91ef60e282c0886701c40048433020207143d7c35b175d1e9e22c856a8ec707140e1876303f207f46db4763838a070c6dd81f31b7d1d6e72482b11ca9096612c8267128a16b44e5463b856e3dba219c1d10866163c4bb82af056e3cb22c7c1c5058910ce0e28433058a25da219ce6d05ff074407fc2b11ced01c607f843313a20d340c28071113e00240e2863303a20ac44bb82c501ae03ec171858f058226241bc863b12b60c4c17f8119023a40d445c463b838a0b8c16083790c751ce64cc860b132112e63ad8762886700242ab8433038a0b1407d82e30aaa1ce2219c071030a074415880ff0aae00242aa81010f461d740108adb097218b440785fd0cae252c6728b450c7e1cd443b88f511550eee1dd828b051a38c21ddca471c0501c6004818500e20eec219810101f60b8c2aa85570e73163c32f8b1f041a155c0048473077e016a219c48d1cd90eee038818501fe071421982c50e721e8c3ae83bb0e6a39b23d1c60b0c1e26023aec9eb0c2225f239cc1c5058a39ec0b587351302182c0af897c8867155c00485550e7101c60c285570012155403884330e73040407d82e30b1e197c0cf8f22886727440e282c512ee18340b589cd075a10cc100416b838a39ec15b8f1880e3002464f89d1030a03fc004807102d612fc07d416b838a0b144bb860d139a130444580d91cd9))) (q (q (ReplayFast.packedGroup 6 0x46c2de85bb024e05fc225906a826f023421c879680bf011c2cc80710aaa1a2c0da85b8808f010c00381c302d20574023845504fa017c19a85cd046d011e0b4815d008600f40e280070aaa04dc0238171089602341304171800e070c0218169026e017c19a823704d60e2c0ae85550ca616ea09bc555071a167a021c043038608e42ce8071096204da0b4c0710aae15542888654826f01c42ab855508a60c3c32a815c8087070c11c80430b3209dc19485550aae1d8403885cd010d010e0e18239007a01c42ab8009000e15542cf833703060df402185110a36197c1828b9b029901ae36488e5108a01ac4a1404380e2010c043c4b102b9010e0e182390836155c2aa859f066e060c14e827304ae0df401e813f000e021c0458581087a04dc5568171077e010c0b4817d034a20ac428883903560cfc34c8184834b00f43648071034a01ac0da8942834b00f403881b511c9061616983131fba17120bec8dd107e01ac49f416999de0aac3b14043919e20bc47e8907122223fc48288a300d60c4c08e84f700860e3a09bc1c30472155c2aa859f066e060c1c5813f0946049e01e8009000e192c3248154818b12c403840a9838a09ba01ec071096200f2043c1c3066e09d201ec03d00e2147402cc45b02b901162ab81c30c0204d201ec0710a3a15540e181b50962057422c8453007a011409f85bc808b01c42aa81b50a3a12c40ae84590b7a049c038851d09620574229803d038608e40228087026e064c0ca811900b203c4054845902fa1dc40da8557038a155431982550b720ad4136825906c635740e58603088a07240624137824e02a401e80710a3a12c40ae845902fa016404380f10aaa001c0da84530aae070c09b8dab0cba197c418808f027e19f42428604826f1474258815d08a611640da8557038a001c2aa81c306f20e141c181a5026e023c80e813f0f4e08e40228d5d018a05a41968603088a072418b416983861c0c11c80450622061445881251305049e01e816d035205ca054c03d00b201c404380f10aaa1474258815d08a611640b486490b3e02a409c816c8153070c11c804508be02a201ec0710aaa001c28e84b102ba114c22c805f0436167c1fc800700e21474258815d08a6018410d84590aaa167c2c0803d02fa1dc404380f1035e10f40da83610c92098c0d2806705e60c6409389db112226cc18089a2863306bc42a8821108a2104180c4ab09fe1f92179c84d024e274a131c3610aaa07140c98261823616f210dc00700e21474258815d08a6018402f833508b206d42aa81c3046e09ac2de417d804201c428e84b102ba0ef4317416980e21474258815d08b206d41f8405980e21474258815d08a6070c02c81350bfa0e7a09bc4b102ba0d8c1e3821880b301640388555036a1474258815d08b2155c0e185b906c204d409b860108be335c6394137838601c428e84b102ba114c09a85ff073d01660438193032a01c42aa81b50a3a12c40ae8459038a01644a0408780e2147404381b506fa123c0d340a99aba026e20e82611151021e038851d096205742298459036a0eec2448557038a001c2aa81c30c6612741dc83b704360d4c04786a106ba046427085b905e605f418081370372167c02f8021046e01140438603088a05a40548d671b3a366c04d8d990a5235f20b4c9a51162098c4d54087808a00843b881c50386086c17481af03960ba401081c3026a177c18c81690956021c22841cb839624220b4c89702d22182179cfb909c207140e1821b0776155c00480070aaa19740a9852f03520514088844105e50d4e038851d0aae15540d0816306a632f21ddc071038a03dc162422f8aaa08bc2fb81a282df0eec7ae816f1ddd128e2aa84a30b75135625f815c835f06c40d7882083530ce40d444a38aae15542cc82770372195a247c0070aaa092c615431993ce05a4461431791fe2b543ba4261883a1b3443940a3838a29e2038c0710631021e01082c9038a070c315826101460c5c08282b311262184043889681fb002407e848f0946224c439888710ee179420e86688947128c4be894b12ea17940648e42894707140e180dd1cd61a1c27386cd1151123e00480fd139a25dc4df895b0bca1fcc334445192fa25e44b886970d4e25ca16dc2db120d10763f9841d110d1116003805d123222a447f896112ce20e4020858701350fce2aa85c080e3116403883f287f30fe429e404783860de44f24045808a011c491441b8aaa2a6a1fcc5570aaa04e409b865e87e7155422685b886eb07141ac8fb286df0dbc3ae89cc86df1e8c4e8860d12ed0d0e1ac89fc8647112c03081728397244c417886b120e243c25581ca849b003c1264311838a070c10d85550b46011c6c382db0c560c44062c8a51232031443643118aaa001c1f481851b0616241e689b285b724442c488f885a302a43ba4047808a011c45242638bc605a20c2c99f13a616246c34045808a01040c24045904a011445841cb83621a9a0d4c5570aaa04e41314185808e2102054c58b0685026e0e281c31afa35dc0f98cea808f1b7c0238832803307140e182790032085a038c45900e20d8404d838b038a15540548067030902a604d80210152276c16d83830716155c0e181a9126208dc0c18581007a049a0d4c09b004202a44ed82db0166114c4d240b3808a162409340a985b6) (ReplayFast.packedGroup 6 0x16dc2d589490dc2277219bc0cf07320e6c24485110646125c7428337090a38ac0828d4706833d5c072c399073638ac7bb8e85056603941e28f72866f0e641cd8f57056638ac0828d47078a3dcc0728f770bb6098c57a869f01860e7c1cc839b1ef63d5c76082fb1c5610346c88b9b03ab04ec0ac88ae81cb196c5ce40cf87320e6c0678e2a81c7226431b889c819f0e641cd84b10912038c30a80cf080e057419184971d0a03941598f5681cb03943138612819f0e7c44080e30c2a0e6c1cc8cc519920d4c21f858107360e64244847908c6117c230888f09d213fc1fa87870f121e3c3d0876b0832132c03381d5019e12b437241d58232047c092886903aa21f2071c39b073233146648581112a0cdc7bb834108f2117c4478345110206d444280e30dda1b8c0688f5686a706d444240e389d20e6c1cc848909fe10fc1fa87870f121e3c3d0876b0832132c30c82a302ee038a1a2c895066e0e741a0c39b07323ddc44485e10bca226443a839f081a30646c88b9b1f72218c0ac8ec0866f176c2428601073e0e641cd84b1081a101c6c88b9b0de6218c3418159141d0cd62ed8fd4865315e420083e4864712547bc431b87820ef4106c5dd02ba083424b8476863315c44e2431785f6387a189c5150db10c16269815c81430284214857d09e212c424a830502b90c461fe815c860b116417e43019256059434785bd06fa317a17bc02500563562050c3b3085215f405082f707ca1004214857d01420bdc1f2845312561a2415042f7885213c4258857d09b20d020fcc1f90abd05a66ab81691b710b761d6849b036d081610282070289042e16e810a85e715cc3e142678736099a170c02d0826000216bc1f5056e1dba169c4b50de5027e1a8809e831b14340c642d1806e024a0f4c2e103d10ad62ba83dc8557101441a42a59f962d3425b829f885e057214ec57105f6198c264864280c7018c33b429b885a057213eca27002d09e613c827d16a2179c5ac427d8bca178c5a9427996762ce42f08b3084ef2fbc0d08521075909a6013826884eb0ed41d88110837b0e6c01681bc84d70ac4135426f83ea073c1b2872484d7191c5d84269844a2e12133c02d0d61098e01e8a8884c312dc1c9425986b2406212bcd6d1afe0bec6c642378a2603541ed902083d309b40f48216831f063c3ad421b8a0e131a0ffc02f094d072e1698376835f0b7c14f41a98aea2baa0c7c0d714c5060e23c81a882fb00bc5394171818613b209bc4bd1621046e1a6811a824f177413440d5896e06da024c049192103161cc842a816702fc07d407d88b6007454b4071828a01f410781d680bf0014128809280b308945df40578a26030c57d404386ba0d5c07c403d818a010c22c8043007a019c038855502ba017c0be81c50305010e0388555008606940ae40438166114c5f6403d80e206d4059803d00e2071400385550086016422a815d0de6146c02f812702fa0ea434a835100ae09c409b825480b3010c0388555034a06da021c03d00e2001c2aa8043026e03540d2805881ab001c01e80430126094c09b848f00e218cc22e85ad02ba13ec288805f02e20c140a2811900420352021c071038a1554021815d00be06940be818386a20f52021c0b300862a942aa800707d2063c2dc85bd0d1602a40c1418f8aaa001c1f4845d030701840c14185853618120c1c1c31b7237146e482f71aad01ae2aa85bd08ba01aa0bec5190a3617020b4c2251b91050622c85bc816701c42aa80b3028205f40b4827b036a16f20bec141018a02cc01e80710aaa060c2e085190309050606280b3007a09b40a081690306049c0c24169807a05a40384141816609b401e8071028205a628d868b031d050603880b304da06bc81a81cb0232031401e85550c66060c0c28141037205f427d851902d20694033867d0b2e03520d7c0c50166010c1c18171035d06a60d487e90bc2258a0d7c0070aaa05740d785d5070a09b413c83230b79072e0108bb4830b001c2aa815d039206140bec1c502f907262128713026d05f61a889f8824f01c42aa851902e205f4093418380be00f4038815d03060de41c2818f838a001c2aa818e835f07140e18267043102ce0e181350165063e0da84b100b205740468459128103560c788e1135a07fc36d40b3808600f403881c50aaa18cc0da80b30a7613ec288851b02d2017c0b881a50b8219f41a882710b8e165c0a2830504aa0a94164811900ce063c06a8952831f07240d7818f0e2e1c643c9881b0d0a26f438d89d88393239447684e90e360f342678790835f06ac1b4834d068a26f44f589d9130210fc3f282e30956226a06ac8e1124626b448381ab06360d342f740b380e212c40da8043007a0714003855502ba016421e845301aa11642d185b90b7a1a2c27c8f8b0cfa0b045da80b305a223844918971134a268c4d5890703560d1418d858705ad02ce46b8919107225844ab895300da02ca0d4c5e70fd1069628c852c830b16ec22785c08307010c2ab85550cae19f42e685b90896168a093c03d00e200240038511024d05f61a885c082e305a4196805e824f2edc02f411b8a1e064202cc4b100b1017e03885570aaa14443a5404380e2155402181b50962116c0ae851b02d216642dc404791b625cc039893c808701c42588047066e1664021803d038a001c2aa805f026e)) (q (ReplayFast.packedGroup 6 0xe6c1cc80ed01a63dca076c0870896032c0208b4b08720eac11080ed04f211cc8108557208909e6043800908da3f9c02b40ed87360e6406484711eee38ac06084bd078612fc7428f7901da351a110c087089610e40ae41ef939e22540d0c0db11e5021e0928087075904961cd804106a5021e0438493092e06da043c087016f0ecc1d780ca810f0e740208087016e2fc44908fa30d2102de1a2804107360e6423580c10186114c25880cb07660f147ab8ec11a8e3dec7158e8502220bec082888f10fa18fc431811f117e21a2037c4810609010603780b7075a0102071c731135219ea063ce2f1c6a198c718404180de02dc7e4840302da010411084010732031c06480e3027619d42408125030e08e40ec827304760e0c0d2862d0341069613c8f2283430e64457899712a2264c2f18ec71b2a05647184125873224a4453891f1272049431e8ec8818f0f7c06380090c9d061e6708186818f0f842018401018d061e197823a8083100c20080b700de08841fd8fc900820c141ce80e388e211bc002855307d901060b683990c4a088c03d81d703b6120425e83c1186a0f0c58e80410cf6061a020c3990c4a0ccc14c80e30342010446588b7118a23042c385e11efd06861cc885d06c2214c2c38f7e81c704ec1cc82570682365205bc42d016d032624285db08dd031e1cc800b0386189411c881e816f112c150806f07b6100c20086b909020f0c10084bf078211c439d846f0182030c2ed8675086202dc0d080e3018e28b42db85ab0d1e07bc1bc837b06fa087c0c381a4818f05b41cc80c9018e22ec450830310c6036c74440e38732357c7188cf91b4a025c1b040c787320d6407180c7138e18dc4e043599b2e056476440c9873203244f68e331c62185c71640e381c6223a064c0c911390a8621382a08647076c03d8a36860722ec466860b118901be03780870732100c1fd80cb07660c0c11181d70c490c0e1fd830f09621ae428e82c301960ecc1a2813b07323aa479188ef123e263446f8b5b023e22ba161c4030076030c26840cb819612c435c851b010e1b6213cc8ef1d5106961cc81d90472189413c83591ef9032e25880e707920e641cd839d061e3d5c1a28f7b010e032c7bc838f0bb61a0c53580c1018619ec7428ec106f20e0c19682b305f60b0c4b7406f836a12c4043806f06061ae41fd857d034a09ec31a430380de15f41f2845f0605039e248865081a309cc3fe406f8962039c03781f107360e64244836301a2351c7428377073e10247ab815d06d20c8a1bbc37706c7039c0378345010e1214068839b07320d8c74240e787360e64073406f87360e64258806f01cf1264798406f877e19440378087093a0eec348839e80df01bc01883b5015e12c4073849d0a322802073c49701ce0ea2037c0e500dd0d861b08848816b3a346a581051c7501be037808707aa02d41e283930bb62fb4029869101822fc2065c39b0732021c7ba83451ef619843318f770bb629aa05ac3d507360e640378d911ba6021c7ba83451ef6351c05a8097019621743318f770bb6181c30085690ed9032e4248345010e0e6c1cc8795104e38ac06580c71076208c1738fa687ab0e6c1cc806f1b22374c0438f75068a3dec2428f770cea198c1dd8d47016a025c42e43bb87360e640438f75068a3dec2428f770cc60e3e33a839b07323ddc7bc83c515da0e3a1c6c225052216321bbc08708f90d8e1cc839b1a8e3dd47bd8f770cc62d1c33a838d1c55039e0db8bec80df0e6c1cc836306ee01bc1da8ef901ce030424383a8871f0e3c7b943a9878a0e4a073c39907363de40f88e8507360e647158f5705660c22037c36306ee08240e1839b0732122425883b5077e00740da8dd31ef23c7c0ae87650a3a125c7608e8502ee01bc12080e686ef0e6c1cc80e51a8d0d8e1bb80e5001a0d14043839b07323dec7ba8f791ee612c41e4840917da0d8a1c9c39907363dcc7bc80871eea0d147bd836390520d8c7bb438f8c2e27a21bbc1f107360e641d98f7907320e6c1e08489077a057424b83771d090e36082889886ef0e6c1cc8f5706d30acc7158a810c6232a21b1c6630c2e19d44f4436190ae178442e406f82ee239c416806f11a90d6649789330aba23ea1a9c3991e610d162ee803d1fcd0c7601e831c82b71ae40ad870c8683261c4cb85e113250cde1cc839b1e610ca601e8bd0855b00f437a40bd8d4202f47d4837d19050a8e01e902c83f707d40564107807a11a2076c617020a2252043c08701cb12c4068c3af0ca1033e288851907c9012e01c804a810f021c200839f08be06d419440878962021c067843d080e0efc580839f07320e6c6a38103198a332423c845f090a2d1c82c90551eee38ac38880d701e20b2417682a31eae0764068828f1df21b9c374895f129a240446c896512aa1c8c3f182ad03f6140c30c84e916c2416c2f640cf810e0e641cd84b10912033c242815d0646125c1a08b46819f021c1cc839b096212240ae8323092e3d5c076815f0d820ba42d980e4810f0e641cd8e2b066e033c043840717d903264e480c9018e25ac58188cc819f0cdc25880cf02ba101c1cf40cf87360e6419b80cf0962117c0ae843d080e0efc6a38105020e0a8c1de839b07323ddc6628cc9096216047b986170c5227544d384e907ea1e343c487db0ed6140427f89ed136e) (ReplayFast.packedGroup 6 0x9f44eb406b81b200f403984e5008e155c0048b1f01e20574039806d008e00f46da8eab0826069482383b900d63e2c08a40d9807a01cc27280a9136201b406a8557001211d423b8eb5007a002400386410c7a26f44dd8b15009a102c13f8956815326c40368047025603c447240738aaa001c1f6804700e6134c054406d808e03640368073015101b606c80070aaa0fb403685150b8102a62ab8009163e0572039c0070aaa1c72036c555000e03641f683e9007a04ec4c28047038a070c27c852b123a01b42dc807308aa0b4a036c009000e00f409d85270fe2155c0e1851506be02a458f883f06fe0c44036816880e700f409d89890012001c2aa80d907da149c3f880d500e625b408080df05fd036601e813b130a011c004800702521fc406c84e5066e067c28a89891332044c039896d0202037c308873c8227036401e84e50a2a0fca06cc04713f6036428d8113096a05742aa81408227146c01e816481b3011c4fd84b5007a04ec4c589850012001c09487f10a1a26641f9834d1f1601cc4b680ab10361c6406c8112815700f409d898b0aae00243428fe30c6e18344ca8991015611d206cc0d7038a13e41a6803d0276063408f80d88253086c02380f18aae00241a980f108ed011e2aa80470252010c2e0421b807a145c2724043801207142aa80430b2904a601e8009106203ec58a80f881b71704039c1c50aaa13e47c583d90b71011e14a803d027600240038353008e21ec4c287f10536262c27283370a2a26244cc80db094a04a449f80731b5104a6094821b12d90a6e0048007007a04ec1a987f1130a0a6c49f80731b9e36d42648dc48537130c01e813b06a6071427c812912da0a6c06a81c5031d0a6e3b980d9a06a22b2023c353052a035401e80d904e2011c09481d1055e25cc46d812b1d5636d475a84130c8206944c088d102c904a60e28128808f09c40048557098611dc1a980d5007a15540e882af05360bec6da8047162a170214dc27101aa07441578353007a07146e782c5008d09c606a803d1c960bec73c40d986a60a5406c8da905360cdc4d888ed00da21341388073128d09c62aa82710a9602a2138cf8b038a13e406a803d0276070c13883d904aa2c3c50b4337807a172214dcda9052a00f42ab8009038a155423b83ad09ca069428a83f309f23e2c2dc83d90536104c738429b8012001c4d7840b137a220c252821a81b30d4c14a80d5007a07142aa80d909ca145428881d106820a6a094c129126903661a9803d0aae00240e2855508ee223447680d912f204a458a833686a7155c00485f317de11da1a0c129066f24d42e0433586de39da14dc531055e1cd452e42958aaa001c1f683e909a627d435c40d5852a0a6c0e280070aaa0cd419b834107d2035428b835306b227c4162836f1e590d66003829b0aaa0fa41f882710ac610042eb43538682155419a85c086830cdc14a851305b300242ab82d908e50cde14a855700120cda19ac2950aae002419a833788be014a19ac2950a2a0a6c2ab8009000e155423980d507d20b6622683aa81ab00242ab80d508e50a5614d85570012001c2aa829508ed0a6e01e855700120a6c16c832f098a3c8c2ab800908ea12bc4f9432f807a1a6a181c985137a18e44dd429b85363c9214fc39f096206da14dc303053600f42ab80090386014c2408485026a0cd414f84771c261fbc197895d12ae190431e83cd12d2259c4a9851b0cea101c1ff4335838604d401e800909ca145c288807902220cd446b895b10e6036c73643358fde0a7a181c29f06063c9414d85570012070c029868308ee384c09a832f0fde257432089690a360efc1d5432f853600f409d898b129e13241488eba860700f400484e50a222344571830305b30b647924303838604d401e813b034a05bc4a742d9853615cc0e28ea71e121d5c062429f83863b8214ec78301f50a6e01e8f2e8507147c516427982f2170213bc1c5066909d67948a7b1d5d08de02086b284430a3414e41ef84660ad20eac19702b906be01a86448343030c6838ba282ef15f41f2816d883e0a6a0acc45901d9049617d828281db15e457240d388420a7a063c39f02ae0e2425b83c8816b030424b819d00b5023e22e808e8083010404380b501a60e7c063857d008212141a2848103522b942e683c881cf00d410e40c7890a0d142be80410732031c7c08f5d1746120476380b71c620bec01a8d9502da0752063c57d00820e645d18481016e19d401a816d034a04ec4cb88af018e0d643318ec502b2364a069c0b5008215f41e183bf060a0a6c1f240cb860a05741f580cf000a11da05bc57d07d20fac20f8304816b0cdc043c3af0762039c4dc815c80f301e408040418082049422983b30196030c229839d0762135c238404180820cdc05b83b301a609d402083ad010e034c1cd80b51b5a03b41d881b681db0e6c02080871bb6375429c85210a2603243148dd90c2e07ba05ac3b5075a010404380d307360e740d9873b08e209dc0648aed02ee02d40768e8f1d16393c6848deb1cfa3a4411082d9051e0bec7338965132606bc27140ed873608dc0d0861701d906860d089ce846f35240828e3682ef0e6c44a8869044205dc76788430c2e3b32110ce8f1d16185c74640ed9a9a041471e40d3a08e030424c839d046e11c2043c08707820882043c0870082)))) (q (q (q (ReplayFast.packedGroup 6 0x3540ae8047011f003c00480070a2a0d540aa404786fa0dec1bc800f001207140038047069e055428880b30589011e01e867b009a003c0048007008e14440aa809f074501b6047806c808f19b404780a9008d035601e83790cf2120c01e83790cf20dec044855703860612055c03d06f219e41bd8089001e155c0e1819b02ba12dc0c240a3807a0de433c8089001e028c0cd809502b9028e01e83790cf219ec1bd8089009a003c0048007012a05740518c4f01560554288851502020d5c1d140ab86f600f41bc867b06fa013404f83550745028e01e83790cf2155c3b440958aae12ec3b44089811217e425e89fe811f013400780070aaa2ac2045c04d001e001c0cc808c8113003c01e8009000e19e419c832d0296054c28b87448103060c0408958810b0df41c283068103060c3f485e31385013622689f5009a057203fc0a91ced01561578e76808f0dbc1a3401f807a1a3a00ec99b14461a1a00cc03d06f60e0c183400f83a20354007801d04e20abc02a804700321044120803d15de022a00ec055008e0064044841104820744007803d001206d408080fb054e12fc57783810349006604281d1003a07d40f98081078a006200ec07f00aa011c00381c3011e00740c481e9033a2aca00ec08f00aa09b400f807f010a09040e8800f008e019c06a866d04e20abc0f088770e521eb405182c900420b9c4be894b09560a2c04a8019021a085400e86fb010220f435e84490abd02560e880d5001e023c02a826d003e01fc3368271055e09040f0872f0d96011c006884f002a025427740a3811e015413681c50386286480e401f85da007a047c07f03a2003c023806701aa002448480a3119e0cfc04782a7055e0ac40b382710e32040440d851b1fca245a047c007008e01fc051808d012a023c29c808500aa09040e8800f007a002448180ab04e20b740d2874f143e122400c801b01f502ae0e280d70589028e0e8800f008e03540ce82710b1e0abc481408f920e001c2aa83e9121201fc29c80550482074400780d5007a028c17d8f45079a00bc04740a380aa09040e8800f007a3aac1e683d1011f21e448781a5066e152203fc08500fe02040e881f501aa015412090570e523edc0e7800f007a0c5c020807f010202140e881f500aa09044f7803d1d6a001c2aa85731d560fa44fa81b68033003c06a803d003101fe03f8055008e094c01e85550ace1a3c2dc407f80fe00843d380aa80ff015402382530496003c01e80070aaa070c0a280d900fe08bc051815d0ba2114c2d4813f047209d404782da8147002405186c281b3011c003808d08b602ae4fa815c811f074400780d5007a02140fa81f3010215ac25e815d078e0062040c00f01aa00f475682fb1e9101562aa8055010216f2042c00f01aa00f40e1806a8103011c01e855700120134042832f098a11d4257879680d7296c74a4055800e011c02a8093007a155413c4055808e0154040815d086212c401e806a811710dc0d240858862011a040c047000e020421c80928103155463c4055800e113c047401993ae3442007c047007a04ec2ab80090aaa003c0bc80190b8210c402a896d0302131202ac03d0276003c0bc89990aaa00642e0804708620cbc4c58501127e020441f825b036231e43ee815d093e0d2c2dd869301aa07140e181d105620aa40ef8fe3120a205c40e856504f640445ab89910c3e18742ad828904320b9c4a74019801e155c004835d0032035c0dd81a2803300f409d800f008e02244c2807f107e110c0338009000e00641ba80a3068621ec0108905132209941264019807a04ec0078047011201fc004800712da0064350864d007a003c0bc80470112155419e4019807a04ec00781791332011c003851d0a2e06744c48caf0c220d1a007c03d0276155c004800f133200640b2851b15a1006601e813b001e266400480070fe2011c06a893f0126022c2198431087216ac0bf832f145a1a3c4c7849f131625b41bd837d04ba140c167803d027625b449f8349008e019c06a8009000e070c0c887150e2e1be43a382450552077c4828019203e1b3c43d400f8012001c01e813b008e071433f8085015625b4162800f012610cc21c815d036a262407d84c10e71003e0048007007a04ec3f8804700ce071404280ab12da0b1406b811b0e2a1be438c834d0d2606ac0e1835713e2092c16089fd01e60e0c01082df120a21ec4c8894f0956042c0e5813d001e2474456883f00aa08d2055c009000e00f409d87f1069a143c33f804700ce03542aa82b30c22183408d898913221c642598021103607240ae8511015502160048007007a04ec3f8834d0a1e011c03380d5038a3f8c40d87190236035c16282cf12d901ce00481c5175e0b12036c0851e85011e039806d008e10b416c8046815314c439a888a80e706d4023406d808e06d401e804700d7155c00484c4809b155c0048ca4808f035401e81c300da01cc06c804714b60bec054821b11ca0474459903712ae0a2c70f404781b201ac023803d1d6a070c74a80d50276155c004892101be255c02687090606125c56840df851637ca06cc06d007a03640d2807301aa037c6da84131d55037e01e82fb1e8a104c6e740d991a201ae020807300da011c08180d5007a070c06c806b14b60bec0e88f451b9e1a0420988ef097e05741db83b90af6) (ReplayFast.packedGroup 6 0x13742bf800504560fb400481b508dd03c67e880f083d307cc80241e18076077e05f800a83ab0a843d441d1851e381a0e7c0270056355205dc54315ee02ea0e5cb1b141107261588162801317741fd840109ba07240028008839313743418c9f07fe071628d8c108387009c0158d568097100c02582a48383100c5a681b30b0506fe0958dc28377030404d41ab81820832051c4c3019101fe2068b408037006c03f8eab1d2a022c0d54085891a040200dc07f1d56006c04280a2833b0a3400f40a39d4e3acc74a8e4b1be60a2c2d840858bba028c0ce8ea7010a06ec74a419d8182121a00dcea91d5601fc74a8107003602140ce41bb83623ac20dbc28d021b04342a341ab9d4e06ac6f941b181ca1c9c06d8faf0a9906ae145803c834700b411b419f84ce151a0cec0e50e4e036c7d78eb10a9a3a9a0cdc5370bf50666145811c8323008c11b418d8f6202b20c4c08f0f890616112811c808301041794007800e419a0c1c04104dd0606020853282ff0104134417380821b72099c041026501de020807682cf01041494165808212a20b1c0410fe905860208a1082bf01043be4155808229120a6c00720f1052e02081c0829301048034141800e2dfa09ec0410d5d04e6020872a825701040df41298082284a08ec0411709046e020861a822b01041b6411380822e1a088c0070ec9043e0039044821b01041b2410b80823fe2080c041170503f60038c3c81d7001c07540f380821a92078c0410d4503be02086ac81cb01043e140db80821efa06cc0410f7102ce0208550815b01043dd40038082000a055c0411025029e0038c86813f01043e7409b800e3e8a005c007001502660208ac8811b01047e0407f9d3e0104755834500fe3b5c74d85731d7a023404f8ed2811b3aac0468ebd1dae01040f98573013502361e28d1880ff3a541a2808d00fe3aac04c80410f761f0c7ca87270ea6029c15881e503ea37e45ce8ed0814f3ae475d87211be901fe00383451d2a02342ed801b01661564060856d014e01fc0418eb9103220241458af2811b02b475580ab01b215cc04640d9878a346a055c00d015502b600380410bb61bf42ac83c50ada02b46898cf105621bda056c00701020ac415b87e1001502ae02080d90ae602ac6898d1719e20ac450940ab808215cc0f980ad05e6020439382b1015502b60f98dfb015a3aea06ccebf1a3637fc1588161088d03560038fd481672b8c2e486828157414c6fa40a980821f9a00dc0e50035028e0038ff4813f07d404dc7c30e4e073c6fe40998ae63b5475f81f5015a37fa04ac0291585023e02086b0811b01043e187531d4e0ac47588ea7173a37ca045c5731d6902162b88eae810707d4026408183e6013203fc2b71c9501ce07a8c3103b501b62ba8c3e80b7010415887f50d620a1c397874303b101360208228808b001c2ac40438a2e016a01ec0410b21007e0208396803b0414177401b81922fb41d88525075900660038a58801f01042b887be801317742078485090215fc1e98c10800f001c22c80070a76013401e855505f9001e0078009003a011400c801f000e040408781d4800f006c00e804302c6135429c8435000d010e022801f003a057c1b7804300da0572021c4bf0039008615882af1d1d001e007803d0012001c04785152091007e0268555003e006c06d401f803a0b8c00c800f00120714003835b057e043c077815d0a2a05540a6802106190066022801d001e002400c84bb02ba01cc5a34019803a01fc08a8557003e007403f82f10c020714162804506f60064174804301020dbc7a8407f808a002400e800f097e0574039c19700f10116004800f003a12d40ae851d000e14440aa804d0aaa146c01e853f0b81006e00e804d001e00f40048007003612d40ae851d0a220b4429f8154803700740078009097e05740cc808b003601e40884043801e00f4004800702f21a3c28a8154804300f4042401d8042007425e815d0daa158c021804d001e00f4003855503320234168853f0a2a020a021c01d00421b542b1804d007a07142aa8043060e13e42de4043804201341aa835107e50086004800f000e010c0aa801d004201140ae8523013201341f84045897a0072021c01d0ebe01342aa85b90d8a00760e2801d058a003c03f8193009a00f4021401d80fe0134007803d003a064c021c17900860fca00ec04500fe01cc28b815d001e04e40a4801f007a05e404a83910136007204ac5570c060dbc25b80fc808b01fc0398517003e070c09a8367008901ce03f8557001201cc28e847680e705742ab800900e611da03fc00f007a0024003807f029a055429f832b060e0d5402683f280ff0ae403f401d8aae070c3008135007a074400e897d12fe25b44c0894b0bc618e4722408986f205ca03fc00f016607141628adb04c202a400780b3066901ce2ab8009095e11d2023caa11e75007e0238073003e148c28a809e80e70224039807f0a3a0a7a044cadb00ff01fc0448073012a0dbc03683aa80ff01cc0238089001e07143de807f058a065c1d540958a3a0ffa03fc03d0aae0e0c16f86050cf101ce02380890156057401e80070012003c051814b067219e4258800900e604041b7809500fd02ae023809f01121444039836f00d9028e01e877e813f003c01e8009000e05340aa8339060d011e04480a30156)) (q (ReplayFast.packedGroup 6 0x3d4a0d1c1b11b9506860168fef046d06660e18db4830b1d6401581698e4a1d442a68f4106520a52086c1c305a5012601d821c806b01246e0810d04ee00f40b4810d009200d40618ae3090a1a0c2448fb9098609fc45e4169821a012401a811904b104c6797856f1e510436098810d009200f4137819a82bf17340ae4131821a00d410c803c821b00d4024813102d204340af827482d3012401a81311e5e3cac7928f290cc600ec26f81730afa15bc1f58e131afe0fbc1c6415f804a3c940b98d7e826306b4792410d80760432024c049006a0476061848680c73d542b78f4c80930124031811b9b9637140d88573041a373a024c03d023600d40af828d005a04641d0819b04ce04740c081630ae61d44024825f059a0dcc5bb8489062a0cec672813082bf00f408d8063068a099c16f85fa8237018c01e815f023600946c181110069057e0318f40826332d425c411b95861f5a031c035007606b40b9810d026a08e408d854f02d2018c59d8dcb1b92198c6e7411b806a00ec0d6810d023605cc0988d87004a06da098c28d02e606b40308d8d0ade06c208dc1730f8e36247a58061804a061201ac061006a3a9a08ac0251add00d60308dc100c200d401e80ef9e4a1d243c281a1068a3cba01ac22500c23cac01e8759022a00d41a28d7f1c2603bc08d8f2908f204c208ac3451e5e04340b08f28821b282407685cf0b9616bc39b40ef8e4a1f7c714856f0bf501860868db5021a01846e2868101de3ebc0db8dcb065236841608dce80c3043403082ad1b9e02ec13b83e6817703943a982c11b4101860868dcb051a04546e782fb02be08a401181c30446100c030845b017504562bf80cb1b9205fc0e08d56821b068c01e8199003604543c2802b065206d40d0810d1c3d06d67a282a91c2d068e01e81990346006a0ccc227036a04fc1888df305a61c040cc41b5836a089e01e81a3044b176c0dec57d008906d6758857d036e070416941a38eb21d4439287c70a6906862098226807b00f419c417b89be05ea01ec087007a3c8a0c5c57d038100f6043803d1b8501f62438f3680cb01f4032403d837a021c01e8a9d03463cc20bdc5db065a2bd209fc4851f9500f609f8087037a38540bd8f3b05162a8401e41738806137c0d081b5048d04fe0438d81010e05cc2be82250802172c09f85bb047e0f040c54225804a08920b9c08702e634c40438d81037a0a8401d86fd034a3cdc3998f3505db10041df870b05470c140bb42a19b02009410e82258c4a066470a41739b020094799822502e63cd414683111e6d03c601280f0844b009411282ec83ab27cc25040f1812e03c20dec1bd1e4606f46e080a103aa0ecc79341d586523cac79283b51a5e3b84016875502e506f619c81d5010e370c0de857f001206ce0028b4d080606cc1f541d5867207540438dc3037b38540de8f3083ab07546e180191b02009452081b71e6d07561b881d5054236d41848da0854307541b8857f05460a8417b81b71c350a86150802302190a862bf82a1070d0c260e1810c84b33c9404cc3191d4d01061a28041010e3c8c1a183cb04b2030c00d8041005e026212cc041010e096479142838aea16ec14185bc84b301041a1809b04b202661e583470dfd01065a781f10da20a9c02083430796043c00d809904ee0c2454682348133108c1848317013101061a183cb0da20a9c087801b14b60a143a980411dd90d0e0a186d1169e0a9c0f883431dc9050e0a18aa685ff0bfc70b42eb8aee176417586730ec20d9a12cc0291afd050e12886d1025e10c42be8bfd028631e412c434784de3c921a1ce1706123c921a0c0271b190cfe5a18a80867b0a643034039807214ec2178fb08673021c7714307860e2a1219bc48517da2eb41634335872a03e2172c0c10281073e0e782e51ad501e629c85190a4201e2197c02515850cb61eb84768267115c2929068814704cc051865886571aec6b94203805235ca065c4010af2177410180cb0a76056a051c48901450c6e3bd82c68633030c26f8682862310045f6410989020422186c56f1dcd0c1e7d4906886070c441f4407582ea01d217fc0291ab90bf62b98d3a85e700a4674410d85160432178c28b18c5017600280af0466158481b805c85df15c479442ed811e1c945b542e9805235ea173c2251db10b8e014831884eb09d4792427184e23cf2144c2891dc90b7e16a8f4085bb042c07242db804e08da16cc56f02710b4e0128d6c85a300946bd42cf934238e2164c009193d059e01582fb02cd0b0e01582fb02790b06145812485530a2c01582fb03110a963eb8f40853f0ac40268c43003d0a760ec8b5d03b50a6e0e48c431c41044e08981f103b20a1c0a5404f83b2013c0ed4295884608da149c5731ea90a262b98eec84ff15c42b98f6c84fb00a40168d5684f70fbc0ff4279897e0a7213ac26f046d09c62b98f4884df15cc797426d8ae63c5a134c5db01a9056e240815a81971204065426581820c6a076c40101d9014e060805284c3137c161425d805e2a620d0c4df034105f62b9817c80230414008425b815e1aa2126c02f0dfd092e061801a848b030473d42358f8e007a117c0291ac508ae01b800a84530a34387421b804a360a106c5dd041908661b9848919c90856792802d06323ca2106c0d50ccd014e2ee83bf00a612040d540098bba) (ReplayFast.packedGroup 6 0x26e029806501363c8a032c0a5046601b4206857700c9026e08a8168801f014c0ee807f001e3fbc70981390376379a007c345001e024602981bb003b014c036842301a1003e029806d1e523c8c797800f0de206ec73680911a5e00747964091821e3a9c13d8b8080ff08cc03f809080bb017404d40c58716338414e405380b6004402983c51e4d014e062805b00220ed47918f251afe00a479580531cda0c843f581131e59031602d8f251afe00a4008826f076a031479141138c2e300a07fc4bf022d03a62e9820f0479021615b8084812301b40e0809080fb094c21c868d0b7d019e1318bed090a0c841e186bf0635016e00883b50022019c03e80e900120bb43b3810d004e016c03140ef873e0f0c35c40e980fa019c07480c500560b9410080270272392a074c07d0012019c6c08ea9034a009c09e8e6f05ca06fa03ec067002206cc08980e900ce06cc08980c51c2a39bc060807d02520ac479c40678072019c008810f0362044c074c05b1cee014c0c5406780ce0784068c0e502721adc3a98bdd1ced026601d848a80cf039408781b1000500e601d8038809f00ec0bd4011802234bc0088ce9009e008c17980271a66344401cc48b0632030c01c404f811e1cbc14d8d38807f089402740098012121c01f404f97da114c06a840e809309641e44011810e0d14008403f8bba032c0048049024d00e601d84df0332061c581832302a5004601c80111e5e384c6bf803f02b204c47948161046e03bc36581550046370475380eb1cda13cc0c384df0186034201fc34704b9004601c80990046019c245801101d200fc55b80230916013c012810d02520ac46c5404f87ce04a41588dcc807f2aec6c440118072077406b82af0502061c0ec804f03e21c1466c81e506f20e0c397872d057e1b2c7d78011173a387c16c8e188023386c6c48105002200fc51a40e9828203a46ae8027033d03a6172815d01fe04a2070c431106a04bc099830680cf026401c81b101d206cc03380eb0296070c17f82af173a04143a690031f2a2a040708f8f03ca14241a481f704862bfa0e1c22f1ce1052e73a8f371b12052c7a0414190b2050204cc08f0e5e00e404c815905363d54047872f053605847a6419f847e379a0acc4010e16069c0ac83c88133016c0cf403984d200e404c82ad1afe3ca41718f24813300e41348d7f04c2070c013809884c335fc098825d8d763c920e1c131046d00e61348039090e2fb400483a4807309a412e85db090e2fb4003831901820f7c12f80c9097a1ae428e80390056016c0e1425f81c61b5a12ec2690bb612142438bed0186030407181b30c0e044c04782871cf2392c3a8812484b314e425884e5019105ee2bc817a849b06cc08781b0847f03ac6f94101855e040211cc0a11c2908a670f85731c2d0756183845720d102566b180951ce1052e01480950296075409e4227810e3a2210ec1b1046d086e7a3856f1e91086669d856f1a6d08567a9856f1e95083614f8f42840304e46b141ef8fa20abc31d41d58e5e29ba0e8c50b0259073e5418da88123103411980a500f62fd4048821e838b3cd42b88f308387044c73b41c1881a07ba0dbc5bb0b82115421d41b5847e147c20b418d831a157a0b4c1691b8106ce074825d1d5506c613e821b1b8906b61d783b103a906660ed80d183b2013c0688152805700ac0cc41a99fde0b3a099c5410265068e1748f0c823700d4266404b809606ca015c02b05a50106020803480d701ac6dc408d885a0804096406b8672046c18e811b0afa001c01a8ed91dd6046c77081a300d605cc56581b080d7056c035808c83473b8408d857d006a039c18884011746073c5618751034606c476c41a383463a6a0d3c4010351068e78381a31e09046e01a8ee1035a046c0d38ed8835b3b6477281ad04c600b477581b19dd2380414781c8835b0a240d3cee5034e3bac7748e0105622e7429b8750834f12142a241a383a204920d0c0871cb5067e11b818b85263d0a0c2c57d195e0fa418983fb060105c670c856f1c3d057673c856f1ce500f617e8d32806b00d401e8db8811312341f18ccc807b00d41a280890512057401e411b82363b920aec19b1dc902262be81c10afa022406081850076137c3e68ba31fd610b40b88cbf02b9061601a81cf068a05dc0ad8236811305dc044818482ef100406a870b073e11940bb40898afa030c01d84df0f9a2e8c2168261064a02240d34185868a00f401a81cf158617ec0adc30d1dd9046e2b88ee6821b361c2b78d8c806b00d40868dc08093137416481c502b500d6086803d006a046c0248345068e05a60cd8f248237043410a814d006903be11b80251afd00d6086803d006a03bc00d411585de3c9201ac03505da043401e818b068a04c405982370eb20452086c10d007a05a41e5811b157a09f41a284150dfd046e0b483cb021a00f400d811b065209dc1fb824c823704340b483cb023505a601a810d02d208946e24169830a0efc0b4811a830b068c1a283e6821b00f4086818504ee0d140168ac30e4a1d442a682d5033506160cf828b0341043601e8035021a0efc13b8169030a2af410d8ac30549061600d8759054905a638584010545043601e810d030a006c55e821b158605a2086c18b021a0536061814c821b089408683451586000c39287510a6a1534072873f0ade))) (q (q (ReplayFast.packedGroup 6 0xc60088ba704620daa012c01308f6000400980c108020be405b849304f1004612485f5028a0aec00840158196004a008c5f5040a07b2000c015002200ec01e80330082017400081f103fa07cc78780130ada172c2b5808d097a0c0a000c001044600540088031006601040098037004a36f201bc001044600540e68725002200c40198041002600dc07382d1011d00de0008223002a00440098025804a0a9c01d80bf14121b0c0b6403180720042012c1e9007900560088033007201aa008c033017e0044115806a802300441a2803d03e600041118bbf0e3e3e540f186c70e4a023c0118025002a1052012c011007a07cc0008223177e1c7c7ca81e304823e6480282a7068a064c2c98031153900560348014802300cc020809a800300cc00080eb00d500061a28001006e00cc01e8041003208a405c818a800300dc0198039008201ac023803d014200ec009856d0802039c15a85a30b8600046e18dc700221f240fc4001800208e46c08f33004a060a000c0131412104401e8001004a00446c28a071ab9011e050803b00263c2c6de8a0901ce10441688000806f00cc01b803900d60104784803d03e6004c6e0804701ce35fa023c025002615b420085a3056a170c0018f268073004c01e800d0556038201bc345068d00ce0ef8009007600dc70580190066004c01e800d1e1200e4143828f03b20a740ed8273077a06e41758f128073002401d803700320994004803b006e3c2401e802303120bd40b182a7003200cc00980bf001a03fc07c8147032a3f5c07a80c5043e075a01bc037007600cc00980bf007a00342b68621008e0af404e80af040a01140ed85a706660cc419385a10b9a018c0d680ff175203ec0bc8197036d000e001803880c703dc15c814e808f18840198013017e15b402380f9032e065407a820503b60ccc2d085cd0c99011e019803d001a03fa019c033040e2f7a019c1df017e00cc185807b044600dc01d8023001236f47868d7b007a025c07980ab0d8e0f3c03b8175066900661368f0c8027004c1a2801900c600f2009c0130122050c03e803480270244009831d012202840234013807a022c10d80130032018e004815b02e2018c05c813080333c5c2b78f108027004c0ae856d000e085403185a50261004e048814307ce00f40608019021a009404b82cb0cb203c436386d3091207c400981eb0206090403a80fa81170c740484061849e30ec2da403d868a022c0048061007a0a24114818b078a09c40fd834680c3021c04580610ade029c69b831102b1029e2b780090ada0bb400380a71c323b9c7a58d87052205343b38027030207d41e28f4680c3022c004856d1dda34ec17680071c3e085414880a7021a3d3c0bf80611d6a043c1f340a788fe100c2c183c30609022e04580a7028600d40ab8345017a0862068c143006902f60bb80a6816302840ac40a781160244053803d17520102057c30b057a03d2053c157008102962ee810908e5022e693808b01373c34049c26d0ae2177406a8f1081170bb4788856f063a3c5a03fcba101ea075c0ed8299040901f60de831f0416317401681d9196e03a411d402d841607645d3812d18de17c4285401d805a0f2c00e802d033601c41e58009046e00bc00d80c3021e029c2438da9055e08d2038c34500123bb401680db1f5e01ac1e58e0100e23ba41478125021e006a038c0ad1f32036c00483cb090a176c16384c30ffe0bec00d80c301fa0caa016c345005901be0da868f082d00b62b9806f005a00bc6e7810f011501be03780710ae60024783828b030602a47c383c51aa501c62b98e4680df15cc0048eed03920f2c145822880cf0024700405d885a00ec26d8cae80b70d1479d40398f96157a00ec24d046d00463bc81ca801f01bc06080c3000a04bc218883508ce134c1fd80388013007418f8009003a0c44007400980120f140084009801e0074008809b0bb62fb4242800901c62dbc3004031886e024a00ec08700b600c40ee801c80630174018809104190176792803180620ca400740318062017454e80b304ce370a018c05b0062003c0ee801d077a084c2ed8bed090a1f040718601067a158c03e80708063003c02d803100910176033805b078a01fa018c0af0062026c2ed810f014a01745f6848501c60cf4589869c80cf016c058800f0426176c0ee801d090e2fb424283bd0f82108c06180e3067a019a058c05b001e01262438bed0186102402440a58376096a033c60100e204dc03e806680ff077400e800f0bb62fb4242811101c6181c12c8601052e18ba033c6810006029202dc06700b63c92033c05b00fe003c6bf802900ce3d6c2438bed04c6030c1f78f61094e3ada033cd7f0052000c0588011001e176403340b1868e02963c2877b001e176c19b409b8422309a03fc581001e0e945f6403981de02f2007c00f00720c7c02d4039801e0c7c007800900fe003c6bf803905da3a9c09882da80ff003c18f801080df3f2c24081730806034c123806f016206ba029c7571d4d007603f8064801f014c00e800f00ca02461a28422801f003c7928345012100760078f251e82385c09482b11e85003e0438053001e019400e81a91c2a066c6d0401d801e014c032801d038a370c01682dc803b0d14007809b00a6019421180db033600747d78dcf1b96029c14781251b69) (ReplayFast.packedGroup 6 0x21c00b8bed003a001c00484b1007e3c22003c01d044a3c9400e8bed07de0894003811d00361d5c253401d97da0fbc1128017000e176c2428087003a0f1424380c1018612c4014801b006200e4244808700421d347cc8f95074e3a147b987411df1008617d8021050900a61f78009007e3c340188e9e803b2fb41f78225002e122400385db090a021c00e8009090e030406184b1007e3c3401880291d4500765f683ef044a005c00386330bb61214043801d0222121c204830f009204ec00d80c10f820f0417d851b0a3a011c16280311e1a00845b88ae716ea047c31b8a9f0a7a2dca018c4c900a900760038bed07de089400b84890bb61214020801d0062068c17f81c3055e00d477287b71a6500d610187a505e500c601880451e1a39c470b81011a6500c626184750186006c26482fb1e1a04f4738401d97da089400b80070c66030424b84930d06149427281d50061005e24280c9073e0164242839f0192001c3198ae300ae030c060808709ca096428b801d002e3c3401f8034802f3aac3198f25002e0174738401d95c6030c0038633090a176c1cf80c904b20fbc2618087003a015400d8009007e3a7a02ac17d00aa1e0200ecae30186001c3198485073e09641f78087003a016c00d803f1d41016e003848504f60e7a01ac05f0069007600481ff0035001e243801d010e2fb40038047808200fe229838902ae0f22003c0c3000e0d1412c4007803a0d142ed84850622001c5f683df08de0104071838914d5007600e83451e2d00a67508e49031e37c419f8d0e803b0ca4043805b007e011c014801d1f0a353c71f83c51f0607ec7b340298bb6121409f800700521dec16383df17d9007600e8f2e808f00fc0048d2500d63824243810f17da3bdc060800f1d3a0fbc7318efd055e00bc023841114b6079c05182411f5a35e201fc009090a01a40358e09007e06ec7e581111cc63bf474e802f010a3c1a034c00903e608940348111090e2fb400d80c107de01cc24480c9098601d4017804480eb38fc7c280b91ecd01ce5918659005e00847b34069805200ea02cc3df000d00fe2ed803e80530024393875300d23cbc0398eed0d6e1c9c0f98e211b3e01640858f8900520c447c24073801234046a982f11a4901a6004848701860f1419083411bfe3a7475f8a431da9015617d805480030004041406780020202032c0010bf5018e000816480bb00040a4405580021ffa027c001025501360008128808f00047fd401f8002007a022c0010d55010e000809e802b0cbc00a403d8002067201dc00101c900de000804c80670004091403180020872016c065036100ae0438dc3000200c401a802d041607c42ba80330056377a019c00104ee372c01681f102ca00d4016820b1b8d00ae3838411162e00aa018c035005a081c12780f503b600d40168207049e03d4102820b03e20d140ab857506660a642d085c300ca02c40d880f30f62157c6e3402d8c4200d2015c0010319009600080ac8047000406c40198002064200ac0010165004e00a8dcb1b82000408c801300d60d1405d8dce802b0d146e780011b820bec04f8da0802700246de85db068a021c24380050712004c5f68453079212f412c848b04bd004e00481571b79004615986ee801b000437f4003846e0006000800d0796004c043810715390006001804100022ea400940018006000400683cb002609dc16a818b068e01042d2802d04e1000600680011525000e0068003012500360438011001a3aac01b8a9d068e005400b80890315005e17d8f44801b0c7400680110002050c00b8e6f1e463aa479d8dc302ce3ce200bc00d0022050c00980d10cca00f400b8d6d1b6a025c16586c71f9a188200bc00d0022050c06880130cca006401e862103e2005c6bf80f11b81005e000801704ae358c0448d8a802f000401e8ac301e61d44363865901e2005c6e78da905f603741424019828600aa00ac0011ce1004600a8013020e004c0068001153a0d1c13b8041031600b416f82710b4a39c2006c011001a005604c8012801b003400880a100063c247858e9f15861d4400a8003000239942f48ccd1e2900360018f0d0006008c00980191d3e0094168800d1b790096009856d080a2e8a00cc0030026009c55482ab1af50046786800380060d1411480110006004c23d8da08023000c0008de700220d1401e80030026387c70982c30f3237cc3e38803009d004603380038012000c008834505110046035847b002500362188a088007000c01e81f300021ed405c80548007021c791803d03e60d140008003001a15cc74181511ee100360008e7d02a23d92001c013010e00f41a2800d0ada001c0ac4001802600642038001018206ac24980a480030094114803d000600240098019081a009400081b3051202a41458346800700ec02080130032103401280010ada0e242fa80110c4201fc1c181f100e6170c0d9800304e100661cf8037006600940188041003100c601b8033004a004c01880188077009400c403980823c3201bc107002500ce01e8009002600942b680450bba176c2408ae5006607cc16f834704d6062a019c013007a003403580b502bd0096009803d001a005438580a1006e0f240d3801500260094200839f006e001401e800d0ada0d9c03c80cf006500de0098459062203b2019c04307c9)) (q (ReplayFast.packedGroup 5 0x415780c301be007a002c0050026005c00d8021000e003400080330082055c69c400d80820044143800c802300040ec81f1004900360008105001a00ec375875302420332003c021000a004c00d8017000e01040ec828701863acc2d88000800f01041c48001018608240118d151da604142468011051e001c7684023808208240f880010186008c012c0251951008e68c85a5000e345a010c0c31be6005c002801300420bec00080891c3900861a28e1e8037382c00b80050026008400d87f880431fe4003831d00623c4a00bc005002600040198f2c8027021c7858ee30712021c0108f33002e07c400981d6802f021c00380171e6d008604380071e6e0e2479981d903e2005e0318f38800b00140e38040800b0014705401585f60172009c1d303da01440f540058006001400381c700823c4c00080171e29000e00981c7002a010406180031e3a3a840bb801b9e1a00bc00640039e52001c00080d70006008c7db801b20a607bc01b401b868a001c0618087038e07cc0fa801b02b2344c0178d3e80370bb41e2801b005e3d8a00ac007010e071c000816f00823c647af82b705ae019c7ac83c51a79004e0e380411e12071c02080150026030c02980028027003c0278012802b16040e38007026a030c00080d700363a8475d831d05223afc33a82c51d7a198c15b8b64800b0a2c00082af003d00060608e6d0002030c0038087000a399473888591bce39bc725804d05c20a9c36880128003000473980050186002400d8e6d000e39c442c83451cb2088473c4001868a00a4020802700520104003801500d6000401083c503a2085c08d837d00dd00060028e7105c236f46d78db118020002014c015000a00b401c802b010e39bc0798f99180e39c200ac005002a00a41d0834500da00e43688251054e0a0c2e680c70b36076c143803d1f1a39b201ec0950ea100a60438e6e804f39940438007044e09140d08e87056200f200ac003000a39c4002802f04950016002848b002a15f40258d670006009c40240158afa012c05080050b0200fc0148041071201840a18621040e08147378b6f008635a400a8dca808715f4116816b06520a6407181850c1210b41b34029807200fc01480071cfd00a6003803f0052397a01fc043007200fc021804500463edc2be804b008e0ac401e804d1bc5011e6b08e5705ce2eca022ce6b001200a473040438afa012c0508143039e0034737403f814239ec032857d009635940aa87e08073002473240358516007a018c5e9008500a618e80c300761d4c7258865058239e2012c6c7004900861bd838b04aa01ba00ec0091dc1005e159803c800f) (q (ReplayFast.packedGroup 1 0x2c0028001003a000c7094001800a0024000806b001e00040028009010e3b8c0388ee48003001400082af006a00141a28001000e005470f4007800a) (ReplayFast.packedGroup 0 0x32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30986 : (runProg 6 (evenMask 217) (s30986,get4 s30986 0) p30986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 44] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h85 h89 h98 h100 h105 h110 h114 h115 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30986 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3872,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1014,Z4757,Z1014,Z1014⟩,⟨(R u98 Z1956 98),Z6080,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2993 u114 114),(R (R (R Z7203 u21 21) u74 74) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z335,Z4087,Z335,Z335⟩,⟨(R (R Z1278 u9 9) u57 57),Z5070,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u105 (R u98 Z2164 98) 105),(R (R Z6404 u21 21) u85 85),(R u105 (R u98 Z2164 98) 105),(R u105 (R u98 Z2164 98) 105)⟩,⟨(R Z3232 u55 55),(R (R Z7351 u89 89) u123 123),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z564 u67 67),Z4263,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1502,Z5267,Z1502,Z1502⟩,⟨(R u48 Z2404 48),(R Z6763 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3445,(R Z7555 u123 123),Z3445,Z3445⟩⟩,⟨⟨Z740,Z4510,Z740,Z740⟩,⟨(R u96 Z1647 96),Z5706,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2734,(R (R Z6973 u21 21) u85 85),Z2734,Z2734⟩,⟨Z3666,Z7795,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3974,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1041,Z4848,Z1041,Z1041⟩,⟨Z2007,Z6160,Z2007,Z2007⟩,⟨Z3078,(R (R Z7239 u74 74) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z366,Z4123,Z366,Z366⟩,⟨(R (R Z1357 u74 74) u89 89),Z5133,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z6473 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7412 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z626,Z4333,Z626,Z626⟩,⟨(R u32 Z1533 32),Z5389,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2436 112),Z6803,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3491,(R Z7621 u123 123),Z3491,Z3491⟩⟩,⟨⟨Z772,Z4605,Z772,Z772⟩,⟨Z1765,Z5813,Z1765,Z1765⟩,⟨(R Z2782 u114 114),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3733⟩⟩,⟨⟨⟨Z261,Z4014,Z261,Z261⟩,⟨Z1148,Z4924,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R (R Z6226 u74 74) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3121,(R Z7284 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4175,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5184,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u112 Z2287 112),(R Z6524 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3339,Z7453,Z3339,Z3339⟩⟩,⟨⟨Z654,Z4389,Z654,Z654⟩,⟨(R u32 Z1576 32),Z5455,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2481 112),(R Z6833 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3533,(R (R Z7664 u21 21) u85 85),Z3533,Z3533⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4655,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z5879,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3773⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4050,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1215 32),Z5001,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u105 Z2112 105),Z6330,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨Z3158,(R Z7318 u123 123),Z3158,Z3158⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4218,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5236,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2340 105),(R Z6684 u123 123),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3399,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z680,Z4454,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5586,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z6919,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3613,(R Z7704 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R Z958 u51 51),Z4714,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1906,(R Z6022 u123 123),Z1906,Z1906⟩,⟨Z2958,Z7166,Z2958,Z2958⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z4767,Z1018,Z1018⟩,⟨(R u98 Z1963 98),(R Z6094 u123 123),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2998 u114 114),(R Z7214 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z346,Z4095,Z346,Z346⟩,⟨Z1314,Z5083,Z1314,Z1314⟩,⟨Z2189,Z6446,Z2189,Z2189⟩,⟨(R u119 Z3251 119),(R Z7368 u123 123),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z588,Z4282,Z588,Z588⟩,⟨(R Z1515 u89 89),Z5287,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2408 48),Z6771,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3454,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z745,Z4530,Z745,Z745⟩,⟨(R u96 Z1651 96),Z5724,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2750,(R (R Z6979 u21 21) u85 85),Z2750,Z2750⟩,⟨Z3672,(R Z7848 u123 123),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3981,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1121,Z4875,Z1121,Z1121⟩,⟨(R u119 Z2015 119),(R Z6182 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z3099 u123 123),(R (R Z7247 u74 74) u89 89),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z377,Z4138,Z377,Z377⟩,⟨Z1362,Z5141,Z1362,Z1362⟩,⟨(R u48 Z2255 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3321,(R (R Z7425 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z633,Z4351,Z633,Z633⟩,⟨(R u96 Z1547 96),Z5431,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2458 48),(R Z6807 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3498,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z777,Z4613,Z777,Z777⟩,⟨(R (R Z1791 u3 3) u51 51),Z5834,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u119 Z2815 119),(R (R Z7056 u21 21) u85 85),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3756⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4023,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u119 Z1181 119),Z4937,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2050 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3134,Z7294,Z3134,Z3134⟩⟩,⟨⟨Z475,Z4182,Z475,Z475⟩,⟨Z1413,Z5192,Z1413,Z1413⟩,⟨Z2315,Z6571,Z2315,Z2315⟩,⟨Z3353,Z7460,Z3353,Z3353⟩⟩,⟨⟨Z660,Z4411,Z660,Z660⟩,⟨(R u32 Z1580 32),Z5473,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2485 112),Z6857,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3542,(R (R Z7677 u21 21) u85 85),Z3542,Z3542⟩⟩,⟨⟨Z894,Z4671,Z894,Z894⟩,⟨(R u100 Z1869 100),Z5943,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2866,(R (R Z7113 u21 21) u85 85),Z2866,Z2866⟩,Z3799⟩⟩,⟨⟨⟨Z303,Z4055,Z303,Z303⟩,⟨(R u32 Z1221 32),Z5056,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u105 Z2121 105),Z6350,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨Z3179,Z7326,Z3179,Z3179⟩⟩,⟨⟨Z539,Z4226,Z539,Z539⟩,⟨(R u96 Z1451 96),Z5250,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2350 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3418,(R (R Z7509 u21 21) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z695,Z4466,Z695,Z695⟩,⟨(R u32 Z1631 32),Z5603,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u100 Z2674 100),Z6929,(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3617,(R (R Z7721 u89 89) u123 123),Z3617,Z3617⟩⟩,⟨⟨Z967,Z4723,Z967,Z967⟩,⟨(R Z1920 u97 97),(R Z6034 u74 74),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7177 u74 74) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3880,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1029,Z4775,Z1029,Z1029⟩,⟨Z1977,(R Z6104 u74 74),Z1977,Z1977⟩,⟨Z3018,(R (R Z7225 u74 74) u123 123),Z3018,Z3018⟩⟩,⟨⟨(R Z351 u67 67),Z4106,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1327,Z5097,Z1327,Z1327⟩,⟨(R u105 Z2217 105),(R (R Z6457 u21 21) u85 85),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3264,Z7376,Z3264,Z3264⟩⟩,⟨⟨(R Z613 u74 74),Z4298,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1519,Z5305,Z1519,Z1519⟩,⟨(R u112 Z2428 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,(R (R Z7573 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨Z749,Z4542,Z749,Z749⟩,⟨(R u96 Z1655 96),Z5743,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2763,Z7001,Z2763,Z2763⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3989,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z4905,Z1139,Z1139⟩,⟨(R u119 Z2019 119),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3104,(R Z7262 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z383,Z4154,Z383,Z383⟩,⟨Z1375,Z5146,Z1375,Z1375⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z6489 u21 21) u85 85),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3325,(R (R Z7431 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R Z640 u9 9),Z4358,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1557 96),Z5436,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2462 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3506,(R (R Z7652 u21 21) u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4630,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5859,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R u119 Z2827 119),(R Z7066 u123 123),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3761⟩⟩,⟨⟨⟨Z282,Z4034,Z282,Z282⟩,⟨(R u119 Z1193 119),Z4953,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2065 112),Z6298,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3143,Z7301,Z3143,Z3143⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4197,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5203,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2320 u41 41),(R Z6594 u123 123),(R Z2320 u41 41),(R Z2320 u41 41)⟩,⟨Z3382,Z7476,Z3382,Z3382⟩⟩,⟨⟨Z668,Z4427,Z668,Z668⟩,⟨(R u96 Z1600 96),Z5491,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6872 u123 123),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3560,(R (R (R Z7685 u21 21) u85 85) u123 123),Z3560,Z3560⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4690,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1875,(R Z5964 u74 74),Z1875,Z1875⟩,⟨(R u119 Z2872 119),(R Z7125 u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3826⟩⟩,⟨⟨⟨Z314,Z4066,Z314,Z314⟩,⟨(R u96 Z1236 96),Z5060,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6378,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3184,(R (R Z7335 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z545,Z4242,Z545,Z545⟩,⟨(R u96 Z1458 96),Z5259,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2360 48),(R Z6749 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3427,(R Z7516 u89 89),Z3427,Z3427⟩⟩,⟨⟨(R Z721 u110 110),Z4478,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u32 Z1636 32),Z5658,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2687 49),Z6946,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3642,(R (R Z7732 u89 89) u123 123),Z3642,Z3642⟩⟩,⟨⟨Z989,Z4733,Z989,Z989⟩,⟨Z1933,Z6044,Z1933,Z1933⟩,⟨Z2976,(R Z7189 u74 74),Z2976,Z2976⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨Z184,Z3884,Z184,Z184⟩,⟨Z1037,Z4807,Z1037,Z1037⟩,⟨Z1999,(R (R Z6124 u21 21) u85 85),Z1999,Z1999⟩,⟨Z3055,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z356,Z4115,Z356,Z356⟩,⟨Z1351,Z5110,Z1351,Z1351⟩,⟨(R u105 Z2230 105),(R (R Z6462 u21 21) u85 85),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7408,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z618,Z4318,Z618,Z618⟩,⟨(R u32 Z1523 32),Z5314,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),(R Z6791 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R Z7579 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z765,Z4550,Z765,Z765⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5748,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2775,Z7022,Z2775,Z2775⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3998,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1144 u85 85),Z4912,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u119 Z2023 119),(R Z6202 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3109,(R Z7267 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z403,Z4166,Z403,Z403⟩,⟨Z1381,Z5164,Z1381,Z1381⟩,⟨(R u112 Z2280 112),(R Z6498 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3331,(R Z7438 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z648,Z4363,Z648,Z648⟩,⟨(R u96 Z1561 96),Z5440,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z6827 u21 21) u85 85) u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3515,(R (R (R Z7658 u21 21) u85 85) u123 123),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4641,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1851 100),Z5868,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7083 u21 21) u85 85),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3765⟩⟩,⟨⟨⟨Z289,Z4041,Z289,Z289⟩,⟨(R u32 Z1206 32),Z4979,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6314,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3154,(R (R Z7308 u21 21) u85 85),Z3154,Z3154⟩⟩,⟨⟨Z518,Z4203,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5217,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2335,Z6664,Z2335,Z2335⟩,⟨Z3393,(R (R Z7489 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z676,Z4442,Z676,Z676⟩,⟨(R u96 Z1604 96),Z5506,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R Z6902 u74 74),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3572,(R Z7699 u89 89),Z3572,Z3572⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4706,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨(R u113 Z2924 113),Z7149,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3830⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4075,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1244 96),Z5066,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,⟨(R Z3207 u110 110),(R (R Z7342 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z559 u67 67),Z4254,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1482,Z5263,Z1482,Z1482⟩,⟨(R u48 Z2364 48),(R Z6755 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,Z7531,Z3434,Z3434⟩⟩,⟨⟨Z736,Z4494,Z736,Z736⟩,⟨(R u96 Z1643 96),Z5681,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2713 113),Z6958,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,(R Z7774 u123 123),Z3649,Z3649⟩⟩,⟨⟨Z999,Z4742,Z999,Z999⟩,⟨(R Z1950 u34 34),(R (R Z6053 u21 21) u85 85),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2984,(R Z7196 u74 74),Z2984,Z2984⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3873,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1015,Z4760,Z1015,Z1015⟩,⟨(R u98 Z1957 98),Z6084,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2994 u114 114),(R Z7206 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z336,Z4090,Z336,Z336⟩,⟨(R (R Z1279 u9 9) u57 57),Z5071,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u105 Z2165 105),(R Z6408 u89 89),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3234,(R Z7352 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z565,Z4266,Z565,Z565⟩,⟨Z1508,Z5280,Z1508,Z1508⟩,⟨(R u48 Z2405 48),Z6765,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3446,Z7558,Z3446,Z3446⟩⟩,⟨⟨Z741,Z4518,Z741,Z741⟩,⟨(R u96 Z1648 96),Z5707,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2736,(R (R Z6974 u21 21) u85 85),Z2736,Z2736⟩,⟨Z3668,Z7807,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z3975,Z194,Z194⟩,⟨Z1095,Z4854,Z1095,Z1095⟩,⟨Z2010,(R Z6162 u123 123),Z2010,Z2010⟩,⟨Z3093,(R (R Z7243 u74 74) u89 89),Z3093,Z3093⟩⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,⟨(R (R Z1358 u74 74) u89 89),Z5137,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3317,Z7414,Z3317,Z3317⟩⟩,⟨⟨Z627,Z4334,Z627,Z627⟩,⟨(R u32 Z1534 32),Z5414,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2437 112),(R Z6804 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3493,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3493,Z3493⟩⟩,⟨⟨Z773,Z4606,Z773,Z773⟩,⟨(R (R Z1786 u36 36) u51 51),Z5814,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨(R Z2783 u114 114),(R (R Z7042 u74 74) u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3735⟩⟩,⟨⟨⟨Z262,Z4017,Z262,Z262⟩,⟨(R (R Z1172 u21 21) u55 55),Z4926,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2039 48),(R (R Z6228 u74 74) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3130 u57 57),(R (R Z7290 u74 74) u123 123),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4178,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5185,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2295,(R (R Z6526 u89 89) u123 123),Z2295,Z2295⟩,⟨Z3341,Z7455,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4390,Z657,Z657⟩,⟨(R u32 Z1577 32),Z5459,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2482 112),(R Z6836 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3534,(R (R (R Z7665 u21 21) u85 85) u123 123),Z3534,Z3534⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4662,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5883,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2840,(R (R Z7109 u21 21) u85 85),Z2840,Z2840⟩,Z3774⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4051,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1216 32),Z5007,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u105 Z2113 105),Z6332,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3163,Z7319,Z3163,Z3163⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4221,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5241,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2341,Z6686,Z2341,Z2341⟩,⟨Z3412,(R (R Z7503 u21 21) u85 85),Z3412,Z3412⟩⟩,⟨⟨Z690,Z4458,Z690,Z690⟩,⟨(R u32 Z1627 32),Z5592,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u100 Z2671 100),(R (R Z6920 u21 21) u85 85),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3614,(R Z7706 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4718,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1917,Z6026,Z1917,Z1917⟩,⟨Z2959,(R Z7174 u74 74),Z2959,Z2959⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3877,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1019,Z4769,Z1019,Z1019⟩,⟨Z1966,Z6098,Z1966,Z1966⟩,⟨Z3005,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R Z347 u67 67),Z4098,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1315,Z5089,Z1315,Z1315⟩,⟨Z2199,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2199,Z2199⟩,⟨(R u119 Z3252 119),Z7371,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z590,Z4286,Z590,Z590⟩,⟨(R Z1516 u85 85),Z5293,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2409 48),Z6773,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,(R (R Z7569 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z746,Z4534,Z746,Z746⟩,⟨(R u96 Z1652 96),Z5727,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2754,(R (R (R Z6980 u21 21) u85 85) u123 123),Z2754,Z2754⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3982,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1133,Z4900,Z1133,Z1133⟩,⟨Z2016,(R Z6184 u74 74),Z2016,Z2016⟩,⟨(R Z3100 u123 123),(R Z7257 u74 74),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z378,Z4142,Z378,Z378⟩,⟨Z1371,Z5143,Z1371,Z1371⟩,⟨(R u48 Z2261 48),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3322,(R (R Z7426 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z634,Z4353,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5432,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2459 48),Z6812,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3500,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4614,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1796 100),Z5837,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u119 Z2821 119),(R Z7057 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3758⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4026,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u119 Z1184 119),Z4938,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2058 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3135,(R (R Z7295 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z478,Z4183,Z478,Z478⟩,⟨(R u32 Z1414 32),Z5196,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2317 u41 41),Z6572,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3357,Z7462,Z3357,Z3357⟩⟩,⟨⟨Z665,Z4422,Z665,Z665⟩,⟨(R u32 Z1581 32),Z5476,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6860,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3553,(R (R Z7679 u21 21) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R Z905 u50 50),Z4678,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1871,Z5951,Z1871,Z1871⟩,⟨(R u119 Z2867 119),(R (R Z7115 u21 21) u85 85),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z3800⟩⟩,⟨⟨⟨Z308,Z4058,Z308,Z308⟩,⟨(R u96 Z1229 96),Z5057,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u105 Z2122 105),(R (R Z6353 u21 21) u85 85),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3180,(R Z7330 u123 123),Z3180,Z3180⟩⟩,⟨⟨Z541,Z4230,Z541,Z541⟩,⟨(R u96 Z1452 96),Z5252,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2351 48),Z6726,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3420,(R (R (R Z7510 u21 21) u85 85) u123 123),Z3420,Z3420⟩⟩,⟨⟨Z697,Z4467,Z697,Z697⟩,⟨(R u32 Z1632 32),Z5624,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6932,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3618,(R Z7724 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4726,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1922 u97 97),(R Z6035 u74 74),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7180 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3881,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨Z1030,Z4779,Z1030,Z1030⟩,⟨Z1990,Z6110,Z1990,Z1990⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z352 u67 67),Z4110,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1329,Z5100,Z1329,Z1329⟩,⟨(R u105 Z2219 105),(R (R Z6458 u21 21) u85 85),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7395 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z614 u74 74),Z4302,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1520 32),Z5306,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),(R Z6782 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3462,(R (R Z7575 u21 21) u85 85),Z3462,Z3462⟩⟩,⟨⟨Z761,Z4543,Z761,Z761⟩,⟨(R u96 Z1656 96),Z5744,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2768,Z7004,Z2768,Z2768⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3990,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,Z4906,Z1140,Z1140⟩,⟨(R u119 Z2020 119),(R (R Z6190 u74 74) u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3105,(R (R Z7263 u74 74) u123 123),Z3105,Z3105⟩⟩,⟨⟨Z389,Z4158,Z389,Z389⟩,⟨Z1376,Z5147,Z1376,Z1376⟩,⟨(R u112 Z2274 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3326,(R (R (R Z7432 u21 21) u85 85) u123 123),Z3326,Z3326⟩⟩,⟨⟨(R Z643 u9 9),Z4359,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1558 96),Z5437,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2466 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,(R (R Z7654 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4634,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z5862,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R u119 Z2828 119),Z7068,(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3762⟩⟩,⟨⟨⟨Z283,Z4035,Z283,Z283⟩,⟨(R u119 Z1194 119),Z4957,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R (R Z6301 u21 21) u85 85),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3147,Z7302,Z3147,Z3147⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4198,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5209,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2332 105),Z6598,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3384,(R Z7477 u123 123),Z3384,Z3384⟩⟩,⟨⟨Z669,Z4434,Z669,Z669⟩,⟨(R u96 Z1601 96),Z5492,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2515 113),(R Z6883 u123 123),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3561,(R (R Z7686 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨Z920,Z4694,Z920,Z920⟩,⟨Z1893,(R (R Z5981 u21 21) u85 85),Z1893,Z1893⟩,⟨(R u119 Z2873 119),Z7137,(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3827⟩⟩,⟨⟨⟨Z320,Z4070,Z320,Z320⟩,⟨(R u96 Z1238 96),Z5062,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u105 (R Z2133 u97 97) 105),Z6380,(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨Z3189,(R (R Z7338 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z548,Z4243,Z548,Z548⟩,⟨Z1463,Z5260,Z1463,Z1463⟩,⟨(R u48 Z2361 48),(R Z6750 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3430,(R Z7517 u89 89),Z3430,Z3430⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4482,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1638 32),Z5661,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u49 Z2698 49),(R (R Z6947 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3644,Z7770,Z3644,Z3644⟩⟩,⟨⟨Z992,Z4734,Z992,Z992⟩,⟨Z1934,Z6046,Z1934,Z1934⟩,⟨Z2978,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2978,Z2978⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z3885,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1038,Z4812,Z1038,Z1038⟩,⟨(R Z2001 u55 55),Z6138,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3056,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z357,Z4118,Z357,Z357⟩,⟨(R (R Z1354 u74 74) u89 89),Z5116,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2233,(R (R Z6464 u21 21) u85 85),Z2233,Z2233⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7409 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z620,Z4319,Z620,Z620⟩,⟨(R u32 Z1530 32),Z5357,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2433 112),Z6792,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3467,(R Z7582 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z766,Z4590,Z766,Z766⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5749,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2776,Z7028,Z2776,Z2776⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3999,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1145 u85 85),Z4916,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2025,(R Z6212 u74 74),Z2025,Z2025⟩,⟨Z3114,(R Z7269 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z404,Z4167,Z404,Z404⟩,⟨Z1394,Z5167,Z1394,Z1394⟩,⟨(R u112 Z2281 112),(R Z6502 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3333,(R Z7441 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z650,Z4370,Z650,Z650⟩,⟨(R u32 Z1573 32),Z5441,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2474 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3527,(R (R Z7659 u21 21) u85 85),Z3527,Z3527⟩⟩,⟨⟨Z830,Z4642,Z830,Z830⟩,⟨(R u100 Z1854 100),Z5870,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7089,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3767⟩⟩,⟨⟨⟨Z293,Z4042,Z293,Z293⟩,⟨(R u32 Z1209 32),Z4985,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6318,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3155,Z7311,Z3155,Z3155⟩⟩,⟨⟨Z519,Z4206,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5224,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2336,(R Z6665 u123 123),Z2336,Z2336⟩,⟨Z3394,(R Z7490 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z677,Z4446,Z677,Z677⟩,⟨(R u96 Z1605 96),Z5508,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2628,(R Z6903 u74 74),Z2628,Z2628⟩,⟨Z3589,(R Z7700 u89 89),Z3589,Z3589⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4710,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1899,Z6008,Z1899,Z1899⟩,⟨(R u113 (R u105 Z2927 105) 113),(R Z7150 u123 123),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩,Z3831⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4078,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1245 96),Z5067,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2158 u34 34) u41 41),(R Z6394 u123 123),(R (R Z2158 u34 34) u41 41),(R (R Z2158 u34 34) u41 41)⟩,⟨(R Z3208 u110 110),(R Z7344 u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z560 u67 67),Z4255,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1485,Z5264,Z1485,Z1485⟩,⟨Z2401,(R Z6758 u74 74),Z2401,Z2401⟩,⟨Z3436,Z7536,Z3436,Z3436⟩⟩,⟨⟨Z737,Z4498,Z737,Z737⟩,⟨(R u96 Z1644 96),Z5686,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z6959 u21 21) u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3651,Z7775,Z3651,Z3651⟩⟩,⟨⟨Z1001,Z4743,Z1001,Z1001⟩,⟨(R u98 Z1951 98),(R (R Z6054 u21 21) u85 85),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2985,(R Z7199 u74 74),Z2985,Z2985⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,Z4762,Z1016,Z1016⟩,⟨Z1960,Z6090,Z1960,Z1960⟩,⟨(R Z2996 u114 114),(R Z7210 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z340,Z4091,Z340,Z340⟩,⟨(R (R Z1280 u9 9) u57 57),Z5072,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u105 (R u98 Z2170 98) 105),Z6426,(R u105 (R u98 Z2170 98) 105),(R u105 (R u98 Z2170 98) 105)⟩,⟨(R Z3235 u55 55),Z7362,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z567,Z4270,Z567,Z567⟩,⟨(R (R Z1513 u85 85) u89 89),Z5284,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2406 48),Z6766,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3451,(R Z7564 u123 123),Z3451,Z3451⟩⟩,⟨⟨Z742,Z4522,Z742,Z742⟩,⟨(R u96 Z1649 96),Z5720,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2748,(R (R Z6976 u21 21) u85 85),Z2748,Z2748⟩,⟨Z3670,(R Z7817 u123 123),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3978,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,Z4868,Z1114,Z1114⟩,⟨(R u119 Z2013 119),Z6166,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3094,(R (R Z7245 u74 74) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z374,Z4130,Z374,Z374⟩,⟨(R Z1359 u74 74),Z5139,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2249 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3319,(R Z7421 u123 123),Z3319,Z3319⟩⟩,⟨⟨Z628,Z4338,Z628,Z628⟩,⟨(R u32 Z1535 32),Z5417,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2456 48),Z6805,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3495,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3495,Z3495⟩⟩,⟨⟨Z774,Z4610,Z774,Z774⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5815,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R Z2785 u114 114),(R Z7044 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3739⟩⟩,⟨⟨⟨Z263,Z4018,Z263,Z263⟩,⟨(R Z1173 u55 55),Z4929,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2044 48),(R Z6230 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3132,(R Z7291 u74 74),Z3132,Z3132⟩⟩,⟨⟨Z471,Z4179,Z471,Z471⟩,⟨(R (R Z1410 u89 89) u123 123),Z5186,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2305,Z6569,Z2305,Z2305⟩,⟨Z3351,Z7456,Z3351,Z3351⟩⟩,⟨⟨Z658,Z4398,Z658,Z658⟩,⟨(R u32 Z1578 32),Z5462,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2483 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3536,(R (R Z7666 u21 21) u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5930,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R Z2864 u55 55),(R (R Z7110 u21 21) u85 85),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3793⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4053,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1218 32),Z5028,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u105 Z2115 105),Z6340,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z3175,(R (R Z7320 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4222,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5242,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2345 u110 110),Z6688,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3413,(R (R Z7504 u21 21) u85 85),Z3413,Z3413⟩⟩,⟨⟨Z692,Z4459,Z692,Z692⟩,⟨(R u32 Z1628 32),Z5596,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2672,(R Z6921 u89 89),Z2672,Z2672⟩,⟨Z3615,(R (R Z7710 u89 89) u123 123),Z3615,Z3615⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4721,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1918 u97 97),Z6030,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2962,(R Z7175 u74 74),Z2962,Z2962⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z1025,Z4772,Z1025,Z1025⟩,⟨(R u98 Z1969 98),Z6100,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z3006,(R Z7221 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R Z348 u67 67),Z4102,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1316,Z5091,Z1316,Z1316⟩,⟨Z2209,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2209,Z2209⟩,⟨(R u119 Z3257 119),Z7374,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z591,Z4290,Z591,Z591⟩,⟨(R (R Z1517 u85 85) u89 89),Z5303,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2410 48),(R Z6777 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R (R Z7570 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z747,Z4535,Z747,Z747⟩,⟨(R u96 Z1653 96),Z5733,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2759 u50 50),(R (R Z6981 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3983,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1134,Z4903,Z1134,Z1134⟩,⟨(R u119 Z2017 119),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z3101 u123 123),(R Z7259 u74 74),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z379,Z4146,Z379,Z379⟩,⟨Z1373,Z5144,Z1373,Z1373⟩,⟨(R Z2266 u36 36),(R (R (R Z6486 u21 21) u85 85) u123 123),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3323,(R (R Z7428 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨Z638,Z4354,Z638,Z638⟩,⟨(R u96 Z1549 96),Z5434,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2460 48),(R Z6816 u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3503,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4618,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5849,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u119 Z2822 119),Z7060,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3759⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4030,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1191,Z4940,Z1191,Z1191⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6276,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3137,Z7298,Z3137,Z3137⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4187,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z5197,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2318 u41 41),Z6580,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3373,Z7465,Z3373,Z3373⟩⟩,⟨⟨Z666,Z4423,Z666,Z666⟩,⟨(R u32 Z1582 32),Z5479,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 Z2500 49),(R Z6861 u123 123),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3555,(R (R (R Z7680 u21 21) u85 85) u123 123),Z3555,Z3555⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4682,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1873,Z5956,Z1873,Z1873⟩,⟨(R u119 Z2869 119),(R (R (R Z7116 u21 21) u85 85) u123 123),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3813⟩⟩,⟨⟨⟨Z309,Z4062,Z309,Z309⟩,⟨(R u96 Z1232 96),Z5058,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u105 Z2128 105),(R (R Z6354 u21 21) u85 85),(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3181,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z542,Z4234,Z542,Z542⟩,⟨(R u96 Z1456 96),Z5253,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2352 48),Z6735,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3422,(R (R Z7511 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4470,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1633 32),Z5649,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2681,(R (R Z6934 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3619,(R Z7726 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4727,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1923 u97 97),(R Z6036 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7185 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3882,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨Z1035,Z4800,Z1035,Z1035⟩,⟨Z1992,(R (R Z6121 u21 21) u85 85),Z1992,Z1992⟩,⟨Z3052,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z353,Z4111,Z353,Z353⟩,⟨Z1333,Z5101,Z1333,Z1333⟩,⟨(R u105 Z2226 105),(R (R Z6460 u21 21) u85 85),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7399 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z616,Z4306,Z616,Z616⟩,⟨(R u32 Z1521 32),Z5309,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2430 112),Z6787,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3463,(R (R (R Z7576 u21 21) u85 85) u123 123),Z3463,Z3463⟩⟩,⟨⟨Z762,Z4546,Z762,Z762⟩,⟨(R u96 Z1657 96),Z5745,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2769,Z7006,Z2769,Z2769⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1142 u85 85),Z4909,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2021,(R (R Z6192 u74 74) u89 89),Z2021,Z2021⟩,⟨Z3107,(R Z7264 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z400,Z4162,Z400,Z400⟩,⟨Z1378,Z5157,Z1378,Z1378⟩,⟨(R u112 Z2275 112),(R (R Z6491 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3327,(R (R Z7433 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z645,Z4361,Z645,Z645⟩,⟨(R u96 Z1559 96),Z5438,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2468 48),(R (R Z6823 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3512,(R (R Z7655 u21 21) u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4638,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5865,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u119 Z2829 119),(R (R Z7070 u21 21) u85 85),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3763⟩⟩,⟨⟨⟨Z287,Z4038,Z287,Z287⟩,⟨(R Z1195 u85 85),Z4959,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3152,(R Z7305 u123 123),Z3152,Z3152⟩⟩,⟨⟨(R Z485 u2 2),Z4199,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u32 Z1425 32),Z5211,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2333 105),(R Z6622 u123 123),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3385,Z7478,Z3385,Z3385⟩⟩,⟨⟨Z670,Z4435,Z670,Z670⟩,⟨(R u96 Z1602 96),Z5501,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2517 113),Z6887,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R (R (R Z7687 u21 21) u85 85) u123 123),Z3564,Z3564⟩⟩,⟨⟨(R Z931 u114 114),Z4699,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1894,(R (R Z5982 u21 21) u85 85),Z1894,Z1894⟩,⟨(R u119 Z2876 119),Z7146,(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3828⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4071,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1241 96),Z5064,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6384,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨(R Z3205 u110 110),(R (R Z7340 u21 21) u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z550,Z4246,Z550,Z550⟩,⟨Z1466,Z5261,Z1466,Z1466⟩,⟨(R u48 Z2362 48),(R Z6751 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,(R (R Z7520 u89 89) u123 123),Z3432,Z3432⟩⟩,⟨⟨Z724,Z4486,Z724,Z724⟩,⟨(R u32 Z1639 32),Z5662,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6953,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3645,Z7771,Z3645,Z3645⟩⟩,⟨⟨Z993,Z4735,Z993,Z993⟩,⟨(R Z1945 u34 34),Z6048,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2979,(R (R Z7191 u74 74) u89 89),Z2979,Z2979⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z3886,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1039,Z4841,Z1039,Z1039⟩,⟨(R Z2002 u55 55),Z6150,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3075,(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),Z3075,Z3075⟩⟩,⟨⟨Z359,Z4119,Z359,Z359⟩,⟨(R Z1355 u89 89),Z5122,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2240 u123 123),(R (R Z6469 u21 21) u85 85),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7410,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z621,Z4326,Z621,Z621⟩,⟨(R u32 Z1531 32),Z5362,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2434 112),Z6793,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,(R Z7583 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z768,Z4598,Z768,Z768⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5752,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2780,(R Z7029 u123 123),Z2780,Z2780⟩,Z3719⟩⟩,⟨⟨⟨Z247,Z4002,Z247,Z247⟩,⟨(R Z1146 u85 85),Z4921,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2030,(R Z6216 u74 74),Z2030,Z2030⟩,⟨Z3115,(R (R Z7270 u74 74) u123 123),Z3115,Z3115⟩⟩,⟨⟨Z405,Z4170,Z405,Z405⟩,⟨Z1403,Z5173,Z1403,Z1403⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6512 u89 89),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3335,(R (R Z7442 u89 89) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z651,Z4374,Z651,Z651⟩,⟨(R u32 Z1574 32),Z5442,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2475 112),(R Z6830 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,(R (R Z7661 u21 21) u85 85),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4646,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 (R u98 Z1856 98) 100),Z5871,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7095 u21 21) u85 85),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3769⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4043,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1210 32),Z4996,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),Z6320,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3156,Z7314,Z3156,Z3156⟩⟩,⟨⟨Z522,Z4210,Z522,Z522⟩,⟨(R u32 Z1432 32),Z5230,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2338 105),Z6680,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3395,Z7496,Z3395,Z3395⟩⟩,⟨⟨Z678,Z4450,Z678,Z678⟩,⟨(R u96 Z1606 96),Z5537,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2646,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2646,Z2646⟩,⟨Z3591,(R Z7702 u89 89),Z3591,Z3591⟩⟩,⟨⟨Z936,Z4711,Z936,Z936⟩,⟨Z1901,Z6012,Z1901,Z1901⟩,⟨(R u113 (R u105 Z2936 105) 113),Z7151,(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩,Z3832⟩⟩,⟨⟨⟨Z328,Z4079,Z328,Z328⟩,⟨(R u96 Z1247 96),Z5068,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2159 u41 41),(R (R Z6401 u21 21) u85 85),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R Z3210 u110 110),(R Z7345 u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z562 u67 67),Z4258,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1489,Z5265,Z1489,Z1489⟩,⟨(R u48 Z2402 48),(R Z6761 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,Z7545,Z3437,Z3437⟩⟩,⟨⟨Z738,Z4502,Z738,Z738⟩,⟨(R u96 Z1645 96),Z5692,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6966,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3663,Z7784,Z3663,Z3663⟩⟩,⟨⟨Z1005,Z4746,Z1005,Z1005⟩,⟨Z1953,(R (R Z6056 u21 21) u85 85),Z1953,Z1953⟩,⟨Z2988,(R (R Z7200 u74 74) u123 123),Z2988,Z2988⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1017,Z4763,Z1017,Z1017⟩,⟨(R u98 Z1962 98),Z6092,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2997 u114 114),(R (R Z7213 u74 74) u123 123),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z342,Z4094,Z342,Z342⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R u98 Z2176 98),Z6432,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3236 u55 55),Z7367,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z580,Z4278,Z580,Z580⟩,⟨(R (R Z1514 u85 85) u89 89),Z5286,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2407 48),(R Z6768 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3452,(R Z7566 u123 123),Z3452,Z3452⟩⟩,⟨⟨Z743,Z4527,Z743,Z743⟩,⟨(R u96 Z1650 96),Z5721,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2749,(R (R Z6977 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3671,(R Z7842 u123 123),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3979,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1119 u21 21),Z4870,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2014,(R Z6180 u74 74),Z2014,Z2014⟩,⟨Z3098,(R (R (R Z7246 u74 74) u89 89) u123 123),Z3098,Z3098⟩⟩,⟨⟨Z375,Z4131,Z375,Z375⟩,⟨Z1360,Z5140,Z1360,Z1360⟩,⟨(R u48 Z2254 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3320,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z632,Z4346,Z632,Z632⟩,⟨(R u96 Z1546 96),Z5418,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2457 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3496,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z775,Z4611,Z775,Z775⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5816,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨(R Z2786 u114 114),(R Z7050 u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3741⟩⟩,⟨⟨⟨Z267,Z4022,Z267,Z267⟩,⟨Z1180,Z4932,Z1180,Z1180⟩,⟨(R u48 Z2045 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3133,(R (R Z7292 u74 74) u123 123),Z3133,Z3133⟩⟩,⟨⟨Z472,Z4181,Z472,Z472⟩,⟨(R (R Z1412 u89 89) u123 123),Z5189,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2311,Z6570,Z2311,Z2311⟩,⟨Z3352,Z7458,Z3352,Z3352⟩⟩,⟨⟨Z659,Z4402,Z659,Z659⟩,⟨(R u32 Z1579 32),Z5463,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2484 112),Z6848,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3540,(R (R Z7673 u21 21) u85 85),Z3540,Z3540⟩⟩,⟨⟨Z883,Z4667,Z883,Z883⟩,⟨(R u100 Z1863 100),Z5934,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2865 u55 55),(R (R Z7112 u21 21) u85 85),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3794⟩⟩,⟨⟨⟨Z300,Z4054,Z300,Z300⟩,⟨(R u32 Z1219 32),Z5053,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u105 Z2116 105),(R Z6342 u123 123),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3176,Z7324,Z3176,Z3176⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4223,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5247,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2349 48),(R Z6702 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3417,(R (R Z7507 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z694,Z4462,Z694,Z694⟩,⟨(R u32 Z1629 32),Z5597,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u100 Z2673 100),Z6927,(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3616,(R Z7711 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4722,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1919 u97 97),Z6032,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2965,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2965,Z2965⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨Z1028,Z4773,Z1028,Z1028⟩,⟨(R Z1974 u110 110),(R Z6102 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3009,(R Z7224 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R Z349 u67 67),Z4103,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1317,Z5094,Z1317,Z1317⟩,⟨(R Z2212 u41 41),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R Z3260 u123 123),(R Z7375 u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z600,Z4294,Z600,Z600⟩,⟨(R (R Z1518 u85 85) u89 89),Z5304,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2411 48),Z6780,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3458,(R (R Z7572 u21 21) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z748,Z4538,Z748,Z748⟩,⟨(R u96 Z1654 96),Z5738,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2762,(R Z6987 u89 89),Z2762,Z2762⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3986,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1138,Z4904,Z1138,Z1138⟩,⟨Z2018,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2018,Z2018⟩,⟨(R Z3103 u123 123),(R Z7260 u74 74),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z380,Z4147,Z380,Z380⟩,⟨Z1374,Z5145,Z1374,Z1374⟩,⟨(R u112 Z2269 112),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3324,(R (R Z7429 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨(R Z639 u9 9),Z4355,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1556 96),Z5435,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3505,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4626,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5852,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R u119 Z2823 119),Z7062,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3760⟩⟩,⟨⟨⟨Z281,Z4033,Z281,Z281⟩,⟨(R u119 Z1192 119),Z4946,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2064 112),(R Z6288 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3139,Z7299,Z3139,Z3139⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4190,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5202,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2319,Z6582,Z2319,Z2319⟩,⟨Z3375,(R Z7466 u123 123),Z3375,Z3375⟩⟩,⟨⟨Z667,Z4426,Z667,Z667⟩,⟨(R u96 Z1599 96),Z5480,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2501 49),Z6862,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3559,(R (R Z7681 u21 21) u85 85),Z3559,Z3559⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4683,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1874,Z5958,Z1874,Z1874⟩,⟨(R u119 Z2870 119),(R (R Z7117 u21 21) u85 85),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3823⟩⟩,⟨⟨⟨Z310,Z4063,Z310,Z310⟩,⟨(R u96 Z1235 96),Z5059,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u105 (R Z2130 u97 97) 105),(R (R Z6356 u21 21) u85 85),(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨Z3182,(R (R Z7334 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z544,Z4235,Z544,Z544⟩,⟨(R u96 Z1457 96),Z5257,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2359 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R Z7513 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4471,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1634 32),Z5652,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u49 Z2686 49),(R Z6935 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3620,(R (R Z7730 u89 89) u123 123),Z3620,Z3620⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4730,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1924,Z6040,Z1924,Z1924⟩,⟨Z2973,(R (R Z7186 u74 74) u123 123),Z2973,Z2973⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z3883,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨Z1036,Z4805,Z1036,Z1036⟩,⟨(R Z1998 u55 55),(R (R Z6122 u21 21) u85 85),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z3054,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z354,Z4114,Z354,Z354⟩,⟨Z1348,Z5104,Z1348,Z1348⟩,⟨(R u105 Z2228 105),(R (R Z6461 u21 21) u85 85),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7402,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z617 u74 74),Z4310,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1522 32),Z5312,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2431 112),Z6790,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3464,(R (R Z7577 u21 21) u85 85),Z3464,Z3464⟩⟩,⟨⟨Z763,Z4547,Z763,Z763⟩,⟨(R u96 Z1658 96),Z5746,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2774,Z7008,Z2774,Z2774⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3994,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1143 u85 85),Z4910,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u119 Z2022 119),(R Z6200 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3108,(R Z7266 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z401,Z4163,Z401,Z401⟩,⟨Z1380,Z5160,Z1380,Z1380⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R Z6492 u21 21) u85 85),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3328,(R Z7435 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z647,Z4362,Z647,Z647⟩,⟨(R u96 Z1560 96),Z5439,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2471 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3514,(R (R Z7657 u21 21) u85 85),Z3514,Z3514⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4639,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1850 100),Z5866,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u119 Z2833 119),Z7082,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3764⟩⟩,⟨⟨⟨Z288,Z4039,Z288,Z288⟩,⟨Z1201,Z4961,Z1201,Z1201⟩,⟨(R u112 Z2071 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3153,Z7307,Z3153,Z3153⟩⟩,⟨⟨Z512,Z4202,Z512,Z512⟩,⟨(R u32 Z1426 32),Z5213,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2334 105),Z6656,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3392,(R Z7488 u123 123),Z3392,Z3392⟩⟩,⟨⟨Z671,Z4438,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5505,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2519 113),(R (R Z6889 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,(R Z7697 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4702,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1896,(R (R Z5984 u21 21) u85 85),Z1896,Z1896⟩,⟨Z2892,Z7147,Z2892,Z2892⟩,Z3829⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4074,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1242 96),Z5065,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 (R Z2135 u97 97) 105),Z6390,(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨Z3206,(R (R (R Z7341 u21 21) u85 85) u123 123),Z3206,Z3206⟩⟩,⟨⟨Z557,Z4250,Z557,Z557⟩,⟨Z1472,Z5262,Z1472,Z1472⟩,⟨(R u48 Z2363 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R Z7521 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z735,Z4490,Z735,Z735⟩,⟨(R u32 Z1642 32),Z5679,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2712 113),Z6954,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3647,Z7773,Z3647,Z3647⟩⟩,⟨⟨Z995,Z4736,Z995,Z995⟩,⟨Z1948,Z6050,Z1948,Z1948⟩,⟨Z2982,(R Z7193 u74 74),Z2982,Z2982⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3915,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1040,Z4843,Z1040,Z1040⟩,⟨(R u119 Z2006 119),Z6158,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3077,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z365,Z4122,Z365,Z365⟩,⟨(R (R Z1356 u74 74) u89 89),Z5127,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2242,(R (R Z6472 u21 21) u85 85),Z2242,Z2242⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7411 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z622,Z4327,Z622,Z622⟩,⟨(R u32 Z1532 32),Z5368,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2435 112),(R Z6795 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3489,Z7597,Z3489,Z3489⟩⟩,⟨⟨Z771,Z4602,Z771,Z771⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5812,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2781 u114 114),(R Z7036 u123 123),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3726⟩⟩,⟨⟨⟨Z249,Z4006,Z249,Z249⟩,⟨Z1147,Z4922,Z1147,Z1147⟩,⟨(R u48 Z2032 48),(R Z6224 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3120,(R Z7271 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z443 65),Z4171,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1407 u89 89),Z5183,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z6516 u89 89),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3337,(R Z7443 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z652,Z4378,Z652,Z652⟩,⟨(R u32 Z1575 32),Z5453,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2476 112),(R Z6831 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,(R (R Z7662 u21 21) u85 85),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4650,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z5872,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7101,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3771⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4046,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1212 32),Z4999,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u105 Z2110 105),Z6328,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3157,Z7317,Z3157,Z3157⟩⟩,⟨⟨Z531,Z4211,Z531,Z531⟩,⟨(R u96 Z1440 96),Z5235,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2339 105),(R Z6682 u123 123),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3397,(R Z7499 u123 123),Z3397,Z3397⟩⟩,⟨⟨Z679,Z4451,Z679,Z679⟩,⟨(R u96 Z1607 96),Z5583,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z6908 u74 74),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3596,(R (R Z7703 u89 89) u123 123),Z3596,Z3596⟩⟩,⟨⟨Z941,Z4713,Z941,Z941⟩,⟨Z1905,Z6020,Z1905,Z1905⟩,⟨Z2946,(R Z7161 u123 123),Z2946,Z2946⟩,Z3842⟩⟩,⟨⟨⟨Z334,Z4086,Z334,Z334⟩,⟨Z1255,Z5069,Z1255,Z1255⟩,⟨(R Z2162 u34 34),(R (R Z6402 u21 21) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3211,(R Z7350 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z563 u67 67),Z4262,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1490 u21 21),Z5266,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2403 48),(R (R Z6762 u74 74) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,Z7552,Z3439,Z3439⟩⟩,⟨⟨Z739,Z4506,Z739,Z739⟩,⟨(R u96 Z1646 96),Z5704,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2724 113),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3665,Z7788,Z3665,Z3665⟩⟩,⟨⟨Z1011,Z4751,Z1011,Z1011⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨Z2991,(R Z7201 u74 74),Z2991,Z2991⟩,Z3870⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30986 ok30986)
