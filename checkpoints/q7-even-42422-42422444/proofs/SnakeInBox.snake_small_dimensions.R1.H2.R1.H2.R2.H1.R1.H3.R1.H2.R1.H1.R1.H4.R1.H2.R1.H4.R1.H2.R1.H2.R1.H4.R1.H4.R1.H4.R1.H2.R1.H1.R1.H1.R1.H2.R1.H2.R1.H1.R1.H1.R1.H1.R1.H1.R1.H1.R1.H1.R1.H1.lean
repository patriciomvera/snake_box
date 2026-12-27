import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33327 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211625) (lf 108856349081636) (lf 90117)) (node (lf 59926403915789) (lf 102265521045562) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 981886979388538938) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 134149546344456) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603750411) (lf 756694357259911184) (lf 15838576678) (lf 25840603750411)) (node (lf 31339772796951) (lf 138546787516483) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 1044909887320236040) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243499579) (lf 8707908114877520871436) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1252047977422454807) (lf 927848736091652124) (lf 9076861041537218084932) (lf 1252047977422454807)) (node (lf 8389107765) (lf 711654507863588892) (lf 8389107765) (lf 8389107765)) (node (lf 122060556427474) (lf 135247849357345) (lf 122060556427474) (lf 122060556427474)) (node (lf 3244303) (lf 9224434964440348983310) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802154638) (lf 918828892922937388) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1614019) (lf 981871586225750046) (lf 1614019) (lf 1614019)) (node (lf 1777873) (lf 630578717978099720) (lf 1777873) (lf 1777873)) (node (lf 3326259) (lf 9076861016248450646038) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3277173) (lf 1044942872669356068) (lf 1122313)) (node (lf 7449600047) (lf 138549404860488) (lf 7449600047) (lf 7449600047)) (node (lf 7583965261) (lf 1135019264605519944) (lf 7583965261) (lf 7583965261)) (node (lf 139104664576181) (lf 76969169600524) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927828394321764490) (lf 981874338628845584) (lf 891820483057057842) (lf 927828394321764490)) (node (lf 135252682399894) (lf 6862873421732043227152) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804250415303) (lf 675618011645919246) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732019293) (lf 1071934784021938190) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1253401) (lf 774706001822973982) (lf 9076843028238220197958) (lf 1253401)) (node (lf 4228341807) (lf 819740902544556060) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 1056818) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 10066624534) (lf 3408153) (lf 3408153))) (node (node (lf 29139809902597) (lf 918829992434565166) (lf 29139809902597) (lf 29139809902597)) (node (lf 47834058006599) (lf 819749698637578284) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 675614713446580232) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 3355754522) (lf 3178821) (lf 3178821)))) (node (node (node (lf 221195) (lf 3219847) (lf 16375513124) (lf 221195)) (node (lf 3288703017) (lf 954876383787122766) (lf 3288703017) (lf 3288703017)) (node (lf 133605092925651) (lf 9298276018015710412876) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684415537923153974) (lf 1125976880844144652) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 114908697059465) (lf 810737553325326360) (lf 15570108466) (lf 114908697059465)) (node (lf 12416622761) (lf 819734305474789392) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 141297310908438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243728991) (lf 1062927584633077774) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 32437673615371) (lf 954849988058832926) (lf 135255768875116) (lf 32437673615371)) (node (lf 516153) (lf 1116978477951549468) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 1157552660737228868) (lf 6376054863) (lf 6376054863)) (node (lf 3440927) (lf 1107967979624382486) (lf 3440927) (lf 3440927))) (node (node (lf 26940786663433) (lf 98966985834548) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877828) (lf 927837185985019950) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68727060930637) (lf 882780298319003656) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440973) (lf 891820483057057818) (lf 3440973) (lf 3440973)))) (node (node (node (lf 112710479093899) (lf 3506559) (lf 130849266090022) (lf 112710479093899)) (node (lf 168229171789875) (lf 981902377450422358) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311307530437) (lf 138546921832560) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554793) (lf 9076680866765797359628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14295670931) (lf 711654507528044572) (lf 8560181070686570725444) (lf 14295670931)) (node (lf 67623924949019) (lf 6862900447727854010392) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 1056794) (lf 14564384921) (lf 14564384921)) (node (lf 3219847) (lf 108861181181966) (lf 3219847) (lf 3219847))) (node (node (lf 990895282853224588) (lf 837761900606865448) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105535) (lf 7896017198347805163550) (lf 2105535) (lf 2105535)) (node (lf 778273) (lf 17248993398) (lf 778273) (lf 778273)) (node (lf 3408169) (lf 8560181045397803286550) (lf 3408169) (lf 3408169))) (node (node (lf 3154485259) (lf 963870386754863158) (lf 3154485259) (lf 3154485259)) (node (lf 130305886822541) (lf 918833288486420532) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 882780298319118344) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359067) (lf 16375513114) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3211631) (lf 130849265991716) (lf 1204363)) (node (lf 103365905588364) (lf 102265521160250) (lf 103365905588364) (lf 103365905588364)) (node (lf 131406606491791) (lf 927843786276061242) (lf 131406606491791) (lf 131406606491791)) (node (lf 16577880275) (lf 8781695088973470040072) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593105863934074890) (lf 810737552788455440) (lf 16778215462) (lf 9961593105863934074890)) (node (lf 30239992635415) (lf 13087260784) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 1125988426656464904) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067163867) (lf 9003074034455920082956) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 87421443301523) (lf 963877533110681628) (lf 9224444001326417690692) (lf 87421443301523)) (node (lf 12685107381) (lf 7895918118056491204636) (lf 12685107381) (lf 12685107381)) (node (lf 137453853434066) (lf 311329) (lf 137453853434066) (lf 137453853434066)) (node (lf 3408145) (lf 82465922433046) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627843072142) (lf 963864889196724268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 9298140884738121613342) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 5534662808028219293704) (lf 1712289) (lf 1712289)) (node (lf 3359031) (lf 9076897045045469675542) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 1126007667169984548) (lf 40134926016521)) (node (lf 131404458745999) (lf 927853684363739212) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965201) (lf 117656200593480) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 1062926485121351692) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 1135014318145765392) (lf 1062957271447273522) (lf 9346855575561)) (node (lf 3825655833) (lf 8043483056850111528976) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 78073982926862) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672658288700) (lf 882783596853886990) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330573028833030774792) (lf 810734798842003486) (lf 127557442535506) (lf 10330573028833030774792)) (node (lf 4228309023) (lf 837755300114546716) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 130849266090017) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 1071939182068531222) (lf 3522841) (lf 3522841))) (node (node (lf 1315079681179164676) (lf 963865988708352046) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 117661570228418) (lf 927836088755142700) (lf 117661570228418) (lf 117661570228418)) (node (lf 1621361844068098088) (lf 82472499068936) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3342661) (lf 129749620146202) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740152582155) (lf 3375485) (lf 1126015363751493668) (lf 24740152582155)) (node (lf 7583703081) (lf 1117005968225271886) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 1117005965742243918) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775308983) (lf 1062926485121449996) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114910844559501) (lf 89620398800920) (lf 16509747250) (lf 114910844559501)) (node (lf 16711622825) (lf 5829873772398985314328) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 1157555956185153558) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186097745982) (lf 891790796242960398) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10404224882845128286218) (lf 981874339568369694) (lf 137454926381166) (lf 10404224882845128286218)) (node (lf 499769) (lf 6641602572536254922782) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 17248600134) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 945838390623223830) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128457) (lf 954862087988478004) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 9150512897748741242926) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868428) (lf 1071931485487136776) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3457359) (lf 1107993268392067098) (lf 3457359) (lf 3457359)))) (node (node (node (lf 112711552868493) (lf 100066497421366) (lf 1044942872669356070) (lf 112711552868493)) (node (lf 64325255864371) (lf 1135024764781297750) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832804051) (lf 134151224172660) (lf 14832804051) (lf 14832804051)) (node (lf 136905775325369) (lf 8707754992490189996044) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14295670941) (lf 783715955829489692) (lf 9224263857341322543172) (lf 14295670941)) (node (lf 137451705696443) (lf 7896017195049270280216) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 141304022384666) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 127552879132686) (lf 3285391) (lf 3285391))) (node (node (lf 52228882915351) (lf 954855490918711336) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105533) (lf 7896026205547059920926) (lf 2105533) (lf 2105533)) (node (lf 729121) (lf 1157554862176436328) (lf 729121) (lf 729121)) (node (lf 3162411) (lf 9224263832052555104278) (lf 3162411) (lf 3162411))) (node (node (lf 163831125229612) (lf 1135007172595253302) (lf 163831125229612) (lf 163831125229612)) (node (lf 1062963875027648652) (lf 9297996782744185028662) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1648386740299874350) (lf 1044909887320375304) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3408225) (lf 1126015363751493658) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 409636) (lf 1597587)) (node (lf 129754989961356) (lf 113260637044808) (lf 129754989961356) (lf 129754989961356)) (node (lf 1071978771065200782) (lf 9150566947541339553850) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 68727597867093) (lf 639588115316588556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113809185431691) (lf 79169669586960) (lf 1071984262045827110) (lf 113809185431691)) (node (lf 93696104730989123407757334) (lf 136347898544195) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 88520081571852) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135045111048913114) (lf 675618011847245838) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 118208171548823) (lf 107212853608476) (lf 129755660517446) (lf 118208171548823)) (node (lf 12685058221) (lf 9297870667660967264284) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 127550328455201) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 1062931982679490582) (lf 3522833) (lf 3522833))) (node (node (lf 270361) (lf 1135001675037114412) (lf 270361) (lf 270361)) (node (lf 11953868503918762827842) (lf 9297996775047603634216) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1925315) (lf 639585917232857096) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 108856349065242) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10201727113) (lf 3375481) (lf 1062958370958917668) (lf 10201727113)) (node (lf 1071961176731410574) (lf 963882483530252364) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912791199888) (lf 136347898544200) (lf 114912791199888) (lf 114912791199888)) (node (lf 1117027414004367540) (lf 76969169682444) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 82208726765350394861289480) (lf 878287699444989976) (lf 13288128562) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 6641539514444890226704) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 891790796242821134) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245789) (lf 1062927584633061390) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416393353) (lf 837756396606275614) (lf 135254024044626) (lf 12416393353)) (node (lf 8523341855) (lf 981870486714122268) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 141303753916466) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 82466727837718) (lf 3375389) (lf 3375389))) (node (node (lf 161631296618535) (lf 95665028358190) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535120453701) (lf 1116987274044571692) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644907176) (lf 9076473698983914684424) (lf 16644907176) (lf 16644907176)) (node (lf 3293511) (lf 137447141064730) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 1071986461069115428) (lf 42333143965709)) (node (lf 11879702673) (lf 963886881576763476) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 117656200806486) (lf 1744981) (lf 1744981)) (node (lf 1117028513516011702) (lf 1062926485121548300) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674638256168252833928) (lf 963859940656201752) (lf 1126015363751493682) (lf 7674638256168252833928)) (node (lf 33539064487963) (lf 7600761203478323494936) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385289) (lf 1157560354231730198) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 1071934784022134798) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 1134996726899245086) (lf 9224444021117626990696) (lf 1286173)) (node (lf 466977) (lf 7822194193255813709854) (lf 466977) (lf 466977)) (node (lf 14967070879) (lf 1126008767151816774) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 1125982378402398230) (lf 3309861) (lf 3309861))) (node (node (lf 128104984289417) (lf 1116991674574110772) (lf 128104984289417) (lf 128104984289417)) (node (lf 59929625468941) (lf 1116988373153480750) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104127393965) (lf 882780298319020040) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277139) (lf 1044943972181000218) (lf 3277139) (lf 3277139)))) (node (node (node (lf 918828891648401546) (lf 10939777091) (lf 945864778902454310) (lf 918828891648401546)) (node (lf 11363464596172608782372) (lf 119857707090010) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 134704738771141) (lf 74769206878216) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812360920) (lf 115458116829196) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 116560313417874) (lf 878301993364799516) (lf 130855037943876) (lf 116560313417874)) (node (lf 16778772667) (lf 918817895323631640) (lf 16778772667) (lf 16778772667)) (node (lf 52232909905947) (lf 294945) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 135249460641806) (lf 3350935) (lf 3350935))) (node (node (lf 52231030431767) (lf 1116985077504344104) (lf 52231030431767) (lf 52231030431767)) (node (lf 1450145) (lf 7527109338470707314718) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 1157560360003092588) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 130851950936086) (lf 3309867) (lf 3309867))) (node (node (lf 1417261) (lf 102265520717882) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 918834387998048310) (lf 1695823) (lf 1695823)) (node (lf 16040706222) (lf 8560172030501967134728) (lf 16040706222) (lf 16040706222)) (node (lf 3514795) (lf 1126029657402867738) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 135247849472036) (lf 4630585349)) (node (lf 3288719375) (lf 119857706909768) (lf 3288719375) (lf 3288719375)) (node (lf 5436465225) (lf 102263038017594) (lf 5436465225) (lf 5436465225)) (node (lf 1675407239156768852) (lf 8781289767206029213708) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 96217938911371) (lf 927820693310562320) (lf 1126029657402867750) (lf 96217938911371)) (node (lf 135252682408119) (lf 5756068777307456864272) (lf 135252682408119) (lf 135252682408119)) (node (lf 103367511432038939215052822) (lf 1157540562351046668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298289549712696230074) (lf 9076473702282449567758) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 819742003801809042) (lf 756694358199435294) (lf 137452242026566) (lf 819742003801809042)) (node (lf 16980091053) (lf 783712105525526556) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 141303753916454) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 1125982378402201622) (lf 3277079) (lf 3277079))) (node (node (lf 1319065) (lf 819750794189783086) (lf 1319065) (lf 1319065)) (node (lf 13691822274) (lf 918826691416653864) (lf 13691822274) (lf 13691822274)) (node (lf 1597603) (lf 8559928836122088685576) (lf 1597603) (lf 1597603)) (node (lf 3473729) (lf 130849265975322) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1812045835) (lf 3473785) (lf 14093533220) (lf 1812045835)) (node (lf 3288719405) (lf 1135019267223158860) (lf 3288719405) (lf 3288719405)) (node (lf 1522263958689046594) (lf 981896876469731404) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827109511255) (lf 1044912086343516172) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849055752) (lf 774708756306296856) (lf 1071965570347876402) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7822131135164449013776) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1071934785297694734) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 882783596853903374) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 32437673631771) (lf 918823944785068062) (lf 134155988795496) (lf 32437673631771)) (node (lf 12819292335) (lf 9150566931048665137180) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 13153894433) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 945838390623125526) (lf 3490077) (lf 3490077))) (node (node (lf 26940786663461) (lf 95668451393582) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745223) (lf 8043618181331607306286) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846266603) (lf 9127018504) (lf 16846266603) (lf 16846266603)) (node (lf 3457353) (lf 115454224252954) (lf 3457353) (lf 3457353)))) (node (node (node (lf 86321394720907) (lf 3383707) (lf 108856349179942) (lf 86321394720907)) (node (lf 797232803100295312) (lf 1135023665269669972) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544200349672429731908) (lf 119855224062042) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528440393833) (lf 8560172032700990390284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537345171) (lf 1134996726496591896) (lf 1108016358136594482) (lf 10537345171)) (node (lf 4228341787) (lf 6198817661073102192664) (lf 4228341787) (lf 4228341787)) (node (lf 5973286937) (lf 17247387674) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 8707745986390446866446) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280076) (lf 774711505823563816) (lf 9224480056511715786868) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 7822203200455068467230) (lf 1564861) (lf 1564861)) (node (lf 1004422578034032798) (lf 15839010924) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227943) (lf 9076680872263355498518) (lf 3227943) (lf 3227943))) (node (node (lf 127555161366664) (lf 100066497462326) (lf 127555161366664) (lf 127555161366664)) (node (lf 114912724033677) (lf 1135002772065714222) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 1071931485487153160) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3391829) (lf 14093533210) (lf 3391829) (lf 3391829)))) (node (node (node (lf 17043571204107) (lf 734172510832263184) (lf 1107994367903711270) (lf 17043571204107)) (node (lf 16443220149) (lf 119857707204698) (lf 16443220149) (lf 16443220149)) (node (lf 16443482325) (lf 1157533965012746248) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 135249326424076) (lf 2056315) (lf 2056315))) (node (node (lf 47830836387863) (lf 107212853280796) (lf 8560235113882099269700) (lf 47830836387863)) (node (lf 4094124061) (lf 6420178592157042720796) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844770185242) (lf 129749620129825) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3514795) (lf 8781695092272004923406) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550765582) (lf 810742501865848876) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1597507) (lf 9150422816960100646942) (lf 1597507) (lf 1597507)) (node (lf 1810649) (lf 1157562559563251828) (lf 1810649) (lf 1810649)) (node (lf 3195187) (lf 8560235088593331830806) (lf 3195187) (lf 3195187))) (node (node (lf 3020201997) (lf 963872585778118714) (lf 3020201997) (lf 3020201997)) (node (lf 12322920488879407095822) (lf 981884782781349942) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 111225898279995991999184944) (lf 115457848393736) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3228003) (lf 1126034055449444378) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 311332) (lf 548869)) (node (lf 90673421238059478307602444) (lf 1116994973108994106) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131406606491847) (lf 8043699252721969889338) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846332147) (lf 135249057988616) (lf 16846332147) (lf 16846332147))) (node (node (lf 43432789794827) (lf 756683906732064784) (lf 15972810790) (lf 43432789794827)) (node (lf 34638307680295) (lf 138551552344176) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587159) (lf 1157552656710696968) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702429936701104186) (lf 9003056020057410568204) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1252047979033067543) (lf 954852741669879836) (lf 9224434994127162933316) (lf 1252047979033067543)) (node (lf 4094009373) (lf 7526983236581629083676) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051474) (lf 17247387686) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260687) (lf 9003083042754686468110) (lf 3260687) (lf 3260687))) (node (node (lf 999887088878010510) (lf 927836092177694764) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1630403) (lf 8043744273325080887326) (lf 1630403) (lf 1630403)) (node (lf 2105561) (lf 7231754255613330292744) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 9003083047152732979222) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13745036271621) (lf 3309941) (lf 1062957271447273508) (lf 13745036271621)) (node (lf 7449468943) (lf 138551552344136) (lf 7449468943) (lf 7449468943)) (node (lf 5436448785) (lf 112158642372680) (lf 5436448785) (lf 5436448785)) (node (lf 134706483601589) (lf 882782497342177292) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 927837190414786698) (lf 89619862257680) (lf 13153894450) (lf 927837190414786698)) (node (lf 1515577) (lf 5829873768000938803216) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 78067540377614) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019261) (lf 1125977980355690510) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 48929945346057) (lf 878296495940796446) (lf 9224416980828165046342) (lf 48929945346057)) (node (lf 4228341791) (lf 837755297430192156) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 2105394) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 945838390623109142) (lf 3424537) (lf 3424537))) (node (node (lf 29140078338053) (lf 927837191689322542) (lf 29140078338053) (lf 29140078338053)) (node (lf 1468216364308684866) (lf 8043618180232095678508) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 62129453998121) (lf 675614714251886600) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 108856349081626) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597722763) (lf 3244411) (lf 16509747236) (lf 9597722763)) (node (lf 3288702993) (lf 963883580894396494) (lf 3288702993) (lf 3288702993)) (node (lf 133605361377491) (lf 1117004866230616140) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684412239320891446) (lf 891789696731234316) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 114910844559503) (lf 819744752580083736) (lf 15838576690) (lf 114910844559503)) (node (lf 12416622745) (lf 8043618164838932889616) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 882787994900373526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975227999) (lf 1071934784022036494) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50029859659787) (lf 954870333990141982) (lf 137454792163436) (lf 50029859659787)) (node (lf 516145) (lf 6346436652957855711262) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 1062957271447273505) (lf 8523604055) (lf 8523604055)) (node (lf 3473695) (lf 882787994900512790) (lf 3473695) (lf 3473695))) (node (node (lf 31338833174537) (lf 918833290969448500) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 95665028399150) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930605) (lf 891787497707962376) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457357) (lf 13153894426) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112711552835723) (lf 3539327) (lf 135247849472038) (lf 112711552835723)) (node (lf 168229171806259) (lf 981902379597906006) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368595) (lf 1135043453995942008) (lf 14564368595) (lf 14564368595)) (node (lf 136905775554777) (lf 9224254819355742208012) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12147990681) (lf 878288799225069596) (lf 8707755023276515573828) (lf 12147990681)) (node (lf 8254873627) (lf 8043492068447412797464) (lf 8254873627) (lf 8254873627)) (node (lf 16711885013) (lf 2105370) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 8781541969884674048014) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 92369916067880) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 8043591150937750011934) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 17249026170) (lf 761945) (lf 761945)) (node (lf 3424553) (lf 8707754997987748134934) (lf 3424553) (lf 3424553))) (node (node (lf 3959791627) (lf 981884785264377910) (lf 3959791627) (lf 3959791627)) (node (lf 130306960629901) (lf 98964503134260) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856700463) (lf 891787497708077064) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539291) (lf 16509747226) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335435) (lf 3244399) (lf 134148203528228) (lf 1335435)) (node (lf 129754989985965) (lf 102263037648954) (lf 129754989985965) (lf 129754989985965)) (node (lf 1071978771065200838) (lf 8043735281518988918842) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16846315731) (lf 9003056017858387312648) (lf 16846315731) (lf 16846315731))) (node (node (lf 9961593105864873598986) (lf 819744752043212816) (lf 1108000964973576230) (lf 9961593105864873598986)) (node (lf 65424633258023) (lf 1135043456478969976) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470487) (lf 639588115115261964) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067032763) (lf 9224434963340837355532) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100615582834835) (lf 981874339434151964) (lf 9224480030123436720196) (lf 100615582834835)) (node (lf 12685107373) (lf 8043492070646436053020) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 1318950) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 82466727739414) (lf 3440913) (lf 3440913))) (node (node (lf 1318945) (lf 981879287706239020) (lf 1318945) (lf 1318945)) (node (lf 42336097181701) (lf 981871588641816606) (lf 42336097181701) (lf 42336097181701)) (node (lf 9445732885817342951584) (lf 639585915622244360) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506487) (lf 9224480004834669281302) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926082057) (lf 3277175) (lf 13288128548) (lf 40134926082057)) (node (lf 104465417232526) (lf 927853686511222860) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448525) (lf 1135026961187029064) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 1071933684510310412) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898509) (lf 89619862372368) (lf 1071964470836232242) (lf 44531361898509)) (node (lf 8120639543) (lf 6198817656675055681552) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 141296773939214) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672121417788) (lf 891790796242845710) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893321) (lf 878300893987373086) (lf 129756465823826) (lf 10268893321)) (node (lf 8523341879) (lf 9150422815860589019164) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 141303216980018) (lf 16980353237) (lf 16980353237)) (node (lf 3244315) (lf 1098960780235407382) (lf 3244315) (lf 3244315))) (node (node (lf 1315079681447600132) (lf 963865983540813870) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13826056386) (lf 927836089694666796) (lf 13826056386) (lf 13826056386)) (node (lf 1621357445551554600) (lf 7748308125674411048968) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162439) (lf 130849265991706) (lf 3162439) (lf 3162439)))) (node (node (node (lf 15944059559941) (lf 3391869) (lf 1062977062656868388) (lf 15944059559941)) (node (lf 7583703057) (lf 1135020366734786638) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 1135023662652325972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805995245751) (lf 1071933684510408716) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6493974569610265067656) (lf 918823944382414872) (lf 16778215474) (lf 6493974569610265067656)) (node (lf 16711622809) (lf 6346382606463792283672) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 1157559254720086038) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711701987074490430) (lf 9529868302) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10404369013426501156891) (lf 89620801781790) (lf 135256305746036) (lf 10404369013426501156891)) (node (lf 499761) (lf 6862963501421172195358) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 1157552660871446598) (lf 8523603999) (lf 8523603999)) (node (lf 3195173) (lf 1062931982679687190) (lf 3195173) (lf 3195173))) (node (node (lf 89464347826477860678582308) (lf 963869287243235380) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 59928820162629) (lf 9298086850338686091310) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441399271468) (lf 1107960283042971656) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3162451) (lf 1126007667169984538) (lf 3162451) (lf 3162451)))) (node (node (node (lf 112711552966797) (lf 102265520676922) (lf 1071964470836232230) (lf 112711552966797)) (node (lf 33538661834789) (lf 1135024766928781398) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319301) (lf 137449759055994) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641238745) (lf 8781541968785162420236) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 98966516727954) (lf 878297595318222876) (lf 115461874925636) (lf 98966516727954)) (node (lf 137451705696443) (lf 7896026202248525037592) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978131) (lf 2550431777) (lf 67626206978131) (lf 67626206978131)) (node (lf 3293443) (lf 129751902421006) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915343) (lf 963862690173468712) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 8043600158137004769310) (lf 1515697) (lf 1515697)) (node (lf 663585) (lf 1157559260223012968) (lf 663585) (lf 663585)) (node (lf 3195179) (lf 115458787917846) (lf 3195179) (lf 3195179))) (node (node (lf 163830319906826) (lf 100066497904694) (lf 163830319906826) (lf 163830319906826)) (node (lf 1062970472298815628) (lf 837769594705231926) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040935630) (lf 1071931485487251464) (lf 16040935630) (lf 16040935630)) (node (lf 3440993) (lf 1071984262045827098) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 106663500726410) (lf 3408241) (lf 115454224252964) (lf 106663500726410)) (node (lf 1062952877965025420) (lf 113262784528456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1071978770998018190) (lf 9298140900131284402234) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 639588115450806284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938927759) (lf 918823943845543952) (lf 1108013059601661990) (lf 96217938927759)) (node (lf 135802102669463) (lf 138549404876924) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907479) (lf 882782497342234636) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135045111048913082) (lf 675618012786769934) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 118209782161559) (lf 1116982328255512604) (lf 130855172161606) (lf 118209782161559)) (node (lf 12685058205) (lf 711654511487467548) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 141303082745894) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 1071939182068449302) (lf 3162391) (lf 3162391))) (node (node (lf 270353) (lf 94568939765804) (lf 270353) (lf 270353)) (node (lf 11953832472922519257092) (lf 837761898123837480) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925283) (lf 7231763262812585050120) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 294938) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11275468937) (lf 3408249) (lf 1071965570347876388) (lf 11275468937)) (node (lf 1071961176731410574) (lf 981896879892283468) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1728595) (lf 138546921832520) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 882782497342259212) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 82209907356971112272592904) (lf 734173610880778264) (lf 945864778902454322) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 6862900443329807499280) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 9529729038) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245757) (lf 1071934784022020110) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14563877001) (lf 878304192522305566) (lf 137453047332946) (lf 14563877001)) (node (lf 12819325111) (lf 918820094346887196) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 137447141163041) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 882787994900414486) (lf 3391773) (lf 3391773))) (node (node (lf 161631833489447) (lf 1116988376039227438) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166964805) (lf 1135001672554086444) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908904) (lf 9224047651573859532808) (lf 1908904) (lf 1908904)) (node (lf 3342663) (lf 107756703334426) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 1126029657402867748) (lf 42334217707533)) (node (lf 11879686313) (lf 981901277938794580) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369477) (lf 1135024762298269782) (lf 48933972369477) (lf 48933972369477)) (node (lf 136356019486902) (lf 1098955282677383180) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1237139) (lf 981874339165716504) (lf 1071984262045827122) (lf 1237139)) (node (lf 4094124059) (lf 8043483061248158040088) (lf 4094124059) (lf 4094124059)) (node (lf 8120901717) (lf 1157562553255018518) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 7305793436785970806798) (lf 1056889) (lf 1056889))) (node (node (lf 33537051025421) (lf 1134993975838007326) (lf 9224471044914414518380) (lf 33537051025421)) (node (lf 1056825) (lf 8043555122140730982430) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 17248698450) (lf 14967038159) (lf 14967038159)) (node (lf 3326245) (lf 7305793441184017317910) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160329) (lf 1135006073083625524) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504204) (lf 1135002771931398190) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 138554371817676) (lf 891787497707978760) (lf 138554371817676) (lf 138554371817676)) (node (lf 3293523) (lf 1062958370958917658) (lf 3293523) (lf 3293523)))) (node (node (node (lf 918828892453707914) (lf 734170311808974864) (lf 1044943972181000230) (lf 918828892453707914)) (node (lf 11363716799950966136882) (lf 1117012565295038554) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14564368581) (lf 74769341095944) (lf 14564368581) (lf 14564368581)) (node (lf 9445854497302812229816) (lf 127552744914956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116560313417880) (lf 837759151358033948) (lf 134153572876356) (lf 116560313417880)) (node (lf 1548349) (lf 83571340345368) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 1318948) (lf 67626072694811) (lf 67626072694811)) (node (lf 3416479) (lf 137448483930126) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431759) (lf 1134999476013858856) (lf 52231030431759) (lf 52231030431759)) (node (lf 2105521) (lf 7822257243650597011486) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 1157559260625666158) (lf 1827025) (lf 1827025)) (node (lf 3326251) (lf 134150485868566) (lf 3326251) (lf 3326251))) (node (node (lf 3288703013) (lf 918836589504331834) (lf 3288703013) (lf 3288703013)) (node (lf 61028331806735) (lf 954863185017077814) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344681134) (lf 8781532959386884407304) (lf 131407344681134) (lf 131407344681134)) (node (lf 3539297) (lf 1099009158747635738) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 2483134469) (lf 3506545) (lf 137447141163044) (lf 2483134469)) (node (lf 4228243495) (lf 10939662408) (lf 4228243495) (lf 4228243495)) (node (lf 7583965263) (lf 9298276008120105762874) (lf 7583965263) (lf 7583965263)) (node (lf 1675407239156768820) (lf 7231799293808627335180) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 113810124955787) (lf 954852740864573456) (lf 1099009158747635750) (lf 113810124955787)) (node (lf 1107989974287310998) (lf 5829855753602429288464) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748167) (lf 1062926485121409036) (lf 119311441748167) (lf 119311441748167)) (node (lf 1130536563082215610) (lf 9529671694) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 963857191877664914) (lf 756691603313459230) (lf 8781596043866528170054) (lf 963857191877664914)) (node (lf 16980091037) (lf 8043591149838238384156) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 141304022384678) (lf 8389369933) (lf 8389369933)) (node (lf 3293463) (lf 82465922514966) (lf 3293463) (lf 3293463))) (node (node (lf 1319057) (lf 837765199141748782) (lf 1319057) (lf 1319057)) (node (lf 14228693186) (lf 9298140890235679752232) (lf 14228693186) (lf 14228693186)) (node (lf 133056612024482) (lf 8781289765007005958152) (lf 133056612024482) (lf 133056612024482)) (node (lf 3506497) (lf 134148203511834) (lf 3506497) (lf 3506497)))) (node (node (node (lf 106507) (lf 3506553) (lf 15570108452) (lf 106507)) (node (lf 3288719401) (lf 1135019269370642508) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157712302146) (lf 9150566957436944203852) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827109511223) (lf 1062926485121433612) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 79724190736521) (lf 878296495538143256) (lf 1107994367903711282) (lf 79724190736521)) (node (lf 12416639145) (lf 8043492064049366286352) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 1157562552718147598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 891790796242862094) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 50029859676187) (lf 918841536971112478) (lf 135255500439656) (lf 50029859676187)) (node (lf 12819292319) (lf 9298140883638609985564) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 13154656324) (lf 6376087631) (lf 6376087631)) (node (lf 3522845) (lf 1044917583901671446) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174565) (lf 95665967882286) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 837765195719196718) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846282987) (lf 1044909887320178696) (lf 16846282987) (lf 16846282987)) (node (lf 3490121) (lf 129749620244506) (lf 3490121) (lf 3490121)))) (node (node (node (lf 95117487743115) (lf 3408255) (lf 409638) (lf 95117487743115)) (node (lf 32439284441139) (lf 1135023667417153620) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262711230546) (lf 9298276025712291807322) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643749955258445950812216) (lf 8707745985290935238668) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147957907) (lf 89620399243288) (lf 1108019656671526962) (lf 12147957907)) (node (lf 8254906427) (lf 6346391613663047041048) (lf 8254906427) (lf 8254906427)) (node (lf 8120901657) (lf 108856349040666) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 8781532962685419290638) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958028) (lf 783718705078321192) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564857) (lf 6715425577628246376478) (lf 1564857) (lf 1564857)) (node (lf 778333) (lf 17248911468) (lf 778333) (lf 778333)) (node (lf 3260711) (lf 9224254824853300346902) (lf 3260711) (lf 3260711))) (node (node (lf 127555698237576) (lf 918834390481076278) (lf 127555698237576) (lf 127555698237576)) (node (lf 130306155323533) (lf 7896026217641687826484) (lf 130306155323533) (lf 130306155323533)) (node (lf 138554371571884) (lf 1098953083654029320) (lf 138554371571884) (lf 138554371571884)) (node (lf 3424597) (lf 15570108442) (lf 3424597) (lf 3424597)))) (node (node (node (lf 25840603766799) (lf 734173610343907344) (lf 1126008766681628710) (lf 25840603766799)) (node (lf 134153036562613) (lf 136350381572208) (lf 134153036562613) (lf 134153036562613)) (node (lf 16443416773) (lf 10805641224) (lf 16443416773) (lf 16443416773)) (node (lf 69827377979483) (lf 137448349712396) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47832447000599) (lf 918823944650850332) (lf 9076743947946906239044) (lf 47832447000599)) (node (lf 8389107771) (lf 6641539521041959993372) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 141303082745892) (lf 138003542139091) (lf 138003542139091)) (node (lf 3547567) (lf 9003056021156922195982) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 819749701120606252) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 9297996769550045495326) (lf 565315) (lf 565315)) (node (lf 1810641) (lf 1126035157578367094) (lf 1810641) (lf 1810641)) (node (lf 3227955) (lf 8707809041183276679190) (lf 3227955) (lf 3227955))) (node (node (lf 7315234853) (lf 981886984287633466) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 100064014762038) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991998988336) (lf 127552476479496) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3260771) (lf 1126035154961088538) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 548875) (lf 3178861) (lf 115454224154660) (lf 548875)) (node (lf 130304007577741) (lf 1116994970222878778) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439662223) (lf 918836587021303866) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443662547) (lf 9224317867551502254088) (lf 16443662547) (lf 16443662547))) (node (node (lf 43433863667727) (lf 774708755769425936) (lf 16375513126) (lf 43433863667727)) (node (lf 34638307680279) (lf 10939777136) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426915254343) (lf 1157554855733985288) (lf 65426915254343) (lf 65426915254343)) (node (lf 1702428837122097210) (lf 9076842996352382992396) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10256777044239291973655) (lf 954870333855924252) (lf 9003083072441500418116) (lf 10256777044239291973655)) (node (lf 8389107757) (lf 7600770212876601507868) (lf 8389107757) (lf 8389107757)) (node (lf 137453853442267) (lf 107756703236129) (lf 137453853442267) (lf 137453853442267)) (node (lf 3293455) (lf 9076870019049658892302) (lf 3293455) (lf 3293455))) (node (node (lf 999903581619609750) (lf 927848737165393964) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1728707) (lf 981871587702292510) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 8559919828922833928200) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 9076870023447705403414) (lf 3424565) (lf 3424565)))) (node (node (node (lf 22541666230281) (lf 3162487) (lf 1071964470836232228) (lf 22541666230281)) (node (lf 61026049777679) (lf 10939777096) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 113257214492744) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 9395453964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837191354310794) (lf 1116982327450206224) (lf 945863679390810162) (lf 927837191354310794)) (node (lf 3825655861) (lf 6862891436130552741904) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 78067741761550) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658419804) (lf 78067876003854) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330573028833030774806) (lf 783715955963707422) (lf 9224434995226674561094) (lf 10330573028833030774806)) (node (lf 8523341883) (lf 7527109337371195686940) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 141302814277682) (lf 16980353243) (lf 16980353243)) (node (lf 3473689) (lf 1044917583901655062) (lf 3473689) (lf 3473689))) (node (node (lf 1315079681447624741) (lf 927848737299611694) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762355195970) (lf 918828887084433452) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 66527500509225) (lf 7231799291609604079624) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260741) (lf 311322) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9530605707) (lf 3277179) (lf 16778215460) (lf 9530605707)) (node (lf 7583703085) (lf 981897979403911246) (lf 7583703085) (lf 7583703085)) (node (lf 120410953375891) (lf 1135019264740130892) (lf 120410953375891) (lf 120410953375891)) (node (lf 1684415537855774774) (lf 9395552268) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 97316510998665) (lf 837759151089598488) (lf 15972810802) (lf 97316510998665)) (node (lf 16711622837) (lf 918813497277120528) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 10066599958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634747966) (lf 1098956382188912654) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 50031738740763) (lf 963859941058854942) (lf 134156391448686) (lf 50031738740763)) (node (lf 516129) (lf 6641584558137745408030) (lf 516129) (lf 516129)) (node (lf 6376054815) (lf 1157554859760517188) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 891795194289471510) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 927840490224205876) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 95665967923246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722466349) (lf 9127100424) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490125) (lf 945863679390810138) (lf 3490125) (lf 3490125)))) (node (node (node (lf 95118293082253) (lf 94568939282476) (lf 891820483057057830) (lf 95118293082253)) (node (lf 1482805) (lf 117658683834454) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 2105377) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554745) (lf 108861046964236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295474329) (lf 756694358065217564) (lf 9002902928456405270596) (lf 14295474329)) (node (lf 94905178124558541550665754) (lf 7822176175558769311768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 141303619682330) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 9224263827654508593166) (lf 3252619) (lf 3252619))) (node (node (lf 17044242358287) (lf 918826693899681832) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 6863008537417445982238) (lf 1548465) (lf 1548465)) (node (lf 761889) (lf 1157554860700041298) (lf 761889) (lf 761889)) (node (lf 3506473) (lf 9002902903167637831702) (lf 3506473) (lf 3506473))) (node (node (lf 3959808011) (lf 100066497790006) (lf 3959808011) (lf 3959808011)) (node (lf 1062970472298815684) (lf 8043618185729653817398) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826438094895) (lf 9127215112) (lf 69826438094895) (lf 69826438094895)) (node (lf 3318163) (lf 16778215450) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 135247849373732) (lf 1597579)) (node (lf 129754184654988) (lf 112161125400648) (lf 129754184654988) (lf 129754184654988)) (node (lf 999913480378695822) (lf 8043744288718243676218) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1126035163149394130) (lf 9076842994153359736840) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 87420906365067) (lf 837759150552727568) (lf 1126015363751493670) (lf 87420906365067)) (node (lf 65424633258007) (lf 1135043453861691459) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 675616912134291468) (lf 65426781003847) (lf 65426781003847)) (node (lf 138005018534075) (lf 9076870017950147264524) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 118207768879251) (lf 981870486714081308) (lf 115462009143366) (lf 118207768879251)) (node (lf 12685107357) (lf 711654510547943452) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 1056806) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 10066542614) (lf 3457297) (lf 3457297))) (node (node (lf 270367) (lf 94568939651116) (lf 270367) (lf 270367)) (node (lf 46734143692805) (lf 86869875228702) (lf 46734143692805) (lf 46734143692805)) (node (lf 2900034) (lf 639585916293333000) (lf 2900034) (lf 2900034)) (node (lf 3522871) (lf 2550431770) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92919001391241) (lf 3309943) (lf 945864778902454308) (lf 92919001391241)) (node (lf 130854635831471) (lf 954875282128011340) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027448465) (lf 119855223881800) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 1125976880844062732) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 44531361898505) (lf 79173293465616) (lf 1107993268392067122) (lf 44531361898505)) (node (lf 3825639465) (lf 6346391609265000529936) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 78068681285646) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 9529753614) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416393367) (lf 819744752982736926) (lf 130855977467986) (lf 12416393367)) (node (lf 4228243487) (lf 9297996768450533867548) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 141303619682354) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 1107967979624366102) (lf 3277083) (lf 3277083))) (node (node (lf 30239724216359) (lf 981880387217866798) (lf 30239724216359) (lf 30239724216359)) (node (lf 14362927298) (lf 94566456623148) (lf 14362927298) (lf 14362927298)) (node (lf 1621361843598065704) (lf 8559964864919107715080) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3211591) (lf 134148203528218) (lf 3211591) (lf 3211591)))) (node (node (node (lf 24740152582149) (lf 3416479) (lf 1071984262045827108) (lf 24740152582149)) (node (lf 11879702701) (lf 1135020368882270286) (lf 11879702701) (lf 11879702701)) (node (lf 8929206032956583854226) (lf 116556689178708) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136356019716310) (lf 882782497342373900) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 7674638256168252850316) (lf 927831143637172248) (lf 1062964968028782642) (lf 7674638256168252850316)) (node (lf 9150418326558640242840) (lf 6420169582758764707864) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901719) (lf 1107967979624341526) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 1044913185855258638) (lf 2105473) (lf 2105473))) (node (node (lf 10404369013426366930954) (lf 1116982328389730334) (lf 9076870056433054236754) (lf 10404369013426366930954)) (node (lf 499745) (lf 774706002158518302) (lf 499745) (lf 499745)) (node (lf 14967070935) (lf 1157554859894734918) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 1071939182068645910) (lf 3227941) (lf 3227941))) (node (node (lf 89464347826477860678582280) (lf 981883685752750132) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388872717) (lf 927837189206294574) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1125974681820889096) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195219) (lf 13288128538) (lf 3195219) (lf 3195219)))) (node (node (node (lf 774704907479523466) (lf 117658683621443) (lf 1107993268392067110) (lf 774704907479523466)) (node (lf 64325524299827) (lf 117658683949142) (lf 64325524299827) (lf 64325524299827)) (node (lf 14295916741) (lf 630578723279699976) (lf 14295916741) (lf 14295916741)) (node (lf 136905641238713) (lf 9076689873965052117004) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 116558702772370) (lf 810737553593761820) (lf 127556503011396) (lf 116558702772370)) (node (lf 137451705696443) (lf 819738703521300504) (lf 137451705696443) (lf 137451705696443)) (node (lf 51133398278171) (lf 3355738145) (lf 51133398278171) (lf 51133398278171)) (node (lf 3318163) (lf 130851414065166) (lf 3318163) (lf 3318163))) (node (node (lf 52231030431771) (lf 981877088682983464) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 819742002056183838) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 1157562558757945448) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244331) (lf 127553416003606) (lf 3244331) (lf 3244331))) (node (node (lf 163831125213194) (lf 100064014393398) (lf 163831125213194) (lf 163831125213194)) (node (lf 1062970472097415308) (lf 963870381587365942) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040935598) (lf 1107960283043086344) (lf 16040935598) (lf 16040935598)) (node (lf 3473761) (lf 1071986461069115418) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 872488965) (lf 3441009) (lf 127550328553508) (lf 872488965)) (node (lf 1433647) (lf 117658683621448) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 981886981804605498) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 8559928838321111941132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124972175) (lf 918813493921603600) (lf 1071986461069115430) (lf 113810124972175)) (node (lf 135802505322647) (lf 138546921832515) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 10805673996) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135045111048782010) (lf 7231799294908138962958) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 100615985488019) (lf 1134996726765027356) (lf 134153707094086) (lf 100615985488019)) (node (lf 16980091061) (lf 6862963500321660567580) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 130849265991713) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 1098960780235325462) (lf 3211543) (lf 3211543))) (node (node (lf 1319071) (lf 810743601377476654) (lf 1319071) (lf 1319071)) (node (lf 11953868501719538221060) (lf 981877083783888936) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990851) (lf 78074452492296) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 115454224138266) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11275534473) (lf 3424633) (lf 1107994367903711268) (lf 11275534473)) (node (lf 130854635823246) (lf 112161125695564) (lf 130854635823246) (lf 130854635823246)) (node (lf 50033618231379) (lf 927853681880711244) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982617780) (lf 891789696731217932) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 82209907429036952849072140) (lf 878288798956634136) (lf 1044943972181000242) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 711647910793822224) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 17248141326) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067180221) (lf 1107963581577854990) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7969822190145161576584) (lf 89620801454110) (lf 129757942218856) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 8043735265026314502172) (lf 12819325103) (lf 12819325103)) (node (lf 9298154428528259072156) (lf 141304022384690) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3440925) (lf 891795194289373206) (lf 3440925) (lf 3440925))) (node (node (lf 161631833538599) (lf 1116988373153112110) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259987013) (lf 7600878309163263246382) (lf 57729259987013) (lf 57729259987013)) (node (lf 16644907176) (lf 74770146344968) (lf 16644907176) (lf 16644907176)) (node (lf 3408201) (lf 108856349179930) (lf 3408201) (lf 3408201)))) (node (node (node (lf 42333143932933) (lf 3539325) (lf 1108016358136594468) (lf 42333143932933)) (node (lf 11879686289) (lf 116559172206676) (lf 11879686289) (lf 11879686289)) (node (lf 51132995625029) (lf 1117012562409291866) (lf 51132995625029) (lf 51132995625029)) (node (lf 135805928128694) (lf 1125976880844259340) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1728659) (lf 89620399128600) (lf 1108013059601662002) (lf 1728659)) (node (lf 67624059232283) (lf 9297861658262689251352) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 2416189466) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 107761669537806) (lf 1056881) (lf 1056881))) (node (node (lf 51129237069837) (lf 1135014319085289502) (lf 9076897093423981297774) (lf 51129237069837)) (node (lf 401441) (lf 6715398556030482104350) (lf 401441) (lf 401441)) (node (lf 14967038111) (lf 15570575464) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 107762206408726) (lf 3162407) (lf 3162407))) (node (node (lf 101166882300040) (lf 98966986276916) (lf 101166882300040) (lf 101166882300040)) (node (lf 100344827939109294114897932) (lf 95665968250926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138554371817644) (lf 9127116808) (lf 138554371817644) (lf 138554371817644)) (node (lf 3342675) (lf 1107994367903711258) (lf 3342675) (lf 3342675)))) (node (node (node (lf 918828892453732493) (lf 684626312694005776) (lf 1071965570347876390) (lf 918828892453732493)) (node (lf 11363716799950966136868) (lf 1117012562409111619) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443449557) (lf 74775448043528) (lf 16443449557) (lf 16443449557)) (node (lf 9445854497302006923448) (lf 129751768203276) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237015) (lf 837755297094647836) (lf 135253084520516) (lf 1237015)) (node (lf 4094124085) (lf 6198817663272125448220) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185298) (lf 2105380) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3449251) (lf 9076743918260092289038) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 92369916510248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 8043618172535514284062) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 1157560360137310318) (lf 2105567) (lf 2105567)) (node (lf 3506477) (lf 135249997512726) (lf 3506477) (lf 3506477))) (node (node (lf 7315267629) (lf 927843788759089210) (lf 7315267629) (lf 7315267629)) (node (lf 61028197523471) (lf 963870384271835190) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 9076680864566774104072) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162467) (lf 1108016358136594458) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 4630618117) (lf 3539313) (lf 891820483057057828) (lf 4630618117)) (node (lf 3154436111) (lf 136350381572168) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 1116994970625966138) (lf 5436465169) (lf 5436465169)) (node (lf 1675405039931916340) (lf 82472767504396) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113811198828687) (lf 954842291477438480) (lf 1108016358136594470) (lf 113811198828687)) (node (lf 135252279746710) (lf 6346364587667236257808) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804250415315) (lf 1157554856002420748) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 945833992576516110) (lf 2072701) (lf 2072701))) (node (node (lf 963870386017198226) (lf 878294296917508126) (lf 9076743949046417866822) (lf 963870386017198226)) (node (lf 1564735) (lf 6863008536317934354460) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 108856349179937) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 82466727821334) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 837765192699297838) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561924366530) (lf 981877086199955496) (lf 116561924366530) (lf 116561924366530)) (node (lf 1908841) (lf 675614712641273864) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 135247849357338) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1812062219) (lf 3539321) (lf 15838576676) (lf 1812062219)) (node (lf 3288719377) (lf 112161125810252) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846519874) (lf 981896877409255500) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528440148023) (lf 1071933684510392332) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059469) (lf 783715955561054232) (lf 1126008766681628722) (lf 114908697059469)) (node (lf 12416639129) (lf 711647913478176784) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 82465788272662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872510601273245884) (lf 9529769998) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 50029725442059) (lf 927831144039825438) (lf 130857722298476) (lf 50029725442059)) (node (lf 12819226783) (lf 981870489130188828) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 13154394180) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 1071939182068547606) (lf 3359007) (lf 3359007))) (node (node (lf 22542605918217) (lf 819754099167117364) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 9297996778346138517550) (lf 57730333745221) (lf 57730333745221)) (node (lf 137454927315179) (lf 74769341120520) (lf 137454927315179) (lf 137454927315179)) (node (lf 3539273) (lf 134148203626522) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112709673787531) (lf 3441023) (lf 115454224252966) (lf 112709673787531)) (node (lf 1378133375436881971) (lf 116559172321364) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12544308436063486623812) (lf 1117012562812010586) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 113643749955258445145505848) (lf 8781532961585907662860) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14295441555) (lf 83571339976728) (lf 1126034055449444402) (lf 14295441555)) (node (lf 3959840795) (lf 6420178589958019465240) (lf 3959840795) (lf 3959840795)) (node (lf 14564384981) (lf 270362) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 9076680867865308987406) (lf 3187075) (lf 3187075))) (node (node (lf 12684861581) (lf 810740302842593320) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 6862999530218191224862) (lf 1564849) (lf 1564849)) (node (lf 778329) (lf 17248927854) (lf 778329) (lf 778329)) (node (lf 3309863) (lf 108861718052886) (lf 3309863) (lf 3309863))) (node (node (lf 1044936280432255112) (lf 927841589735833654) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 130306960629957) (lf 819754096684089396) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1107960283042988040) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 15838576666) (lf 3359063) (lf 3359063)))) (node (node (node (lf 43432789811215) (lf 711647910458277904) (lf 14093533222) (lf 43432789811215)) (node (lf 1499191) (lf 136347495825475) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 17248092168) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979451) (lf 8560235083095773691916) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447049751) (lf 918841536836894748) (lf 8707908145663846449220) (lf 47832447049751)) (node (lf 4094074925) (lf 6715326497336932417564) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 134151224066084) (lf 138003676356819) (lf 138003676356819)) (node (lf 3383707) (lf 9224416950041839468558) (lf 3383707) (lf 3383707))) (node (node (lf 122606218043535) (lf 837764099630121004) (lf 122606218043535) (lf 122606218043535)) (node (lf 581699) (lf 837756400565698590) (lf 581699) (lf 581699)) (node (lf 2105565) (lf 630578717038575624) (lf 2105565) (lf 2105565)) (node (lf 3277107) (lf 8781596017478249103382) (lf 3277107) (lf 3277107))) (node (node (lf 7315365933) (lf 981886979388497978) (lf 7315365933) (lf 7315365933)) (node (lf 131405666967751) (lf 1116992771602710582) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 129751499767816) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3309923) (lf 3355754532) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 141841429250052) (lf 3244397) (lf 127550328455204) (lf 141841429250052)) (node (lf 130304812884109) (lf 1135009371618508858) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 927843785336537146) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846348531) (lf 8707908112678497615880) (lf 16846348531) (lf 16846348531))) (node (node (lf 9961448981879765196810) (lf 783715955024183312) (lf 16509747238) (lf 9961448981879765196810)) (node (lf 65425170161715) (lf 8456634435) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426915254295) (lf 1157559253780561928) (lf 65426915254295) (lf 65426915254295)) (node (lf 1702429936633724986) (lf 8781713105571002810380) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1252047979033116695) (lf 963859940924637212) (lf 9076870048736472842308) (lf 1252047979033116695)) (node (lf 8389107741) (lf 7822131141761518780444) (lf 8389107741) (lf 8389107741)) (node (lf 137453719216338) (lf 108856349081633) (lf 137453719216338) (lf 137453719216338)) (node (lf 3375377) (lf 82465788215318) (lf 3375377) (lf 3375377))) (node (node (lf 999903581619609742) (lf 954857689941966892) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1613893) (lf 9150566932148176764958) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 8707493781512778776584) (lf 2105553) (lf 2105553)) (node (lf 3506485) (lf 9224443976037650251798) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40133852274697) (lf 3211639) (lf 1107993268392067108) (lf 40133852274697)) (node (lf 131403519221903) (lf 8456306755) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416017) (lf 113258154016840) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 945832893064888332) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 1044942872669356082) (lf 1187857)) (node (lf 3825655849) (lf 7895909104260166680592) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631495) (lf 78073982910478) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658419772) (lf 78068681310222) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210760) (lf 810737553727979550) (lf 9224480031222948347974) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 8043618171436002656284) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 141303082745906) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 1062931982679572502) (lf 3490073) (lf 3490073))) (node (node (lf 1315075283132653572) (lf 954858789453594670) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1468220762757849154) (lf 918828890439909420) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1621361844068098120) (lf 7305586267904576503816) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3293509) (lf 115454224154650) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155085) (lf 3342715) (lf 1108000964973576228) (lf 1155085)) (node (lf 3288670225) (lf 113260637323342) (lf 3288670225) (lf 3288670225)) (node (lf 133605092909203) (lf 1117005965339525198) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775538359) (lf 1044912086343532556) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 114908697043081) (lf 878304192119652376) (lf 16375513138) (lf 114908697043081)) (node (lf 12416524441) (lf 79173293834256) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 17248206870) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 882783596854001678) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738707979) (lf 963877533244899358) (lf 135255903092846) (lf 50031738707979)) (node (lf 1056831) (lf 756691603649003550) (lf 1056831) (lf 1056831)) (node (lf 8523604047) (lf 1157559257807093828) (lf 8523604047) (lf 8523604047)) (node (lf 3522847) (lf 10066739222) (lf 3522847) (lf 3522847))) (node (node (lf 57727112224777) (lf 927848737702264884) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 918829989951537198) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792233005) (lf 1044909887320260616) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359055) (lf 1062957271447273498) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112710479126669) (lf 95668450910254) (lf 13153894438) (lf 112710479126669)) (node (lf 31339638579237) (lf 1117010366271782998) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206611) (lf 141303619682337) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775456441) (lf 8560181039900245147660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295670937) (lf 774708756574732316) (lf 9076689904751377694788) (lf 14295670937)) (node (lf 12752224443) (lf 6715425574329711493144) (lf 12752224443) (lf 12752224443)) (node (lf 16711884953) (lf 141303753916442) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 115458251046926) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870935) (lf 927833893154439208) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 819741998432305182) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 1157560358258262098) (lf 1056857) (lf 1056857)) (node (lf 3522857) (lf 9076689879462610255894) (lf 3522857) (lf 3522857))) (node (node (lf 1342104577880981514) (lf 1116992774085738550) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 990906280989720716) (lf 9150422830154240180278) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1648379043718479918) (lf 945830694041829384) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3375457) (lf 1071972167417741338) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 108856349179940) (lf 1335443)) (node (lf 1062952877965025420) (lf 112163272884296) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1071971074416623758) (lf 981886980865081402) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007157) (lf 9003083039456151584776) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387275) (lf 89619861930000) (lf 1062977062656868390) (lf 96216999387275)) (node (lf 65424633159703) (lf 136350381621368) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 76968230133772) (lf 47834326425623) (lf 47834326425623)) (node (lf 138004481663163) (lf 9224470992137856385036) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 100615985504407) (lf 89620667564060) (lf 127556637229126) (lf 100615985504407)) (node (lf 16980091067) (lf 9150296715071022415900) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 2105382) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 945838390623027222) (lf 3490065) (lf 3490065))) (node (node (lf 270365) (lf 1116987276527599660) (lf 270365) (lf 270365)) (node (lf 46734412128261) (lf 8043618178033072422952) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 639585916427550728) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 3355738138) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92369178460297) (lf 3342711) (lf 1044943972181000228) (lf 92369178460297)) (node (lf 130853696299150) (lf 963882481382768716) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027432081) (lf 8456634440) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863540) (lf 76968364376076) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 44531361882121) (lf 734172511369134104) (lf 1126007667169984562) (lf 44531361882121)) (node (lf 3825639449) (lf 6420178585559972954128) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 882783596853862414) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 1044913185855143950) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14563877015) (lf 837759151492251678) (lf 134154512400466) (lf 14563877015)) (node (lf 8523341871) (lf 837755301054070812) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 135247849472033) (lf 16980353229) (lf 16980353229)) (node (lf 3293467) (lf 1125982378402283542) (lf 3293467) (lf 3293467))) (node (node (lf 1324087980348211239) (lf 95668451278894) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661570228418) (lf 9298276000423524368428) (lf 117661570228418) (lf 117661570228418)) (node (lf 2031849) (lf 9002686722688942260232) (lf 2031849) (lf 2031849)) (node (lf 3227975) (lf 135247849373722) (lf 3227975) (lf 3227975)))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 1108013059601661988) (lf 24740957921293)) (node (lf 11879702697) (lf 113260637438030) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056095482002) (lf 9298276022413756923988) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136356019716278) (lf 9395650572) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 7674638256168252850312) (lf 927848735823216664) (lf 1108000964973576242) (lf 7674638256168252850312)) (node (lf 1531963) (lf 6862891440528599253016) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 1107967980363235350) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 1062927584633176078) (lf 1056895) (lf 1056895))) (node (node (lf 10404369013426501148682) (lf 1116979577060089886) (lf 9076870068527682142312) (lf 10404369013426501148682)) (node (lf 466993) (lf 7527046288075924013086) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 1126008766681628705) (lf 14967070927) (lf 14967070927)) (node (lf 3260709) (lf 1107967979624480790) (lf 3260709) (lf 3260709))) (node (node (lf 89464347826477860678565896) (lf 98966986162228) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551661581) (lf 981880384734838830) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 74770146443272) (lf 130307900154029) (lf 130307900154029)) (node (lf 3227987) (lf 945864778902454298) (lf 3227987) (lf 3227987)))) (node (node (node (lf 918820095555379338) (lf 10939662403) (lf 13288128550) (lf 918820095555379338)) (node (lf 64324987412517) (lf 117660831432790) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416787) (lf 1157502079175065608) (lf 16443416787) (lf 16443416787)) (node (lf 136905641107641) (lf 9224263826554996965388) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 116560313385106) (lf 819744752848519196) (lf 129755526299716) (lf 116560313385106)) (node (lf 16778756283) (lf 8043618169236979400728) (lf 16778756283) (lf 16778756283)) (node (lf 67626341195859) (lf 107756703219745) (lf 67626341195859) (lf 67626341195859)) (node (lf 3326211) (lf 134149948997646) (lf 3326211) (lf 3326211))) (node (node (lf 52228882882575) (lf 92369916395560) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 837756396941819934) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 1157559260491448428) (lf 1827037) (lf 1827037)) (node (lf 3260715) (lf 129752439291926) (lf 3260715) (lf 3260715))) (node (node (lf 163831125229578) (lf 107214598553654) (lf 163831125229578) (lf 163831125229578)) (node (lf 8707854109071898083468) (lf 100064014434358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344681134) (lf 107761266884616) (lf 131407344681134) (lf 131407344681134)) (node (lf 3490145) (lf 1099008059235991578) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 2483101701) (lf 3457393) (lf 129749620244516) (lf 2483101701)) (node (lf 3288719399) (lf 117660831105096) (lf 3288719399) (lf 3288719399)) (node (lf 5436465229) (lf 1135009369001164858) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 8707502790911056789516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198713999) (lf 927831143100301328) (lf 1108015258624950310) (lf 113811198713999)) (node (lf 104465954168982) (lf 138551552360572) (lf 104465954168982) (lf 104465954168982)) (node (lf 103367511432038939215151126) (lf 17248124940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135045110511911098) (lf 82472901722126) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 118209782210711) (lf 89620667678748) (lf 135253218738246) (lf 118209782210711)) (node (lf 12684992669) (lf 8043564128240474112028) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 141303216980006) (lf 8389369941) (lf 8389369941)) (node (lf 3227927) (lf 1107967979624284182) (lf 3227927) (lf 3227927))) (node (node (lf 1319069) (lf 819750800632234030) (lf 1319069) (lf 1319069)) (node (lf 11953868503918561476612) (lf 92367433039912) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990819) (lf 7748272096877392019464) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 129749620129818) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3449251) (lf 1126008766681628708) (lf 1138699)) (node (lf 1450033) (lf 112157702848579) (lf 1450033) (lf 1450033)) (node (lf 12470404365078758056002) (lf 954875279644983372) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2023543) (lf 9395535884) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072136) (lf 756694357796782104) (lf 1062958370958917682) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 7526983229984559317008) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 1071934784021995534) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664527069) (lf 78068681326606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 17044376608779) (lf 107212987498526) (lf 130857453863016) (lf 17044376608779)) (node (lf 12819325087) (lf 981870488190664732) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1157533969039278148) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 10066640918) (lf 3473693) (lf 3473693))) (node (node (lf 1384489) (lf 1135002774548742190) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 7600896323561772761134) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 882780298318921736) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 409626) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 107756703334438) (lf 42334217805837)) (node (lf 11879653521) (lf 1117009263874179139) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 1135026961187209306) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 107761535320076) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1116982327987077144) (lf 1126029657402867762) (lf 14161207443)) (node (lf 4228341811) (lf 702645113209454616) (lf 4228341811) (lf 4228341811)) (node (lf 8120901705) (lf 8657453082) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 8560172033800502018062) (lf 2105597) (lf 2105597))) (node (node (lf 10478164998020239958042) (lf 89620801896478) (lf 9224480053213180903534) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 7527055295275178770462) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 17248878696) (lf 14966972575) (lf 14966972575)) (node (lf 3211559) (lf 8781532967083465801750) (lf 3211559) (lf 3211559))) (node (node (lf 127555698294953) (lf 837769597188259894) (lf 127555698294953) (lf 127555698294953)) (node (lf 130306155323589) (lf 1116988373556199470) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833036972) (lf 1044909887320277000) (lf 130307833036972) (lf 130307833036972)) (node (lf 3375445) (lf 1126008766681628698) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171471) (lf 878285499884830736) (lf 1098987168514752550) (lf 1171471)) (node (lf 16443187381) (lf 1135026963804553306) (lf 16443187381) (lf 16443187381)) (node (lf 14832804037) (lf 1157532865501102088) (lf 14832804037) (lf 14832804037)) (node (lf 9445854496202495295672) (lf 134149814779916) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 30238650343447) (lf 89620667236380) (lf 137452107808836) (lf 30238650343447)) (node (lf 4094124077) (lf 6346391615862070296604) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955625000986) (lf 127550328438817) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3482023) (lf 8707908115977032499214) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 783720904101576748) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 837756399626174494) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 1126030756914511905) (lf 1826977) (lf 1826977)) (node (lf 3162419) (lf 137449020801046) (lf 3162419) (lf 3162419))) (node (node (lf 4094009381) (lf 954865386523361338) (lf 4094009381) (lf 4094009381)) (node (lf 12322920488879407095878) (lf 9298140897932261146678) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129856946257) (lf 8560181037701221892104) (lf 62129856946257) (lf 62129856946257)) (node (lf 3195235) (lf 1126030756914511898) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 4630814725) (lf 3178869) (lf 13153894436) (lf 4630814725)) (node (lf 7449468967) (lf 136347495497795) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 112157702848584) (lf 5436448841) (lf 5436448841)) (node (lf 1675407238955171892) (lf 8707538819708075819020) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 783713206245908618) (lf 963859940119330832) (lf 1108019656671526950) (lf 783713206245908618)) (node (lf 1107989974287310998) (lf 6420151563962208682000) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748119) (lf 1157559254048997388) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084845) (lf 1044913185855062030) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 963870386419851410) (lf 774708756708950046) (lf 8707908146763358076998) (lf 963870386419851410)) (node (lf 4228341815) (lf 8043600157037493141532) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 409633) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 891795194289356822) (lf 3375385) (lf 3375385))) (node (node (lf 24741763391493) (lf 95668450951214) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630279) (lf 92367433367592) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 675614713312362504) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 137447141048346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122891) (lf 3187075) (lf 15972810788) (lf 122891)) (node (lf 7583703087) (lf 112158642372675) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 112158642667596) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 1107962482066227212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015049) (lf 878297595049787416) (lf 14093533234) (lf 97316511015049)) (node (lf 16711622839) (lf 9297870661063897497616) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 141297310810134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243729007) (lf 1044913185855160334) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 50031738724379) (lf 954852741804097566) (lf 134156257230956) (lf 50031738724379)) (node (lf 860289795624386718) (lf 85770363600924) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087583) (lf 17248583748) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 1098960780235423766) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241189) (lf 837768497676632116) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 837765196658720814) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 74770146426888) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 137447141163034) (lf 3391821) (lf 3391821)))) (node (node (node (lf 95118293049483) (lf 3473791) (lf 127550328553510) (lf 95118293049483)) (node (lf 168228903354419) (lf 116556688949315) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544308438262711230532) (lf 136347898544240) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955257345633878072) (lf 9002893890470824935436) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12147990675) (lf 734173611149213724) (lf 108864805060676) (lf 12147990675)) (node (lf 8254873651) (lf 6641539518842936737816) (lf 8254873651) (lf 8254873651)) (node (lf 16711885015) (lf 1318938) (lf 16711885015) (lf 16711885015)) (node (lf 3195139) (lf 9224254820455253835790) (lf 3195139) (lf 3195139))) (node (node (lf 14832345229) (lf 819747502097350696) (lf 14832345229) (lf 14832345229)) (node (lf 1564833) (lf 810734799177547806) (lf 1564833) (lf 1564833)) (node (lf 778321) (lf 17248977012) (lf 778321) (lf 778321)) (node (lf 3326247) (lf 7748524306153106620438) (lf 3326247) (lf 3326247))) (node (node (lf 3959808045) (lf 954863187500105782) (lf 3959808045) (lf 3959808045)) (node (lf 121509793800333) (lf 8043618184630142189620) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 1125974681820905480) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424599) (lf 15972810778) (lf 3424599) (lf 3424599)))) (node (node (node (lf 43433863553039) (lf 878288798419763216) (lf 15570108454) (lf 43433863553039)) (node (lf 31339772796967) (lf 138549404860528) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1157540562082611208) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 8707809035685718540300) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252030385236410391) (lf 927831143905607708) (lf 9224416979728653418564) (lf 1252030385236410391)) (node (lf 4094074909) (lf 6862900449926877265948) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051474) (lf 141303619682340) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211535) (lf 8781713106670514438158) (lf 3211535) (lf 3211535))) (node (node (lf 122608365592719) (lf 94568939323436) (lf 122608365592719) (lf 122608365592719)) (node (lf 680003) (lf 963857187447832606) (lf 680003) (lf 680003)) (node (lf 1810593) (lf 630578717172793352) (lf 1810593) (lf 1810593)) (node (lf 3309875) (lf 9076743922658138800150) (lf 3309875) (lf 3309875))) (node (node (lf 7315234829) (lf 981891933633462330) (lf 7315234829) (lf 7315234829)) (node (lf 114912858267791) (lf 1135007170112225334) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279994892218925104) (lf 130851011411976) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342691) (lf 107756703236132) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p33327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3940718bf317ba145c93fc3010d5949f615b82b115da038c5ee527b860e147c32f86ad106649e6426884aa4ef161c1ba837300d2034293ac61109a6145c32f845b0fb220ca939c605232d49be8f381b29a8f1d443d3c7e50f4d2fae36b87850baa1b645fe8bff13d627bc1b7836906c249bc2cd860b242a2f743098d4717d549be302859a9a4b20dc4274cff8df61ca262acbfb0db22ff42cf8bee93db349416f8d6c8f0b16e42c785bf0db22ff436b8bff0d9a0da41b0927317ba18bc3098301056235e44f685cf17e2146c356884f0dea1e1413982df17d70ba45f549ed8db22ff436b8bff18aa49cc5ee86130b1e18bc5fd89ed0bb6477c1e483e11ad6167c67f4c558b1e1b6436b85870afa0dcc1b482090bb60f9c62a847b0c5931569378c54a4e7163c36c86d706de0da4939862d04f549ce2dc86d717fe15f42ba836906c203a459082ed0a0a2fac5fc9271827e19fc674526f8db22ff436b8bff06de0da49374d479af20b7c6964cff9a8e33fc00f83930f4316343d0883f0fe949be309827b17b933ee64e81f919f5315664f837306d233fc10481f917410bae1b48361088a0baa61dc6d91876170462a526d85be46d2935c6d70b6e174a934c43d0fa3001c3e8880d0dcd475e8df81b48ebf1d7c8eb83a4a4cf0a243705265895e0ea2931c52702c1498619b8186a4bf144c29c9230a4bb094c0ea525ba4661e5a918d23102b549661b08575030d495e1b1920a84070bdc101522d8ada48b422f52538ada494c36352558ada1b2c929c8570fcd494619c924f849e08aa926c197061a0ccc1bb524b86720a5a224c4490a0149261b5924786b608aa922c6030b35490e18482e6a4831484291839ca47f1e541ab516d8b1a45b40f5523d8bea179a224c4490896182c282523b87020e6a913d22706ad060e0ca8182a4730e0c00952378c0e193291ac6fb0fe548ce37a8834a46315b4399884d0fd109c618f8270a45f065c298806b02c148b63f487d9909a1f623f7c6f90fde15b23bac16100be004a101c5150b8a080c1ea87750f8b1fc43e2522b83be0522913c79310af216442b471590821c52138c2f5054a096c1ab922704e11e0e4268782a45309d41ab92278f0621343ca5225829e1f3c395c8290e55488e2dc85d8a44311ec13d521f84a60c44104521d833204d42c18376a437056c13a8735243320dc3c252178c0e166a90ac31104f5484e16080eaa4230c441298376830306540c0520f8b72166a906c73906ae1be43cd520b86660b9a8d7d1af0e291dbe406876ea4130e040094135833204d23abd1af0ead1ebe90187aea3fb0c1c8fe5207811648163ac920390521c02900c0d5002547fe2dd859a87530e0c1d446cb8d9e1b2a8fec6d10a3e0d5c0ad879523f7213439951f98daa17f48fbc357102e20643cc51f58f9e47ce41488428fbb21643ee482390221f1e42c87c68ddb1f4c30f86ed1045201641f8804a3e346fc0d847f78fee16328f7c75b0e33203438c47b18fca1ec28f6c04123ca45fa371c6e3000d47ae01f821d03dd47a68b7917ea3cf46743aa47738256130a378c6f10ee547963b891e3800e1bae37686eaa3c31bc43af51d98ebe0e9c8ebc6f10f65474e1bf91d68dff210437f46e18dc206d2222c361088a16ec36b836923b2474a8d5c28b2356468a8efc6d90b5d47763d887e50eb9476e301862ca3b30d8422285bb0dae15f42ba83690a02182c8db51d7874e10f48eac7ad235f21043e644458dae0da41b08445235e474e1738696a3a30e5c36dc7a10dba1b6c00351cf803e06aa3b6c01f0dcb1db40d386e50e9947361bf845723751d4e3788752a39745bc0f4443b86fe10ea3b4d19d0ed147266ba87caa30f001c8c381aa8dd3098c374877ca38f0dfc309861104c246cc21d51c58fca1f4a8e1c80d0fa146be8d7857d0aea14023fdc21f03d51ba637487fb06fe16328e0c2dd232546fe2c6875710821fda8dec0d3002546ee21d91b98fa21ba48d051b785ce1a4a8dac37f087a098c8d9c7d30fca1dfa8d8c225036946be22286d70c16460434951ad8516464e2c6919304c51b863ab86e10ef2098a8d5c1b5235345843bc51a78ef21b843ab81b2a34b0a2466851a38516098a8d0c7fb0b19467e3bb919d907e1d2206fc0df0025466e8cc91930b1946661378260a32f1b6436b846f0c5946562c6826123271fec8c8c80d0ef9463e41486e2a31b45bc0f6518b8086028a222c6d70b1e16e48c084450d2935d641f87a0992f1b64256864c93770b7413149b5808602ec05149ab9aea0a2c69549998b0e15d406b84af075e047c208809b002511162be85750a020d841b9822d0b1e1b646718d5d1ab6010410f918b1332193432784b108fe111413e8cc7036a1d5c3ad86e10dd21dac38c81eb020e07fc0b28c97230a32d24ccc6d906de0d846b0858d22ba26ec4da89990c720a7c25789aaa3171fe4372876d22fe0b7469149998db226644dd863b136946260d48007230f1d2441f86daa30b164c2c891838086004a8c0c36906c20b9a8bfc04103dd45f62c683a722f71fdc8bcc8410f5945de2c6916d03dd45d6414876ca2e71fe42c65171a2be45be2c6916d8eda45ae41487f8a2d300c405d83eaa2cf087c8af9165836a458e3b5916190821d5a8afc041043e07ba8aec37d1a9110de1bf8436a2b7109412485a30bf9) (ReplayFast.packedGroup 6 0x1fb2614c5870afa0f9a5fdc56d0e1b1c8c41b87ea8def1bdc3864bf390222db642c873c966734943ed4af18b6e17b2576c4f319c52b0610485d4873b0e041ce46dd8dba1d224f6c1291742056a413c7790f0b210441340e181c21b5c36c862d0b1e18042e989ed0dae038436c862d0b1e174c560883481c320d436b85830aea114423780e106f20e0c2c88a89152e174c2e08d4d1aca349c3c284bb1ae2123453747a185c2464a3c2c6d90dae1804326864f0c5e11fc13e826508721dd68d9825e8dcf1e841ca46dd8dba1fd2311c6e7000d0386576846f16da1e1441a86d70afa0dd41b48bf302e203842c785970c02188c2e989ed17de2bc409580d30eea03aa578c5830aea12fc5788bf081c32bb45f9817108de20d436b85870b0615d45fe8bfb097e2fc457889ed1666174c93587b901c2461420883a897fb1b643274bfb95da2fcc5b687850256034c08c88350dae0dd45fd85d30f72461492c4bfb958227b25f9c6d906de0d8414b82990c0212e43264be18256034c08e4af18db22ff2576cb6d0f0a2bb45f0846f16da20d436c86d70c5e18045fd8ac11a8a35341da8af097c31b641b9836f01ce00d45cbc5af03ad2bb636b85db1666174c07380e10b261ee4576803096db0e045f047858db20dcc1b78b6d23be30d43c28c2f186207745cb85a11aad1e163c283bf17e52fee2ba858309762fec6148d4d1aca12346b84c3596da477c36c837306de31dc69b8d41077630bc61885a103ba2e5a5fdc6d7186617046174b6da3be2db25f7c6d717de2fec6304bb389e649b24f6cd271ae20dbc1b089ec96db20d45b68bf9186a2b0636b8c3d0b8217145608bb2987b1b5c6308ac117dd30d636c8c351ad2317c6178c378b4a2e7a5b6c3830db21b5c2c3857506e60da42ed8b330ba649ac2c7859304120eac3168b6d082130d636c8d691a8a32141df8c31184716845cb4c058db21b5c07280e30c692ff65fe85c118be2ffe31e8c5097fb1b6436b8c630c7a314a5fdc5c517652fce1db8d4a97e334c48d28d1897df17042e38bac97c311ec1ce4835a3be20d25eec36f06d248825d3c3971733351c0d447118df61c4241acb99106a2b025ccc8350db2310c36b8c45187e2e9c2e18bdd1ad12c868bd858c95e31b642d78d6893df063c90d49ed9a260a6414581708feb1fd42c648358db2310c61f86d706d20d842ed89ef106a174c2dc921f0b622e6417485a113da301241ac6d70db2310c6228be11666184c2e985b9106a35e23dcc6d70f72176a562cd47034d27be36c8c43187e011c4f7802115e22b145908b331ad62f762cf8c2296671b6436b862f0b1e174a590c0470dae27bc0108af10b7e1b645e385d30b1e16e43168b2101d22cca5e3c36f06d209ea578c6d918861b5c62286130c222f8461b80e901ce2ccc578818f0a3e0c1c0ad84db056e04a45d0c733109a1c824f7c6d918861b5c6228ba10c2627bc5f04ba18dae1b646218c3f06e60dbc56281dd173216842e985b9106a35b2562c6d70bb6011c2df8c3f0d9a161c2ba837306c216742e9926b0b722c845998065158a064c12584290bfe206c37c870f016a01dc1188411178e01fc61a4b218dae3114366857d0aea0da41b0818f0a3e0c1c35688530df21ce40ac82ed0a0a301409f8c3c902f1bdc40b4aed80b6004a4f7c6d7188a1b646218611186e03a459983070b7e147c366818f008e056c39c86f910a61aac41ac6790dae31142be857506d20d841768505180a19fc61e47b986e60da4104478598f231dc1da8c82873720643dc417197f62fbc21286d917fa167c36b8bff17e22e842e186cd048a17fc40b86f70fda1e6440a86f50e4627bc3c28d6f0c262f7441a8aed056e06441cd84d701d204940b88b2097e31e14560c37306d2082a3b3c6fb0ecd20d61cd86d917fa1e141b9836917e22b0407380e517ba2c84158883504252b061cd86d917fa1b5c5608bfe97e327bc1cd8bfb0db22ff43c286d717fe2e842e18d6f1583184c5f949ef8db216bc4f74835808e2fec36c8bfd17de167c26b86d717fe1b3493d88350b822b040348bf093df183c1cd8bfb0db22ff45f7859f09ae1e1436b8bff0b0e15f46b485c30b822e845f889ef07de011c034806b15822c8441a82b705622bb45f9c0e717b927be23d839b93de0e6c5f9857d0b0e1e1436b8bff17f62fbc62a83e517e131562e083891a892db60709182906b1b5c5ff83070a3e2fec214824b03261b645fe86cd06ea197c41988350de61bd4399870b0fd6056405a856d02d601dc92c8b6c97f30dcc1b781dc97eb02e45f5c70b0dea1c8c094417181ea1b5c5ff86cd0aea0dd41b0851f060e15b41ab8171030a2db2409cd750f551e1636c8bfd0f0a135c5f7478597d61b5c62a85bf0db22ff45ff86cd0b0615f42ba87850c1e18443098bf317ba11f407380e9070e2bb45908bef0322147c18388130de61ccc42581570d5614045fc84f31aa5204e5fd84250db22ff415b81910d9a160c2ba87210f6a20cc09283c10cba03d424a8637097e2fd23c2cc550b7e1b645fe8bfb0dae2ffc36687851642147c183927b0d5a0d3c42586f3102617fc2128bee8f0b1b5c3c285d30baa31542df86d917fa2fec366927d0cbe20cc41a883b0de61bd437c884b102a1c9c9408aed032204a4010927715824a0e12584290bfd4a0636b8bff0d9a)) (q (ReplayFast.packedGroup 6 0x3362249d1f70bfd0dd602d86d9183a16845c9410d827e04e45c540ab81562c62070c2e303d902ae36b8bd9179e49c45df405b8afa0dd41b4805b0156058459f40af8b721a5a055c05b0dae318436c8c5f0b0e0dd41b9836f06d20d8405580f5021a034490e8ac715e602bc41a805118de00945cf80e1193e184c5f1921f0bb62fbc64e40af8db2317c1b9836106d20dbc05580f5021a487457982b709b6161c1ba805b01a22b1c36b8c61060e147c0578611189a1a3461780270df102be057858700b615f41f585bf0db2317c1b9836106d20dbc05580f5021a487457982b709b60dd40688ac70dae31843668c8724f600945fc40af8b0e016c2be83e707d616fc36c8c5f06e60d841b4836f015603d4086921d15e60adc26d837501a22b1c36b8c61060e147c0c786cd0b0615d4307878d0d5a212c37987e91066196c31b84bf18a212442498c9918fe02bc2b6410d8dae3184183851f0db2317c0108795189a1a340868af309b62e8237cc18f1511043634686d718c20c1c28f818f00b61b342c3857d06e60da408681570e721be442986ad0b7e084c5ea468d815603d42be857506ea0d840c28b8d027204ec60c8c590a0a1404347868d0e662bcc08691971abd1e5605580f50dae3184183851f0db2317c366857d0aea0dd41b0861109a62eb40c28b8d0276316428285010cf210cc354884f0deb1bd43ca4bad8db2317c26986d718c21844183851f031e016c36685870afa055c39a87390dea1be43ed885308be1ab41c383e7106a03841e78c9e9743063c15b8a8982522e840ab47958fb6116a399c3610aea02ac07a8375030a2e345428a890b0603e407b8c5102e210fc25f864b0b3502ae36b8c610a3e02ac37986cd0db2317c42587330b7e30dc5f183070d5a183c5e3473381561bcc3998795180a016c1b48373042607fc5d64c0580b60da41b9821319f62eb25eac3eb17de20d23cac6d718c218d618381dd8a3e02b60c7815a8157063c36c8c5f0e4202ac57984db056e0492055c1dd17c620cc36c8c5f0dae0dbc1b080ab021a039c6658c4d09a602b415581710536180431640ad86de043466583610db2317c366865b0c6e0a6c0b8927317a902ae02d858706ea0dcc0558ac702560342055c6d918be308c62884cd0fd21cfc36b8c610a3e063c02d86cd0c6a0d041558171021e04ac5c685450ada05e405680ab18dd18d641986d918be308c62884cd0c6a1e5436b8c61060e063c366836906c20d5c086865b0c7a05c40878b8d0646301231ac34f048e2e7c36c8c5f0d9a043409586350cbd308e0ee8be310661e5436b8c61060e063c02d86d918be1b342c3837506e604440898b8d02e20aac1948357021a04ac07380d1189a2b1c26982470cbe2fe65cf86358b3a2fe20eec6d918be077426b8c2e83bb1b6462f82b10dae318430986cd1066197c3908bff15e61b5c63086d918be184c132805b03ba332c31a80e108f630a20eec59d0db2317c1b9836f025607725ffc2b1031e136c09249ed832227b25fac24702e52f5636c8c5f0b0615d466884bf17fd1e3636c86d708d61814316472386ae049c3cb86fd906e1c8a06dc79706ad016e06d8a89150a46f436b837506e60d84021878d045649645ea8b8d00f62b1c02e805b106a176c5f786fd1a25036e06d8af3198e15d41ba836f06c2061414b8b8d01ee05c23c6c6d718c215f42ba836906c2010c655844505da141465d8c190cfe316239ec4070be11bf61b9836100ee08ac37e4731a4b60d5a37ec21d17a905ce0c88bf482131c8c41b870a81b7011c06d810901ea2a1436b8c6115121b6462f86cd0b0e15f41ba8013008605cc92c8b3f171a063c28f8307187e1cd439c86f50df21f6c429810d0dfa314c356817101c216fc08983e518a20e1c23d84cd08be3132086c6d718c21b6462f86110c2631340738be2821303d436b8c610db2317c366810901b2043408580d7171a2cfc62881710ca6133431e82ab0652339c6b38d31027604e48e38c190cb60bac41e82910df61e3237ec6d718c20c1c28f818f0d9a15f42ba83291846056439887390dfa1be439e885302ea1aa429f86790a0a3162611c36906c2308a3c4c8590f11314e1ba9259171a0da41b08ce5184704e4602c2e71831036e1b9836f06d20d8406d921c82e71b5c63086d9180a317a06dc047150a2a240b9801306ea1b5c63086d918be1b342be857506c2035406e80db01b206146268be30c6a2cfc5c685170c220c046338c3f19ca1ce409d86f918b2214c28186790d5105ce1ba86d718c21b6462f857506c2010c0c48b8d02e62cfc602c0e5180a018402f8c4d106a176c5d686110b8e35ba0b9c18d008e1b5c63086d918be1b341b4851f060e30fc39986f30f2a308c5d68173173e0ad4120835706520c8c0b8920b183105ce36c8c5f005a30bc563824302e5308e36b8c610a3e06340238c3f0e661bcc384804300420dcc1b4836100b6018c5638835084602e411e8bd5046249ac10541738dae318428f84270d9a135c0c787e90ada151462887950e120c1c2c1836f017202d4010802702e62bcc1ab81350556044c0b8483b90761c9e3f8872683bb07746114c458b6e17aa576caed1aa5310e0898134987f0c1c0ad4c3d81aa112a61bc61324fd30d637c81910e4e04a2611cc230b3e30da611cc23185d30c62b680b50dee) (ReplayFast.packedGroup 6 0x41a34bc25104591a5634b858f0d2945ae00b91e2a2cb0a3c0da515b8e2a041a6bcc28b0ef935c63a283569adf08740da4d6da2ca07aa6b5c7c90fd135a63fb858d22f2471421c91e3071a0e926b3cb210749359691d839909ba14a42c54d4d8b6616bc1648d4b89be19ca6a2c01f002e37426a0c26f04bd34de10589929a6b0a64698c2bd0235349e228923a9a4b0e0c2cd4cd399a648ea68dc21d03d534661da83a49a2702ec0194d0387760e924f7c9ef0b1933ee1d28ce9a3aa10e2673c7190c45339600c91e299b3478c3bf825e99a7114421c4cd189ce03ba419c83324f21aa2665c7eb0eed0f7e1ef839c9993043c0754cc184ca098265fc2650c6132ee1db83a4995712342488f1e993f071c00b81a6993b0c6435e47758eea10e264cc3f10755325e30186b10d31321e12f8c85a33e06aa405c2dd1015320e00d81a698ff0e049224c798fee31de3c2864297c7115c21c4bad8702166a5cfc12b01d92e363f7886093df471421c49998c2e098242cc5fb109b205c3f44841887a13a434d483f825600d241bc38513311ca626c87289053063c9184821831e497a101c2450405207e2138be28e1b06443864747831e1d1a40cc2ff13dd203615d924a8e73063c39c48078da249d2400c18f23f90f0e20f83c28fe306445c647e58a2a2e7a3ddc6d117591e7e160921087230dec1c8439786f60e5a32fc6d30cbd1976369865c82b3063c0ac4157831e055a363c6cf0d8d1b2636786c88d8b1b3c36240b1832602c2059c19301650e561bd839487270dec1c9465b8da6196a353c6d10d4d0e961be83a48173064c05c40b5832602d22fcc6d50bf117fe36a85fe82530644094412583220492093c191024d1aa636886a88d5b1b4435646a58da21a92355c6d10d5517ee36a85fa8e771e7c39d47918fe21eea3a2c7f10e89001e3c880068f031e443c0471d8f221c72397c7e50e5d1c6e3f2871a8f9320643e447c390321f0a3efc8370fbd1f6e41b87da8f6f20dc3db47bf909a1efa3c7c84d0f1d1f8642c87e08ffb2034410472d901a1cb23f9c829100d1fb642088008fd720fc40f458d8ffa16322b6c7f30ad91fa63f6856c8fcf1fac2b6479b8fd215b23ccc7e70ad90d5e3cd83568ddf1e641ab40078dde001a36fc6df000d10e61bf8438887b0dfc21e4c6f8702460a0bac18d02e905de0c68176816f064c05b43a786fa0e9a0bcc18d02f12f662128bd897ab066c5ea4b7d86022df2425c19310952e4e2898b9298cf1b549414c3d870a30f2631c381248131860cb926298bf06549304c5985824852068c19b01a1032e0cd80ca819f066c06740cd833603320b0c19702c106260ca8188830b06540c2444b870a112a62ac6d522b50eb61c183ac87570e0c1d5444d870a1132227c385089d1af636b86bc8cef1b6433b46758db219d2339c6d90ce519c636c8670830f06540c346bb8dae1aea35cc6d70d710e661c0839890870c5c9174797839a0d5c3cb8763906e1d8a405c2630ede07b23cec3570ada48d43ce47558e921d523fcd26f034d1e4e3c983568fa70d5c3cf879c8efb098c0f7876f8ede1df21d7c383080e0eba343c58d23261ff43fc87e510521f4c42186870879104e05d809e881f16348b5880a846b104c2b9840e845f08bc1ae82348e0300f4380475f86fa1d7a629d1790e9531461be8b20987f481c0da4c2584de06925e6c27d08fe3062382c7e50e092ede00f8c3e976b1b5c5db8bcd17962ed433e8c251a35313632c8642905720344154845901a2112624d16f23d5311e1be83a722f21daa61fc6dd03552e7636c805b18ba16845ce4bf78afa15d42824be997d2301436b817117d219f45fb4c378dae016c62b867d181d30661be8c18986720a44054749907e1d240d34c2fa2c21e8a611c4f3184530a668b8d2b05123322613c1b50dd7001c375875c984b34d41448cd29843163400386eb0ff92f266248bc90bc2311a5f8cc21197e2fc41468d0298130dfc8eb4c0797d6301c2f08c088f5b0df41d380070f5a210436f4c23a37210f2610cbf105160a3c6604c1f8512464a2f4c6bf0bd130768f281ee901321044044c19a3b206d2343c63f0d0d2fa636b817117ca19ec5f44c058d0219fc3ca4bf999c60b8c8f44bef808246325f5c5e50bc6016a1d1c58d22f60e8a5e0c3e10ba52e965e08c270bc23092579cc21174a170c60f470182ca022c003918f0e011ca609483c515e61ca25f1c0270486013c0b94bd98daa09242d185fe97ab09540664bcf826203ba2fec6d50bf92f1e36b82c50c4e19ca5d6c3070d552e862db85f2973f0e2420f83d4878713441c483c29727063c17c813f02ad2e3626780f90249056e0c980510a3a056a5c5c18f0606013c0ad4b7d8da2145c30b86ac967f18141c280d508de1132386c2b709b615b43868124967b087c6ae475f8ebe06ca346c193056e136c5f580b6815f1a340574b2fa37e06ca3ffc7ff0b192c663048c9695e71e7c3de47958dae1b64631805b0f2a2b1e8ef8d569513206c387c7f10e1d212e125842901691e562cf8c328e8f147c61f87330d591ce628f83070d5a055c399c8530df71fc439c46f98c02166a086c10d167a2cbc0a28b12821b04345be813b1829176e2ed86f385c60b7469a40af8dae02ba346c6d70afa15d428285010b72182c34946138df61d1a2edcce905be))) (q (q (ReplayFast.packedGroup 6 0x28dc61c91a10732470c94d8d3f075a11fc21b8d530c162c6421f862d1722358221bc6d90dae10dc41b845123b6357a350c6a30d42016c33d86790afa15d41b483610a0a0bb461b46a38dae1a8433c836906c21a8c1768c168d471b5c3508679180a2fdc62b46a18b3e19e42ce80630db21b5c2c3857d06d20d84350929b1a7e0f941d686a318820e246278bdd18b630141748c1a8d47018c6ad86790b8220d433d8bf718751a860318d5b18ca167c21286790db21b342c3857d0aea2a342e186a10d461a7c2e08bc3173a357c5d888350f1a468491d83eb1aa613fc8e18451008e01ac62e8b4109e613bc0ac843923f6132c3cd4a8d80c6356c2cf86d90dae2a343fa880507320f242e580631ab607ec67a4bc380c6356c33d869f173a357c3c68d532342470c8bd923a80c71b5c0318d630b724604349860b0ba617546a9837f178528161458c1880c728148b991751792018c10a917f19c52f0e0f891df1aae018c10a837306d245cc3ff91750ea607ac1048cf5000201a464f81a7178631f2502c67923be355c36c836906c20dfc1bd915d1aa634fc58c8b9b1a460ba416f8a04980f007c1cb4bfd837e06c21c9c01f07252fc669f837b19ea1b740554be9a38610ea5f3d1c908712f762be8575087e13fa5d2cba504c12f5e8f381b097a716dc2cd4b9d86fe354c3c68d5e97370dfc6a98d610f1a2e4632c8d5e86eb2e441ba8c0517392e4636c86d71736301433d8c17183616845c84b9b8dae30dc5e985a1173619f45c74bd38db21b5c62d867d18212f4636b8c01185a19f46154bc985be348a5e2d2a10bf52f0e0db8032978305940454aed876a0e8a505c77f04c526ae11281b0906f115c21b476d92de25d42f0895a8c1b26e42edc5df135d018e22380631ac5173e10f81b08b071db40f6406395e2018c6ae436fa4f21e6a0b8cc671512212a031c58300c605c46b08bfd04fa348c69f82df06f6464a0b8c67906d20d8417480630b9e2bc431b86bf06de05c45f8860d106e176c504436f8cf215f42ba836f06c20a6c30680d7095e1ba6282844e8c1b19e41b4836105d215f42ba84ff0bb62bb460a458380c6173c1c1836906c22f042cd85b905d21ba45e2858304fa2f0c3068a0b135634b2505c0630db21b5c3168bdd0c5d26ae35f82df1416464a2c1cbc50dd22b1c2e7838300c62f042cd85b906d20d841748af10db215f42ba8583135634ac5f482df09fe2f9c3c686591ae5160e3748bc5158e1afc5dd8582978b173c1c180631782166c2dc8d628c1b1ba431b860c8dd3173c1c180631782166c2dc8d631ac2018c2e78bfd04fa2c646918d5305be1ba25ddc21f1a1d2ed65e886d91791194e10f91d68c97087c0da460d8b9e0e0c0318bc10b3616e48ef86d91aae35846b186590d7e2a4430646418bbe2f4a306c6590d7e190441591a080c71b5c2c785d300c617541b483e106e60822031c0631a7d160e36c8bd700b6167c5e24447888a343a057c37f237210da055c01f034d018e57885cf070e1b5c2c785d30b0e15f41f385d500d2018c22383830b2e004c0358bc30aea0da41b080af0c0e13fc17485830c1a10441d4864b0bb6301c5da80ab0bbe2eea306c3830b2e004c2c1857506c2345a2c1c6d90b0e15d425c86530752045461440af95e2173c1c386d70b1e174c2c3857d07ce17540348063088e160c1b483610c1a0b9c0574d17830a027a223c3830b2e004c2c3857506c2111c06b8d168b070e1c36b858f0baa174c2cb85cf07062bc42c385830afa15d41b086050c020f9c03480630026034c25f8d17830a0ea4614c09f08212fe61cb87a717530dec2c649ab9a2e09f436c89ab185212e43294ba5a36610ea560c6eb0365173e36c85af0dae0dcc1b48ba50b9e2b023dcc21f22d9173e5788d5d0b0e15d4205836906c216e43dc85cf17f22ea40ef82e9180d2fe62dc8d6322ba2fe23dcc7b9174b2e9494ec3e107312f0636b859317824a72950c81710bd4a7e27482cf0d294a7636b837306d2164c5604c358dfa04a25f5cc3506ad2f465f586d917a2177c5eb4ba58b0e2bc42ba840b17862e9494dcd571a920ed469f4bc395e235725d5c5b90d212ea65f58ba90bc22eaa5d2cba517d62f0c2ef8bc4a53300ec0f5529783f21ffc3a98c82a52b0364009529382c20c4c07752918a5a0c340b0528f8a421412946c33d030d11c6238923aa5170ce4944c2bd053135e616e8d78a50f1aa4942d279247d4a0e14581b2a5030cdc173527f851e06ca749c28f1d2549f61468262a33f0e142dd919ea4f70c441268376a4ef1a6c3498525245d49d61fd88230bf906be14581aea4e7115c30f52718516097a935c6570b69498e09580eea4c304ac018516f892245ba913d2270d91497e21c925b88fe0eb292cc47f074d492e16e877ca48312bc1d65235a322188a918c50d072d48be18a86bca4430afc3394ac587fa0eaa1c9cac5072548760ae80eaa4371dbc13042a193c20a76150835b0539484616e91a2a40f06dc8f851c1a3823e528fec47f074947de235923aa3d30354234844c88cb11941ef51d98516368a8eac46d2475471e2d985af059219ca8d2c4fb09fa162a8cfc60b0b35465e305844e84ef09dc31846db8db60e4a8c7c5bb248916ae0db85aa98ff16ec63f45ab8bea16aa382c7050ee146161468d40a2f7114421d516f851e) (ReplayFast.packedGroup 6 0x351e0ca81970d0219f439e4d3f832a065c33d86f38de62dea696c21f1af1325e2918c969a5707e40d34d1b807e346a691c18f031a2c0268bc54d097934460c8818d091e0402640c37d076a359a639cd11190206fc6394d11837a071c68845e78446179a680cd2f04de3402687c4cb0a8215b267ac035019d338e16286290ced331e0fd8c4903d932d60208006993f1da40d54c9982ca03fa64ac319049a0822642c6070b721a6a1d1c3a303dd320e2dc86030d5e1a6263ec20d130131e625683a898cb10ec8fa868498bb0dfc8dd4c5b8402320a62bc22d013d313e0cd81990061312e0db85b4872706f41c94c4980023214130462f8cc218ba620c03b192930ee09286fd01b530e62a5833102ed30de18386a8986748d41314bdd885a2f72616c37b23c515d6290854d0ae90846279843c841b08341b28210898b092c21485fc82130adc26d8127021202da260c4c50ae21302615c07b065a05e2211c4230a2a1f9a614c2b70cb5306e1bd90de982f13cc21d4c1589ba0eb2604c43923920e52602c4df0ce12fde247843897e33b2c86283f521612fa622880ee97bb094404b80cc97a31a5434d86030d7913de3f084f697970af414b4bc98aaa4a321b7c36f0d512f0e85a83b7214d2f0625c811c87db10ac20843e987da15ec1f44bbf8c9e195426f8676977b153c2a9844e822f0cec08b855503112eee2ab85f29773094c18582f0976b011c1044bb18faa10e25d7c03f000d200e3d88802973b15540c14b9b866e15440c246a1803e1a82560c28915812e662f580970bd9191e9108647241d2e46324922096a7137c33a44bf89ba10fc25f4b4b8ac6159c2b4867d064a4a1a59ec0d70962182422541cb8ece1f4c14181ca965b09142fd4b198aaa045c19d8184958f12e41d44a7d89ce19da4d8c5230a5211324cec57902be11a407880ed058604d202dc05b24f520e602d8d649063016c8d2479f80b61e7a2c5c05b24990dde02d858a85e3016c1bb42ef85de0d6417848058b8617848e5473d96822e22379c13b16591b665de8bbf0cf62ee22f8c01f17320e522e4c54b0662494a2d4c3310d91163e42b86c88afb2bdc5a9813f169515d621f8500888f02ec01844458df6055a207c6f70e6d0dd615b84db0cba17f440b883886e707140d843698bfa2a2405b43618512097a175c6f103d902be3d3839480c719642fa8a7c80b7016c1b98361045a111c02d8369080e0ea423f82151a1e018c6b080af24ca331c14781b50eb6458441587f723be190c4188d56815f111c02d88051ac6085468786d90afa15d46a984ff06fe47c40db85b11aae0bac1ba4063888e016c1b484070bd6163c10a8d0f0db22c643278d5304fa302202dc6d900b602bc2d78d5680b70da402d8d0f0e7a2cf202dcd0f0db2016c0578d570b6206dc0d8875922ea338c22286f322fd016e2f88d5d00c6356c20785c91a1e0e0c8ef8d570bea016c4d784450b51103e2f88d5d158e0fc40318d5b0bea48f44d8840e8be30da42f88407088f02bc56343699a1e0dcc1b48361196a08ac10e84471ac60ba469182df133a31225a0cc1302722cea546c03d17812a06257844e946f06fc8f84835a33a06a23cac01f0dbb1b740d4478d881e17a23c2d1a12322097a36bc0d900dd1a861ca8d470155190601f80888b931e5436b8641179516f60b18215014916ae8df91b08b4f007c8f243a38e0a022a1c8c46f089502be8ae80631ab635241d183f10b56358436c86d706e60da43fb91790fda17246ae85eb0b76358c0578d5f0d3e19641058cf503f62eba057c0af1a9216ac6b080631ab645743fb917922c21fb41d183f10b7a17246ae85f10b4e17ac2dd8d63042a16343d3917322ea1b6436b857d0aea18b422886a10f2a17042e1839103d234fc1678c050f1a13fc5e846a1842a35846a48d0f036a18fc1d245c980c6356c05785f50b4f016c2d38639074916f60318d5b0b1e17ac3fb8d5d0fda17d42d3805b0cb21afc6af86031ac516ae1d183f11a92018c6ad915d015e15f42ba836906c216f42e4858f0c0e18242f587f71ac60ba427f8d5d0fda16ac1ba45c98db247f432645bda2ba2c821d1c0af074516a66ae80631ab6358c2de86bf0d3e166c6b086011abd0e8e6a4915d0745161e16f9192815f161c2ba85a922ba172405785bb0bda17ac10a840d012e352468783bb18fa481c01940af8b520dcc1b080af0b0e15d42058d5d045a2ed22d4c6a11ac61e142dd85ed075a11fc2f58407042a16a46a98cb506fe00fc41a47859aba16a46a9837f193228dc8b98c33177648f22d4c805146e02bc5408d5d0db217d464c8a7d22e61fdc61987ed0f0a0eb491e85a908fe190c0d68d0e95032c646b04a3780c6356a41bc28d18f120d636b87ff23421bc48e181ef253e10f2402c5bb100a17aa057c0af0d42358c27486d723021a52418c37f06f6354c69f8b19173520161b98361080e16ec366c22b0bd91a8e31b86c68b931a846b144379062215c36340af80c6356c2cf86a10dae02bc54091a10fea470c40285c91ac616741e483990dae315c94d8d3f0712312c1d6847f087e10dc6a940af8b4a02bc1e485c707322fc2057c6a11ac6018c2c3857d0d460f9491d8451015e357c5ce878d23422fa46a940af88a21b6432c8d610c0e193423f846d015e354a351c6a11ac6167c2ce86d90dae)) (q (ReplayFast.packedGroup 6 0x3cc0ca819715fe0cc429f819b154a16141b686f31a7e1444352884910a2215c40b86c70c6e19d42ce8c6716512f960ad860f19be16fc2c2836d033606540cb813f028a2a8c08686810a7a0c945e88b1105f61a9c424885110ae205c36386370cea16746338b0c97a306640cb80f2970b06540cb8cdf021a2c2c1918ae30c1e062c16a8d4705c2189c58d82af247e1e0c1394b37832a065c59b813917092dee2db86f896cb337c5b28c108e7b337c0ca81970e792d960ca81971aad2c7666f8195032e2f945b2813b16392d2e16e8b398516275a376c26f0dda10e2583c609095a113a57dc24b0bf52166125842910b1281635f8644881f103c05c46db8a2219fc27c46d98cc216ba222c6610b610b4e2468a04841f1bec5c9416d888a0d5a0adccdf0b0a0db40cd81950316065c1b3857f03321b640b6815b028a04fc5648aa3161a1b5412584291672083c2ee810d0db60c9435d86c91622216c42f88570a220bec93c88170f321aa42fe84db0c1e167433b8b0e842730d43f3420f9672065c0b6815b028a066c0ca813f15462c34214824b0daa066456486d906ce15fc10786bd1622144417d810d064a084c0ca8199032e2b242c2818b0f321e7442b82a9056e1b1c57e8b0f0c6e4882107cb39032e05b40ad81450336065409f8aa3161a10a412586d503322b2436c818b0c1e083c588851105f61aa442987ef09aa136c5838b0f0c522bec08682af1695083e59c819702da056c0a2819b032a04fc5518b0d0852092c36a81991592062c10786270c562c3c58382b709b614343f7810d064a0b4c1ab420f8afe0d9c59c819702da056c0a2819b032a04fc5518b0d04961b540cc8ac90db2062c2c4837106be2bec17a82af021a0c941ab87d30e1e218c36485e115f208c403b884b008e0fac1078b0300a615f259cc16d1263065c0ca8b5c84271364580415b8336065459c8ab303ba06540cd8b39156605b46ad819715fe056c59582b709b63594289818b021a14f42b68213004604f44988c209683008c610421399fe04a20adcd65032a2ce40b6819704262d040ad8b5d8a7a04325a0c195167205b46ad84d916dd084e0ca819b156607762138b6e82b705b40ca819716722bfc289818b0fde1e6c2b6885323f61f6467f8b7702da06540cb8b3915fe04f42898d5b0db20d9c2bf815b0c1e1af437987bb0b8615f40ca819715fe0c1c109804703b9084e1b383710425056e0ca819b1566065c57f893106ce15fc61b8b7b0d7a18943138b7316ba0abc17f8d5f02b52ce60b6819706ce15fc0cc8b390d7a2d040798b2a9683065c0b6813b16522cec6aa859f16452cee32b85ae967305b409d8d5b0db21a540cd8197154a313c6448833804e2c8a36dc3670afe16ec5e8416d8db605b460745a98a9616a21b7c8330cbd05b60cc86db15de0dbc60884db056e35940cb8b2703362b0c0ca8b7503160d9c1b88d5902aa0c0c1058ba282ab05b4214824b0f3a0d5c0aa870f0e4e212c0b2812482db092c0b641678496136c15b830702ce05b60b681691875059e183851f0852092c26d82b70f3a059c386436f9aca1b6c0cc8aef032e2c9c0cd8ac3032a2dd436c858506da062c1b3857f16762ce41578bdf181e0434214854b06de1af43398b410c6e300428f84d90b910dbe0cc8aef032e2c9c0ca8b750316183c314862718162d0428c84d506dd35960ca81971ac71b3c0864b398db6356459d8b3903322bbc0cd8ac303160d5c5f58c009ab306545ba8197181b0cc40864b3b832e1b6c593819516ea0d9c2bf82ff060e2f7c59d8b4097d71c9c26c8d5e9673066c6068ac28db706545718b3902721b6c5c4c4d917012e1e1598bea8db7065459c813903362aec57186d90316065c1b3857f1ab21b6c1a082a9056e0abc5b58b8716c62e14214810d0d8618dc3248b830a861b1c43087ef171a2cee31386bc8d8706540cb8139021a066c55d842905f216141b6818b178e19d49108b8d17121a542ce860f1af61aa44288853102e1fbc36184c48db70b6459c81390336065455d86db04962e1236dc18b167204e46ac82f901b61bf45718b3b0251056e094815b08be008c36d4d5f804e04a26acc1950daa2e1259dcb39032a04e4571819b1576009c5c04b39832e0d9c2bf81991abe2cec35e8b3901e7189c31280f297d700941238bea9673065c0cd8aa91abe2cec5718b39056e136c59b824b0da615fc1b386bd0c1e065458583230db2062c086854b05a61f4c431883d0d92197c2fa8d589abf1a7457186951abd35863148b349abf1b640cb819b1552313c6448b31804e2cc26aec19b032a2acc1258b76965706540cb8b7902762caa379c195032e1bca6adc195032e0664567813b15c1355e59c8139170d2e3609c851f17112b8e0ca819703322b8c09c8ad28db315fc1b386790d76066c0ca8197021a351c69f8ac30db22e34606c24b181d2e360cb8b270afe0d9c33c86bb1826147c183819516ea152c198819915de066c56186cf03162e34600842709b21e725c6c19516ea152c198819915de066c56186cf0b0a0db40c582a9056e0abc5f28c1117be303c2148d570cea338c31b864918161b2c60684c91719355e2ce85fd1802206c26c87ee8db315fc1b386790d7606540cb810d1a8e34fc2ee8c0f0bc21b641b8835f0459354e37b86ee9a9303dc1548d7102f1) (q (ReplayFast.packedGroup 6 0x144c09f8ab315c22de40a9867716de16740ee8b7709b21b54633881b16ba1fba0a9c02319be03cc09d813f1aba183c0798cdf004604fc09d819516f22f4437983070a26056c2df86ad10a2205c4248857032e043469f853d03362acc2c2836d02a60d0436386370cea16740ee85ff16ed054e30780f319be008c09f813b032a2de45e886f3060e144c0ad85bf0d5a214c0ca819915c2066c5598beb16dd04de25c83ac81e7337c011813706da161407986770b3a056c2df8153033606540c581971ab62a9447a8aff16522c8c0a1853f0daa092c2148c6709b2009c40d870f0f221fbc05c83c70a1e143400e91d082a70db42c2802301e619dc2ce8cdf02b616fc0cd81950316065c0cc8147028a2a8c4708ac9161a2c0436a824b0852319c26c80271036205c387879101720f1c00e80070f52054c3f4850f2461054e011893119bd04de0ca819716560514587402399be066c0cb8137164e2aa42b3802281b705940b58bfb024d008e0ca8197026e2c2c0cc8ad3164e337c0a9816702ca008c1a482f5163605545b284db024a065c09b816700ee0654585819b155201ec58b8b2719be04340b4816b06461c7c42b8230804706540cb8cdf026e054c0b38b0b021a1b3c0b4816b02ca2c9c191819915a616141b6818b004608cc5b285cd0f26036c42b86fd0d8e049c31b84d50ce6189459a423389b60adc3914023832e04dc0ca8b0b03362aa466f8b27028206640118ad284630dc41af86c90bba08ca0b4c197033604dc55481951616059c66f816502a62c9c0a0832303322b4c486818b06ce15fc33c82d50d7204343678b8516ca136c15b80db0dfa2d04093416782a6059c0cb8137164e337c0ca8b0b02820c8c0cc8ad303362aa4486818b06ce15fc0b4867905aa1ae408686cf170a2d9415b86ef0dee2d0405b41698332065c09b8ad303362aa40b48b2719be065458581410047243401191e3032e04dc486858c82d3054c0b38197026e2c9c0ca8b0b0646066c554815b0b0a0db40c580b70e1e05a41188b650ce617345e38c83163631ac17a83568463065c0cd81371552059c0ca8b0b03322b4c1b6835f021203d407b829b163d05a60cb819b026e2aa40b380b70e0e215c3878b27032a2c2c191819915a6337c31b823116ca04240b486c7021908c60a98197026e2c9c0ca8b0b0646062c2e6862106ae0bd41184621832e337c0ca8d628b9b06640cb813715a60abc118c1551635054e0b38197026e2c9c66f819516160c8c0cd8aa902a6156c2e6810d0462191c05b87070c42215c35146478332065c569819b16622aa2310c5cd032e04dc593873d05f61b440ca8b0b06460664569815b0b7e16141b6818b0e121c3c93c83570d4e0adc307867316c908c60ca8197026e2c2c0cd8aa906e20d7c03b807b162e08c409b8197032a2c2c66f810d0b9a059c593815b0b7e17742d48bc5166d17360cb8137164e0b8c66f4153832e04dc593873d032a337c0a98197026e2c9c17d86d102ce0654585832303322b4c66f815b0b7e16141b6818b0d562124429885510ae1f4c15b82af16ca2c6c086854b0d8e1fbc31b84d51ac219ca0b3c197026e2c9c0cd8aa902ce337a0a9c67d021904de66f81370b9a188416c81528c43337c09b86d5166d17360cd819519be04dc09c8abb0acf092c59b4153832a337c09b813915c62e240ca8cdf026e04e4571815b0b7e065c0a982a9056e0abc5b58b6516c604340aa873d171a351c3dd88530ace150c5c186490d862cda2b3c19b032a337c09b81391576062c3f7816788522cda0aac15b0b0a0d9c2bf8bc70c4e321435c41538336065466f813702722aec17c8ae303160d5c5f58b80826f0664577815316ca136c3698167026e066c561819516ea337c0c58197181e30340aa45638c0e483a1a5c51f0d59054e0b38153026e066c5618cdf02b616fc2c2836d031635641a58c690cee16742498c0e8697337c6ac816702a604dc0cd8ac303322bbc0ca8b7502b616fc0c58197021a1b3c607824b02aa1f4c2b184d510aa302c35686251825059e0a9813703362b0c0cc8aef032a2dd466f815b0b7e062c0cb8353056e0abc5b28bdf021a152c0b386270c521cf4605851f09aa1ab442987ef0852303a0b3c19915de0adc5b282a9163a27ec4ff815b0b0a0d9c2bf8647181e1ae40b3873c82a7066457789fb13fe056c2c283670afe183c1a58c130d72054c15482b7163a191c5b2415383362b0c0a98ba3048604dc66f818b0b9a159c2b18b8b0df635641ab45cd83362b0c0a98ba303322bbc40f8c008697183c1a541538c1e054a1e9c6fd0249054e0a9873d0697303c0b3c51f0da2066c561819915de06545ba8cdf02b616fc2c2836d0316065c0b3842916ca19dc2ce8c67102e300408684d90a961fa20a9c13703362b0c0ad85d1181e300c028851d02a61cdc056415383362b0c214815b0b7e1f0c1e9413799be06545ba813703362b0c0cc8aef06920d2c181815305fe0c1c5d18bdf1826303c31080250b9a2e3c3078c588c43066c561842903322bbc0ad85bf0b0a02e40b9870f09aa136c40d8c0b16ca17fc2ce8ce28b9b2e8c0ad85cd17be066c561819915de27ec4ff89fd004a008c8f18751034a166c3108cfc8927092c214849297cb1444352484d8852213463340f399be2f940ad860f0b7e06540cb8199021a) (ReplayFast.packedGroup 6 0x472e19c822aa39305948ddd225087546e63ea925ea36b124440f51a985ba307a8d2c2892361460616e8c6a9ad7087437043f79ad60fda8bdc01f06f62faa8b6c1430879457610f86e0a2b70dec5f750b583f6302a609c37b182542be280869aa14f0cdc0c24d5981aa35627d3c0d31e8d3dee06a90be9ef31f1c1fc4f2b81a63db2608cc1104c53c9e06a8fa69e4707ec78ac2dd18161dbe3b791989abf03546af4f1185be07ba605c041181520ee079883b024d355e06a8d569e1f03540698f6a9e0f034c7b94d7b83c609826bcc0411875357606a8d5c9ae703540698f7a9ae3034c7904d69803e007471b4d6781aa40e26b2c0d31e19358e06a8fd89ac307fc0f64c5182ca31426afc0d31ef135760698f229ab7006c01d81f9230d35660698f489aaf034c7874d498aae06126a3c3f124b134fe0df86c28eab06fc3aa8bfc9a5b115c5fb4d2b8072001a687c01d007630ea674c48f08ae33a45c64cfd86fa1632671c1cd0ece207266fc03923c5332e1b091a917f5322606a90a49903053c397877e98d708749334c6986fa0fd4112870098a312540834c3b86fa308261bc289186b06f4614d26f0351029e05380329827007c6094c238ee2346a045d20301152fbe0fd82dd17dd306e7e582dd215d304e01f8c2097f706fc5fd4c11a2b61de2607d1ef22dd30366288b90980300046004c0b85ba07b2603c1b72505300e0698f069803123c1be8d6890b321647cd4bfb851206ca5fcc0d31e292f9e5f38c0697d700f461041018202041c154812897bf034c7884bdb876a371a5e8d015038a3ff25e3c0d31e4d1bb622b86ec978b034c7954bb18f9a46d438a8141020d2e9e2478c228daf002406386d7018e00c2423c781108d2e962b7857b08152e8e12882f09723123c1d34b8f867a06125c6c48f07492e262b7857909790f8e1f18376970f153c94746e7803e0dec3734b858622082a5c1c27b062603b25bcc4e101da01640184b77832e066c0364b75861209ea3f9c2c301d91d360af80ec8b9706ac2e587f30e992dbe8d984388be30edc2f84b6b87b6031c0384b6587c6057c0394b6386f630825b0c04118412d7616e8aa496b70c3c9054b4186660bc259bc35b03112b9e5ed8b5b01f22b9a59ac55103052ba659a8b6101ee2ba259ac0fd01f62b7a598c0d508d22cae0af80f094fb3b441378f028f4b1ea43d287810ffa097c53e861c965309440674b278d7a482c3494207840e08141784b0f89ba2c3a30fcccb0c3d1bb6137801f08721bb43e5919d1aea06ac2e38c06964b087c8b24b23843e2ff258fc2e322bd2c76246881e963709bc9384b1781ae127c231c46308952c5600f8b1186f632d2587c4e101dd204e1ca8813074928de58783ac834f06fc00f837b146e1ffc610875303c2069a587c47f103d2c2e38a810286c309bc1b04b03985e0e52580c47f19012bf635187fe95f7007c6104aef891e3202571c7fd0e9d2b0e16f8aa49553010416e923523312a960fd8c9f198d2a0613e865494fb09f432b865093fb0f246034931876e06f42f8490d84de23d617084f31749216622b881e909b123c65a8bb083970a9c0e548338322352240fc37f13dd036e26a80da8f771b544264233832208ca249c19309251e260c988588e8f064c5c343a3807e0e8a2e4c18d0b911cf60208d788e53064439442038842080a0aac31f02a901360c9804c8e73010469647238832343a211c19308451c7e00f8bf88e1b1b4c38646f3860e1d1a377c37b174d077612581dc82a708fc0a946c3803634aa351c37d000d1a362dd92168c8f1b4439c40f389b603ca310c42915f5173628f8c3683b711ec91d41d983b60dac0ec45858b7617aa2bec4db1851159e06b8a80897f153425f45138c0e1952288c51f0f7514262718ce28a0f0df460d4349859629f21a0c4df17210b5600c83bf072908c621680cc84270d741b5829683bb10a405a8a8915f50656284856f0a0d05ae1ae820882d3135c2cf865c82cf0934115415b847e17f20aac2f5054a1bba0a9c5e30bf9043609382910f121c7a079c2b70cb9008e0ca819719be008c086404d85ee090c3e9402381e6337c011804d027e06540cc8197028a2b2426d819b15461b4c0ad85bf03161a0429e81551622144417d86ab10a6054c3f74155809a0c9401180f319be04fc0ca8199032e051456482b703362a8c369815b0b7e062c0aa850f16061744586857d05ee124c2cf8b0082ab337c011804d027e05140aa83250a7a1a0407981950332065c56482b709b623840cd8aa3028e1b4c1b6818b06be1e642b6885719fe1b1c31b863b15fa2d0409380f5053505560cb819b032a2a8c0a9c4291619036e094845f0fb21c82026c0f319be008c6ad82b709b61b4c0ad819b0316065c0a9853f02762a94594824b0852013458a815501b6144428786f30ba22c920aac1970046337c0a9813b03362a9447a81431682356a026c02319be054c09d8d5b02ce337c01181530276065c0cd8aa5165210a412588f5028603cc6ad82b709b605540b281270e4a1bdc05c804d1841059e0cb819b10662a920aac19b032e2a94214824b0d19036e06d856d0e2202da0a9c023032a065c57f851303362acc0798cdf1ab60adc26d86d30316043429e8b6f004e109c10940f38046337c0ad85bf0b0a0db40cd81950316065c0cc80f30276))))) (q (q (q (ReplayFast.packedGroup 6 0x300440c4ba78d0e20625bdc37b003e010457e481985022c4440c801f206d20661408b11217a0dec8c2907a8f0f1ec48e28b8d071a2fda244c0d31ed10a065bd828109123e9a343c04106f62bf2244c37b174d0a065bd8bc5050212241bd84f305c21a1c6ae92ba89132dec5e2828123ea183c17084f306f64b4c6108c5d2342464c5f5803908aa1cb48c891c3108a09fc141826104221a1440c84890602052c13a81790e8a1e1a5e2cb7b09e60a048e691f517890a0602082e109e60dec247843d24da49a43e78281050a0074395917523e605348bf80e10d0a08e44004d2b86f600746954b7b96f62c4480b4b7b96f6034c58882e31e3e13cc588800920de01041bd91850512007400c877d04c6085410e877f0e5e053c71a8dc31d56058c2094b7b9fda0b8c1bd8b11003e24347b280d316220044007837b20ee3cd45f791ad1ec62dec7b35077803e2c441bd918520dd3d960698f649fdb2c447f69017a3ea403a7f6d1f501a63fb26aec6011aba31727f6cb111e3e40043c590329f1b1804330862c9ecb3d948c290769abb11448d09191108a098493d868481c301040704d2189e64462588c4331621337e35785d296df2dbc8f14ba98d621a52588c26919be3574588915b00820dec6908ba922e61cbc8e291f31f1a1244864856321960b8c60b84f3029a1a1422b8bf90de52c468ad837b0ffe2c4400f90169f5b46bc21c4f8d842210e4865845725be431a6aec2691f6d337e1348fa697f30dec66f485986f64612134c269003e2fe41bd8859230a357242cc26910b2007c5fc837b00820b749708fac90b32164793426984d22fe4146885906f647026aec8591ac509a642c8269208d2fe642c837b1aae357400f8b6096df12445b74bdf85760a625b7c71b238a45b242cc859003e3e341bd8bdf230a0dec8ad8f8d10b22f7c5fc8b6f0512161c95c8b251fd94ae67f28fa91fc12fe67c68bdf10b2007c1bd8bf9230b010478cc2dd18652fe61348fe297bf216400f8f8d06f646141458b6122b60dec5ef85871e324b7c9638bf8a30b216400f826906f62d8495c48599f1a09a41bd8d7120864b0c7c68269208635c4248828922b63e5c1bd85871f3e4b7c42c4b6f8922115c5b79184a50f00d4018825703ad46d6248828d0c4649a438c9191020e051493e4fa98022003c8c74f8da5823e347d482dd259e3eb41468491176642248ad908525be42027d6c269210d20de30188369f533e34960826922b60b74821828d092249f45d9877f238a10e422b903d208a4b7c8204f8da58209a48ad837b1f1a3ebc7d491b51f5a4b7c9438fb0a36b115c7ef91849fdb3fb47f992df1fed20de8da828d092220da970d23524f94b7e008800f0b72491278cc0d31e3146c637591b0a5bb1abc34852d785ba4b5a96dc6af0c652d560b2822516a94b6614591b0a5af0a2c6b551b385c2305c8d991a29edf034c7b74d678a02008a672c03d1dcd0a461bd8ce484d30a44134801f1acd4b560b2814e84d34b5414882dd008209a41bd8c3320f94b561488d62a59f115c8cc8fdf8f0246e2148c26905223f7c00f82dd06f6307c8014fdf96c60a461488fdea4bf088c0f74fdf801e00442cd86011fc2115c51b429184d20a442db8fdf0ac63f943c58fa48f3b0a043ce478b85121e2a5e3c45724bd1e2e16f915c8523456c7ee4269a59e007c6ae80d31aca4b3c000801d003e003c0088bc70b36181c300826925aa003c008859b0c0e3dda134c63718062f1422b8f2f05c213cc47a8c17237609a43e787d50e561e040a6826306520a443c586fb0c6a31925e3d2cf1aca2f1c960801f1e5e4b5617084f325a7007c00e800106f645cc8d09193239a3174395919104fe11540a6881904c14b06967801f25812f1e967801f22b616e45e352d18fba1262486c45712194b3e5b18d648ac700440078562a4cf0b7c01f9266a59b0b7c78c52cb84aa2e12398c7310cb507ae10f81fb008207aa964c28d25354966144828d2115456e8ad91f524b1456e8ad8fb6a58f09bc3c24fe781aa3f9a962c0d501a63dfa8b6d16d22dd4ade01e8165256e188a405c1fb0082202a41bc785106e114465f51e5a16a01048f2515ba2b60dec92c8bef24b2007c1bd81fb258a0eac6118fdf080e3a6a962c21f22e61fdc3fa917522c246740f481b504b606aa8adcfa522b64962592c7f722c22c92961c491051a46848c98719238645bc0a2843ca583034c78d4cdf803a337a95fc0d31ee14af60698f74a577034c7a052b981a63c5a65fc657197d4ade38c81069b9b0b7c6e652b589222dbc93e52b38c024aaa92cd25920054ac636592af82f24ab63098862a557198431852a988f218ca797c0d31e5d49666b88f9324b24042953c6610c994a9620383aaa5470b7c7d8529f858a2d4a94dcf1705123eba93dc69d24f54a1e1468586a4f70994319516785ba0a248b34c278512309a937c4b9075d48f60df923ca4cf47948f54cd98512336292cc37b235130ce1448c32809b0a9c02643e387b60f8a929c1fb03d5493600f837b155120d60db8834a47b1bac4d55231880a0ffc1bb522586ba082a910c21d17f9481e8df8d6e8e671ccc2884b6380822d8a8fec03b1c49308e01f91e318451b5e21586d6a3eb01048f3c01f16c5477e05d806ea3b71aa43998634a3af32d48dc51d1880e26d28afc2dd22bd) (ReplayFast.packedGroup 6 0x64c1018bd715650e3e0c9818d15720f2455a839d071232bc10e8d048407017c1e48071006e011c0c9818d155a21f467d827d03be2abc9288aab0256038c0728ab11572067455e8cbd04060e3c574405f99f60c5c63286db00be2aee0c9818d10fe21ec94a46db83260634630816101c6039455d853315622ae455f86db24162aca36dc6170aca0d441a685610cfe1aa4424884f0fc2486413982dd0db533ee0c88193031a2a6c67d8c65862e0194632857b02c133ee0c9818d03222a6c56d8bd715c2077c56e833919d309441154ce7833a335416e8cec99830c341734c6580ca2f52621d29101dd2136033884c981302ec6044c11805e0aec5e24c0986760604601c11500252e0621780670a620faa5afc38915dd2d1e5af8b4d168e2e040ce89fc98030cec5ef4bc5862e0bc41298bc497af0c349054bc584aa00ba574cce701fd20a6233882895ab0af45744ad38322063c5698ad50cf62b5a5d9c2bd18852bb61be8aec96830ae45a04ba785ba486c6054b8d86fe478a5bcc5b90d252dbe908804124691ea623788290c0a112c959854d0f52130a5b1c0eb01de14b40b04ae989c2310a573cae915cd2c5600b81bd17ae06a2588c03d25a92bbe7e18ae3a1d613cc87b49fd9f2627be82284f3207126ee83e908909e63e92404cf2920aa125481945e9901217a24cecf970d3e3e6a486c3ab098123d604f8d490145211e17a884690b314cc0b0484d8a620582423c2ad0f2520de2ab8095030520ce095811a9053181422646b98bae174c18c852b0d71209e2dd86909033148426e854d06ed1f3e21683aa8f77003c07747a999a218c23d3c15f0a691e7619d82988f130b0416285b48f0f2b8c30d45c3935e25dc2e189b68ec30ca4419475f86fa478a379c4dd16f11bbe1bf92688c5f064c3dd45c98daa1e22249c6d5092513b636785c8891703544ce44838da21bca0e1c01f0ddd054e20d81528383070c0e09228828f0b0c13d410185a22bbc1688101028e41fa1d8c03718410e5e1c1918285a32d8c00c801f06f60b448d48dbc85a32d8c00f82d1003a0e5c801828922ce460416e86e1207e3ab410a91d0872f0dec8d48e2e85a32d8c00f902a852315c4280414b86160b9a0a3c59d029604040a38b63003e1224806410186f604040a14147829630040a341018032007c24782890f0e1d743bf81b50366098c12f823b05a20ab40e787650ec21c9c3c182751a5a33a43e683b30201051e0a5837b05221804020884d05ba478c228877f19824aaa0a1c48f05120e5c40c8147028630421cbc289091e188c934882718650a461bd814b072e115c426414b82960dec14883b1090612441468bb3091620dc844448b86f64b0a241c01f20850ec60a5837b0ebe0ec20a0c49116de46d43bf927d0282051c38a87cd08790ec642c908687370594496429182960a4422b839b0906007c1d88bc70faa1e044dd82892019120e148845702960dec1d89185210d0e6e148845702960e6c00f83b120690e6e148845702960dec1d8918520f105068b7814123690a460a5837b22964b0c842414b82960a441cd90030906115c36c904089070b741448fdf04c50e6e00f860706f62c548dc845108ae0e5c9558f8d04ca1abc8c28b5d21010e5e0208f1921090a46815814b06f6007c926911523ca4444357829108a23e32148c5b90cc2181c357828104ca0e5c00f825f190e1dfc0f887a713fa1762110c5530ca9052e0a5837b044246148444221803e41120a5c2e109e6052c14882210cc218041708c170faa1e04131839784fa193a110c45104410a461cd829108ae0e5c842429185c2305c14887d50f02098c14492a51d790e6e815890d2229052e0a591490296444c84183978512496c5d9429185c213cc01e91c8829720a40a5845708a20dec27982e1183e4214110c60125563e34132869d04c2211c342414b8c5e11fc2ce814b0442007c1d6903684430dec8eb848b09060dec6a88d4f00820b7465a87d50f5210ec1cb839509da107c3f4839b078a0a443b8877f181645fc131826105fa08e4110879c8297122c24184f305c2305c47a8c650f9e1f2c3ea86d106021cac6ba878104c603f4695814a9053459c844414ba376052c000851f072e0e5420f88288c5f0dec4f742818c0218ba041c08305023592585c6af24451f8e1458d6e8c271abc2ea44f988ae33ea22ac01f1811114e30192da868f034c7ae428181062d8c00f8d708107020c6008b10820304a458540839622123c5d382810cf20dec40f91a10b1a308422a84530e32470c3d88d11087a2e445c6853b08320edc27c87e30fc233fc309879902020d1c041817697630a243fb8c21232645840f281b496232c447e68ba7974e30045b14ba796c6007c588902a904f1c640a281069033123c5d8843c8ebf01048da44ef8c6618b4132865704be209c32143b185ba4ad2142c3b5037e1d7a140c28505023f92142c281050a007c1d88c0289130dec2c687b1091a0e941c6881e87630a1400f8281162230047c840ff831a064407f4285850235941408fb70912123c140837b05be161c2c691730ffe207c14287b10e3647148f98baf08aa114c5c68d11087a0edc1d884ef0d0615b467f861302ee0402341c6cf0da21a0a244cb111f9a0a0640c82810912007c7974687891a10e2244c68705022c442448819974e)) (q (ReplayFast.packedGroup 6 0x2bd40438d2300420244586410587420fea048c18f031a2be446f88e303262a8c03b856b0ad20d541a883450ac2168c08281cd039e087c2fe88111036215c3e38791078e0f1400f8115002602441fc8b04822b087c47082bd02162c4c3658637053e2bf419981e515fd04163b1881518aa1784589408780be01642b58355031e064c0c68021010e04545518d23005a2bd458685a3020a2c141188bdd04aa2be457b81170ec6205462a85ff044607fc645411786aa0d440e681cf043a07e46454105831a063c58985a3031a063c470856b0ad20d541a8819104fa177c2fe881b103a1e443b383c5039a0e848d087ff16121c648f08113020a35bc65040bf8ad60d541a285610bbe17f404cd2a10d91021e02f808701320cec08785570311026602f8059031e064c0c68aa31a4600b457a80990b462c3204cc18f00b2063402f8193154600b40628d23010e008404c91cb15f208746594099831e063457a856b0ad20d541a881cd0eca1d8c3c88815078a0e7c11a818f031a2bd42ee8c551619021e043818f031a016402f8193022e02fc5848113018a06340c7819104fa472c57c80991946328402081050e2e1cac0a482dd1959045e5518117154d021e23f83a900b2063c0c681151a462c141d08cb1032606340c78181007e021c381872d19b6347416e814883030874683411580be02fe19d810f0301017e02c8191031e0634564833b00be06040c7819100b222bc458818d1592045402f8013006e09f46598cdd0132492c68f4099843a342202fc18f0322016445781931532063456488b1011a300c0c7819100b2064c54c818d1592024c566805f1596077c567833b017e062c04c82f1061e2e6c05d829b0db60bbc3038baa8133063c0c8805903262a640c68ac901262b3402f8acb03be495c567405f831e06440c98059153202ec02f836310fd017e0c7819100b20634564833b03262a6405f818b05e20c2c18c80bb053608340c2818f032206345648193153202545688093159a15446428ad715a62e842f28d7680b3017c19d8059013204540c2856f02c20d8c14b409980be0cec02c80990626062c15c82f10aca02fc0c3856f02c1159643e805f062606440c98bd70676062c15c82f1117e2f1445d409990fa01645b188c70d2a22d443e805f067606440c9830d052e159443b8873117602648de4565916a21f42b2805e918f22d443e805900be0cec0c88193118e0d9418691cb1176033448dc573030d231e43e805916c522fe127802e8d2b21f415d80348acb024c0468191069a159434a801291772a7c54e81df154122d643e805900be0cec0c58317178a21fe1b5820890fb21f402f46db8db633e40fc8c9a90fb043c15e833b052d016602f833b00b20af407fc10f052d016602f833b0322064c02c80bb008621dc0178873002604540c28557101a26d202cc05f01fe2f5c02c8065018a0cec0c88181022a472c1a6856518121a5645c81df1179159645d81df117d0d3646288c7002503fe02f833b0322062c0c98c11005e2a749288a9f03be2f5c55040df86722e8a06cc2550411017e07f80df00be063406c89230d2a0c5c12a820380ca082202fc0df00be06440c9818d15362b6c03280bf0719037e07f8191031a080c07188b3116a037a101c0ff00be06440c9818d040602ec55d8a9a840703fc02f834d01b2039434a80c10406159234ac193031a21ec43f80128acb06341ce891b0aca1a541c489391276004a34ac943127e004a2b2c935126e004a1a6c0ff031a06445eb8ae103be2b7456f88b5116646f44068ce715b103fe02f81910316064c0c68009008603fc1a68a9b017e023c56e81df15c20c345a08c42869b063407f805f069a023c15e80bf0b16010c06082030aca00b40f8812b01c603941ce829706b231840b085330d2a0a7443e891b07122d1c30491e89237324c0fc8cee90fb2dcc0ef8b588acb2d5c0ef8b70869b03fc02f8043032606342b2830d06360c4c55f834d0db707ec0ff8c8e869b06340c98ab303be2abc5588351069a04ac072880d15722aac30b8b7d033a213c90c82748acb15a42b28193031a058407180e50a6214cc5588ab9156e2afc2e3861716fa213c3ed845f07122ad207fc05f008606440c9818d01fe2a6c55683170db503fe02f8043017e03fc1c6c317041103fe0c8818d15b600b407f42038a620f9c072923a81ff06340c88adb006e09f407f812b198903fe0c68b4312422ba4678818d03222b6c0d080e31691017e0c6827d19f6017c101802d0256038c072838d006e016407f8921169a2d4443e839d169e0e246498cc319de006c574487d885e21341b280cc81ff063407f81f9191a21f45a28929033e2ba243ec18d033a068c48d8ae881ff063c0c9818d19aa329465e887d01fd0e3602f8cfb040600b407180e501b204ac0c6827d124624cc1bc83811286247449b892b033a335465e8cef00820e345744933831a017c67d820301b2248c01680e302560af400989271232084c0ce858b19aa33b416e838e9247247c4918012871f24bc49980128407080c0c9818d00be2ab467d827d0256038c0728abd24a22abc0ef8ab3061a05841c78531156d2af60c6819315622ab40c8818f1556067466a8ca5197a010464c887d8e2e480c395922b010d080e0c9818d10fe21ec67d8203156e018494a4203831a) (ReplayFast.packedGroup 6 0x229c53f8a21006616cc01485a31c0d14e612982550c1e08342df848314fe229c4b98a21006616cc01485a31b0910e6298861d09d2183c18885790ade14e42df83e3243e08241ae84388a7314c448789150da20f2c481800f01da187430785790a1608345c28069049a094c43c88e9032610a429c890711ee239443c890f0052168c01985b31bae2ecc0d688ee8c3b187438685310a46242a386c3cb0c1e012c28586f502be1d3c48188fb0b7e1c3447b461d8796183c025850b02a2187453b8a590a4628e437a874f0b7e2884386c4d107121f9422f87db0f811bd62c9870c8c3b0544025856f090618d42df8737041a2e1437b874f06ba09541268523114226b4538884b00ee01ec0c3894880970c442858593008e487c10680d9041216fc1ae823706d6093413d860f0d6e174c29885230872012c5388a77114226b418384290d5a214440b85fb0bc229e2025c311008e487c06c820d0b7e08241ae824d06d609ec30786b70b26174c298852308720f2c00780ed0b2e26c40f882650096191c4b98a59136e18744f481ad106514e629c843509921bd43f348338b2e003c4d8859305ce325c4dd461d936e229c00582130226043c534809f12a210d403d8e9c8097165c00789b10b2604fc173888d192e012c41c443992162454472890f10662f94428881717b223da1e5c5930a5214ac30e83cb008e10e4386c5d304190f2e1e584790e1920e609f813d13de21ac8c343cb8a5a14a42df83cb10431d3c106470d81ce1484386852d0a5614a42c9800b001e20842ec8311242a31641ad82a3058a0ae441c8877109e234c46c86350df6214c28886790cfe0ba41a6487794e62a2c31a86fb10a6144433c867f05d2280a427c50b0b2e164c26d884f12e621dc43ec2e70d3121de53b82e9140e27f44dd82f9037a27b2427c56f0a160c1c31a89ed0e6a1bec37e8853024a144407a867905d2061442789e301ee2522427c6790cfe27f44dd81bd12c120e6285890b122a22bc4728913106620e442786ab05f60b9c479483989b61bf4094802b11ed20ce33c867f05d223ca410c52d0a5239d43a7c00b00de4b2c039470d8b2e47a230ec57b0ade073221cc5930a5614a42ec83cb1066260481e852d11ce0154290898b08a209942859081218643bc1e681ab0ea21d3c8e291910ffa11e489f846901ce0d8489588b90c3a1c3429c84388ddb165c2c98e571c9e35a45618aa51cf60b3c34c43cb8a5a20cc473852b13220c1c3688521131614a44c0800b00e609942bd856f08f2073423480e7117220e471b8e771cae39c472786ed0796133c41048398b2e164c1e780552146407c8798aa50d3e0b3c34c90f69067002c296852900e614ac41981ff106f07ec71b48338b2617640058073106339d4413c1f9207920660fc89fc902b24542e388fa90270cdc92147cf801e30541d684df09c2128c250898f12fe22e414e897b0f9e00d4408c03104ae200e0eb82c1179d1f3e0ec89590b4a00ac3e3cdd71c1a0a2c6f440598b3a01646398ceb038a31c232ec2b50b4219723cfc24b016d1e46006800b23fd1d9e1448765836a47bc083476381a620ca395c48d0efe47146694719a27e09bc81e47179b7237f46e28e011e463792381ce0b1b8e09bc6f446e58c0e16ec34d46db8aa60e6421584728d2b112c5c3844e8d1f1b940f6419b870a066a2f8c39907b211ca2c4c557012a10b441b818706b20d6c1ae833b019e16245f045bd9fd20b7c7dc43a3843a0e8a2c4c42d019e03342c4842d0819162609580d30b12057c07580ed08f209ea2c4c12b09460bc43e780308aff06c48ee83a681bf2834507859a8047008c06f41cd8046073207fc02301fd15de01188188ad7008c5a043e380460f8a2b4c0232461081e011820688ef008c5dc405b8046016a239c02310710dde011883086e3008c3cf42f180460dda139c02305e108c68b785bd22c90666693881e80eb0e0434640238046066413940238b1215fc03a83e707ca08c423b84730045066e305920e832f0dfc61040759a7601d400f801d1922066c0cb837080eb0dec0cd8197046201d46208c208acb0fc43d64561843a25da23bc00b16ed11ce0068b76833303540cc41a5837e06921fcc1b523ba0e921e3c37d078b1bac0d842ed85da47aa1c9c01f03510dc611880748333065c0cc846d01d90db600b81bd23110d9e22b85f086bf16e437c43558d1e49121a8c35117da03e45b3435181f603dc5bf42eda2c635ba139c57706ce15fc1af82ec846308c41b883670412082c0cd819700de002c0068023804616e42cd80230aee15fc305850104e50d160ea85b2804715dc2bf8505004508c6118837106ce082c10483e11a750bb61738d66838703b4132845103850a7e12d81b48537181c413402380460d9c1af82ec84630f24118427386ce0d7c139423183e2313c118427385ce008a118cc7b19e60db41b881d51a160e4c1df85b31aa9073e0008d6c839b11cc23b83768317138c6684181877616b440183a482930ed4409411789c21394225410b85c60b7c7c740ff89ba14ac1bb4091867604740c1408f823a0612043c2a504b609ca02fcfcd1a42443202cc05f057a016419d80fe80b3021c02f8059031e064c0c68aa311c6237c048808f0216004a08ac3a10789042e0858339179502460c78059031a017c0c98aa3005a))) (q (q (ReplayFast.packedGroup 6 0x15c47945bd93e628f433e84d503fe1cca26ac63503f2414a1efc3df11f627cc51e89390cfa04e43a643df860a171c0a286ad1092214c42b86fb07be245c46f88f30a960c9433e85a90d8e426439c90d687bf015c05642fb85de0c24025852500aa0134307867905ce0cdc19a82fb1322239c4c9891f12ee173442488570b520dbe2f0898c85f714942c9804b0bb20bec0ff882685f7149402a8679009a164c02585d9001601cc307850b1cea205418180ad0df6214c0b685cd147105b62e285c714fd01562cb85250796012c13285930a62149c0af8055027b1a4417740558b2617642cb869900aa25f43e0883080ab165c007844d0b2617641ce805513220f7c09e40558b2617642cb800f089a0e740b68055027905b62cb800f089a0e74432898b13fa2edc577404d8a4a012c1e582650a16165c0078593009a0c4c298852702be038c13d85d9089a0d6c15182c505820b9c34c816d1322262c45c898712fa263c4ac89bb13fa19fc26a82fb0c2206fc1b7416d8b26165c34c800f089a0e740b6813d00aa0f7e53b8827040227f209ec6350e6604f453b86ed13f904f62e3813c82db1f0439b88271d11015602a8826827b19fc51940558402171c4fe8a32809b14941e58597001e164c07682c304f60c24349813d009a0f2c00780ed058609ec18482f306ca0d64292804b0a16015463183df073a0f7453b898b13f61b440b688a1009e2e2c31a86fb0e66214c3ca4055827a063c02683cb001e03b4161827b06120bcc1b283590a4a012c2bc856f0a16165c00580551362148c53b898b14a627ec36886a9008e0f8c03680ad0e761c344a481390b7a1d344ce861d08ae1a7c7e3470d8ade142c0c28187012a04445228a610e462862354c6d10ade142c0b688a1009e090c5c586fb10a61aa4386813912920614095810f03aa278c4b6831f054e2002386ce2308ae389a0b6c18f0af615bc28580d1025600b414b818512da278c4a48241063e0a9c09c816c80ab0f2c00780ed058609ec18485250096002c039870d00aa1f040ff87a70e651f0650385c713e51e9e0fd82df1c611e5634f86a88e6707ec72046a98d520b7c72940558e1a012c292800b00e604f41e58265130226444c380550e660e244bf47339cbe1a7c731405593020f3c02a90f721462b0c80f470d8b26012c29285d90796003c07682c304f60c243868981130e25f44bf838922060b7c854470d8b26012c29285d9001601cc1e5813d001e03b4161827b06120d941ac85790e1a27cc4fb80571d12396c7288e490e6e115c3398e7f167a0a5c70f828913ad1c362bd856f0c6a013c02b889301a205140958139030a24e231ace8b05be394209ec04d0796003c07682c304f60c24292804b0016164c473890b120623cc29180730bb2205431a813d028918d663184fb104e3a2472d84571cfd05163868f96827b209c74582e11ca101361e5800f01da0b0c13d830905e60d941ac8525009615ec2b7850b0b2e002c2c984e9089a14d434c813d0b7e2d941ee89fd15de18d44738915120623cc3ca86d10cfe051435588df10aa0614095810f03aa034447788e510f20c7c02646358b2e0f2c00784e9089a164c161827b0612149434c8579001615bc4dd89fd00962d942df836506b21ccc39a897d0f2a04ec31a838f0ce60614088810f0ca91e567f0845703f2389a39ac13f0e6a115c2de473394b227dc5c9867f0e6504f600783cb01da0b0c13d830909d2164c2cb85250d320d941ac804b0ade1e9c09e898714b227dc09f867f0e9904f6161859304f60c242cb852509d21a64025813d1322281c09f8794827b0b0c2c9827b0612165c29284e90d320f2c007844d06ca0d64025856f00161f044be886b0fce04f409d838f030a04ac08781d513ae25844fe89bb033e06b460e47e78e9a1f6e33d8a088f83165c00784e9089a04fc39a867f0b7a115c91d8fca8f4f003c27485930b2e1a6422680ed11ce245448188f30cfe1d340a288df030a04ac08881d5120e239421a908d209206f470247958e9a1d3e3408a928e9b3fc40fd8f9e8e6f281c501861113ed1cd609f8ff905be3ef231ac00f001604ec09f838f030a04ac088810f03aa281c50189f713f2275c4b08435055606fc403461d83f63fba292c3cb001e0c5429985250fe609ea292c5250a5e165c1e5800f089a14cc02582650a16183c31386b70d6218740058073073a0bbc4fe89bb15de1cd438686350e6e23da31ac303027e27cc50189f700ae134c31a80ac8e6b1cd4473473792060e2447d4735930e263c4be84d3172618d631a87348e1b07e40fd8e288c6b48cc1bd8795056a06fc32f461d931629cc5298a3312160c0c2698057015a1cd43ed845f0712286229cc04f00a22602025c539009614bc29986b7104114e618883cb001e48541b582c30e9a0822025c3cb0c3a13a402587a70de9012e18885790ade012c5c2843987c60822025c43907960c442cb862d058a003c29880ed07921874307804b03e209942bd85790ade164c1ae823704aa0934129853907c60f7c38687c1006616cc09a8675026e18d43a785ed081518d631a87370df61bdc42985cd0cf219fc1748961140227c4214802901711f0645386350df6214c2e686790cfe0ba4446474f936e29fc2c985ef1496462c03f85e31d663b6c2e5c01f0b951c36307848312e6) (ReplayFast.packedGroup 6 0x265a231c597001e118a33fc12f05e1191e00f87ac8c6b0a642bdc2b901dd15be0258533875a0eac2a9852d87fa0bc21f0c3e107391496007811b2516047a290c597001e112c2a6844c88f3165c00784a70752153c22743c7837a005c1e342db81ca11220e6c42b00e1057e01081bd03b225720a2c00f001627ec09d838e827b02440a28dc11b860ed409e4145812207147ff83bf027b28742d08a1a812325bc4b8859f12c50146048818680970144025404d941217944cd404b809611a402640518b26012c29585210b2e04f2026c593009614ac290804d0b2e1a64028814513f5012e025800f05b6012c00780f1009a14c41ce901f02be164c298804d0ba640f20afc597001e149c2268531009618cc02690412072115c5168525079e38da0a2c10b20360b747cf40518b2e164c34c89fc809b012c2cb800b0b2601342df815f028a01440fd8979041a073429085290a5a01bc12a820b061626fc34c83cb85ba080616f8fe4839b01342df8145009607ec4bc8525041901460a2804d0b7e012c2978051041a25e41008836828b012c0078145009a057c137857b0ade0f2c23c8533039a43ca299c37b17de3f821e5c3cb0a4b012c0078b2a879701340fd815f04de16fc025859718fa0f2c292839d0c6639dc1e790f28a4b16fc63e8525079e11e473b4525873211e487943cb8096003c1e5415f8096003c0af83cb8a560b6e29980f0828b14c40a24051801614cc039806f063201420afc04d0096003c16d80f102be14c437a839d0796428c1e78e4e879707ec4c042db85b61484026847908d2431c34f8a77217e13cc7db42db809a148423490bf03f6165c2c9837f21961a64167918d00823eda028c255041501362c9804d0a6214cc2e9805084371dc4397814c80a301342cb852d009614cc3198635009a012c0af820d12f207e473a404d8096003c078804d05b6086c02583cb0a4201444e689d30b2e164c4df8699027e19fc7f8404d8436164c02685290ba5013616d821b00960f2c02685970b2618cc29289c90d521bec34085d30096165c00789b10a46191a37dc5790ade1bb62c983e30ba51aa610d85930ba91a06129867d86160822323c9cd0b2e164c4df86990e6a2bba1e5c21b0096165c954821b079618d638c90c28c3b0b1c005807300de094c29ac02d03a90f2e025800f0b2605142e942fb801e03aa16dc04b11da01342bc856f0b2e164c10d891505b6174c2ea85290a460f8c12986331206242c104861706161a644798fe10cfe0b7486e42db809623b410d8915001e03c423c852112160bec17788f30cfe435c1379152809b012c007804d0a5603c216cc4210bfd086e29583ca809b01341e5852100a101561b282e680a3165c2c9813c809b0f2c29080550096165c2c9869900a225744b988e512c225b409f867f1f7e09bc0264051801614842c985970d3214a402581b9037601442ec80730436067416d897c843726fc4bc81f90c6901460dd81b90a42012c285805113a623b44df83070a6a0b5c16c40518a5214840dc81bb03420b6c50388f313f627cc180805104de3edc4358b6080a3063c368857b0a16003c00586ad0906191c42a804700a204ec3e9888d071e086c5ea809313350b6e29085930b2e1a6428582f505b209bc16e82df08f23fe216cc5930b2e1a6416c82db0da214d4485867f0d5634cc94245358da2063c91f927923f61444171815685b7245453b818f027e2e4c66b920c85b30b6416d8fbe8a4b0f741ce416b849a08b2026c97311ca013424182dd008e07e44b0895902b30c2c0b582e680ab012c107805508f2421202ad0810b2605642ec905b03e2015402386f48797012c107c00f01e10566025800f028b14a407840558096142c13789d311da0c1c05686fb10a6144416f8c490ede07b2025c5970b2614940ac85230d22012a026c9730c8e2392025c3cb0c3a0b8c0ac85230a6a0f2c30e867f00aa242c107804b009a183c0a285bf0c8d051602381448c3b0564291804b05de083c0078597136219f20a2c1ff02890f2e025820f001e056429182ef0b2e26c41e5861d0cfb20644fd461d83f20b7480d4535841e01540ac852305de012c2928915140e29dc09f8a930d020f2e0fc8f9e841f01540ac852305de14941078915140e29dc09f874f0795083e107800f00aa056429182ef0096165c4d885790ade23cc485867f07960f7c1f189fd05ba07ec86b43cb82b2012c2bc856f0e9a0f8c716420f841e056429183cb0cfe19f453c43cb82b2148c17787db13f5083e0258305009a183c28591da809705642918055009a183c292804b1322083c29281590a460bee2cb85930d21083e10782ef12f9083e4c588e70cfe1734107885282b3149402583cb0b260e742ec82fb02b226044be85350c3a430c16e8fdc8c3b0f3c85185bd85ba3f0a29ac04b0a4a05644c8805511ce0c1c17d897d001601cc026860f0a160f7c33c91da89ab0e841e143df87be395416e8e2c87bf0b8c16f8e2082b30bec2c9804b0a4a1764005805500e6056448a8a39140e015c41b83df0289056617d80550a1609941e58525009a183c005804b00e6164c2ec853509d205621efc2dd1ca1056618285970b261a4c1ef81630b7a171c35688530df613540ac89171412015c31a41598b8e0c1433e88f300ae056472882610082320226ac4d51d16)) (q (ReplayFast.packedGroup 6 0xa8c1b1836b0cd2199c110842d08561054017888112c625bc13a84d9049605ca333c2cb059200d443586690cce0d4416282c912ba021c025800f057e0b2c1b5876f01de03ac3f382f101a212a4033839908f91f9e4ba870312ce164c217896f0bd60e641d589630bbe09c43f3887784de383a435c2c9058a2574043836b06b621da3b7c8b7001e04743b786659b3e368c1378dae86a30b2416582c512ba0afc1b1835b0cca21ac333835090ef25bc44089670016164c4ba85eb0bbe08b44ad80a300fe29f47594351916e1ca44af83ab12c6009c440842f0732206412d835090d70b24336808710a316cc33846658cda021c33286710e6f0b242d9466585960afc1648087058a2574336822100960bc429b8021116e257c005836b06b618dc332855512ea24644b1832b01ee009c44080cf00ee02940bc822d0e8a177443086ca8ccb165c32a422180960bc42cb82210cc919b600782c50315199645b895f0096003c17885570aa625d408c874f12d6101631f815f9e9e3cb41378f88810f012c2cb800f0b260b2415f82cb06c60d6c3378665010e10140af895f116e19b439482f10a9e155c2a9896d089e046448c874f12d618fc7a78f7f05ae10d44b0896905d218943484729885a2204356c02712c519b616482cb02be22dc20280870e6e1994337804b057e1ab41788415085a19b426c89628d5b22dc4af800f0aae154c08c874f12d618fc6d8466d82be0b2444082cb116e021c39b82a306c60dac215896f049605cc13ac96512de2204005859300e225642eb80530b8a361a0afc405010e1cdc332866d0cde183c025800f05920b1415f82cb05460d6c0af8851082a15cc21686ad107209d4394884f023203bc23784bb0ad2061a3a3c839111627644f2824709b2168c6e3819d12f605ce5da81728e53023c07a8853098627644f2839f0b461ca213ac42d1072023c21583990ae6003c1d6811d0e8e213c135874f0312027442989e113ca265c26785e104e9214e14682891bb92146025800f05e2155c2a9811910a2230c45988d101fa1e0a428c04b05e2154c2ab874f0f061e9c427c84f1b591e0e3c187c7109f367c0df8da08f0710743c18f1b1003071c79d4783837a20020afc04b001e26f4460878305e2155c2a9811915ce272c31f8f411e5a057c6d84783885a20e44e08783139d101604387370cca19b433782c9057e0b2c4ba884f0096165c00782f10a9e155c2a988db13d60464227874f14da10143998a250056023c1458db0880b155c4ab836b06b6100c202822d019e26e445581ad00f600946c7484f857e0b2433686650e6e021c4ba842d0d5a20e45128a8513d61e0e2d187c68e8f372c6de827105162762356c087085610b420a82cb0d5a232a13ac83902521c843928783102e09d43a389d918aa27923a3c8390f8e1f6c0df888f133e31d41938746900f10fc3194801838a0a2c827441d97a206f40e3905e810f003c16282cb06c60dac400808710e6233420e86ad1196201c45c820900d603aa40ac0291191201e1658087100221cc16488b7058a230415f88c30e6e1994336819d07562324014880710291ab616582c9116e0b1446082bf1186183c00786ad0c4a03ba356c873048e064c151836306d6236436883010a3620cc45c820b041216fc02386ad10a2215437b87d3016a0c9c03b9249117920ce1e4800b0b2607c40ce80530b8e01c42ec8e3a904327744e2825b13e91fce0df8dc4810f076c04347e79bc20ed46f147db837e37441da8dd284e3370c5ed8dc0811f1f9c6df40878322200439b86650cda19bc307800f05920b1415f82cb05460d8c1ad80ef08de1894047808710721f6c4ec89c11442223c368824704e20b9c4f842718fe609c23edc8390096003c07580ef0756165c2c984d910660b9c0b08047109e1a643ed888d13ea10745fa47db90420b743ed81bf1b75213e02582f108a2165c00785930aee154408e874f0d2636cc6d88dab1b3a46cc6d0408792be25744b1897311021364180802702521c843c1808706a30b9c4b0408f801e03bc23783ab0ae612ec08e808f0e9e0d446d4883912ce258c1d0896a90730094015888e90031cdc332866d001e0b2416282bf05960d8c1b5835b01de03ac237847b0c4a0eac41c884f0ae610bc1d585930ba6082c40085970b2621f40258500909f165c2c980d100ca0b9c34988009073230c46088b7001e002c1d588c91066096c173834c9067205440c87e690030ba440089bd12ba26fc4e0802b0fb61f9c41081bf05163832410c2df1bbd2006400895f12c6258412d88191bc2378c1da8de890332f0c1dd83bf214120566df900f07764052400c80112fa275c4f8819d005636fc403cdcb051636f2400c8010f4e00ac12d897f033a2f42400c7db033a25ec3f9c25b0fcf373c0df8de88fb737346df47c192b606744bb47a792be00ac4ec47958aaa12ea3b7c95f01f625aa3a6c983074226221a8c4c10e9e1d341a8474f8e9e278407b89448e9f03e407d892c8e9b3d4c7b083bf1b4d0d46260835112c628543998f1f037a369a39dc8f7120e0e8447f473785920b2c01a4735812e4922399cf351e82123479c4723916e06b445e470d92f6019447742d785ae152c16e82df0df705d495686c68deb1b5412487928d5315142a58a6c8c2b1854158865a8d3f0ccc94446818512) (q (ReplayFast.packedGroup 6 0xdc61b885b287c7148c96e437195c21abc2dc85d31086180c316866b0b3a114c2df860f06e2487c02383db00d20f8c57385371516153c56c85510d260cd447c85db0906296c54188a909a2146431745db91c624444758901121223c407e85da95cf137c5458ae58a4615341784ae18b72184a56fc491051e278256ec51708be2ccc3524adb892a446c8598fcf22ce41c213cc27904e52b662dc86af0c061a4c184920a95af091421285fe95a711bc0774ad19c2207fc758461f85ba09bc30f91988bd319bc11185e90ed52b3e01f82231e212b36304844e92e7007c78d48f5808602ec47a46b1849e0ce411645cf8b9e458c4b943eb8d5e1ac41f54acb807e494a564c0a1171e028a561c3850c122f4a55fc85d0fbe126255ec383012a1032511c093179105fe006840902fe08a405248f991f2120c5114abb8c4e03c2295c6250a5611f255cc7e71565189e18a8626956f27544e28927132a234e19688d2956b0674559cab304e20efc1db902e9567370481081c51ffd2ac66be8d85037e35fa557c6cf244d22c626884d915c90b2e27382cb0ce91fa620f851511611f0e28a84d10fd21f0c3f24aad9d5206f46c947e7954e1f9c6ec4aa7837a06fc704461b8fd6186a552c8371ce9163e36783250b1e211a551c02b02512a8636785430c7e4952313c2c50c4e09ea54fc3310d8d2a7626f85ae953715cc2c084bc9533153c2a880a49517180c2dc92dc881f090c20748078c0a1a2c40349998d3a470c8c885bb0c0e0a6c34984e9059e266421d452d82560462201c4030a5929f62488fad22dd26b621689ac94f31804330864e905f3134083871d8e3a20ba53bc49b05e129ce6cb8d891b2204046c54a71819e298621785d694a70a3c3b24a45808247f2519c16308fe047a516c24105fa0d5a07dc2a901f6049250cc33508ed15ae184856a941f153c21582f093db0dfc36f49d38aa611ca4e6c4ad075927261ac8365045519be01f925e84ef180c337847504ed26c61d686db075526b604b8b28933b09bc00d81f9190d262e127924703a925ce10f929892db0ae414c835904f525a612b80ca819b095c06649338256113c3b1808d0aa20142495c12b01de03b4189827b058200d2494cb8301dd248e1b2836b04f524860df8392923b24747ba84af222d247625684b11eb9244e94980ec9217138407643918c0a0e42342c5430d09199e2a1866692072db40ba440f9716013c20748ed8b7617b2082c419020923865ec80290b46338a469c54b010a179495848cd858e07522edc153010a0cb42ed4823883649d21fdc41b0bc6054c41183fa91970ca42a48178918f009c15484d9024d22fe2e98c950bad0b262d785b30592352c1d644c5898a2a2427f43538e161bdc37e87e906a6049a45dc2c904e522d6302846f18790d2e183834a916313441c4922c909b0c6c42648a18c4a19da43fc24b0b3e47e241cc11103091e7e250840a8f2f0b7c8744747864605da342c6390d8d1856312867285d30d8c17444d389a61852211c2cb09ce04d21e1c4230f6e0f0a336c4e7059619ca333c63f0d8d199621085fa820b150408244ff88521e7a230c461206207fc71a446183f607e4734440588560bc420283e708c217542dc84fe880b10ac1f542e986ca075215fc30904c30cd41394221a322470c42282610876185c3424173803200746be408785920b1415f82cb001e165c043817305d208842b985710a9e155c2a98815089e19943cb85970caa10143a788b301fa2342202c6670cda009446088db080a2342336c8ab113e101444446678042012c1b58735019e15a433381bd035a3cb44dc863f1351199e3998f1b1e623cfc13789ca8ccb088404382bf05d2165c2a98655059620542ab82c9058a00d433287370cce2b9c6d04665918626f43a7866484430b1415f8221137a0b2c46182e902e6012c00782c905460d8c1b5803503160bc420a842d0b661d1a110c2e902e6021c02582c9058a0afc165866d05e21054216842b044200d42d983990cd220e444489cf10fe168c4e0487f848e375c1b481ad132920e6047804b001e199c14480ef109e11f4258811c8cd320e4334485390a6023a43bd09b04de418239bc73723b236c2435c24904822632428c9a3148e17845274815801e04642aa811c8e6f214c1478dec8e471c8c4614669902a21ca2edcbf302f10ba60b982c50596176c17488c1005627022edc2cb059200d40b982c50bb627044e785b30b4637ea1b4c36b06b6492411680770bba0da2174c66905960afc16481730f2e0d8c1ad85b3083a096c39b802b05d227c239bc00f00160d34174c58505d119a616582bf059205cc3cb836b06b608b433487370fce214443588bd0bc62352435c02b133e178c50d4851919a00ac50847e7a122071c80447978f4e230a334c723035a00ac4cf45db8cd20dac1ad85db13720d44116476f93ca05c44454669810e199c0b981ad057e176c4f546678cce373a2edc08702e6176c381808f0fe6199e6ed826f1b79176e367808702e60afc16582a306d60d6c2ce8351045a199c2ed89a313ba2334193823b035a06446e78ddb04da1e5a2edc5e50bb50d462c985ea82e7021c0b98351238e19c2333cdc910ee37aa1a8c351058a0b244ae8087057e0b2c26f80350edd08862c0885082e70d4416282c912ba0b2c45b8087057e) (ReplayFast.packedGroup 6 0x205c3a2817900ee4944471831b04e61d8c11b82570b8e07642ce86610d7a16fc2fc88a300fa291a02cd23700aa189c04385970caa18dc007800b0cf20e3c4a2895711be24f449383250a860c6c363827310ae016448c8253049e247c0ef892480b308dc3678325108e016405f894a8197165c32a9237010e0a5c07a80550d1618dc33c80cb14da255c5048a4f144a151419181390742132c0ba84990fbe1d02065c4ed0ab6032c4f885471269156e4a289f90a8f04e41dc40cb801e002c26580cb071e24f419283a1157e1b1a065c4cb07722a7c09c885d13ea1f7c1d0849880ab48dc04385970caa18dc025800f0b2619e4349869106660a5c07a811b09ce0154507858b198213b42a380cb144229a44a88a4b09960e8455f8a9e8a8f237c48384ed0e7623dc54f84cb157d13b62ad84ec8197162c02585930b2e1a4491b800f0caa021c3498333052e046c2738055141e18dc33c851f019613b62af85430a8e13b450a40cba46e164c2cb86930d221954199800f010e0a5c08d84e700aa012c507851f060e063c2c586cf01ea18dc33c80cb06622a7c42d886124f21d142e686ab02f2183c33b82e702960d9403b91cb0b8616cc469807b03aa00b444b40cb928a24f406589348b17012c2c985970d2248dc0078655010e1a4c19982970236139c02a8a0f01ea18dc53689571526293c2a2818d0da20b9c18689170a3e2894065c4cb07421064968879880ab165c32a85930d260ccc02a80ca87731aa419886fa81970ee42ee8593246e021c2cb86930d221954199814b001e0a5c08d84e70096162c2b5822d0196171c2a782f1075a10b41cc88330cc22442419c39903ae00cc306866b0bc228f441989d48cd719ac4d0460d92de286c4c68ab5139d032e2cb86550b261a4c19983b90bba08b42b59237010e162c348814b001e0a5c08d84e70cf2032c1bb45c790a218342f285e3150913b6521893d09da293a065c00b00e603d404386370ec607542e3842d014a032a2e3c3ad082a002c2ee809f046a2adc48288fd0cd6171c41985e5148624f4276c4cb09d920ce4ba8993152620cc4554905927228f44d088d31451171e2ee800b013e08d433585c7114f087c75e466b92b626544bb8887106626da2e3c5c700f601fc49e45d99dfe38641e78eda8b8f21ec45588d314210ee691b85930b2e1a4c32a8333010e0a5c007811b0772164c2cb86930d22139c173851b86ca243a1dcc5930b2e1a4c32a833302960ee428d82e70b261764005830d00e625fc51088f700ae171c743451b8b2e164c06f43b9a46e165c32a80870b261a4c19982970c6e19e428d866b0c1e4a9c1dc8905114e24e2482c14b05ce183c1d683990b2617640058365061a075c03988fd120a24243b18ab9123119ae2c99237010e165c34986550666003c14b811b09ce19dc3b182e706ca0d1228dc593246e021c2cb86930d221954199800f052e046c27389150a3619aa48ad237010e164c2cb86930d221954199800f052e046c27383b90cee146e28d890e922311f4107490f809623b42c2822b0a9e18be20082f08a3716cc12788ec877348dc04385930b2e1a4c32a83330296003c14b811b0c6e4a9c30783ad0732164c2cb86930cf22c2c31788a70a36132c53489890b8e438c1dc90fc914f28f451c85a910b649e42e68cc111f5146e48485150a3623f40728a588c5f0e6448f8951128a255c49c85c70996150c6a1862e8cd748dc00785970caa021c2c9869306660a5c08d84e70cee183c1d68637001619e4335827303ae162c2b582f306162c2c03988a711fa2414484891f11be254423080570b8e0ed47404909883e063435484ed13262a4c2e3862e920b0eb41d984cb08c2262247ec51b0a3a2452453c939147a25944e18981031a1aa419882ad04822aba335c5970caa164c349833300a917fe1e78837156205160148884827f051409f8139129115e600780ec881f147420744538daa1b4c53d43e395660f8c0e381bd20d10f8e1388df086e30cd434942718fb609c2148c55118bd01ae12485fe80b71abc2dc85d30c0618b4148866b06e20f8c47e845315c215e42ce86af0b72174c16285bf0c06183c2cd921f008e01a4035869300b6229c24188e910f223fc482890e914f292c53f88a7136e241603f817091fb283c54545798b660a421fdc3a107f513be0c6819315550f8e2dc860307c510e6199829880b70cd402d43db851a13ba148c6af0c0618b422982c5052219d494f8603151615c42bc8c3d0a010a4635785b90ba6114c57083110c0618b433183db0872114c30186af0c5a16e41ed8693151613f42a6829091f33b540418ee687b7180c35785b907b61a4a478c07b1df123ae0b1847f0e9e03f446148e3922e23a446988fe87b7238c570437188a62b8430186af0c5a0e141b88b7907b611fc14888e386ba052a148c2c50c0615ac54586550cea15e414843db95c20f6c454c3370295176e2a592af0d890f6e1b886030d5e114c3168ae100220c442df860f0cf20b9c905835d04122a2c02385db10860f6c0768ae70caa0b2a2edc38500220e0c47185db031a137c68b811901c623e44548a5b152e28ec367854b0fd122a62418905115223f2471c94312aa24ec49b88a989a20e2456e462f8da2107c28d879b24f21a922edc947146229ac5288a1714de06342a586d10fd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36616780b100b21aa402a8679053a27ac54f88610e8a055c06c8c391ad63eba06cc0b100aa0a7402c89e111d6039c4de80d9201a09bc84f846f08f6422c080906c81b301640b28055053a27ac19886a9031a19e402091670dc2085410b80d882b7099c1358aae81b30a74434826318661de48b081b300160ab40d08aaf1d6a0bcc17f82fd013e25ec38680d882af1aa414e89eb153e21843a283311e8205e403b821d01f6265a058c0590d52063402a800f04fa0ca408f815714da03f47a08ccf1e5a09fc0ad82f9132607cc0c781f702be1e4c1ab89d516da1c9c058821d02f1063e79681fb03e6333c33c860f031e2a4c18292850d4d0be67a0800b0616052c1ad835d066a08244dc81ad043a25d474c841303a9063e796830f0d5e0b9c7c0835d03f634da0adc2f91411055e22886a90b2e164c33c8a9f10b621748fd923302ae3d0479683b902b609fc16b869313f21a7430f8f890c4a280c266865a82af114407b80fd0512234480680e7139609bc135909f08de11ec072925920da241c0808be70a3a055a0adc2cf0d522a7c430874510ba1bf443186cf065206347a08f2d077205e413f804100ee087405880fb10ce26540af826b0fa611ec0f98f590b4e079a07dc33513920b9a058c30901ce0b9c19a89a90fe222f202cc0550cf225144ab80b1053a24b4195866710ba1bf402c88b3099e03ea02cc05512ae016449f80b106460c944a28679053a24b4195866710c618fc36780e7124e063c144815b075a41e20c7c29d125a0a946668f411e5a09ac3e9821703e606e4492891f12320b1c50c415b928a0a74496863f0512123c806818f04de11bc0ad4325928a0a74496863f21910c8e4a2867912ae0154058829d125a0cac33388630c7e016449f86cf001e002c1c783230e9e22cc073892705ea0a9412d8d2f20c640643e9823703722464466802d1296092c43d4323801e002c1c78f4f05f30b7478b40b180b224fc4ab86cf128a150c02a8597001e002c2c9867901ea149408f811b124a09f415e84e5065e10e4349869b071e1854274894d0c721334342885d10c648cc3ef84970162418c10f85ed21b102c621d87d50f02097c15882f50cb6340413787d3042e403202cc957128a01542cb800f0b26114422580b100b21a6c4a48435031e0a74174cd310871063e4a2800f023e24b431f90cf21160a247bf40b192ae251402a8597001e164c33c869312a202c40438439023e24b4195863f0cce216c42e92790dfa063c307861716ea249a0c7c439125a254426484510b2e056c31985cd11be038c07d88b28163254422889450b2e003c316894d0c2218e4058815b0d3e047a0add0db213e0a747c48289125902c6007811b11660a743a78f8880b3003c4a284c912ae1b3c2a18055001619e4345838f064a01644a686390d0a216c42e886123f61f6491986fd09a6249c058811b11660a743a782b7024902c618a804b0586038c13d88df0c1e1abc0c782f90a321fbc056845f082a011c1e6838707de24e202cc957001e002c345838f128a015404380b10c7e016449640b18c4e249c007800b0d160e3c2cb84510896251402a80b1023e24b412d8f4f219e123c1d690ba8163003c005868b071e021c02a8059853a0a64292811b06b20d74492866d0d5e082c0ef891e80ab016402a9237010e165c32a804b0b32003c0588339052e056c2a78449001e046c2738087114216cc3b1824f03a9056e2cb865500aa02c419c85930d36054e18782e6816348dc02a80870b2e195400780b106b21acc14b811b069216cc09582e8822b003c0c540b1a46e016447685970caa012c0058593075a045404f842d02a6198c05882f082a7016400583ad246e01544768115013e10b431385970caa012c00786bd241632142a7818b05e102c62a780b0822b08d402c40cb873228f45128a5d017f0e241f140b1a4161a6a02cc0550b2e19542c9805916b61a6a02cd23700aa189c2cb86550c6e003c00585930cf21a2c02c831d06b20d7414a83390be60294058838f128a255c49e8927124a150c36385e510be205c05f89190476163c65b821d1a2902fe04381d70b3a054c4a540b18b2617cc04386a9016207540eb80210b3a171c05f8a9f10ba217c43087b7102e1d1406589a31422291c212815a8197032c4d4899f0996106408a40cb8196054c50040bf8d5229b452789b9144a2a1404283fa81631aa40c685930be6189c05f8a6d10e2282452789d512ea26e417a82ad0476021419188470fa60d5c5b687bd0e1e1d1c0bc813901f2245c46d8c6108460394023802114ba02c4455884d144a135451e4323994e32a465c819d03ca1ee205fc18d0d9e2a7c43088570e8a02fc12480850bca032c7598ec31da226fc4b0826b0372099c3c94249932a256c2a38249135d032e04285e50e8e0b7476840bf93ea27144b389a30476211a02cc0550d1648dc31380870b2e195431b8679052e03d40658059031a1aa405f83230d9e0cc454f886110ae1d140bc80770b0a08bc4718ab7063609cc11b854711a627d442389668a8f266c423895a864728244ea897506460bd41568a4f031a161454286f516da05e403b8085045e26e205fc05900aa48dc0438679017e282448b831b04e6094c12784ed932612660ef89b8817f1aa42cb8655010e0a5c07a863700960cc454f885f10c2) (ReplayFast.packedGroup 6 0x2022040c049015a016435480550b2e003c2c9867901ea149408f811b057a10e414c8693063a0d641ae80810d5e082c05782cb0162055c3138139137d055e058818d04ca04e44cd897d04720bf40ab85a9155e2184156874512c230ac0ea802d1119055e4cd814d8bc2280209cc6cf0b3a063416e81750e862db43a286f7102e21843648139049225dc0ea802d0042267c44389af15ae090c21381ff017104e60ef836e816313b450440af82ae02bc31c8499141102be50181df1365020602a800f023e046c15e829906ba0c7421c852501ea012405680590d520634336896d04321d8c0ea80af0d9e18e450189b312e20b7404040af831a28244dc8a8f12ea0b7436980818476240c4234049815a0164354818d00aa003c33c8049010212340588525023e046c13e82bd08720a641ac835d029a057c4b680af0ec604e210cc9d50c72274209cd05d202607546f38219037a25d2057c00f00aa01640568049010202c408f815f12da046c15e829906b2165c21c818d0d52149413e835d029a19e422584510ec6475407281d5015e3ff47c78219141204e448b40af86fa0a846a28dcf20ae16341db80ae8543063410c8a09122e25d409c81bd1b69086631c8a03136625c44e8821f042e163a0afc05500b2063435480ad009202040588525001e046c08f827d057a10e414c835906ba05342c985970d261234357820b02ae003c0af83912199057e00781fb0722404a0abc9930c72263a0a6c5930b2e1a4c246837d001e19e4273866d0c4e1854357844b219a082c809905d03f6264c4be897712f2087c10b858f165d02c624684950b2e003c14e8f4901ce112c06c84e3010e0e443394081809202b402c805501620eb404040e78c7218f44f540d9951e18fc4f34081853a165c0078f450102124447589eb216618e422589e701ce0b2c3d4866c8163012405680550b2e003c2c98525023e046c15e843905321a4c1ac835d075a403c05889b90c7226cc33686af216e082c0fd8976816341640258593043e087485c8ec90be61024200867e809302b402a8593009202c429289a9075a416410f85ed217102c614e89e1075a02067a2828f20b1012653680ad00b201540078049010204bc08d4081853a278431d8a6709ce234407b8f46809302b402a80490102149414e89e101623a4c75b40b1810201542928f4700aa0204292829d13c202b402c828f02ca3e82040c04914da02b402c86a900aa19e44d480d9010202c206cc3311d6e087c2d488610e8a05e407a828f054102c602a8059015a01244d4839f0096165c0078593010a01ec52187ad113e08d421682f10a9e1a4434d844f02be29b4025829d13c218ec53380870c2a2bc406c923b07c90126058807700b229b419880ad0d5201542cb85930cf2010461c873f0e861d143c786f710c21b242ee814d0a4a0a744f0863b14ce0124116833506e227e431382e505ea272a024c251049a227c4c48a650092212a0a6c05914da0cc4354867900ee30e43a288610d9226a42f08a64816302c40568055001605340ab85650149055e02c8a6d06621b3c43680ad0d52063402a85970b2619e410a8525053a278431d8a67010e19cc30781570b7e1abc02d869314d20dc43148cc11396241c15282ff0696212442a88570fa61b2411b85dd0459055e82d828f0dc63d2c8ba9252829b21b40058ffd0dbe1eb48b083f1014a085429291651e3902c643680b122f904ee1608b748163012c02a80ad01620bc4536800b07e2029405085590a4a09441bb829d13c218ec53380870ce604ec02580d903b60f9209dc5970b261abc62283710459036650a8399145e0e2c7a1905715be4292058ca6d0016164c50a80b107e202842178399145e2e64532838b0bbe42aa058c00b142a290c1d3842b085a1ecc1cc8a2f013e47841c582150a4a3d0c8b29056815b0154864805900aa003c05880d90432057c167800f0b2e112c3548679053a055c4f589e1153e21843a280ad187204ec24783ad1ad641e209dcd6b211502b63548679053a27ac54f885b23f649e419889e102ae23ac4ef82cf001e165c225818d009616642c98165015a422c8238ef522ce1b848a68215042e17cc0ad8409137a112407189e3027623ba056c041059e19e421a826313c61dfc3bd868b0e5e45d44f4814d0a2e0c1c2888d6101590866007805504fa047c7ba8289210d07ce020819681b3003c02c805501b209f408f929b1eea063e07e82dd13f103662c985970d261a74058805501b2410c0f9825f0eee1fac0c791410d5e452c4ce92731cf20f8487a418f831e410a0f9c055208602c4137914b00b645040c7c80b1fc503660078597089644c2058c0590d5201542cb85930cf202c406c8693031e27ac4f08a9f10ba2184431885724661d144eb82d711d6039c4de82f506621b3c0c682dd187201dc0f982a3058e49243e98219049107ce07389bd09ca18544f384cd05623e74137865a831f164c2cb80d90d3613a434980b108a2016402a800f0cf20a7407a852502360af427282990c2a0c741ac835d031e07cc16e8a091336087c10e85da83e71a7480682dd0c3e427c3579097041607ec4be418f8d5206341dc817514da26e45048a8f0e822db436984cd24661f7c24b843b0faa1e0412f82f505621e4c32d821704de403206cc055001e03640afc2e9023d)) (q (ReplayFast.packedGroup 6 0x14020b4c59319bd042605880490676039c2b9804b0b32165c007800b0b26175c0848169014608b41b2920b0d261a6c35e8625089105a6024833b1235042602480b1010e0cec14b810f0062164c2eb82990096165c06c92a70b6607541b28b2681b300c40ec80d881cf021c2c085730b2e164c2f685eb08020cf4216822b02ce062412785b3006619d432a810f01b310ec2168033087222da058c5730092164c05885ed0bd6100494640b18092165c32680b101ce036422d91470cf205a42e382490b620cf4116836502d6002c2c9803305ce1a6c1e6806d090a121c0488109151e177c53d4487a126413c7068e85037a07e42e74485801601b447f8897142229245238983009e167c74241698b2e193407380d908b6451c1d683f1085605a421bc09d045d05a62d7839901b2165c3268169212641b483c83b5144a286c155c5e1133d05a61cc80d90b2e19340b48485204e40d41da821f133d05a62d780d90b2e193486a821f137226a44d989af132e267c2a182ab050610dc0b444858b5e0e640058593037e024416381d704a601c42eb845f08c22bb488081ff1cc1117e4c9898d0bc225da073c33b2511036607380d914cd116e216845d0b8e116c163838688b716bc22d81e3226d116e2d785970c9a117a058c5970c9a0eb40248593016210bc21685af073217ac22d803508ba171c09e845f92ea25c44b580910c72453a22ec33d0d2d04f63f3813d2099116e2b9800f1802095c0ec811d03ae030459b40b1816200c41b4c5af03b1039e0738a6d0c762782124c33d049102c601a845b0162078e0848a7b0b462872084c5a10b4a286a058c03508b619a42d885970c9a383405888d111b618e446b40b19b8e375c0dc83ad1bee165c3268e0d0f8e1054024810914f6299c45289e7092a0cec14c81e306d2087405841099c1a04244558639113d04266eb8e0d0f8e1054024845d14ca278419d829d053203d41b48109043a26a222ec3ad1bee15cc20a804901ce125419d810900ee061a22dc5b10b2e19344ba8971110225ac45b809112c618e40138e0c887719a46fd87f31ba90ace6e48aa71bb1078e1598247016e04243858a670dfa078c0934439885610663948274864700ac19144138e9a25fa1fdc96f0b8a256202bc21900ae239a10cc3fb009e08621fdc87900a623ea1f9c88b04b622321f7c96f12be25844ae86d502a902fe1ce8893111e02fc44d43e1876e06f483943cd8ae6012c2cc800f05b50c1688f83b71c0d086602b889282db06dc01985b3077205b45798219112505b60b683048773392471d81bd1b0d015e29c805711090e2e442802711710e1e12b853486df0eb406180c1017a075410682e8869702e4125823d135d0d26473873b08c10c960148ab30fb637ea191c5a515660c2e0fd8e0685d325ac4ac896705d2258a183c2c700620762182c98d0b822642180c8371c2d0be644f8885112e223c174c3a108c10b962d2909285af164c2168ce90bdd0b2e1418d52856306f426242a18802164c2f7425d8802002c11380c301450926127822c80fb01f4492807f10f501f6042807d110d08ee005809f085a029210cc0291561078e26684cb1439062e2c9842b0ba5057e00f8bb082b71ccc0ad8491092a41c20add131091e41e209cc00b045a08bc12880a0822b213c09c811482af23ac3a788b2827306f44004115909e3c6c0e28f24810302040e281c71d4902b610e82232121020675781bd1d7d016604080591d6d020610e822320c1016610f8ed080ab3c241458f168093015405680490102016414e89e1051a0a2c79b405980b20204536833100921aa402a800f0cf203d4292811f023626a415e843913f20b740ba874510c229942f086c8816326e431c89b2815f282431c8a028103012405680590d520154040829d01ce036405780b10c7e045413281390c1e055c345862513c6277c26484350a1a056c3eb845a82b719e43f084f482af0a7407380d9016218fc08a82650272183c19882cf0d52165c2c986790d2218cc4f483ad09c60c040ad860f001e0e440ab415b90d20b3c39f874524f2218435386c9100a27920abc45109d218fc198829d0cf2056c93c8c5d02ae121c2428f5e82b70a742e688ef01ca23ac39982ed02f1055e31f83310d9e063433c885b0e421b240ab879b0a3e23bc07288c3055e1fc20abc5dd00961054178854f13ba2b6c1f98178822b18fc19882cf01ce036404386a90b2e003c33c89bd04ba2dd431386290ef6183c4f4844b13be45d41d6811510b61cfc36485dd0cde05e42488ada822b132428b92790fb21a9422d8cc7195502c614e80e701b2021c2cb800f13d60a2c146811513aa2dd4314844b0161045678d800f04de3cfc1c880b1875a1cca057c0ad00aa020414e80e701b201242cb85930d26189c05789eb1412096c4ea40af815a0154040829d01ce03642c985970d360eb43498627010e012402c86a9031a003c33c86cf066218fc43489d7137a0b7405780b112f6078c09c860f0c4a112c4ef81150cea1eec211815b0d9217740ab415b8992216c43087d90e8a05d4248849508ba2bec8164157845e012c00589d90fd2276c50780a1005a16ca09cc087001e062c33940b1810e325418c824d008e082c2df86af0ba219cc4ed84e313b2107c3e189de815f0a742c989970bda279411f85e102b6) (ReplayFast.packedGroup 6 0xacc02485550096165c027811109c20bc404780b301ce193c26140b38092013c08882e8811f01242aa804b009e1384178841502220acc2cb800f0016164c0438423004200cc0478627173a061485380771592039c1ac835d067a1a6c21584010986075c2ba859d0cc203c435e88590b7e011c3b782fb0166228c1f988ab110e11242f08d2902a902ce05981710e12286c52a8a350f7e1f9217dc88902e2273a047c0490aaa165c2c990a70d25013e2cb8593009e0bfc074808f0c4e0bea047c03105fe16bc0ec82f9009e0c4c13282b30b2e48ec181835b04f6193c02d808f12be02443e3408f811e078c18f430385fe16bc027831304ca0acc02485550096165c3278161030e01dc023923b0062076417c83450606258c4588310860700c40ec82f90606078c2df831e868b076404780911bd10c7e6e38df11c0e007c5ae8dba8623076445b895f12e2024415b82cb1bad0c0e01883cd0cd2078c3e3876e81b316bc06c843085ff012400780ef05fe165c2c9845a85ff0cdc03f42438092165c2c985750d21013e00780eb0016013c036806f0096003c12185d10832327217dc8130d25013e024804b0b2e003c2c982fb1026244c02785750d31013e02582fb05fe00c4181804f0566189c91785b50b7e0f3433481e3156207e46e342ff85f6003c20c82fb0487204c2cb85930d25028e04384df068a19da027c0a3009e00c4159804b001e25ec12182fb0606244c1ba85b30a11090e018800f0486256418180ea848716fc4bf84d905520e2c0948725102e2f644c642378b26184a051c00f014603aa027c03106de0acc33c88c3119221cc457804f117208342df80a311820a9417f8237041219f41b186b5118a075446c831f116e1b442888247250908de11b8253049a22dc39188e111a9028e10680490aaa012c0058311250208241ae8923049a061c02d8c8302d2028c23a8a0e809f23244398427115e00c41b7804f05f60c0c45b8669054e090a181c04b001e0b041b481d5124618a4489424398da090a165c289051620ea121c3030486013c05c8d7f059636021e6c0310b5e07644af8963116e2204048896f004e319c6eb8de910360a2439388c686eb00c42d781d9041a0dd44b188b712b2220404888e5004e013c6c24375841a16bc018866910d6023c55883cd03c6375c70381ff131e21944bf898d12f61094145837503fe00ec3dc445b8aea1a6a224c23f0496221a21dc983131a177c4c94439841a38641c885611c95106631580ec8693014c41b83b885d32e7402442b3963201220a9c00b085e01b41f440e787fe0eaa03fc00f05ce0c3418480ea8093012417480e700fe012c17882b302a6165c0078655246e043c271834882a7003c3ce8152856701242cb80e70b26429c34d807f00960acc17844138c4e03ba1e6c8af1172013c439436f8326064443941558daa17e40b888171112055444643498cc624a20a9c12f0239039e02485970b2615440738691066e054a17cc66911021ab445b42e980920d8c94080e700fe012c1788463009601241b1928101ce165c2c990ae85b7206420e89628567118c280410987f62592073c5970b26154434d40c9890e453a058c31b01d501fe2b98049001e02c4043807f019216cc1c3825703aa030402840c98566012405880e700fe117421685c7010e0eb42c085970cea19dc32a81090d660cec14b810f04e64a1c12a80c904ae05b417442b3809202c4073807f08ba10b42e3842f010e165c2c986930d22174c148836f018206dc115c5b302db1f9c1599009038a413203fc0490162039c04385810b2e002c2c9807f0b3a19d433b865506760a5c087810905b60be4349822b1982052c0378057250e05b40ec8419116d0be602485810162021c03f859d0b2e19d432a833b052e043c31388a10f750b6e02485810162021c03f859d0b2e19d432a833b052e043c073800f085608ac31388a101dd08ae2cb800b0b261a4c34882912502028c0c4c365045904262c981690456184a03fc0490162021c2c08597001e164c084807f031208ac2ea86270d5e19cc32a833b19920a5a115c5970b261744454869280ff042421580490162039c043800b00fe06240368219045605ac2d985c7226d08ae2cb859308ee094c349831904e508661ac9224831310ac2b98049009616642cb800f0016164c0c480a3030e014419b82db0d35062602480b101ce021c2c085730096165c0078593067a08b412483650b664a040c4867680ff042421580490162039c04383ad0b02165c10682f9043201fc19e82490b6600cc17486750cee195418b82970692043c0278669132626344c185df1c1101fe02483ad0162039c084842b0432083417c85730096002c051807f009e0d240b08359030d01fe2e38993131226344c1897f12ee150c125874d00fe208a10cc20d043209242e38e6b0722104a10cc20d0b6600cc1748e391b0a06f47234109809202c407380870b02165c08486550cea19cc0b4822b062e08621c8ce3d03f63a1a10cc20d00ae2a942cb8655132626244c6897b0c7e3a3422f85df086e260a02bc21900ae260218bc04b0b2e164c0b086b3061a1a4a115c00b00e201bc18b820b04a616ca084c0b1010e16042b980490096165c007800b0b260cec14b810f021200c492e85b30cee05a4106806f062e482c0c4c69b0722))) (q (q (ReplayFast.packedGroup 6 0x164c067842d075617bc05580bf133e3af40a5895b0b660a440e282708297076492e80870b5d02fe1d580bf029607741db821f1d71077610f8eba8297286c2f18a108157366c7598ec31db63b8c0de80ab18a632ea05fc21f1b1d01be1ad892880d7012403584e10062137c03780bf0123078c04840bf809201ac270803100de0be426f85b51bf501be26f836880d707c4024847f02961a7418c806b00de05a410a824d0416311435783f10ade16cc2d781b70cae081c05f857f222a077485840bfa10a077482d406f809e002c123806f017e0854111809f04cf087c75240bf80de01240a5806b009602fc2d783190b66094c105808724ba00842df855305e210ac20a81b707e216740ac804708fe0b641178569040f40ac2bf900280df091c024814b00d6012c05f85af063216cc129820b0d5e0d040438159040e0c7492e8031004216fc005855305e210ac03784150c4e195c0db859d0d3a011c0f8804f0562077416882d9143208bc03b82fb0ede099c12d826b07e6124c50042d9935e221c4d0844905b22a241a542d180160854111809f043e3b12158c04b0092154c178842b009e165c005859305621a6c19a809f046a03941cf8059056724944d788871372267c4d089a70a961b5426883c28563012c02483f1009e11fc345833f042a08bc2b4905b0afe42c2123c049029601ac02580bf0b5e0c642d9825304161abc043925d006216fc0ac855305e2189c32b81b70be20fc42ce804703e2013c23f824700ee08ec2b482fb042a40fc43b82ab0afe42e2155c26f2289091e34e823502560e7c86282471f3240941688f28848f07747f9910505a23e0a0eec26f0f0e309205fc06b0b3a052c18c804f0096002c050822f00fa171c7598ec31da202fc10c820b193a0dac129844505323c14145888b13ca0ac44af40bf809e002c050822f00fa052c2e38ed11d6607c43578f031e2a3a82035c06b04a60c1c0eb406b8296056402380490096165c2c981dd00d6091c1ad82190b7e1abc2e88677242a0aac2a9803303c60acc19a8339045e1a6c5df80770ad20bec3b784bb0e0610fc20e80bf04b605c450042b386b6013c15942ab809e002c050822f0689091e03581dd029607c4027816b048e00cc1824247809e002c04f80490096154c01982f102da10ac12380810446221c014899e848f0e64005809f040a078c04388a1048e252c4518a3514362a1452a854b04e21b3c268839f0785091e2d182ab144908161488dc71bae37c41bd801f184501ae027804b0016164c03580cb02ce17b2065c0a1081218ba035c5dd03ba052c0ac8047009e012402585970b2619e418e835b043217b42f585bf0d5e174419a83390aa619dc34d864f006615bc0f182f10976105421f80bf0196091c102885f0dee205c05c806b0052286a102c5a90d8a253431d892c83bb052c18c8159008e013c277888112de092c1c5824d041616fc35785d1040a25942ee866503ba205c03b81672492472c19a921507dd0e2e4b784290496013c48c867912b601ec05a870710ae1db42d48974862f3afc10f8ef8840b052c4b78881009e24640ac8047009216fc10286af062e256c0b5822f06b601dc33b809102e10c5e4b7888100f605c401980a301210c1600580a1045e05b41828081052236340df8d8e82970bfc0ac85970b261bb410c814b0d2508362cb859319821a4a0c5cecd1d5e09bc77d41698b2617b20acc04f0096165c0058593041a05a42e882ff02b20c5c1c582f1031602842f7837102cd0e2e106804909ba138402d813d0af2248c1c6413d827a01220acc31702b205a410685d105fe0124025838b08560cda0acd21f02b10e2e005804f014208bc10680490b660d1404384df0cee016c3148158868b0d14061436f89420bc21a2c0330b62002c04f8305068a256c4b785e312cd0cde23983e682b30cdc0ac434583c60a4219bc84302d10bfe02485970b261534348415982d208342e8815905fd0c5e10681690ba2165c2c982550cfa1a4a17fc5930b2e1a6400782ff009101f603e893d112e01ec4d1430385e203fc104c4e1125105a610681690b26174c18c820912460d74025814b02c20c0a188c92f111a01ec4cd430580fa088c4d143038b2601242cb800f0d360bfe2ba80f08567002c04f80330b6619dc061876d03c60a441118995133e221c0148702852302046cc40c38b6600cc06181e30fce4132061c5b30016027c48c888112b60244478404f8092030c02782ff0096003c5ce85750222244a027c30301860bfc148804f056601242aa804b0b2e003c2c9830505e210bc0638399173a288c2ba81110d26104c06443058092030c17f855500962e7424f85008607162402742ff818601242aa85970b26061c19b869a82ab012c0b0413d89c213743dd40c38092030c27084df09ba003c09e80350b5e204209ec04f012a024c02480c30aaa160423984df056603262cb864f0b2617cc1d585af0b8e076409e895f12e202444ba863b229d030e0278093012a0acc02485550096165c007859305e210bc06180bd0182039c15083990b8e032404380a3062e0554139833702f61a4c21182e98c4e03aa0aac0490096165c2c986b30d261a4418488070a0103262cb85af0c9e076409e897512be25c4048863b019102ce2d781e3060a0f8a047c5af03b20ee40488e80809f) (ReplayFast.packedGroup 6 0x3fc07740ad8156012c051836b06b608b402b82bd05760124034834100ca013c01785b1015a154c09e82f0815b002c04f807d0b8e0c140568eb31e0609bc4ae40c385ce07c2051c0ab06d60d6c116805705760d8c024834100ca013c025859301461af453085d708560d12051c0ab06b6015c15e80a28157012402b806906820194027804b001e02ac1ae836504260a6425b8113094a0bc406186bd00dd030e1ae859314c2175c2d780310856076409c83448157015c03280490096165c0078593015609cc19981f10d261a6c35e830301a2030c1d581558856175a068c58100d20194024804b001e002c21f892901e205845b58bb28187160454d8295097502c62a581788157015c0348049001e0d6414b81130162015c1ac8049052e044c051c069001e01be10680ea80d3165c2c98923057215ac103827a80af015c025804900d2154c032800b038a01c421682f109c2165c2c9806f014601fc2eb9276814701a4032800b038a015c038800f0092154c025842d03b901be02b804b009201a42a9806500160714038842d05e2138400784dd00dd023e04b822e80af015c047892305b1023e02481c50156015c02583990b2e003c2c980eb01e2138423e843f0d360cd40c482e680af02ac025804900d207142a98065009e023c010805704320bc202bc593082a10b411d80570bae10e4051897711d2221c20789a08147088c10f8e12811f02ac0e2804900d2154c0258065009e0554047821905e210b412c408f8732154c2c985d70b66028c0688091085a08ec02b80c31c7239647238e15011e0dec01f81fb0f71034602582f101a213841ba41558156003c0aa88cd242607520aac1c500ca012c2cb859306ba0d942eb86bd236d02ae0e2804b00ca164c0aa80ab048607541ae836502d60832064c24f03aa0d6c11640ab82aa0714032804b0b2e164c2eb818b03a202ac158822c815701240aa804b00d2003c03281c5015610b4018820500420e64027800b013e04ac0728235073e0acc216800b013e164c2eb82470872032403d81f9043a402203dc91f00f62212064c439019217640fc8980848f10b4005809f00b2164c2eb845f04460b44064826f1112270c029830083170554025804900d2003c055842d00620b1c13381d68157154c17884dd09c200c412b80ab10050556024824302aa137c2d9867682ab003c025804900d2090c12381c500ca013c00585b505560b6404f815506260c6c33580910186088c0c542d9838a019402585970b2608b42eb82b186b21af41b842ab8096099e1b2816084ab154c3cf82f0848f154c216820985e21374104424380960d8c0b041c5809201a42a9804b001e10ac17884dd09c2071494981c5001e01240348553009610ac17884e109ba019c494804f00160d6c1b58c5704850716007804900d2154c025842b0389090e024855307d9086626e84e10af101a6032804f0092012c2cb800f0016164c034822f027202841ac835b066a0dc40f8869b0d7a2984178857704110816189814682b3087c76d40c99d4a3a9c05986811d2102ce1338eb2815b3a9c02c87c1132902ae0e9892880d302ac005804f014a01a405685970b8e193c7508ed11d862d2c78240ad8016013c05285970b26195c34985c70d3a3a847688eb31e060b740ac40698156013c024807d040a01a404384df0cee0cfc2d9825704e501a6102804b009202ac027807d00ca003c2c985af00d2095c0ec81d7005a0b0405686bd0bae213407540ad809e012403280ab00fa081403482570b5e075c160800f03b200b42cb85930d3202b40638b62815b003c2bb80ee80d316bc1d5806900fa002c052804b001e164c04880ad0192051c4918119006a33d454d8a7103c64754917899f12b6170c05942058156165c2c98205040f0c543494205809202ac2cb85930d261a6c2ba831b041d07c602485970b26153434d40ad815a266c3e0825b2029062e0c583171329077658782f082970a2c1448f748157171c055800b009e0294024804b1dda01f4217814b05fe0bc419b84dd09c2019c2bc414b801602941d5814b1dda40fc18782e706b62dd415580c9932a27140428926815701940258593015603240b5c5d70d7905668cc826f0c361dda064c00b0b2602ac173835b16ea0d741cc80650092012c2cb800f05fe1a442ba820f02c203bc03884e105e2031c05180c88157003c1878309061a090c078406b85160a3479e4069925a2774042899680cb05640358065001e02ac0b58069250e484c01a406982b201ac0328069073202ac063816b03ba02ec024804b0b2e164c270861d05e2154c2a682ff019e1a6c18c85ef2416171c048864f2122434c77c8feb229e02b439e41dd8092012c007808709be2d4c17884a905fe14ac55d416b82b201ac05580c700ca0124025800f0b6616bc01684df05e20ba417f414b97e201644d140ab82b201ac05589ad019e02f403280490b2e003c2c9814b02d60d6c10c833506e21abc34d92150aee03c20a5c0ab00d626b4067806b0b262e62067c351045d02ae0ac806b00d20e6412a81f1009e012423f859303ba033c055814b0b6610b41d585ef03c6267c4d7895b1566168c1f183e10409078e111816d12ce021448c41dd82b201ac032804f0092012c007800b047602942a981c585e202fe26e890a815701a41cc825503e2)) (q (ReplayFast.packedGroup 6 0x164c10a806f0bde002c0278215016a01be037821500b2015c032804f0092012c005855305e208dc11d842d085601c41cc80d908560e64216803300ca002c038804f0476015c11b83fd00f63bac03281fb12b236540de8ebc80f73aa45688eab1b1a0edc4bf406f842a164c2f6822300f5016602780490016028c037821500b2154c05ac0a50b8e02ce776807b843a420a02cc04f00de085402582f10476015c03282370146002c02c842d085601c41cc80d900f6088c1c881f903fe414202cc0c3009e01bc10a804b05e208ec02b8065046e028c1d580d100b204542e280b9042a01f4042842f12710166027806500ae028c037804b05e208dc06180d1042a016403e8223085e28a42e2821d21290166027806500ae028c037804b05e208dc06180d1042a08ec02c842f14521714760821f1dfd0166051804f00de085402582f1047602cc02b8065046e030c06881db047e016420a8431112e054c1f48047016a1c3c40d80ed03b20c1c01881d70256038c0ae835d05ce084c41040ed942216740fd8ad681a3085411d891f130602142f18eec8187013c037804b05e2015c03282370146030c06840d9816603ec4c088a70bb1034610a823b036e002c4a5898d10de28d406c842d073201c445180d100a60e4206cca47010a02e2061c21504760fb4217898d00fa02e607d80b280df013c037892500ca25dc024867901da14dc2a989a313720cc44d785c7048a106c364885f0dee205c2fe859d01722cb42e289a08173076401080d905fe15cc02b83eb008e02e4443825703ae0d6c06140ed80ca01bc4bb80a300ae013c02582f1046e08ec076842f085a04964d089af13460eac2e28115822a44441fa913c822b03ec75840ed847624944bb80ed07da01f475680fb83f63baa076c88710ce25dc0db800b00e2268402983910732034602988371c2e38ec7248e5b00f226ac00f86ea80df028c02b8049009608bc12780c9045a0d6c19a81d703e20bc407380c100dd028e024804b0b260d442a982f101e210b42f6824f2492262c0eb8057009215bc037c0310db21dca036c2dd183901a60c681911165015e03680d100d2015c024859301f601bc0768553014503461ac80d081f70124270806900ae012c2c980fb0d7a2a740ec8c45250e00c439a85ec81f7012427084dd00d2165c00785930d2604ec07740ed8096164c17880f101da17b2078c4010bd503b619a924e80db01a408a813b001e03ac005806500d20b1c1c3806d0096013c02b800f009202fc06580ed01e21534345843f08fa1614202839881e3015c02585970b261a4418780fb15e21af2076c00f01da03c41618b74822b012400780bf00df164c2cb869b03e2015c02582f102aa0d6428d40698b2e164c037806904f62dd4103407f822a214c07b841d11ae2324146828905c901a603782c3006a003c02780690232015c04381890546177433c807f0aba049448c894d12ae24b4459863b06561b1442e86fd154624d2092c2c30a9625d44f588db01ee1e243c1407f80de015c1ad89230b2601fc03b86cc80ff19e402b85dd00de01a41518087058604b4092807f009600d4007804f02320d8c1ad806505ce055417885b1098e04f44ba89eb11b603dc08a413d831a0cc42d4817910ba1bf409e80f70f4e04a209ec8b71172231412082f7155d04b603782c3009e01a402b80870bba24644a68957125a22cc31d832b09b61b2c42e92330cba252a092c7410e8a1bf443085a9151e27ac46d80f709b6049203fc0570092164c2a981f101b217cc0a3833500fd028e2f9833505cd01be03780a306d6015c024804b001e164c10480ad8aa617aa037c0a306d60d7403780570bba0194027804908fe10542b985810b6604f412e856f0cee024416b818904b212ec10a91d5015a04b40a289bd1382222401487c6828b0bf4381814512fd04b64ae82fd12b102b630680ad12be25744b1891912e2220427782a5065221fa051c0570092012c2c980a309c204b41ac80d905e205ac21685ea815b024422980ac82d70124270804f0096002c2c980cb0d9902b605682a7056a279a056c60d10d617f440e816b23f202b40c587c705b60a0c1439092831725ec0ce89bc815b40540e580ac82d731cc67b413d8066030416b412d8092028c27080570096164c0968273027a05ac178413d80ae164c0aa83350bd904b603780a3025a04f20aac05700ca012c2cb85930d261af40aa85ea827b015c02484e10ade04f41ad80870312030c26141898b2e193a09ec0570092164c09e827302d7154c0f883350be5028e0378057009e012400785930232028c49484dd027a154c0f880d904c217ca09ec0570092165c2b784c30b662efa06cc2ff061e07c2068c31b0419028e04382cc80df015c2c9806f067217b2037c049001e028c56a806f01dd028e01a883f179501be02484dd0682015c032804f0096003c0058593176603ac037847d087e028c14c829d06c612ac17880ab0bde0344924842f01410346032804b0b2e164c2eb86bd10f902b6559902f07f2401a055c42d08560362051c05705361b9418d82e680df012402b804b0b260e64106831b0d7a0f5c4e985ea80af003c02b806901560d6c15e806f014602ac1b5835b00ae0af415d836300d2012c35e80ad045a019402780490016164c06880a5006a29c2068c00f0aa6) (q (ReplayFast.packedGroup 6 0xff476a90f105be17a212ec3ab046d096630284670d6e094e1ed90a284a30dec14690a2849f22b435f90f0848f08dc109839907ba0f5c17882458aa60eaa121c37f1ce237e40548ee6846f08dc120c37d06fe443211fc37d06f611b486f423786fa0dec10dd1d521bd0866081871d0c85084e26e923b06fe0dec283849b21d5083e1bc8bd2841b128c17842098c160bc41bb84ab089d081e1bf91ec83c347c43fa81e10e91081660d82e305be3eca0ffc2df18d500560ff801b002a37020ffce33002e360a0fecec7043a415a0facda51b6e46046c941f1837a0e4a093c2b7024d078e12988ba8393136c91986fd01e6072409441a3834646520eec165043a1d920e5d0111f2640e40808f20838b0dfc87541c183f6160a0d4d239006e1f445e340c38186314c681419d964232ea0c0c1c70301062e13786dc811b04ac930803504ae02340eb835b030d06261bd91be82e70c6c42c4171876e13e20b5c3f5188e19ba0b4c16514a5057611291a5240a2a32083c48f020d056600f837b0ea61e040038d7b239d0556014868c82a7007c616415187b20e720a3c555107104d62658aa0805b0b1c0168134828b0b7c7674143807e33620a0c03f043a0f1209ecb1d201904ee10991ca825b2eec0c1412595961c145464115973a060c2ab83a8821b42fc27990ca81f71c6c07d41098512202a073c28b01cd03ee248828d020d03b616e8b1081cf469c6a040e381c6056475c40e3843a088c83540df80520e0c3018bd281b712e45638763025603662ab805081a3005c61a409981321882061c1c7002e06a205fc19106a502f6154810c814703543d440558146015205cc2ad145902d62db86b881630dfc0a040ad86fa050a051c0f52591020600486f280ff0cc4058407d8aae2af203dc601254d01c6271861480df007c0b94065803e0e5202cc1bd0381015e0208fda809f19543278b891536155426f82f080930cf419c81188053013c03780570b2e012401484df09ba18c40328571046e160423984e104ee01a44d6836905f209942d7836900b1013e02b8049005201942b882370b0211cc025804f00e20f944d04071809200a426e804f134e14544cf838909c222f426f89b3056e015c30780db004200ac1b4895a809f015c2cb80490052137c26e84e10c62013c160836900d316bc943404f809e012401484e100d2137c26380570c1e01942da803500f6128425187cf053a08e4229809102d201c448c8971116e257c19682b70cbe03dc41e8f2503ee1f4a038c05700ca00a411b807f0092138426f804f02da01f4015807080ff0c2c6e3407d853a22cc03f88c280f705a401485810ae2102c037407194361784512406f80ae012401484df00ca15c411b858108e613840278593075601c403d806f0b6a00d403e85ef03c501f62da8977136622f44cf832312b501be02480650052015c11b84df0b2e1374318806f0582095c5cb407b809200a42c0804f00ca015c2b8823709be165c26e86310c5a1acc037807100ee099423984e1001e164c10a924904a2008c15f8cf502321a6c05f81b709d20544040807b1fba3e4c03e8fc2810302047d98fbb00fa3e3a040d011218607ec03e891f02ca3d0a03ecacb0ed20e4a038c049009e019401480570ae208dc26f859709ba18c4316869d0b0213842d7807080f7010416e821b22fd01c6132847308fe01c401a82c1250d01c61d5800b03b201c4052821508a6024403d8e07211e2c54825407b83b20eac03d895912fe261c1f18ab30712172a03dc3ab03f640bc6e39007204207f40fa83b7126a284446483f90a921d82038c1d90102024477b81fb1d5d01be27084df006216bc0ec82f909be16bc0ec82650ae21604239805981220c7c6f44029805201ec03b806f00b2015c032804f0092012c2c9867900e20bc42a682ff015a2a2c117895b12ee24944d189af00fa171c4dc886b083616a442f88170bf617f42e2859d0b4226844d98b81010e2284313820e80e300a42b98351014500a603d807700de016402b8065009211fc025800b0aa60bc411b842d085601c40198029045e256c4bb89a1135e221c2e28053077100a621583990b6610b4019800b00e20fc41fe80b512b225fc442898d13020f8c01485a30bfe381a05ac5b30066002c0388461016a16cc019800b00e2258c44082750afe02a41dd8e46816b11841cc80b5141a0d2444740b587c62acc1db83b503f2361203dc06f00b2015c03280490096002c05a855305e208dc216842b00e200cc2d9839901720ff4200807a817316cc2168033017208bc4ad89af133e168c14840b988560e642d9842d0066012c2b480b912b225fc1928884817300cc005807108c202f405c896f12c622044b282750776014c0b840bd8b6600cc0058071021202f41a485c5114502f61cc85970b26037c1928892816b01bc02b8065009e01240058351014615340f88a8b016a029419a8138816b08bc4bb85c71d6607ec77f40a380de016402b8065009e012c00582f1046e028c21780330b660284182822f12b5028e00580a30142039c06080bd0b6602d44ac843b02d902d605a8967148e28a42e280b9904e0ee205ac5b3073202d44b28a35147a177c0b640b58b6620c41fd85c5106e286c1e783e2814708bc092897680f701ec04081f903f6385a040c95912fe0a44040827080df) (ReplayFast.packedGroup 6 0xbbc2c980cf0be608dc4fa899b009a02ca126c21d1dd9091e014804b0aa21412122c10d05ba043401492cc84873bcc0b28f76847f08c40868f0d18d63a6a11bc10d00520f2a118c029032a043417789bb13f60b7495141578e9e0a240ab8aea8443002c54c420b89c6198c2738928838b13cc4fd416f8052012c2a78504821b05bc014804b2162043423c8505044105be0b783f10052012c2cb800f021a1a5423f85530a0a404422684dd05e210ac1cc8fb721460104323416f838a0436014819505de3edc0b7810d13f5071610581c5044300a41778597001e416c858816f0ace2c1c7a3829d21920a3c4eb41c5838a05be0b782e31f6d083e001801f0ffe32d47db41c58b2e003c105844d08a240440e2802905de27d44fd800320b614ec0b791a122e61c7c373884522ea105c28783b30d06347c7db879923d62c7c7bc420b838a05bc01482ef009614142a684790a4211447db901121620b8c4fa89f907421b9a0e2d0a3005207140b7802905de3edc17189fb23aa04320e2d1d5032905be01490ca82a3124400491790e2a45841d383f104610456001822123410016903800386f608dc851837b046e419c001800506f608dc08a877d06fa437c145828921ea04dc7aa411586f608dc2de40ff849a08b41ac820a8153088c453400381fe000c1ce846d048e02a207fc37b0152087c83340a986f608dc87880a91daa087483340a986f60df495290de80c700a48cf400382a20dfc001837d075a4432001c37f02a20454031800301520f6421785b3006644a46fc824301fe220a054c0a9022905468ea811586f60df486f81150759048e96b90f4822b04542158150822b0dec1bf90eb01aa0df486f84af1eaa05bc1f4849b095a018c76a83e515ca14bc2948b31105209148798fc3022a048a031c37b06fa018c21581c5041e437c11f816f000612bc1f483e51a26122a11fc37b06fa083c1d690de841f47540e2c37f06fa44341bd81c500c610ac05483ac80c7018c1bf837d07564432031c06308da48ec031c37b06f20df486f90a318f243d4107816f095e0fa47aa8043051a018c900420f86f60df41d490de8127024c94641c7838e0b7417190bc838f3ed416f8fd68247059409140ff838e40e2054c9d3075648ec1bf837d047e4432031c29d10d1000e054826106f6094c28384ad21ea000c253849b00c643dc0b790ef254a054487883ff0ad21afc07f8529150e2a542e08a3e815309841bd82530a0e12b487a806321ee05bc87780a900060dfc1be820f0a164a9487886bf11ba289c52f8a8709b217d42fb83c10f6a1f6422c420f8a0e126c2b481508247083c4a040cd818200c2054c2610242000c129806306f611fc28390f7095e12b47aa90f5254a43c41288a050e3a040a001c253036e05bc1bd847f0006098428390ef1cae12bc2568f5521ea02a409082510206097438940a98006093c066825304c2141c253849b049e0bc41bd84ad21ea12bc7aa80031cae05bc1f48ed500c643dc12882670d8202a40188dee8153142c1bd8d391a7a0dfc0548875112a2244091841f0f3611a43ec84591139099e130837b04a6141c25690f50006395c0b790ef036e11fc322882504bb467462d901e849f09841bd82530a0e12b487a84af1eaa000c72b816f07d23b5403190f721de34e469e841504ba37bc4b480a910ea225409183d1049e17741fe889904ce1b04456426786fa0fda127c37b21ea018c12790f684bb0544216803082a30eac283400384a60dec1be8003095a12a424e90df047e054412e4003800609868ea82528007094c0db816f06f6141c87a90ef203e12bc7aa906700060a3c0fd87f884bb1194178425993624432129c37f06fa44341d5837b0db60712123c37f043e41f2031c37b00c6071411bc9b1046d018e11b849b094e018c1388ac505e1083e4a7861112a5018e8ea8237095a083c0b78d4d180a018a122c2c51a95018e1bd90ed21e243cc87a806321dd0906259836e841f083c8ea820f048209143448b3e848b083c59f837b0a0e12b487a84af1eaa180c23f843f04a509061bc8212841f083c014837b18fe0712107c24106f6083c23881c4841f09141074219851e0772107c20f04320e6412382f115ca2ea2123c42b075508661bd81c4842700a4922420f859e05bc002837f000644ac896907d2072087c0fd868f0eaa06dc2d9912882df091c11b837b038a12b4109820f08fe08dc123837b038a12bc7aa84ad21ea05bc10990f30cb2094410c419b8052066a109c23706f6091c0e284ad095e084c02d84bf1515084e1bd8247038a181411b84ad21ea12bc7aa847f2146097423386b707b505be123837b046e071425690f5095e3d5423f826104b2091c1bd8237038a12b40b7820f9a9a43b20b7c37b048e43cc130850b046e071425690f5095e3d54109837f08fe167432c8671143e136413a8267254a3b5410784410886428c52b8a75051a20bc22c816502de13dc3eb420f84c2012c107427584c2091c1bd81c504e3182c27d91e884c3091c1bd8237038a12b487a84af1eaa084c23f826121e6353487683ab0ad2094476a882f02ca3f0a133c24706f643dc8798237038a12b487a821321e21afc2ce86590ce22a42130c37b048e0714237805b04bb091c1bd90f7214609741bd8247038a084c11b84a705e212b487a83f10ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x266043820a80f300a4177806913f2008c0258597001e002c1188695089e14141238221071e04e407e833913ad01a601482ef00f2154c4fa8a0900d2023e2ef8a0080d300a41778069133601e42a9855502720ce44eb835b1412003c005838f0662153429b802300ee0434067908310c20a243a2807e80f300a417780691336008c0258a0900f20bc404789f50132030450080c90bbe08ac4b0409980520bbc04789f500d2266c504802300ee003c0058ac9014222341248111006a25841a68091940200942ef84c50b3a05b2047c04b00f20bc420a802905de01a44cd8a090d9e008c03b800f001610b421584370a0a27c44468a0113e60e3c4fd81930496143c198854b011e23140298c3110961c1c5b68177027e23cc268826680a727cc2c9804700a622fc07f897c811f064c26c80270ada1c4427f407980520bbc034899b14120434007800b098e138426f834d140627c415b807913ae0cac04c80b3011e10dc2d7888d00620e3c01381d901ee02441658da0816700a4177800b001e13841a68a0900f2275c19580990b2e137c32784dd00962434282844c80f300a4177806913360ce40594069804601dc01482ef001e002c10a8069163228241c78071098e138426f834d14060adc03c829d01ea01fc1e9874080f301a4011821500162c64052823b00f102ce26e84e1001e02cc2bd829681671374270800f094a18d203cc04b04a901a6034807880e3012c00580a50476154c178406980520bbc03888c513ae0854011810d00160a240d6806912c204441638387013d01c601482ef13ae0c9c011810d0096165c007812103220aa40388119102a05ec50486cf00f2141414581ad13f6258429e80ab0962193c4fe821f042e1b2c43187d305e607dc0f1897c8157087c8a3409981ea043401482ef0096131c25184a5093e137426f85032476280c4f889fb0c76026405980ab1f92442c27990fa81673f5489384f3223902ae15483b7076a0b2a04cc0bd20da0edc83c407180520bbc4eb810d00e20a2403cc02905de28240a6908280e3043403480791e360484086826f1e7e01c4118407980064652038c00f04ca2b4a034c47f043e000c0148f871e523c4c02091e70b1a3d5c8e2821123aa3df2024c00f001603941a64023804602cc007807100d215cc94680790092046a03cc0b3004601a4216803100e2262c17c8dd50ae64a34086813b00f2026423f81568093492400780490232059c14c8649015502660598071045e01a41fe842d042a008c1f8810d00520bbc09d80790512275c60c81c680d301c405992490046043402580f9046202645e4855313a6045c17880b50276137c03485af06d226b417c809100f21cdc0fa8a73073636ea04cc0f9046200a40598071004604341778597001e02642ab811b0276055c32a824516723dd204cc0b3075a1032038c0230166012c007807101f208c404c811701b2046a08bc553041a103207cc0b30052012c2cb800f04ba1a5453b840c813300a417780b3004601c404c810d051208dc007800b069a275c14e80b50aa6155c072c9f901f20e3a05ac04b081a09041d6409980520bbc122899b043a3a5a03cc03100520bbc007800b048a36a41a689f1004e2232038c099016610b40b7810d00520bbc2cb800f0b2617b411a80e50ace2c1c14e80b500aa275c4cb807900e103961188099016610b401482ef016a08044cd821f049902d6086802905de0b741274099804602cc21680310b0215cc00785930306061c2f6835b06ba0cec11a81d5178216cc17c8675012237ea011c0b30b26008c2ab82748047039474d802300520bbc04c899b01660c4410e842d04620974130409981ca080203cc2df043a3a8a011c0e50402008a038c10d00524a8a011c22f0bba02cc01489c902de0bbc025800f0016164c1c789fb141228040c6853f066201c403c83c90a1e10840e08023111a0264310867b1036281c3e286bb07aa011c45f407980520bbc05980e5001e27cc21582610aa60974118823f023e09f41768e9a80e300a417780b3001e002c1c780e5021a01c44f9842b04c2154c12e8231047e047c13e8d6b1d3501c601482ef01662824198818d140205bc4fd80e50a1e1084011888d00e23a6a011ca09045e177492489c9085a008c13089f113ae154c09a89f880e300a417789c9045e02cc50081c102de27ec28783c914120cc429f85dd249203940258597001e092c03c8175022e113420189f10b9202641d983bd09ae19ec7e98fd11406281c05a86d900e10706014804b0b7e170435d8a0682eb108401482ef016605bc4fd853f046227f411f80f502ea1d0c40b86650bfa06fc0e040e58166043401482ef0b2e003c16e824302de09844fd842b13e20e644f98277027e23cc072844d16be27da127c22f13360c4412742778166090c2c98275a51a060c2f68111075a08d2133c0e513ed090e01482ef021a0b74059854f13f609742a985970462090c2798ee725ae35ac5409130848702cc12e8231001e002c01482ef021a0b742ab838f0aa6090c08f827d1ad63bca130c04b05e2103427083ac84a7153c129425d8b2e003c5de42018052080408642538052012c2cb800f0a06045c17842518c7e3dd2127c0a91dd9033e01482ef13f604342cb800f0d921b2c33d8637051618ec50389bb140601c422640b38052) (ReplayFast.packedGroup 6 0x2c2cd40619ac63f64047806900c218248ea8fc300ca3c347d280031f6e057c7c9406580160e148de812b126600c2030cd6300d236e47ec8609011e112c22880691f6e3f643048f93011e01847e688b523aa3f847e1826f0f4a0192034cfd900d23e4c7db8fe31f4a02d414580b71fc209bc00f8c29036e02f441f8f0c817b000c0af40b98aa21d8a05bcfd9011e22d205acdb9016a3edc0478fd9116a3f8413780d080cb0edc03240b585163eda059c181197e030a057c26f012d02ae06b846d1255023e055808f1fb601845808fcc811f023c055cfc323aa3f6204dc0030ca502668b08c4b0365023e0018f931f4a3f640478fe309623c340af8fb6811f023c7d2409780061e12049ccbb18a607c2048c0030339023e001847f1f6e0a2c3ff91a123c220ac0d98643036e49aa043c003236101fe001858680f3062c7f0407185aa30bc1b9400f801e0eaa030cfb71f263f641d6806100d347547e14061895e3e94001805f803e2ec47864055802e30da029c0350cda16d2026c0030761012e25c8ac701b6026c3b1404980061ee2016c003234100a6005835e804f06cc1da8b02804b14c403081608047000c8f8400f893615a2005c23700520bbc01380230b262824016899b001602742f5400b80520bbc504802d133601242cb80250c9e195426f89d7065618dc01385dd004601dc086804b001e002c2c9838f019603c42a5809705e21b2c4fa84a910c21d141188289119501260128637004e1774011807700520bbc007800b009a0d0c1a780491406014c58c8a09071e00b42a5899b0d9608a442e88610e8a01fc07a8297101a0af44b081c90699012601482ef00922822029c0250b2e195c326404d80520bbc50480250c6e009c2ee802300ee043401482ef0b2e003c00586cf005a266c11480491406193458c838f031a152c19886cb10ba218442b92330e8a01fc07a829705460af415c8793069a26fc136857c8093009c011802905de00b44cd8229004a18dc2ee8077001e002c0438649052e27e407a8543009205f41c7833125610126014804b0b2e003c3748023004e0ebc01482ef13f2012c28189fb00be0124178840113ea0e844f84049810e0094007820a805b009431b80270bba008c01482ef0096003c2c98215065e0a842f9840902de0bc44fd853d0d962174919809900520bbc013802302de27ec025840905e2101c01286370b2e003c0058a030c9a1384239849d13e20d34577805f076a03ca012c0270b2617b40128023013a0d44013402580520bbc50480270b2617b4007800b00520bbc1c7802300ee00b402489d7053a03d403f87410dfa1d1419886cf031a009c19c8525044e0a645ef811306c6021c15c8961069a280c4df84db024e02e45ff802512fa23cc101888c8093003c005802905de0e3c198854b004e17740118077021a012c2c9828d0c7e18ec03f89f914061d1426f808710c203c4178854d019d00b6001800f001600a4177838f0662152c01385dd004601dc086804b0d9621843a2807f02ee03d414e89d701ee0a240c788c5201a13840208071019608540168c1d12c2067c0d08ba6804f008c01482ef001e01a44fc8049004e013450480530166275c08f825080a700a4177804d141201a44fc8053015e18fc043879d13ad014e0018163009a00a401382ef13ea04340298ff522ae415402091e70b1a466c883872f22aa47dc0a784f32299014e0478a08809b009c0348597009a195401180b302fa02d2026c63700520bbc01389f500d2008c03b8597001e002c5048655016602d4087834d009a024c358888d12c200bc048404d80520bbc0118027141201a44fc89f50a8201dc4cd804d065e1b2c42f87c9020a27c2013c0690b2e009c32a802905de009c4eb804900d227e40078a090c7e014c2ab811f1ee9014e01482ef00d227e401389d7141218fc2a186cf00f2008c03b804b13e2132c02a82f102de02ac20a842d085627ec4cd888d140227cc02981930496143c618405580520bbc4eb804900d204340258597001e139c271811d089601547c58f7f0a06071203cc02905de009c501806913f2275c31e8023001e01e408f809d133602ae03480290b2e003c34a80ab04610256369826f04d61cc203cc00300520bbc03489f9004e275c31e8049021a01547a091711f09009e024802905de01a44fc8023021a003c0058079013a025419d80b513362234087823d14120d34367832f004e0a645ef8087057225840178a03015e26fc012823304d6372a013c02905de01a44fc800b001e01e405a810f069a133c011809d133628241978543012a223411e8557009201dc025863713e2109c01380b70e0e02fc42b87dd0d8e125c21984eb0a0627ea03cc27d009200a4177806913f2008c03b810d0b2e003c005838f0a8a01e4504833100fe1d1443080bd0c6e1b2c34a915d046102f60078d35053901e601482ef00d227e4007800b071e1514024802300ee165c18e833902f2266c11d874510c201e414e811b04a6113c4fd812f004600a402585690462017c055821f091a44b203cca0913f2151431b814d0d95012601482ef00d227e4011810d0096165c00780f500f20a244eb829d016a012405982bd02de1a54326829713f6139c19c85691336017c10f848f225902d614e85970676193404382968167002c05283390271)) (q (ReplayFast.packedGroup 6 0x48da09fc27d1465037e0a081b70b65016e09f805b1dcd02c61d583ad0066154c063841080b7016c0588eeb008207ec5c6877118163b2a02dc0b10b723b841c18041042605cc765805b1dde3bc476a84571fbe2c6a058c0b101be0e0c01e8b8d0ee20914861915f026e44f408f913e81bf00f412080b785ba08740c040b1816202dc01e8b8d0ee21d7410e8bfd2182457c09b913701be44e205bc233221d02c605889b10b720e0c0b98213007a04348e18b8d0efe02dc0fbd211026e452a05bd0a3178e431a058c03d171a1dfc8589211026e445c36c911480b707dc7788ecb01623a5c02d8eef04de039c05b81b7107e36520fbc607016906ee0df928283730a2c96c9283234649c432281b90b1d05861448148823b06f400b808b8006032a043c16107ea07ec10f803f02c2022c08e81410222057c04381f70652203c0dd86ff0bce124c320424d8076093204bc0970342024a105c03b0415022e01f821d0116043a0b5c3f502d628cc1d1419d85ba0672089c6070225093600e80ca824b0fc4092424b8082092201cc01b007230ea124c2dd0325091e6938686804f009c0cfc19f009108ae24a822a83cf0b7436181f904c606b40f341c1807a0702111c19f0445091610e8aca848707ec1114241a16e07ec0b08ec8847f087c011423d80820b740d1423b8082032a11bc01f191108ce0df81408463005c0de81c1838226aa093c1bf024d08ae1478148844f06fc0cc4223838e346a104c0d70411088607b8770800b0a2c002421785be064a106c28d00fd082e00d80ca8327015406586f1032607b2101c2230315080608e805483eb0b7c0c541f1806e004a0f1c04301aa004a0f0cc7701f103c61c080f083b3005c06541d7a2c245e42dd81b3036209f410a85131a8e17ca0eace2b026a3a820e4c1fb05d601520e2c1c51d45071e3788054838b04d471641c181ee1d720d4c1bf0045068e10f818a833b087c0c04003800607820ccc003252d064e00181a28283000c0a0418f800646fa0a1c003028501b6001806c8017002c904418d80162b0a0c5c00322ed061e00185aa8307002c1aa41818006307203ac00b00e905f60018b6e82f7002c1cb41798006309a0bbc00319b105d60018c1e82e7002c90b4171800630ca0b7c003230905b60018b2482c3000c611415f800648f20abc00317dd053600192668293000c95b413f80062faa09dc0030f4104e60018d5a826f000c55441358016460a097c00b17a5049e0018ac0823f002c8c7411d80062eba08dc00b241d0466001878c822f000c8b5411380162eb2088c0030dbd043e00186e2821b000c311410580061fd207fc00322e503f6001858c81f3000c3fb40f78006478a079c0030e0103c600586f881df002c91c40e5801631ba009c00b00250366001919281a3000c8d640cf8cae1862065c0031841032659191630ff5030e0058385242e11bc59f86891f190256256807a811b02542968be10aaa023205fc75d22c902de001836c816b002c1c0920e8137002c8de40998006466a007c00f0759023e145809a80c308542f9405f8516024a02dc47b00b5017608c8bc9023901662468198804b002c1c0812b237a034c23d839d173e03bc1898024800f3e4c0038fa500c248ec4d884511f9a3edc02f8fe104de0164786848f05121dd202ccf931f6e017c7f0826f00b2001c1cc8381107e06dc0058003237a498401b805d2312006c712407980062ec202ccf931f6e01646dc405f83b6001a02cc003000e005c7d281bd03b601e202ac0030ffd00be02e9260804f0fd4112857e800f3e9402a80591f863e4c0038fcd004e3f8401780af1f6d00be13e80271fc2007c0308fb704de0a247868be108fe2f8c3e58835107d009e0308fb7003e020c047809704ca00bc7ed81bf050a009c247845124c63c32017c0611f6e023c04b82650cc24acc228802f00be3c32017c281010604ac53c80eb052a0a4c18d817304e603140e8802e811f01847db801f010609f41448f0d02562f8423f8a791fb6052468c84510f5603bc8ce82651241017e04c87cd17ed001e7e18fb70016000c030805f1fc2007c0419239006e012c7868cd913da001c132916123722fec22892b31fb5017e0058003003e018404181a880b33e4c02c80031f863f8c7d28fb70516018402a80831f9a025c132805f011e02ce0958be8811f1a1c3e69161180e20fa02cc00b00063f0c7c9801f1fc63e947db806100aa020c02c8fdb037e48e401b8ac11e1a023c04ad261012a20fa047c083011d01661458058812b095c15d81d6811f002c91c8be10a5a12d404640718cae026202cc003075a11fc8d0882b1676190a02ac0611f6e01646dc8fc31f4a3e4c0de80711fc209bc1b380551f9a04dc78640719f863e4c7d28db9037a3edc02c808f03b2024c6dc8fc3011e3f6c1df8601037a018431b843319ba09f4144828304fe3c3409b8fcd00e21144059847f086a2e54289819480e30efc0de893105aa01c422a86a10f46120411c87ed012a16b2047cdb9037a023c049c003165d023e330860100c209f414486511e1a11fc25c8fcd076e024c22a826508a24aca02ccfc31b7201847f18fb700b23f8422b808f016a3f3202ccfa51b72000c307828b19ba33843c291930fee0bd48b09283036a0c8402c40b5946e0182047c48d02e101a60058d2480cb) (q (ReplayFast.packedGroup 6 0x1c01280d50066009402d8045005e23e477480a31d9500be008802f00a60134894912d01a605547b591310512036a026c02f003e01440268011257e055495e8123048d014e01783f5044a05747958bfd0eb245d48af402f802200bc8608f7b1f4e05540df81650121011602d804500ba014c773405d80220174109815501a6021a02ec03d021e480c06381c107ea08940db80a70111016e02e801f00d2016c47c8ee90147034c0ed8e9719963bba02dc01f015a004405180b102ca016c05b81551f52030c5fd8ccb0eba03ec8a540c3936243b205bd13721e2332c0ed914480b703d4889805b02aa1d7407d91168163004495f8f2b02aa06fc95e8fa901ce3c1a056d12921d6034c0ed8f6b199644ba051c22501460a248d2875b2322097c0d08022814706a47954091a192303c93f4069a16226c4851405d808a01a4069805c80d3004401e80f70efe01a410981551f5207da034c03d033901160588eca8067009406a80250066011477380690002092476540699d96014e05680d31d2d011606f8017003e011485f90eb1bf2034c91d8f6b03b60374144912f006a0d840db91a6808b037c00f839f0022011402880530b76047c0aa806901ea0594247828909820a743b38b69042a04b2034cf07257a1cac58d405380a6013495f405387ea08940ae82d3257a158c1218f6e80a3034c7aa804d891e0a240ee40458022428c0178fa7247605540b2845114fa4322017d0c51ef63e9c1fa802e8067009401380331daa26c47704033804e004401e8033004206f411881170eba01144d890b122264a0c0aa9116808b004406190a302aa4a0c87a4033804e19e4019801b008a26c412990b1068e04248884045804e00446f790df2146395c1d583ad0dae154c208811f02aa43cc87a8053036e039a019c03d01ee1dfc01989b121620d1c0ed8361222900ce01e80f7105a1dfc3ae90eb21be34e485183ad08fe1bbc0b084f11eaa06e425c90f4804f020c8868269217d00960128017006601140138ecb009a04dc777404da3aa3b5445a847f01210096012801f008a009c8ea8ed4804b00940198045004e01341c281f100d101361cf8e971d9601340208176809b099413780a31ddd00960228027009a007c6ca80251da901360138385009a026a019c02700a200ca02ec04100d101461c28013006e0762019c033003e0114013838500a2004c02e91d51dae038c0d44051803e014405b83ad0336490474a8ed9093612b413885331dba07ec071828f039d01468ea8ed2806701146ca804500663b84022802700a203bc01b80699d2e3ba40938eca8067009c13880451dc203bc02883ab075a0174253849b173a12b4178829d085a00cc0e981d11a9a182c1c28b3f08de01a40c18689045e18cc19f827881b30a2c046c2dd01b101160138045011a007c00b91d51bdd02360468027007a043c8ba819b048a430a063c23102be37ea061cdef046243c205bc9cd247611ac164408d807a02da043c03d02224584043822b17f644ea043cf6d03763dd202ec60b0f21016e7ae8bfb221d0116022802700b6007c04391d500b9021e02d801f008a009c10d82dd25ae35ac144891d0759016e022803d004e0444063805b010e084c04681790286075a02dc03d021e45d402d8179018603cc0cd82450e3105e601e821d25ae05e47ba40c7807a0434396860b00b6031c23f816125ae24720a1c1bf1eda08740bc4125870a0552079c13702863dca063c44f075a13a40768f5c808b009c022801f23aa428a022c027008a016c7a38c6900c64312046c385011901160228027018e014400f89b103360eac0fe8f43024a42a2063c045003e009c8ea90a080a3182c02840b1807a04448b0818080a3159c257812b015613f402840ab895e1d8a012c0250155011601380c724820eac1d683f1093609c40778403008a02c40db821d01e607047a640c78336090202dc2710c160e1404d8b17008a08240639260804f016c013822380020922101c2dd0131009e0138eca8103198403d8bcd0c9d009e013805b002e37e4101802700b6007c875825905ba0e7c6b5827d05123dac040816b2259080e01390be8227088c01140db97f647bc628402f844a2a343d78b90804f016c06d8233073e005c013802f0b764b5c16e8d6b04fa0a2408980811c06181c07880b50e2d044e1c081551ee902062dd838100262f8429680450102044c3ca402f802e000416e802f04a2080c6ff42519ad609f4012816b043302648a2402f9ad60a2400082031ee1009e02d80db0466009c01785bb02264322017c05b01b608cc00b848d043237941c0801b1c9e3d1c009802f0731009e02d80db002e379401390c5091e11fc10e800107ea3d1c3b18be102c609f461f4027a18a000401342338466005c00f8def00bb0b746b5827d05123d54095816b00ba23b48784233803e428a091c7d50f021f348b09283034249c206dc0db00b608cc1c18155024508ce00f85bb21be044c12a40db80b6048c00b801b003e000406d8253046607ec4d8825081b7428c87890df1bde459c06d8f548247048c02d4255a22e4b5c85841238036007c0918253048608ca129c9b1253a3992091c123214509460249112849f39cc94e90ec846744444d890ee811b023404d405b9af2016a109c233226d060691090c08283479c85140cf819e) (ReplayFast.packedGroup 6 0xbc0078051000d00be017800f801e3cdc0449086801f018c4d8800f00d63cc47a68f0b0082068c1718f5100163c72035c00f218a003c035808d2192087c0c49164811f0104003408d82da42b2035d05b001f003c0358f3d1f0a0364789406b801e01ac78b823d1e8101ae0478f09012608ea007c00f00d63fd484e807985ba05d2035c06b011a02ac03c802500ee10cc1c1800b012e4092055c07f01a20b747fb4097803a03647f381d4811b02347d5400f801e025c0b68089851a022403f8fb0801f09c40074097a10e459c3c58ffa801f003c012c9b100490126814801d1c8100960128ecb007e05048084025800e00940248ead00c63bcc0208216809302ac02492411e410126055839f000e00f4024809705c2490479b80f70efe468c8cc891d116a3dca04bc0ab015a490404b40ada4823dda055c0ab200602b40ff9044815b018c01240ab800e02ac4e682e1007a02bc07b80ad141502be00f820d21e902ae01280ab139a02b492d8148815b00f4086872d051a03b409b84e9167e452a055c01f00c643da04ac03d05c205c2032c60900c9009e02a86f1159d0096012903f2022400c4e680ad000d0096012802720b6432c8628ecb044a27348648119012a0fc49328f46812b0a3c0c34027804a02ac02482011d7a3bcc4e6800700aa3bc417080268093007c00b8f551bde012404a40ab804a02ac75e8ef30f163bb2055c025040202ac00f90f10f1643da053cd691cae006c80f402581aa009204bcf2100163cda012c9cd2482025c75e80251d59025e04b8007015e496c05340af9e42009479b40a78292029c843828d20b5025e4e69241012d02b639c9042812f028c14e80ab001640fc8088f210296025c003822f16a902ae801801f20cd029e005903f20863c84112816881473b5400f8eac81370b740c54097973a2cd48cb4095895e02ac5f08c01107d024e4b98f3281130a34046407d8516025a037c10b031501b600d8e6080c30b7c068404b8002012a024c0d300910056037801480b7034c2964057885a01f2022c04100d900be145808d000d00a60059010804f1e048d14023870a078a005c02300ae006c00f802f004e002c0128029070a01148ea805a808b0354014c01b003e01140148d5e8047015c011802e80af0224005806100ad02260058061221e009c894802f139a44ec0be800680c3026c01280890126018404a8385012229140654095837e3d740bd81991c390186013806101364432030c025004e0224049802f02f639c40df803b03f234fc064874b225a458404a85bb080e01840d740959ed644c489681d724de4432049c089037e00bc0138d5705ba010434780d103f64b142b18d72811301e4017405f8476001a02dc1351cb1015e02b8c3a808b39f407290f8804f009c02d800b008a06fc02f828917f61d6c8c8826300d30b74003405f847e02c2022c0450036009c02d808300163cac14480071016093c89a4045804e016c0348079037e00446b2805f008a4af40aa92be80d3009c02d800b00f23caa011c1bf0002008a025c1bf0005012602580ee80530a2404b400b8052002c008802f009201a4044800705ba08648b380991e0d02260318155226101a6024802f001603646b14049805e00a40058069000e0044041804905ba011410c8155229609bc791813922824a7473c4049a1e643d4137860702aa046c87890ef03f601540248753000206aa034c02f0052002c03480071362022439592108113080c88a40698516020c05790f2805f002c7bd8027801600bc013802500d2001c05181f280d30e6491d85292192181c05a80dd019a45a2022c04100d2065a017c00b01263dea013c00b1ef6002c01389b1004a42c491d84510d0e1f340a88fa6804f18dc005802f046e009c0538063217d009e85880270336430c8ad90a2805300a40228089247611ac36c913081130224014800b0022047c04a8006808b002c01480451ac603545bd90ea812b035439c912c808b00a404a89b10089025601480890016004408f802701ae001c056809501b20142056d11322ce3d72028d14722ce3dd2014c00b011202b40ed80830022047c878805121ea00a487780ff01f245d48b081eb0c960a246b240ad8db2004408f80ad1362444c88b87391f9902b60418011023e43c404790f48113002c0448f7a814f3edc86280411ab2432410f875f017d009e01390ea8147005c6f24093805e002a044c00b03b600be04190a28017002c02d8007004a00bc8ea800b002e007c6f780250016007c00d800700b600bc1c281350126386c726916700c63972017c01b005e0e0409a8e70805f007c11190a4801700bc8ea802f00b6001c0128381001604d401b80f70ea21dc43bf8e71011242fa049c2710c162c5c0498208805f00bc04dcd79000d024e06092608123010c04d405d836e344a019c221181500be02e805b000e0094020817d01ee1dc48af90b5005e4a94019913c80bb0174851408b875e24747b5926f226101768fa800680b7001c02e822300b5022602081e6810f01040d1405b804a017400f801b00b501c6020814080d3067c11f405d83e6001a02dd0a301ca393a011c19300460414049825b03be46740d24053843a044a028c48d051603e403881e0809b06fc0454045a3aa4432019c3830b72066c0b99130805f44340cd9110804b)))) (q (q (ReplayFast.packedGroup 6 0x11e031809a806b05f404d402b829a026a004c011031e00940238289036a087c0128047051200a4004804f010600ac066813b1f8100ae07e8029005602c4027402ba38a002c0278025010610cc023802f15de001c21e847f016e43dc87883af012a23e2004c025008e0a240c781b5036603f40db8215008e013c24780250512020c00487b10e360e945c8810702060fc40b18085024200ac05280351b25013e06a804e80a347546fa404f80ae013c028824b1e4d015e8028051809e011c03c8029009e011c7e280bd1f29013e04d905c808f034c0238f5501063c3a023c0291e6d00861708086802f005c010403d81364162018c0290021009604d8010804308ec7d14011a0b602d4801400d826a003400885910bd5003600680110b2217b2006c215001a00941c0800720ce0e1483e905b02020b74020877d00a23cda006c383001a0cf402b809d0aae059c0e6840c802300941c28595070600342c88011025604c40998021017600c402383f101420cf4116829706ca06140a382e70aa21a6c32a89bb0079011e0128385002204ac79b838320fa3034837403181760e142ca8383001a16444da809f174a155c25e804f214e14040ad869b1376298a010c3831d7a08d41178047134a02a48414011804a0e0c01080590062031405d8ebd006a06dc0088047a0de0fd48414011800a01c41178383046a004450988cf134a064426c806707920e24520804701d648744e38c6504e60abc4c2831d02520bf411c87271a1a0d5a023c00d008e03a40399215170a183c31585bf00b9019e0088a2b00ce070c07540718702419a02ec9010906293202cc447000a00940088591006a00c416080eb18ca019c2eb8070807b056c5314025807a00940958446807b001c02080cf01fa036c16e809a804b009404d8007011e0b7406d80fc804b00f4067800b000e009447a82150136023c16e877d0e7a0162012c00b019e022405d83850b2a00342c8822902fe027c853869b004a140201ec05d009e0014067803c809f0e142ca8383001a02ec47a809f01b2013a01ec09b070a0654003803d05de0b7406e89fe807b0e141c0803d19ca030476540dd870a0e048f38ae280bb085402e80cf000e026c02082dd22fe036c3b8405d842a001c04d808f05ba07bc02e876a81b7001c1c28381032a0bbc4ff89ef02a62b8a06cc00d06720cec04f40bf817e032a06bcecb02ae0012019c1fb0066026a067c00b000902de01480b6819b407400590e8803b007c00e40c98912032a063d02f0016448a025c04b042e026a038cebd00aa1bc4840908301522b2a00ec005003a01c205fc03f1dc1026e04d820f202102e600281351c8101768b0805d036102ce258807a8117022c59e84b101724a3a01dc03b1cad01961c28064813700a48514075807e3a5a024c03b003a1a8a014c0750052012203ac049000e01d4005802d2322484482140758092002c03a4049a3aa012203ec03b1c39012603e8049011e42fc10b91328103089c891407d809201f494e802d238648ec2288007182e082c73d406f807e01ba00dc26f003501f603e912b005a470c03e923b08a2001c60b914280fb01240fd80550de201f400390b501c2434203ec049005a470c02a86f12476114400390b5182e432a037c0530195016e01f8eea80b30a247964049a08a27f40ed9039000e0b8c80881152081006e00d805a800702fc02440018002000a002cead200600148158059207e01f4808405980b20e0c003901125ae05548214005813640e4801901100b2001430180890b7601bc821828b0fc635ac3ae82cf238a02ca037c059000a08743018089018e40ec0378080818f022402c80050b7603c480f808915da01be1f8858480b3031c8084005813640e4064806f000a3ff47ff900b08ae04f480580891ffe115c02c40c9a02201bc0029041203e115c06490430d0e1d5c3f140c9a082115c0448059805a207c3fe899908fe033a002c09b207200140648058800b001480840c980ea01ba002c00500dd01d603a8088800b022403a8004818f4114031c03f00c5026e044806f024a031a037c03f2006087403781f501363e7a063d003000a4042037c06f20350016002904281870b7c0e440c19d2e040476a408d8e5a4644046405b80b607e464f408da3860b842798211011a098a05fc01f0036398a036c01f00d902de00f80171bdd02d612580068167123442040b18106407a057c2df015900ce020803280b70b7c02d40ad838e016e01d805a8117035c04540ab843e081a051c07b2075005609a8014812f0e140484093843e46aa046c13f029d0226044903e811712c45664089a022400c03ec23d000d016602c900c80e304d471a402f805e001a035c07d0195018e10e81f480b707e40f6402f936200bc808802f00e1014613e805a805f003c1c18063005e09a402a823b0de20142017c02f203d018e801802fa3ea00bc0058205011e064a017d06700c645ec0078269005e3af40bd8e4503f22e9c13280b3146d018e01781011e6d014605382dd23d604d4051402f9362003c85f90eb005e41f481c800f003e002c89982e101a2003c1cf816f029a022c773402f801e44b485f823d20f9009602185230a4e477a007d241139a003c864800f1e8e00bc9528024805f0144007802e80a3003c82d402f82da4312007c025254a) (ReplayFast.packedGroup 5 0x26c16f80c300fe015400086f1035a07a200dc20b0027008c71b8031049a407a007c01100520024009800f2062008c71d9023003a3e5a009c0130062008c0048e5b003e08ec7144013806200440058009001e004c8818d0f2249004e057809a8013004c018819b001e006c00490e921c2407402590648013006c009803d0336003c1c28009004200e40088027009a031a013c2df009603448904021801e006c0098385001240ac009803d0336003c0108011015e0202010c013007a066c0078021006e41ec01d8ebd004e063483a403b80a200f201bc00f0336004c01b820100e23b9201bc013001e012c88740219c8639bc0258e668037004c01e80690336003c01080370962063403d80890036399201bc013001e008401e819b006e00e6800903700c240d201bc00f0336004c01e803720f602bc7214037802600f40cd800f041639bc0308e6c8043004c01e80690062066c007838500424074832803721ce0a2c0488066806f004c018800f007a066c3cb8069096201ec04c90e48043004c01e8069070a02440078013070a0024009800f017d004e01280130062066c008901f011e01540248069000a0e1461d801500c6024404582df01a238fa009c0110136004c0088021006e01548f391e102b2079414f40378062066c102402181a2026401085b703360e1409780650c0a4562010c38505be02640c6812f0c0a03448a54013802200c4010804b002200c4010819b0026069c0378ede804300ec009819b004243fc6098efc8043066c009803b006e008474f802b80a600aa01bcef9008e4542009c03901120e14009803700864754035806d019500e601d8011011201a42588007070a013c45a803900160f7c04c8e8300963a3a028c09700d100ee1c2803b0112007c0398c3a807700440148089001601d401d8385002a0144884821f008a3f2a028c06900ea00ec04482df013202b402880b3012e397a028c2df023a37cc049805080eb00ec044801100ea00a46c980e3155a00041e340758112016603780108077004401d80690112002c01480e3040a022c370827d05163b7402c91068077004401480890022002c00680690076081403580ad013239840598e5e80e700dc0094071801e0e140278e6e80cf003c3cb806680d301c4008806902e901c60388da9002204747904071801e3d748ea801100e6001406780711eb6011c74a4073801a015403e80a70d4501c603a91e68037445400d9118807b003c01e4067a0ca0bb4769401d97f233f2004c0090039018e00480b880bb002404640158012005202cc00902d5015e00481c4809f002409a400d80120032009c0090025)) (q (ReplayFast.packedGroup 3 0x28a007c00b0006001c02080c92086002404480050dca0a6c18782e7045223b2004c001000e026c0e5804100124112005c0070002026c16e80050706072c0178015015600d481f926f2085002602e802c800700240018dd3002e4002004c003205602dc02f40038062000c00490651d7a00fc8f390008013000c00280310012007c05f4009800a03340158ed280070094008800d1cca40ac00580af22310006008800f00de0044004800f0002000c06780d71d45002600180090022033c00780131d9e3c040a2805b0325004e02c800f800a000e018801b001e004c008800b004601dc1c28001000600cc02b400183f6) (q (ReplayFast.packedGroup 1 0x481c4003a03e026c002800b0006022400380410192410c00485bb001e13a400983f10be6085402280191ad200346e24013a39a41048e98aed08fe) (ReplayFast.packedGroup 0 0x4a02d401880110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33327 : (runProg 6 (evenMask 217) (s33327,get4 s33327 0) p33327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s33327 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R (R Z7492 u82 82) u83 83),(R u1 Z4 1)⟩,⟨Z1114,(R Z4538 u120 120),Z1114,Z1114⟩,⟨Z2013,(R Z5712 u100 100),Z2013,Z2013⟩,⟨(R u113 Z2921 113),(R (R Z6860 u37 37) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z314,Z3986,(R (R (R Z7607 u37 37) u83 83) u101 101),Z314⟩,⟨Z1363,(R Z4715 u120 120),Z1363,Z1363⟩,⟨Z2191,Z6005,Z2191,Z2191⟩,⟨Z3121,Z7022,Z3121,Z3121⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4160,Z7761,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R Z5063 u100 100),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6393 u82 82),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3385,Z7166,Z3385,Z3385⟩⟩,⟨⟨(R Z771 u77 77),Z4334,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5272 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2481 112),(R Z6720 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3561,Z7390,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R Z7525 u82 82),Z141⟩,⟨(R u21 Z1163 21),(R Z4582 u100 100),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2044 48),(R Z5759 u100 100),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2979,(R (R Z6935 u77 77) u89 89),Z2979,Z2979⟩⟩,⟨⟨(R Z348 u67 67),Z4030,(R Z7688 u89 89),(R Z348 u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),Z4740,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2223,Z6105,Z2223,Z2223⟩,⟨Z3166,(R Z7078 u77 77),Z3166,Z3166⟩⟩,⟨⟨Z565,Z4195,Z7785,Z565⟩,⟨(R u32 Z1574 32),(R Z5137 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z6503 u37 37) u89 89) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3433,Z3433⟩⟩,⟨⟨Z897,Z4386,Z897,Z897⟩,⟨Z1770,(R Z5453 u127 127),Z1770,Z1770⟩,⟨Z2646,(R Z6766 u83 83),Z2646,Z2646⟩,⟨Z3632,(R (R (R Z7412 u77 77) u83 83) u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3868,(R (R (R Z7543 u37 37) u82 82) u101 101),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1212 32),Z4624,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2112,Z5814,Z2112,Z2112⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6958 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z386,Z4070,(R (R (R Z7706 u37 37) u89 89) u101 101),Z386⟩,⟨(R u96 Z1450 96),(R Z4848 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,(R Z6252 u89 89),Z2239,Z2239⟩,⟨Z3223,(R Z7102 u83 83),Z3223,Z3223⟩⟩,⟨⟨Z632,Z4227,(R (R Z7810 u37 37) u101 101),Z632⟩,⟨(R u32 Z1628 32),(R Z5191 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z6548,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3463,(R Z7330 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z995,(R Z4430 u100 100),Z995,Z995⟩,⟨Z1839,(R Z5543 u100 100),Z1839,Z1839⟩,⟨Z2748,(R Z6796 u82 82),Z2748,Z2748⟩,⟨Z3674,(R Z7444 u77 77),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z282,Z3885,(R (R Z7584 u83 83) u89 89),Z282⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4674,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2164,(R (R Z5871 u120 120) u127 127),Z2164,Z2164⟩,⟨Z3080,Z6999,Z3080,Z3080⟩⟩,⟨⟨(R u74 Z495 74),Z4123,Z7735,(R u74 Z495 74)⟩,⟨Z1485,Z4926,Z1485,Z1485⟩,⟨(R u112 Z2275 112),(R (R (R Z6319 u37 37) u77 77) u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3320,(R (R Z7137 u37 37) u101 101),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u77 77),Z4270,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1647 96),Z5241,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2460 48),(R (R Z6624 u37 37) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3509,Z7364,Z3509,Z3509⟩⟩,⟨⟨(R u21 Z1045 21),Z4490,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1969,(R Z5624 u127 127),Z1969,Z1969⟩,⟨Z2796,(R Z6829 u89 89),Z2796,Z2796⟩,⟨Z3733,(R (R (R Z7465 u37 37) u77 77) u101 101),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R (R Z7497 u82 82) u83 83),(R u65 Z28 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4550 u127 127),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2023,(R Z5731 u127 127),Z2023,Z2023⟩,⟨(R u113 Z2933 113),Z6870,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3998,(R (R (R Z7611 u37 37) u83 83) u101 101),(R Z323 u3 3)⟩,⟨Z1374,(R (R Z4720 u120 120) u127 127),Z1374,Z1374⟩,⟨Z2200,Z6026,Z2200,Z2200⟩,⟨Z3139,Z7028,Z3139,Z3139⟩⟩,⟨⟨Z539,Z4168,Z7765,Z539⟩,⟨(R u96 Z1546 96),Z5067,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R (R Z6417 u37 37) u83 83) u101 101),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3393,(R (R Z7294 u77 77) u83 83),Z3393,Z3393⟩⟩,⟨⟨Z775,Z4346,Z775,Z775⟩,⟨Z1723,Z5305,Z1723,Z1723⟩,⟨(R u112 Z2485 112),Z6732,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3572,Z7395,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R Z7530 u82 82),Z160⟩,⟨Z1194,Z4590,Z1194,Z1194⟩,⟨(R u48 Z2050 48),(R (R Z5778 u100 100) u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R Z6941 u77 77),Z2988,Z2988⟩⟩,⟨⟨Z354,Z4044,(R Z7692 u89 89),Z354⟩,⟨(R u32 Z1419 32),Z4763,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,(R Z6119 u83 83),Z2227,Z2227⟩,⟨Z3181,(R Z7085 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R Z591 u10 10),Z4203,(R (R Z7797 u37 37) u101 101),(R Z591 u10 10)⟩,⟨(R u32 Z1578 32),(R Z5144 u120 120),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),(R Z6517 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3439,(R Z7316 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4398,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z5484 u120 120),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6771 u37 37) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3641,(R (R Z7418 u77 77) u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z250,Z3873,(R Z7551 u82 82),Z250⟩,⟨(R u32 Z1219 32),Z4638,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2131,(R Z5836 u127 127),Z2131,Z2131⟩,⟨Z3035,(R Z6966 u83 83),Z3035,Z3035⟩⟩,⟨⟨Z395,(R Z4082 u100 100),(R (R (R Z7710 u37 37) u89 89) u101 101),Z395⟩,⟨(R u96 Z1457 96),Z4904,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z6280,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3235,(R Z7119 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R Z639 u9 9),Z4234,(R (R Z7814 u37 37) u101 101),(R Z639 u9 9)⟩,⟨(R u32 Z1632 32),Z5209,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),(R (R Z6572 u37 37) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3488,(R Z7346 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z1008,Z4442,Z1008,Z1008⟩,⟨Z1924,Z5563,Z1924,Z1924⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6802 u82 82),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3684,(R Z7451 u77 77),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z289,Z3927,(R Z7591 u83 83),Z289⟩,⟨Z1311,Z4686,Z1311,Z1311⟩,⟨(R u74 Z2169 74),Z5943,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3088,Z7004,Z3088,Z3088⟩⟩,⟨⟨(R u74 Z504 74),Z4134,Z7740,(R u74 Z504 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4985,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2295,(R Z6348 u77 77),Z2295,Z2295⟩,⟨Z3324,(R (R Z7146 u37 37) u101 101),Z3324,Z3324⟩⟩,⟨⟨Z737,Z4286,Z737,Z737⟩,⟨(R u96 Z1651 96),Z5252,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2467 48),Z6656,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3517,Z7369,Z3517,Z3517⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4506,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1973 u101 101),Z5661,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6833 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3759,(R Z7473 u77 77),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R u65 Z32 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z4558 u100 100),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z2027 u101 101),Z5744,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2958,(R Z6887 u82 82),Z2958,Z2958⟩⟩,⟨⟨Z330,(R Z4011 u100 100),(R Z7619 u83 83),Z330⟩,⟨Z1385,(R Z4727 u127 127),Z1385,Z1385⟩,⟨Z2205,(R Z6046 u82 82),Z2205,Z2205⟩,⟨(R Z3152 u127 127),(R Z7054 u82 82),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z545,(R Z4176 u120 120),(R (R Z7771 u37 37) u101 101),Z545⟩,⟨(R u96 Z1556 96),Z5071,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R Z6425 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,(R Z7302 u77 77),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4362,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1733 u50 50),Z5371,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u113 Z2516 113),(R Z6737 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R (R Z7402 u77 77) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3858,(R Z7534 u82 82),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R Z1198 u85 85),Z4600,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5787 u100 100) u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z2996 u114 114),(R (R Z6948 u82 82) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z374,Z4052,(R (R (R Z7697 u37 37) u89 89) u101 101),Z374⟩,⟨(R u32 Z1426 32),Z4771,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z6133,Z2231,Z2231⟩,⟨Z3190,(R Z7090 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u74 Z605 74),Z4211,(R (R Z7801 u37 37) u101 101),(R u74 Z605 74)⟩,⟨(R u32 Z1582 32),(R Z5152 u100 100),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),(R Z6528 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R (R Z7321 u83 83) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4407 u120 120),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1819,(R Z5507 u127 127),Z1819,Z1819⟩,⟨(R (R (R Z2676 u114 114) u115 115) u120 120),Z6777,(R (R (R Z2676 u114 114) u115 115) u120 120),(R (R (R Z2676 u114 114) u115 115) u120 120)⟩,⟨Z3649,(R (R Z7422 u77 77) u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z262,Z3877,(R Z7557 u82 82),Z262⟩,⟨(R u96 Z1235 96),Z4652,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R (R Z5859 u120 120) u127 127),Z2136,Z2136⟩,⟨(R Z3049 u115 115),(R Z6987 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z405,Z4098,(R Z7717 u89 89),Z405⟩,⟨Z1472,Z4913,Z1472,Z1472⟩,⟨(R u48 Z2253 48),Z6288,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z671,Z4246,Z7839,Z671⟩,⟨(R u32 Z1637 32),Z5215,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2431 112),Z6599,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3495,(R Z7352 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z1034,Z4458,Z1034,Z1034⟩,⟨Z1944,(R Z5581 u120 120),Z1944,Z1944⟩,⟨Z2780,(R Z6808 u83 83),Z2780,Z2780⟩,⟨Z3703,(R Z7455 u77 77),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3971 u127 127),(R Z7598 u83 83),(R Z296 u66 66)⟩,⟨(R Z1328 u10 10),(R Z4694 u120 120),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2176,(R Z5973 u82 82),Z2176,Z2176⟩,⟨Z3099,(R (R Z7009 u37 37) u101 101),Z3099,Z3099⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4144,(R (R Z7744 u37 37) u101 101),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z5028 u127 127),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2308,(R (R (R Z6369 u37 37) u82 82) u101 101),Z2308,Z2308⟩,⟨Z3328,(R (R Z7150 u37 37) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z743,Z4302,Z743,Z743⟩,⟨(R u96 Z1655 96),Z5259,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),Z6684,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3524,(R (R Z7373 u37 37) u101 101),Z3524,Z3524⟩⟩,⟨⟨Z1095,(R Z4514 u100 100),Z1095,Z1095⟩,⟨Z1977,(R Z5679 u127 127),Z1977,Z1977⟩,⟨(R (R (R Z2838 u115 115) u120 120) u127 127),Z6842,(R (R (R Z2838 u115 115) u120 120) u127 127),(R (R (R Z2838 u115 115) u120 120) u127 127)⟩,⟨Z3763,(R Z7482 u77 77),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3830,(R (R Z7520 u82 82) u89 89),(R u1 Z39 1)⟩,⟨(R u21 Z1151 21),(R Z4570 u100 100),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2035 48),(R (R Z5749 u120 120) u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6897,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z340,Z4019,(R Z7626 u83 83),Z340⟩,⟨(R (R Z1408 u83 83) u89 89),Z4733,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2214,Z6076,Z2214,Z2214⟩,⟨Z3156,Z7066,Z3156,Z3156⟩⟩,⟨⟨(R Z559 u67 67),Z4190,(R (R Z7775 u37 37) u101 101),(R Z559 u67 67)⟩,⟨(R u96 Z1560 96),(R Z5114 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z6444 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,(R Z7306 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4375,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z5389 u127 127),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R u113 Z2520 113),Z6742,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3617,(R (R Z7407 u77 77) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3862,(R (R (R Z7539 u37 37) u82 82) u101 101),(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),Z4614,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5807 u120 120),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3005,(R Z6953 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z379,Z4062,(R Z7701 u89 89),Z379⟩,⟨(R u96 Z1440 96),Z4777,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z6155,Z2235,Z2235⟩,⟨Z3207,(R Z7097 u83 83),Z3207,Z3207⟩⟩,⟨⟨Z621,Z4218,(R (R Z7805 u37 37) u101 101),Z621⟩,⟨(R u96 Z1603 96),Z5184,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R (R Z6537 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,(R Z7325 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z990,(R Z4418 u127 127),Z990,Z990⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨(R u113 Z2712 113),(R (R (R Z6785 u37 37) u77 77) u101 101),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3656,(R (R Z7437 u77 77) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z275,Z3881,(R (R Z7579 u83 83) u89 89),Z275⟩,⟨(R Z1250 u120 120),Z4666,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2158 u10 10),(R (R Z5865 u120 120) u127 127),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3054,Z6995,Z3054,Z3054⟩⟩,⟨⟨(R u74 Z486 74),Z4114,(R Z7728 u89 89),(R u74 Z486 74)⟩,⟨(R u21 Z1480 21),Z4921,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2260 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7132,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z695,Z4254,Z7852,Z695⟩,⟨(R u96 Z1643 96),Z5228,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2453 u127 127),(R (R Z6610 u37 37) u101 101),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3501,Z7360,Z3501,Z3501⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z4474 u100 100),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1963,(R Z5586 u127 127),Z1963,Z1963⟩,⟨(R Z2785 u114 114),(R Z6814 u83 83),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3708,(R (R (R Z7461 u37 37) u77 77) u101 101),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z302,Z3978,(R Z7603 u83 83),Z302⟩,⟨(R u74 Z1352 74),(R Z4706 u127 127),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2181 74),Z5996,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3105,(R (R Z7014 u37 37) u101 101),Z3105,Z3105⟩⟩,⟨⟨Z519,(R Z4152 u100 100),Z7748,Z519⟩,⟨(R u32 Z1522 32),Z5059,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2319 u37 37),(R Z6381 u82 82),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3337,Z7159,Z3337,Z3337⟩⟩,⟨⟨Z749,Z4318,Z749,Z749⟩,⟨Z1659,Z5265,Z1659,Z1659⟩,⟨(R u112 Z2477 112),Z6708,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3555,Z7377,Z3555,Z3555⟩⟩,⟨⟨(R u21 Z1101 21),Z4530,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2001 u37 37),(R Z5701 u127 127),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2862,(R (R Z6856 u37 37) u101 101),Z2862,Z2862⟩,⟨Z3769,(R Z7487 u77 77),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),(R u1 Z7 1)⟩,⟨Z1121,Z4542,Z1121,Z1121⟩,⟨Z2020,Z5720,Z2020,Z2020⟩,⟨(R u113 Z2924 113),(R (R Z6861 u37 37) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z315,Z3987,(R (R (R Z7608 u37 37) u83 83) u101 101),Z315⟩,⟨Z1371,(R Z4716 u120 120),Z1371,Z1371⟩,⟨Z2193,Z6008,Z2193,Z2193⟩,⟨(R (R Z3127 u53 53) u57 57),Z7024,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4162,Z7762,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5064,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2344 u77 77),(R (R Z6408 u83 83) u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3386,Z7167,Z3386,Z3386⟩⟩,⟨⟨(R Z772 u77 77),Z4338,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2482 112),Z6721,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,Z7392,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z152,Z3848,(R Z7526 u82 82),Z152⟩,⟨(R u21 Z1164 21),(R Z4584 u100 100),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2045 48),(R (R Z5760 u100 100) u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2982,(R Z6936 u77 77),Z2982,Z2982⟩⟩,⟨⟨(R Z349 u67 67),(R Z4034 u120 120),(R (R (R Z7689 u37 37) u89 89) u101 101),(R Z349 u67 67)⟩,⟨Z1413,Z4751,Z1413,Z1413⟩,⟨Z2224,(R Z6109 u77 77),Z2224,Z2224⟩,⟨Z3167,(R Z7081 u77 77),Z3167,Z3167⟩⟩,⟨⟨Z574,Z4196,Z7786,Z574⟩,⟨(R u32 Z1575 32),(R Z5138 u100 100),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R Z7313 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z900,Z4390,Z900,Z900⟩,⟨(R (R Z1788 u3 3) u51 51),Z5459,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2647,(R Z6768 u89 89),Z2647,Z2647⟩,⟨Z3633,(R (R Z7414 u77 77) u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3869,(R (R (R Z7544 u37 37) u82 82) u101 101),(R u65 Z221 65)⟩,⟨(R u32 Z1215 32),Z4626,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2121,(R Z5815 u127 127),Z2121,Z2121⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6962 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z389,Z4074,(R (R (R Z7707 u37 37) u89 89) u101 101),Z389⟩,⟨(R u96 Z1451 96),Z4854,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,Z6253,Z2240,Z2240⟩,⟨Z3228,(R Z7103 u83 83),Z3228,Z3228⟩⟩,⟨⟨Z633,Z4228,(R (R Z7811 u37 37) u101 101),Z633⟩,⟨(R u32 Z1629 32),Z5193,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6549,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3464,(R Z7343 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z997,Z4434,Z997,Z997⟩,⟨Z1840,(R (R Z5547 u100 100) u120 120),Z1840,Z1840⟩,⟨Z2749,(R Z6797 u82 82),Z2749,Z2749⟩,⟨Z3675,(R (R (R Z7445 u37 37) u77 77) u101 101),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z283,Z3886,(R (R Z7586 u83 83) u89 89),Z283⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4676,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2166 74),(R Z5872 u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3081,Z7000,Z3081,Z3081⟩⟩,⟨⟨(R u74 Z497 74),Z4124,Z7736,(R u74 Z497 74)⟩,⟨(R u21 Z1486 21),Z4932,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2280 112),(R (R (R Z6320 u37 37) u77 77) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3321,Z7141,Z3321,Z3321⟩⟩,⟨⟨Z724,(R Z4274 u100 100),Z724,Z724⟩,⟨(R u96 Z1648 96),Z5242,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R (R Z6628 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3510,Z7365,Z3510,Z3510⟩⟩,⟨⟨(R u21 Z1050 21),Z4494,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1970,(R (R Z5649 u120 120) u127 127),Z1970,Z1970⟩,⟨Z2797,(R Z6830 u89 89),Z2797,Z2797⟩,⟨Z3741,(R (R (R Z7466 u37 37) u77 77) u101 101),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3821,(R (R Z7498 u82 82) u83 83),(R u65 Z29 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4551 u127 127),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2024 u101 101),Z5733,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u113 Z2936 113),Z6871,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z326 u3 3),Z4002,(R Z7616 u83 83),(R Z326 u3 3)⟩,⟨Z1375,Z4722,Z1375,Z1375⟩,⟨Z2202,Z6029,Z2202,Z2202⟩,⟨Z3141,Z7030,Z3141,Z3141⟩⟩,⟨⟨Z541,Z4170,Z7768,Z541⟩,⟨(R u96 Z1547 96),Z5068,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,(R (R (R Z6418 u37 37) u83 83) u101 101),Z2348,Z2348⟩,⟨Z3394,(R (R Z7296 u77 77) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z777,Z4350,Z777,Z777⟩,⟨Z1725,(R Z5306 u127 127),Z1725,Z1725⟩,⟨(R u112 Z2487 112),(R Z6733 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3578,Z7397,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z161,Z3855,(R (R (R Z7531 u37 37) u82 82) u101 101),Z161⟩,⟨(R (R Z1195 u83 83) u85 85),Z4592,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),(R Z5781 u100 100),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,(R Z6942 u77 77),Z2991,Z2991⟩⟩,⟨⟨Z357,(R Z4046 u127 127),(R Z7693 u89 89),Z357⟩,⟨(R u32 Z1420 32),Z4768,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,(R Z6120 u83 83),Z2228,Z2228⟩,⟨Z3182,(R Z7086 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u74 Z593 74),Z4204,(R (R Z7798 u37 37) u101 101),(R u74 Z593 74)⟩,⟨(R u32 Z1579 32),Z5145,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),(R Z6520 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3445,(R Z7317 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4399,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z5487 u127 127),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6772,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3642,(R (R Z7419 u77 77) u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z258,Z3874,(R Z7552 u82 82),Z258⟩,⟨(R u32 Z1221 32),Z4642,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2133,(R Z5848 u120 120),Z2133,Z2133⟩,⟨Z3041,(R Z6967 u83 83),Z3041,Z3041⟩⟩,⟨⟨Z400,Z4086,(R (R (R Z7711 u37 37) u89 89) u101 101),Z400⟩,⟨(R u96 Z1458 96),Z4906,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z6284,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3236,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3236,Z3236⟩⟩,⟨⟨(R Z641 u9 9),(R Z4238 u120 120),(R (R Z7815 u37 37) u101 101),(R Z641 u9 9)⟩,⟨(R u32 Z1633 32),Z5211,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),Z6580,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3489,(R Z7348 u89 89),Z3489,Z3489⟩⟩,⟨⟨Z1011,Z4446,Z1011,Z1011⟩,⟨Z1936,Z5564,Z1936,Z1936⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6804 u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3697,(R Z7452 u77 77),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z293,Z3931,(R Z7593 u83 83),Z293⟩,⟨Z1312,Z4688,Z1312,Z1312⟩,⟨Z2170,Z5951,Z2170,Z2170⟩,⟨Z3092,Z7005,Z3092,Z3092⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4136,(R (R Z7741 u37 37) u101 101),(R u74 (R Z506 u66 66) 74)⟩,⟨(R (R Z1515 u77 77) u89 89),Z4996,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2301,(R (R Z6349 u82 82) u83 83),Z2301,Z2301⟩,⟨Z3325,(R (R Z7147 u37 37) u101 101),Z3325,Z3325⟩⟩,⟨⟨Z739,Z4290,Z739,Z739⟩,⟨(R u96 Z1652 96),Z5253,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2469 48),Z6664,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3519,(R (R Z7370 u37 37) u101 101),Z3519,Z3519⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z4510 u127 127),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z1974 u101 101),(R Z5662 u127 127),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R (R (R Z2834 u115 115) u120 120) u127 127),(R Z6835 u89 89),(R (R (R Z2834 u115 115) u120 120) u127 127),(R (R (R Z2834 u115 115) u120 120) u127 127)⟩,⟨Z3760,(R Z7475 u77 77),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3827,(R (R Z7515 u82 82) u89 89),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1147 u82 82),(R Z4560 u100 100),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z2029 u101 101),Z5745,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2959,(R Z6888 u83 83),Z2959,Z2959⟩⟩,⟨⟨Z334,Z4014,(R Z7621 u83 83),Z334⟩,⟨Z1396,(R Z4730 u127 127),Z1396,Z1396⟩,⟨Z2208,Z6061,Z2208,Z2208⟩,⟨(R Z3153 u127 127),(R Z7057 u89 89),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z548,Z4178,(R (R Z7772 u37 37) u101 101),Z548⟩,⟨(R u96 Z1557 96),(R Z5072 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z6432 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3422,(R Z7303 u77 77),Z3422,Z3422⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4366 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1735 u50 50),(R Z5372 u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u113 Z2517 113),Z6738,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R (R (R (R Z7403 u37 37) u77 77) u82 82) u101 101),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3859,(R Z7535 u82 82),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z1199 u83 83),Z4602,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2083,(R (R Z5788 u100 100) u127 127),Z2083,Z2083⟩,⟨(R Z2997 u114 114),(R Z6949 u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z375,Z4054,(R Z7698 u89 89),Z375⟩,⟨(R u32 Z1430 32),Z4773,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,(R (R Z6137 u37 37) u101 101),Z2232,Z2232⟩,⟨Z3191,(R Z7091 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u74 Z606 74),Z4212,(R (R Z7802 u37 37) u101 101),(R u74 Z606 74)⟩,⟨(R u96 Z1599 96),(R Z5164 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),(R Z6529 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R Z7322 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4410,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1820,(R Z5508 u127 127),Z1820,Z1820⟩,⟨(R (R (R (R Z2677 u100 100) u114 114) u115 115) u120 120),Z6778,(R (R (R (R Z2677 u100 100) u114 114) u115 115) u120 120),(R (R (R (R Z2677 u100 100) u114 114) u115 115) u120 120)⟩,⟨Z3651,(R (R Z7434 u77 77) u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z263,Z3878,(R Z7560 u82 82),Z263⟩,⟨(R u96 Z1238 96),Z4654,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2138,(R Z5862 u127 127),Z2138,Z2138⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z6989 u89 89),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4102,(R Z7719 u89 89),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u21 Z1474 21),Z4916,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2254 48),Z6292,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7128,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z679,Z4247,Z7847,Z679⟩,⟨(R u32 Z1638 32),Z5217,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),(R (R Z6604 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3496,Z7353,Z3496,Z3496⟩⟩,⟨⟨Z1035,Z4462,Z1035,Z1035⟩,⟨(R Z1948 u37 37),(R Z5582 u120 120),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2781 u114 114) u120 120),(R Z6809 u83 83),(R (R Z2781 u114 114) u120 120),(R (R Z2781 u114 114) u120 120)⟩,⟨Z3704,(R Z7456 u77 77),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3974,(R Z7599 u83 83),(R Z298 u66 66)⟩,⟨(R Z1330 u10 10),Z4698,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2177 74),(R Z5977 u83 83),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3101,(R (R Z7010 u37 37) u101 101),Z3101,Z3101⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4146,(R (R Z7745 u37 37) u101 101),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1519,(R (R Z5053 u120 120) u127 127),Z1519,Z1519⟩,⟨Z2314,(R (R (R Z6370 u37 37) u82 82) u101 101),Z2314,Z2314⟩,⟨Z3331,(R (R Z7151 u37 37) u101 101),Z3331,Z3331⟩⟩,⟨⟨Z744,Z4306,Z744,Z744⟩,⟨(R u96 Z1656 96),Z5261,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),Z6692,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3525,(R (R Z7374 u37 37) u101 101),Z3525,Z3525⟩⟩,⟨⟨(R u21 Z1096 21),Z4518,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1987,(R Z5692 u127 127),Z1987,Z1987⟩,⟨(R (R Z2839 u115 115) u127 127),Z6844,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z3764,(R Z7483 u77 77),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3831,(R (R Z7521 u82 82) u89 89),(R u1 Z41 1)⟩,⟨(R u21 Z1159 21),(R (R Z4574 u100 100) u120 120),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2038 48),Z5750,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6922,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z341,Z4022,(R Z7627 u83 83),Z341⟩,⟨(R Z1409 u89 89),Z4734,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2217,Z6081,Z2217,Z2217⟩,⟨(R Z3157 u127 127),(R (R (R Z7074 u37 37) u77 77) u101 101),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R Z560 u67 67),Z4191,Z7778,(R Z560 u67 67)⟩,⟨(R u96 Z1561 96),Z5122,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R Z6448 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3428,(R (R Z7307 u82 82) u83 83),Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4378,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5410,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6744,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3618,(R (R Z7408 u77 77) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3863,(R (R (R Z7540 u37 37) u82 82) u101 101),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1206 32),Z4616,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5808,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3006,(R Z6954 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z380,Z4064,(R Z7703 u89 89),Z380⟩,⟨(R u96 Z1444 96),Z4779,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z6168,Z2236,Z2236⟩,⟨Z3208,(R Z7098 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z622,Z4220,(R (R Z7806 u37 37) u101 101),Z622⟩,⟨(R u96 Z1604 96),Z5185,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R (R Z6538 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3458,(R Z7326 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z991,(R Z4419 u127 127),Z991,Z991⟩,⟨Z1828,(R Z5538 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2718 113),(R Z6787 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3658,(R (R Z7439 u77 77) u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z276,Z3882,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z276⟩,⟨Z1255,Z4668,Z1255,Z1255⟩,⟨(R Z2159 u10 10),Z5866,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3075,Z6996,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z488 74),(R Z4118 u127 127),(R Z7730 u89 89),(R u74 Z488 74)⟩,⟨(R u21 Z1481 21),Z4922,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2261 48),(R Z6313 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩,⟨⟨(R Z697 u10 10),Z4258,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1644 96),Z5235,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2456 48),(R (R Z6612 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3503,Z7361,Z3503,Z3503⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4478,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1966,Z5592,Z1966,Z1966⟩,⟨(R (R Z2786 u114 114) u120 120),(R Z6815 u83 83),(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩,⟨Z3710,(R (R (R Z7462 u37 37) u77 77) u101 101),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z308,Z3982,(R Z7604 u83 83),Z308⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z4710 u120 120),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u74 Z2182 74),(R (R Z5998 u37 37) u101 101),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3108,(R (R Z7015 u37 37) u101 101),Z3108,Z3108⟩⟩,⟨⟨Z522,Z4154,Z7752,Z522⟩,⟨(R u32 Z1523 32),Z5060,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R Z6384 u82 82),Z2327,Z2327⟩,⟨Z3339,Z7160,Z3339,Z3339⟩⟩,⟨⟨Z767,Z4322,Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5266,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2478 112),Z6710,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3557,Z7378,Z3557,Z3557⟩⟩,⟨⟨(R u21 Z1102 21),Z4534,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2002,(R (R Z5704 u120 120) u127 127),Z2002,Z2002⟩,⟨Z2864,(R (R Z6857 u37 37) u101 101),Z2864,Z2864⟩,⟨Z3771,(R Z7488 u77 77),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3810,(R (R Z7494 u82 82) u83 83),(R u1 Z14 1)⟩,⟨Z1137,Z4543,Z1137,Z1137⟩,⟨Z2021,(R Z5724 u127 127),Z2021,Z2021⟩,⟨(R u113 Z2927 113),Z6868,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z320,Z3990,(R (R (R Z7609 u37 37) u83 83) u101 101),Z320⟩,⟨Z1372,(R (R Z4718 u120 120) u127 127),Z1372,Z1372⟩,⟨Z2197,Z6012,Z2197,Z2197⟩,⟨(R (R Z3130 u53 53) u57 57),Z7025,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z537 u3 3),Z4164,Z7763,(R Z537 u3 3)⟩,⟨(R u32 Z1534 32),Z5065,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6409 u83 83),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3388,Z7168,Z3388,Z3388⟩⟩,⟨⟨(R Z773 u77 77),Z4340,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5303 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),Z6725,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,Z7393,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z158,Z3850,(R Z7527 u82 82),Z158⟩,⟨Z1167,(R (R Z4586 u100 100) u127 127),Z1167,Z1167⟩,⟨(R u48 Z2047 48),(R (R Z5764 u100 100) u120 120),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,(R (R (R Z6938 u37 37) u77 77) u101 101),Z2984,Z2984⟩⟩,⟨⟨(R Z352 u67 67),Z4038,(R Z7690 u89 89),(R Z352 u67 67)⟩,⟨(R u32 Z1414 32),Z4757,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2225,(R Z6113 u82 82),Z2225,Z2225⟩,⟨Z3179,(R (R Z7082 u82 82) u83 83),Z3179,Z3179⟩⟩,⟨⟨(R Z588 u10 10),Z4198,Z7790,(R Z588 u10 10)⟩,⟨(R u32 Z1576 32),Z5139,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R Z6512 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3436,(R Z7314 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4392,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5464 u100 100),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2648,Z6769,Z2648,Z2648⟩,⟨Z3637,(R (R (R (R Z7415 u37 37) u77 77) u83 83) u101 101),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3870,(R (R (R Z7545 u37 37) u82 82) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u32 Z1216 32),Z4630,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2122,(R Z5816 u127 127),Z2122,Z2122⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6963 u37 37) u83 83) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z391,Z4078,(R (R (R Z7708 u37 37) u89 89) u101 101),Z391⟩,⟨(R u96 Z1452 96),(R Z4875 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,(R (R Z6261 u37 37) u101 101),Z2241,Z2241⟩,⟨Z3233,(R Z7104 u83 83),Z3233,Z3233⟩⟩,⟨⟨Z634,Z4230,(R (R Z7812 u37 37) u101 101),Z634⟩,⟨(R u32 Z1630 32),Z5195,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2408 48),Z6552,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3465,(R Z7344 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z999,Z4438,Z999,Z999⟩,⟨Z1843,(R (R Z5550 u100 100) u127 127),Z1843,Z1843⟩,⟨Z2750,(R (R (R Z6798 u37 37) u82 82) u101 101),Z2750,Z2750⟩,⟨Z3677,(R Z7446 u77 77),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z287,Z3915,(R Z7588 u83 83),Z287⟩,⟨Z1307,(R Z4678 u120 120),Z1307,Z1307⟩,⟨Z2167,(R (R Z5922 u37 37) u101 101),Z2167,Z2167⟩,⟨Z3082,(R (R Z7001 u37 37) u101 101),Z3082,Z3082⟩⟩,⟨⟨(R u74 Z498 74),Z4126,Z7738,(R u74 Z498 74)⟩,⟨Z1489,Z4945,Z1489,Z1489⟩,⟨(R u112 Z2281 112),(R Z6340 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3322,Z7144,Z3322,Z3322⟩⟩,⟨⟨Z735,Z4278,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5247,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2464 48),Z6636,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3514,Z7367,Z3514,Z3514⟩⟩,⟨⟨(R u21 Z1056 21),(R Z4498 u120 120),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z1971 u101 101),Z5658,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2807,(R (R (R Z6831 u37 37) u89 89) u101 101),Z2807,Z2807⟩,⟨Z3756,(R (R (R Z7467 u37 37) u77 77) u101 101),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R (R Z7499 u82 82) u83 83),(R u65 Z30 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z4554 u100 100),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2025 u101 101),Z5738,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2942 u89 89),Z6872,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z328,Z4006,(R Z7617 u83 83),Z328⟩,⟨Z1376,Z4723,Z1376,Z1376⟩,⟨Z2203,Z6037,Z2203,Z2203⟩,⟨Z3150,Z7032,Z3150,Z3150⟩⟩,⟨⟨Z542,Z4171,(R (R Z7769 u37 37) u101 101),Z542⟩,⟨(R u96 Z1548 96),(R Z5069 u120 120),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6419 u37 37) u83 83) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,(R (R (R Z7299 u37 37) u77 77) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4354 u120 120),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1727,(R (R Z5309 u120 120) u127 127),Z1727,Z1727⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6734 u82 82),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3579,(R (R (R Z7398 u77 77) u82 82) u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z184,Z3856,(R Z7532 u82 82),Z184⟩,⟨(R (R Z1196 u83 83) u85 85),Z4594,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2065 112),(R (R Z5782 u100 100) u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2993 u114 114),(R Z6945 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z360,(R Z4047 u127 127),(R Z7695 u89 89),Z360⟩,⟨(R u32 Z1424 32),Z4769,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,(R Z6125 u89 89),Z2229,Z2229⟩,⟨Z3184,(R (R (R Z7087 u37 37) u82 82) u101 101),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z594 74),Z4206,(R (R Z7799 u37 37) u101 101),(R u74 Z594 74)⟩,⟨(R u32 Z1580 32),Z5146,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R Z6524 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3446,(R Z7318 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z941,Z4402,Z941,Z941⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R Z5505 u120 120) u127 127),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6773,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3644,(R (R Z7420 u77 77) u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z259,Z3875,(R Z7553 u82 82),Z259⟩,⟨(R u96 Z1229 96),Z4644,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2134,(R (R Z5849 u120 120) u127 127),Z2134,Z2134⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z6982 u89 89),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z403,Z4090,(R Z7713 u89 89),Z403⟩,⟨Z1463,Z4907,Z1463,Z1463⟩,⟨(R u48 Z2248 48),Z6285,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,(R Z7122 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z643 u9 9),Z4242,Z7828,(R Z643 u9 9)⟩,⟨(R u32 Z1634 32),(R Z5212 u100 100),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2428 112),Z6584,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3491,(R Z7349 u89 89),Z3491,Z3491⟩⟩,⟨⟨Z1014,Z4450,Z1014,Z1014⟩,⟨Z1937,(R Z5565 u127 127),Z1937,Z1937⟩,⟨Z2769,(R Z6805 u82 82),Z2769,Z2769⟩,⟨Z3699,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3951,(R Z7595 u83 83),(R Z294 u66 66)⟩,⟨Z1314,(R Z4690 u127 127),Z1314,Z1314⟩,⟨(R u74 Z2171 74),Z5955,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3093,Z7007,Z3093,Z3093⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4138,(R (R Z7742 u37 37) u101 101),(R u74 (R Z507 u66 66) 74)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5001 u127 127),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2302,(R (R Z6357 u82 82) u89 89),Z2302,Z2302⟩,⟨Z3326,(R (R Z7148 u37 37) u101 101),Z3326,Z3326⟩⟩,⟨⟨Z740,Z4294,Z740,Z740⟩,⟨(R u96 Z1653 96),(R Z5257 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),Z6672,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3521,(R (R Z7371 u37 37) u101 101),Z3521,Z3521⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z4511 u127 127),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z1975 u101 101),(R Z5666 u100 100),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R (R (R Z2835 u115 115) u120 120) u127 127),(R Z6837 u89 89),(R (R (R Z2835 u115 115) u120 120) u127 127),(R (R (R Z2835 u115 115) u120 120) u127 127)⟩,⟨Z3761,(R Z7479 u77 77),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3828,(R (R Z7516 u82 82) u89 89),(R u1 Z36 1)⟩,⟨Z1148,(R Z4566 u100 100),Z1148,Z1148⟩,⟨Z2030,(R Z5746 u127 127),Z2030,Z2030⟩,⟨Z2962,Z6895,Z2962,Z2962⟩⟩,⟨⟨Z335,Z4015,(R Z7623 u83 83),Z335⟩,⟨Z1405,(R Z4731 u127 127),Z1405,Z1405⟩,⟨Z2209,(R (R Z6070 u37 37) u101 101),Z2209,Z2209⟩,⟨(R Z3154 u127 127),Z7058,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z550,Z4182,(R (R Z7773 u37 37) u101 101),Z550⟩,⟨(R u96 Z1558 96),Z5091,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z6433 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R Z7304 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4370,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1736 u50 50),(R Z5377 u100 100),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u113 Z2518 113),(R (R Z6740 u37 37) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R (R Z7404 u77 77) u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3860,(R Z7537 u82 82),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z4606 u120 120),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2084,(R Z5795 u127 127),Z2084,Z2084⟩,⟨(R Z2998 u114 114),(R Z6950 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z377,Z4056,(R Z7699 u89 89),Z377⟩,⟨(R u32 Z1431 32),(R Z4774 u100 100),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,(R (R Z6140 u37 37) u101 101),Z2233,Z2233⟩,⟨Z3193,(R Z7093 u82 82),Z3193,Z3193⟩⟩,⟨⟨Z616,(R Z4214 u100 100),(R (R Z7803 u37 37) u101 101),Z616⟩,⟨(R u96 Z1600 96),Z5173,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2399,(R Z6532 u89 89),Z2399,Z2399⟩,⟨Z3454,(R Z7323 u83 83),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4411,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z5524,Z1821,Z1821⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R Z6782 u77 77) u89 89),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3653,(R (R Z7435 u77 77) u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z265,Z3879,(R Z7562 u82 82),Z265⟩,⟨(R u96 Z1241 96),(R Z4658 u120 120),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2141,(R Z5863 u120 120),Z2141,Z2141⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z6991 u89 89),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4106 u120 120),(R Z7721 u89 89),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1476,Z4919,Z1476,Z1476⟩,⟨(R u48 Z2255 48),(R (R Z6293 u77 77) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7129 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z680,Z4248,Z7849,Z680⟩,⟨(R u32 Z1639 32),Z5223,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2434 112),(R (R Z6606 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3498,(R (R Z7354 u37 37) u101 101),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z4466 u127 127),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1950,(R (R Z5583 u120 120) u127 127),Z1950,Z1950⟩,⟨(R (R Z2782 u114 114) u120 120),(R (R (R Z6810 u37 37) u83 83) u101 101),(R (R Z2782 u114 114) u120 120),(R (R Z2782 u114 114) u120 120)⟩,⟨Z3706,(R Z7459 u77 77),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3975,(R Z7601 u83 83),(R Z299 u66 66)⟩,⟨(R Z1333 u10 10),Z4699,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2178 74),(R Z5979 u83 83),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3103,(R (R Z7011 u37 37) u101 101),Z3103,Z3103⟩⟩,⟨⟨Z512,Z4147,(R (R Z7746 u37 37) u101 101),Z512⟩,⟨(R u32 Z1520 32),Z5057,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2316 u37 37),(R (R (R Z6372 u37 37) u82 82) u101 101),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3333,Z7156,Z3333,Z3333⟩⟩,⟨⟨Z747,(R Z4310 u127 127),Z747,Z747⟩,⟨(R u96 Z1657 96),Z5263,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),Z6696,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3533,(R (R Z7375 u37 37) u101 101),Z3533,Z3533⟩⟩,⟨⟨(R u21 Z1099 21),Z4522,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1996,(R Z5697 u127 127),Z1996,Z1996⟩,⟨Z2841,Z6846,Z2841,Z2841⟩,⟨Z3765,(R Z7484 u77 77),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3832,(R Z7522 u82 82),(R u1 Z42 1)⟩,⟨(R u21 Z1160 21),(R Z4578 u100 100),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2039 48),(R Z5751 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6924 u37 37) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z346,Z4023,(R Z7628 u83 83),Z346⟩,⟨(R (R Z1410 u83 83) u89 89),Z4736,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2218,Z6084,Z2218,Z2218⟩,⟨Z3158,(R Z7075 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R Z562 u67 67),Z4192,Z7780,(R Z562 u67 67)⟩,⟨Z1572,Z5127,Z1572,Z1572⟩,⟨(R u48 Z2363 48),(R Z6497 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3430,(R (R Z7309 u82 82) u89 89),Z3430,Z3430⟩⟩,⟨⟨Z894,Z4379,Z894,Z894⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5411 u127 127),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2628,(R Z6764 u77 77),Z2628,Z2628⟩,⟨Z3619,(R (R Z7409 u77 77) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3864,(R (R (R Z7541 u37 37) u82 82) u101 101),(R u1 Z205 1)⟩,⟨(R u32 Z1209 32),(R Z4618 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z5810 u127 127),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3009,(R Z6955 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z383,Z4066,(R Z7704 u89 89),Z383⟩,⟨(R u96 Z1445 96),(R Z4780 u120 120),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,(R Z6237 u82 82),Z2237,Z2237⟩,⟨Z3210,(R (R (R Z7099 u37 37) u83 83) u101 101),Z3210,Z3210⟩⟩,⟨⟨Z627,Z4222,(R (R Z7808 u37 37) u101 101),Z627⟩,⟨(R u96 Z1606 96),(R Z5186 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),(R (R Z6539 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,(R Z7328 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z992,Z4422,Z992,Z992⟩,⟨Z1832,Z5540,Z1832,Z1832⟩,⟨(R (R Z2731 u85 85) u101 101),(R (R Z6793 u82 82) u83 83),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3660,(R (R Z7441 u77 77) u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z277,Z3883,(R (R Z7581 u83 83) u89 89),Z277⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z4670 u127 127),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2160 u10 10),(R Z5867 u127 127),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3077,Z6997,Z3077,Z3077⟩⟩,⟨⟨(R u74 Z489 74),(R Z4119 u127 127),(R Z7731 u89 89),(R u74 Z489 74)⟩,⟨(R u21 Z1483 21),Z4923,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2269 112),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3318,Z7135,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z714 74),Z4262,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),Z5236,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2457 48),(R (R Z6616 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3505,(R (R Z7362 u37 37) u101 101),Z3505,Z3505⟩⟩,⟨⟨(R Z1041 u82 82),Z4482,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1967,(R Z5597 u127 127),Z1967,Z1967⟩,⟨Z2787,(R Z6816 u83 83),Z2787,Z2787⟩,⟨Z3716,(R (R (R Z7463 u37 37) u77 77) u101 101),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z309,Z3983,(R (R (R Z7605 u37 37) u83 83) u101 101),Z309⟩,⟨Z1360,(R Z4711 u120 120),Z1360,Z1360⟩,⟨Z2183,(R (R Z6000 u37 37) u101 101),Z2183,Z2183⟩,⟨Z3109,Z7016,Z3109,Z3109⟩⟩,⟨⟨Z531,Z4156,Z7754,Z531⟩,⟨(R u32 Z1530 32),Z5061,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R Z6390 u82 82),Z2333,Z2333⟩,⟨Z3341,Z7162,Z3341,Z3341⟩⟩,⟨⟨Z768,Z4326,Z768,Z768⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5267 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2479 112),(R Z6717 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3559,Z7379,Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1104 21),Z4535,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2009,(R Z5706 u127 127),Z2009,Z2009⟩,⟨Z2865,(R (R Z6858 u37 37) u101 101),Z2865,Z2865⟩,⟨Z3773,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3813,(R (R Z7495 u82 82) u83 83),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1141,Z4546,Z1141,Z1141⟩,⟨Z2022,(R Z5728 u120 120),Z2022,Z2022⟩,⟨(R u113 Z2930 113),Z6869,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3994,(R (R (R Z7610 u37 37) u83 83) u101 101),(R Z321 u3 3)⟩,⟨Z1373,(R (R Z4719 u120 120) u127 127),Z1373,Z1373⟩,⟨Z2199,Z6020,Z2199,Z2199⟩,⟨(R (R Z3131 u53 53) u57 57),Z7027,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4166,Z7764,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5066,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6413 u83 83),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3392,(R (R Z7293 u77 77) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z774 u77 77),Z4342,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1712,Z5304,Z1712,Z1712⟩,⟨(R u112 Z2484 112),Z6726,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3569,Z7394,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z159,Z3852,(R Z7529 u82 82),Z159⟩,⟨Z1184,(R (R Z4587 u100 100) u127 127),Z1184,Z1184⟩,⟨(R u48 Z2048 48),(R (R Z5767 u100 100) u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,(R Z6939 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z353,Z4042,(R Z7691 u89 89),Z353⟩,⟨(R u32 Z1418 32),Z4762,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2226,(R Z6115 u82 82),Z2226,Z2226⟩,⟨Z3180,(R (R Z7084 u82 82) u89 89),Z3180,Z3180⟩⟩,⟨⟨Z590,Z4202,Z7796,Z590⟩,⟨(R u32 Z1577 32),Z5143,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),(R Z6516 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,(R Z7315 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4394,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z5480 u127 127),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6770,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3639,(R (R Z7416 u77 77) u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z247,Z3872,(R Z7550 u82 82),Z247⟩,⟨(R u32 Z1218 32),(R Z4634 u120 120),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2125,(R Z5832 u120 120),Z2125,Z2125⟩,⟨Z3029,(R Z6965 u83 83),Z3029,Z3029⟩⟩,⟨⟨Z392,Z4080,(R (R (R Z7709 u37 37) u89 89) u101 101),Z392⟩,⟨(R u96 Z1456 96),(R (R Z4900 u120 120) u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,(R (R Z6264 u37 37) u101 101),Z2242,Z2242⟩,⟨Z3234,(R Z7118 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z638,Z4232,(R (R Z7813 u37 37) u101 101),Z638⟩,⟨(R u32 Z1631 32),(R Z5198 u100 100),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2409 48),Z6560,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3467,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3467,Z3467⟩⟩,⟨⟨Z1005,Z4440,Z1005,Z1005⟩,⟨Z1844,(R Z5558 u127 127),Z1844,Z1844⟩,⟨Z2754,(R Z6800 u82 82),Z2754,Z2754⟩,⟨Z3680,(R Z7448 u77 77),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z288,Z3919,(R (R (R Z7589 u37 37) u83 83) u101 101),Z288⟩,⟨Z1309,Z4682,Z1309,Z1309⟩,⟨Z2168,Z5942,Z2168,Z2168⟩,⟨Z3087,Z7003,Z3087,Z3087⟩⟩,⟨⟨(R u74 Z501 74),Z4130,Z7739,(R u74 Z501 74)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4979,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R Z6344 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,(R (R Z7145 u37 37) u101 101),Z3323,Z3323⟩⟩,⟨⟨Z736,Z4282,Z736,Z736⟩,⟨(R u96 Z1650 96),(R Z5248 u100 100),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),Z6648,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3515,Z7368,Z3515,Z3515⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4502,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1972 u101 101),Z5660,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6832 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3758,(R Z7470 u77 77),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R (R Z7513 u82 82) u89 89),(R u65 Z31 65)⟩,⟨(R Z1145 u85 85),(R Z4556 u100 100),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2026 u101 101),(R Z5743 u120 120),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2946,Z6878,Z2946,Z2946⟩⟩,⟨⟨Z329,(R Z4010 u100 100),(R Z7618 u83 83),Z329⟩,⟨Z1380,(R Z4726 u127 127),Z1380,Z1380⟩,⟨Z2204,(R Z6045 u82 82),Z2204,Z2204⟩,⟨Z3151,Z7035,Z3151,Z3151⟩⟩,⟨⟨Z544,(R Z4174 u120 120),(R (R Z7770 u37 37) u101 101),Z544⟩,⟨(R u96 Z1549 96),Z5070,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6420 u37 37) u83 83) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,(R Z7300 u77 77),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4358,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1730,Z5368,Z1730,Z1730⟩,⟨(R u113 Z2515 113),(R Z6735 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3857,(R Z7533 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4598,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),(R (R (R Z5785 u100 100) u120 120) u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u114 114),(R (R Z6946 u82 82) u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z366,Z4050,(R Z7696 u89 89),Z366⟩,⟨(R u32 Z1425 32),Z4770,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z6129,Z2230,Z2230⟩,⟨Z3189,(R Z7089 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u74 Z595 74),Z4210,(R (R Z7800 u37 37) u101 101),(R u74 Z595 74)⟩,⟨(R u32 Z1581 32),(R Z5147 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),(R Z6525 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3447,(R Z7319 u82 82),Z3447,Z3447⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z4406 u120 120),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5506,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R (R (R Z2675 u100 100) u114 114) u115 115) u120 120),Z6776,(R (R (R (R Z2675 u100 100) u114 114) u115 115) u120 120),(R (R (R (R Z2675 u100 100) u114 114) u115 115) u120 120)⟩,⟨Z3645,(R (R Z7421 u77 77) u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z261,Z3876,(R Z7555 u82 82),Z261⟩,⟨(R u96 Z1232 96),(R Z4646 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2135,Z5850,Z2135,Z2135⟩,⟨(R (R Z3047 u115 115) u127 127),(R (R (R Z6984 u37 37) u89 89) u101 101),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z404,Z4092,(R Z7716 u89 89),Z404⟩,⟨Z1466,Z4910,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z6287,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7123 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z644 u9 9),Z4243,Z7838,(R Z644 u9 9)⟩,⟨(R u32 Z1636 32),Z5213,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),Z6597,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3493,(R Z7351 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z1015,(R Z4454 u120 120),Z1015,Z1015⟩,⟨Z1943,(R Z5580 u127 127),Z1943,Z1943⟩,⟨Z2770,(R (R Z6807 u83 83) u89 89),Z2770,Z2770⟩,⟨Z3701,(R Z7454 u77 77),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z3959 u120 120),(R (R (R Z7597 u37 37) u83 83) u101 101),(R Z295 u66 66)⟩,⟨Z1316,(R Z4692 u127 127),Z1316,Z1316⟩,⟨(R u74 Z2172 74),Z5956,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3094,Z7008,Z3094,Z3094⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4142,(R (R Z7743 u37 37) u101 101),(R u74 (R Z509 u66 66) 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5007,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2307,(R Z6361 u82 82),Z2307,Z2307⟩,⟨Z3327,(R (R Z7149 u37 37) u101 101),Z3327,Z3327⟩⟩,⟨⟨Z742,(R Z4298 u120 120),Z742,Z742⟩,⟨(R u96 Z1654 96),(R Z5258 u100 100),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),Z6680,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3522,(R (R Z7372 u37 37) u101 101),Z3522,Z3522⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z4512 u127 127),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1976,(R (R Z5671 u100 100) u127 127),Z1976,Z1976⟩,⟨(R (R Z2836 u115 115) u120 120),(R (R Z6840 u37 37) u101 101),(R (R Z2836 u115 115) u120 120),(R (R Z2836 u115 115) u120 120)⟩,⟨Z3762,(R Z7480 u77 77),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3829,(R (R Z7517 u82 82) u89 89),(R u1 Z38 1)⟩,⟨(R u21 Z1149 21),(R Z4568 u100 100),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2032 48),(R Z5748 u120 120),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,Z6896,Z2965,Z2965⟩⟩,⟨⟨Z336,Z4018,(R Z7625 u83 83),Z336⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z4732 u127 127),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2212,(R (R Z6072 u37 37) u101 101),Z2212,Z2212⟩,⟨(R Z3155 u127 127),(R (R Z7060 u37 37) u101 101),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z557,(R Z4186 u127 127),(R (R Z7774 u37 37) u101 101),Z557⟩,⟨(R u96 Z1559 96),Z5110,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z6436 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3425,(R Z7305 u77 77),Z3425,Z3425⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4374,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1737 u50 50),(R (R Z5381 u100 100) u127 127),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2519 113),Z6741,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,(R (R Z7406 u77 77) u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3861,(R Z7538 u82 82),Z194⟩,⟨Z1201,(R Z4607 u120 120),Z1201,Z1201⟩,⟨(R Z2105 u9 9),(R Z5801 u127 127),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2999,(R (R (R Z6951 u37 37) u82 82) u101 101),Z2999,Z2999⟩⟩,⟨⟨Z378,Z4058,(R Z7700 u89 89),Z378⟩,⟨(R u32 Z1432 32),Z4775,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2234,Z6153,Z2234,Z2234⟩,⟨Z3201,(R (R Z7096 u83 83) u89 89),Z3201,Z3201⟩⟩,⟨⟨Z620,(R Z4216 u100 100),(R (R Z7804 u37 37) u101 101),Z620⟩,⟨(R u96 Z1601 96),(R Z5183 u120 120),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z6536,Z2401,Z2401⟩,⟨Z3455,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3455,Z3455⟩⟩,⟨⟨Z989,Z4414,Z989,Z989⟩,⟨Z1822,Z5534,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z6783 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3654,(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z267,Z3880,(R (R Z7578 u83 83) u89 89),Z267⟩,⟨(R u96 Z1244 96),Z4663,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,(R Z5864 u120 120),Z2144,Z2144⟩,⟨Z3052,(R (R Z6993 u37 37) u101 101),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z447 65),Z4110,(R Z7726 u89 89),(R u65 Z447 65)⟩,⟨(R u21 Z1477 21),(R Z4920 u127 127),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2259 48),(R (R Z6307 u77 77) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7131,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4250 u127 127),Z7851,(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),Z5226,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),(R (R Z6608 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3500,Z7358,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4470,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1962,(R Z5585 u127 127),Z1962,Z1962⟩,⟨(R (R Z2783 u114 114) u120 120),(R Z6812 u83 83),(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩,⟨Z3707,(R Z7460 u77 77),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z300,Z3976,(R Z7602 u83 83),Z300⟩,⟨(R u74 Z1349 74),Z4702,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2180 74),Z5992,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3104,(R (R Z7013 u37 37) u101 101),Z3104,Z3104⟩⟩,⟨⟨Z518,(R Z4150 u100 100),(R (R Z7747 u37 37) u101 101),Z518⟩,⟨(R u32 Z1521 32),Z5058,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2317 u37 37),(R Z6377 u82 82),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3335,Z7158,Z3335,Z3335⟩⟩,⟨⟨Z748,Z4314,Z748,Z748⟩,⟨(R u96 Z1658 96),(R Z5264 u120 120),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),Z6697,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3553,(R (R Z7376 u37 37) u101 101),Z3553,Z3553⟩⟩,⟨⟨(R u21 Z1100 21),Z4526,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1998 u37 37),Z5700,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2843,Z6850,Z2843,Z2843⟩,⟨Z3767,(R Z7485 u77 77),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3842,(R (R (R Z7523 u37 37) u82 82) u101 101),(R u1 Z45 1)⟩,⟨(R u21 Z1161 21),(R Z4579 u100 100),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2041 48),(R (R Z5757 u100 100) u120 120),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6927,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4026,(R Z7630 u83 83),(R Z347 u67 67)⟩,⟨(R Z1411 u83 83),Z4737,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2219,Z6092,Z2219,Z2219⟩,⟨Z3163,(R Z7076 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R Z564 u67 67),Z4194,Z7782,(R Z564 u67 67)⟩,⟨(R u32 Z1573 32),Z5133,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3432,(R Z7311 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z895,(R Z4382 u100 100),Z895,Z895⟩,⟨Z1765,(R (R Z5414 u120 120) u127 127),Z1765,Z1765⟩,⟨Z2645,(R Z6765 u82 82),Z2645,Z2645⟩,⟨Z3620,(R (R Z7410 u77 77) u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3866,(R (R (R Z7542 u37 37) u82 82) u101 101),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1210 32),(R Z4619 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,(R (R Z5813 u120 120) u127 127),Z2110,Z2110⟩,⟨Z3018,(R Z6957 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z385,Z4068,(R (R (R Z7705 u37 37) u89 89) u101 101),Z385⟩,⟨(R u96 Z1446 96),Z4782,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,(R Z6244 u83 83),Z2238,Z2238⟩,⟨Z3222,(R Z7101 u83 83),Z3222,Z3222⟩⟩,⟨⟨Z628,Z4226,(R (R Z7809 u37 37) u101 101),Z628⟩,⟨(R Z1624 u127 127),(R (R Z5189 u120 120) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2405 48),(R (R Z6540 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,(R Z7329 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z993,Z4426,Z993,Z993⟩,⟨Z1834,(R Z5541 u127 127),Z1834,Z1834⟩,⟨Z2734,(R (R Z6795 u82 82) u89 89),Z2734,Z2734⟩,⟨Z3672,(R (R Z7443 u77 77) u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z281,Z3884,(R (R Z7582 u83 83) u89 89),Z281⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4671 u127 127),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2162 u10 10),(R (R Z5870 u120 120) u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3078,Z6998,Z3078,Z3078⟩⟩,⟨⟨(R u74 Z491 74),Z4122,(R (R Z7733 u37 37) u101 101),(R u74 Z491 74)⟩,⟨(R u21 Z1484 21),Z4924,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2274 112),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z715 74),Z4266,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1646 96),(R Z5237 u100 100),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2458 48),(R (R Z6620 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3506,Z7363,Z3506,Z3506⟩⟩,⟨⟨(R u21 Z1044 21),Z4486,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1968,Z5603,Z1968,Z1968⟩,⟨Z2795,(R Z6817 u83 83),Z2795,Z2795⟩,⟨Z3719,(R (R (R Z7464 u37 37) u77 77) u101 101),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z310,Z3984,(R (R (R Z7606 u37 37) u83 83) u101 101),Z310⟩,⟨Z1362,(R Z4714 u120 120),Z1362,Z1362⟩,⟨Z2189,Z6004,Z2189,Z2189⟩,⟨Z3115,Z7017,Z3115,Z3115⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4158,Z7758,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5062,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2342 u101 101),(R Z6392 u82 82),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3384,Z7163,Z3384,Z3384⟩⟩,⟨⟨Z770,(R Z4330 u100 100),Z770,Z770⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5271 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2480 112),(R Z6718 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3560,Z7381,Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1105 21),Z4536,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2010,(R Z5707 u127 127),Z2010,Z2010⟩,⟨Z2866,(R (R Z6859 u37 37) u101 101),Z2866,Z2866⟩,⟨Z3774,(R (R Z7491 u82 82) u83 83),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33327 ok33327)
