import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39561 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3227913) (lf 14094180434) (lf 548875)) (node (lf 270367) (lf 927827290380328988) (lf 9224470999834437779482) (lf 270367)) (node (lf 12027664488512367419458) (lf 7895918118056491204636) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6376087639) (lf 8855392018564662329398) (lf 6376087639) (lf 6376087639))) (node (node (lf 112710479093899) (lf 3195179) (lf 8781289767206029213708) (lf 112710479093899)) (node (lf 3154436111) (lf 1135014320695902262) (lf 9003083072441500418116) (lf 3154436111)) (node (lf 61028197523471) (lf 9298140883638609985564) (lf 61028197523471) (lf 61028197523471)) (node (lf 136355549880520) (lf 1135020364251758670) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 14161207443) (lf 3539285) (lf 693636807732150292) (lf 14161207443)) (node (lf 3825655861) (lf 6862891436130552741904) (lf 3825655861) (lf 3825655861)) (node (lf 64327403610181) (lf 783718702595293224) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867061) (lf 9529729038) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008792731) (lf 3416479) (lf 945838390623125526) (lf 102815008792731)) (node (lf 8523341879) (lf 9297870665461944008728) (lf 8523341879) (lf 8523341879)) (node (lf 5973401625) (lf 8043708253324154880046) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630651) (lf 1157559254988521498) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 22541666230281) (lf 3490065) (lf 1157552661676752978) (lf 22541666230281)) (node (lf 12081004676) (lf 810734798842003486) (lf 15972810790) (lf 12081004676)) (node (lf 48933166948361) (lf 8043564128240474112028) (lf 48933166948361) (lf 48933166948361)) (node (lf 778333) (lf 8043699252721969889338) (lf 778333) (lf 778333))) (node (node (lf 25840603766799) (lf 3391797) (lf 9395650572) (lf 25840603766799)) (node (lf 7583703087) (lf 109964250038344) (lf 127557442535506) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 6862972508620426952734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980467917) (lf 1135039055949430896) (lf 16980467917) (lf 16980467917))) (node (node (lf 1252030385236410391) (lf 3490145) (lf 115454224154644) (lf 1252030385236410391)) (node (lf 16711622837) (lf 6420241635954756255760) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 6641611587432091074604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117027414004367540) (lf 107756703195156) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 8043618172539877081226) (lf 756683906732064784) (lf 9224263832052555104278) (lf 8043618172539877081226)) (node (lf 499761) (lf 7896017195049270280216) (lf 499761) (lf 499761)) (node (lf 14564270233) (lf 1116988373556199470) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227619388) (lf 134151224066086) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 110512261177481) (lf 3424537) (lf 1157562559160598638) (lf 110512261177481)) (node (lf 11879653513) (lf 878297596123529256) (lf 13288128562) (lf 11879653513)) (node (lf 128106595147913) (lf 8043600157037493141532) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827025) (lf 9298276008120105762874) (lf 1827025) (lf 1827025))) (node (node (lf 96217938911371) (lf 3293509) (lf 9076842996352382992396) (lf 96217938911371)) (node (lf 32439284441139) (lf 1135023667417153620) (lf 9224471042715391262824) (lf 32439284441139)) (node (lf 14027448465) (lf 9297978755151535980574) (lf 14027448465) (lf 14027448465)) (node (lf 62129856700463) (lf 17248092168) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963870386419859607) (lf 3285391) (lf 1071964470836232212) (lf 963870386419859607)) (node (lf 137451705696443) (lf 9298113855443775946768) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426781003799) (lf 7527091331768779194412) (lf 65426781003799) (lf 65426781003799)) (node (lf 136356019716278) (lf 137447141023764) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 846764701413228684) (lf 783709902542848024) (lf 9224480004834669281302) (lf 846764701413228684)) (node (lf 2105533) (lf 8043681219631762702360) (lf 2105533) (lf 2105533)) (node (lf 138003676356819) (lf 7822338320538517733428) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186634747966) (lf 134151224066098) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10403045515) (lf 3440927) (lf 891787497708077064) (lf 10403045515)) (node (lf 1342130966160048138) (lf 954870335063883822) (lf 108864805060676) (lf 1342130966160048138)) (node (lf 51132458639373) (lf 900805695837372444) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925315) (lf 9298276015816687157320) (lf 1925315) (lf 1925315))) (node (node (lf 44531361882121) (lf 3490125) (lf 9224254820455253835790) (lf 44531361882121)) (node (lf 34638307680279) (lf 136347898544195) (lf 34638307680279) (lf 34638307680279)) (node (lf 133605361361107) (lf 8043735266125826129950) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194345) (lf 882782497342234636) (lf 16175194345) (lf 16175194345))) (node (node (lf 7969822190145161576584) (lf 3309943) (lf 1044950569250865172) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 8043483061248158040088) (lf 12685107373) (lf 12685107373)) (node (lf 118211661586583) (lf 8855256906177794457646) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 1157555956185153558) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86441664369572614550798358) (lf 981868287690825752) (lf 7748524308352129875994) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 963853891597418520) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 7527109351664846848054) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 1098986069003108385) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 17248878696) (lf 1597573)) (node (lf 1319071) (lf 981870486714081308) (lf 13153894438) (lf 1319071)) (node (lf 118211393167559) (lf 9297870667660967264284) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054863) (lf 9298140897932261146678) (lf 6376054863) (lf 6376054863))) (node (node (lf 112710479126669) (lf 3326251) (lf 1125976880844013580) (lf 112710479126669)) (node (lf 61026049777679) (lf 954870335869190202) (lf 9224480030123436720196) (lf 61026049777679)) (node (lf 12322920488879407095822) (lf 1134992876461064220) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1117024664621220008) (lf 9298140914424935563348) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 46731190542357) (lf 3211609) (lf 945838390622994452) (lf 46731190542357)) (node (lf 3825639465) (lf 702640715162943504) (lf 3825639465) (lf 3825639465)) (node (lf 64327672045589) (lf 7600959370658021179432) (lf 64327672045589) (lf 64327672045589)) (node (lf 1675405039931916340) (lf 945844441963970574) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 102814874558603) (lf 3539325) (lf 10066739222) (lf 102814874558603)) (node (lf 12819325111) (lf 7379472332187444281368) (lf 12819325111) (lf 12819325111)) (node (lf 8120901705) (lf 927837189206294574) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229403) (lf 17247387686) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 1188972293469110281) (lf 3227925) (lf 1157559258746617938) (lf 1188972293469110281)) (node (lf 161631833489447) (lf 878304192522305566) (lf 1071972167417741350) (lf 161631833489447)) (node (lf 99135754527527676485877828) (lf 7379508363183486566428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 761945) (lf 8855364999165921312826) (lf 761945) (lf 761945))) (node (node (lf 43432789794827) (lf 3522875) (lf 9002893890470824935436) (lf 43432789794827)) (node (lf 7583703081) (lf 1117004865827602499) (lf 137453047332946) (lf 7583703081)) (node (lf 5436465225) (lf 7822203200455068467230) (lf 5436465225) (lf 5436465225)) (node (lf 16980517037) (lf 1319041) (lf 16980517037) (lf 16980517037))) (node (node (lf 87421443301523) (lf 3195235) (lf 108856349179924) (lf 87421443301523)) (node (lf 1531963) (lf 8855220860888101011472) (lf 1531963) (lf 1531963)) (node (lf 1098999269653364932) (lf 6715425585324827770924) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827109511255) (lf 141300532297748) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069845) (lf 963849490866397200) (lf 134150485868566) (lf 51129237069845)) (node (lf 1056825) (lf 7379517368183718068248) (lf 1056825) (lf 1056825)) (node (lf 51133398278171) (lf 7527091336166825705524) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599029) (lf 137447141064737) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 900812294115631236) (lf 3195163) (lf 7231754255613330292744) (lf 900812294115631236)) (node (lf 15637749897) (lf 963862685005930536) (lf 14093533234) (lf 15637749897)) (node (lf 119310502109321) (lf 7527109337371195686940) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810641) (lf 8855365006862502707272) (lf 1810641) (lf 1810641))) (node (node (lf 783713206245908618) (lf 3260743) (lf 9529622542) (lf 783713206245908618)) (node (lf 1482805) (lf 1117010363385823299) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 7822257243650597011486) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090831) (lf 1071945231127920648) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 31337759301653) (lf 3457393) (lf 945864778902454292) (lf 31337759301653)) (node (lf 137451705688218) (lf 5829873772398985314328) (lf 137451705688218) (lf 137451705688218)) (node (lf 103366625961301253300994070) (lf 900814491930394668) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2039929) (lf 141297310810134) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224588) (lf 819738699561877528) (lf 1107970178647638042) (lf 990895282853224588)) (node (lf 1450145) (lf 7822338305145354944536) (lf 1450145) (lf 1450145)) (node (lf 1126021967399051474) (lf 918833288486420532) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105473) (lf 137449758998578) (lf 2105473) (lf 2105473)))) (node (node (node (lf 24740957921293) (lf 3162407) (lf 9076680864566774104072) (lf 24740957921293)) (node (lf 3288702989) (lf 1116988373153112110) (lf 115461874925636) (lf 3288702989)) (node (lf 1495245659191222284) (lf 9298077833243826683932) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 66528037642313) (lf 8043735291414593568844) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072136) (lf 3440975) (lf 115458251046926) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 6346364587667236257808) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361344659) (lf 9150566932148176764958) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175145169) (lf 945844441829752844) (lf 16175145169) (lf 16175145169))) (node (node (lf 50029859676187) (lf 3424633) (lf 1108013059601661972) (lf 50029859676187)) (node (lf 12685058205) (lf 6346391613663047041048) (lf 12685058205) (lf 12685058205)) (node (lf 135804653068439) (lf 7600896323561772761134) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812360920) (lf 1125988427595989014) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 105014032031895) (lf 1135014318682636312) (lf 127553684439066) (lf 105014032031895)) (node (lf 1459212463857246274) (lf 1116976278928293912) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8389369885) (lf 9297996782744185028662) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1126007669787672644) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 106662426919044) (lf 3211535) (lf 16375513121) (lf 106662426919044)) (node (lf 12148121769) (lf 1135014318951071772) (lf 1107993268392067110) (lf 12148121769)) (node (lf 117661570228418) (lf 756690507761254428) (lf 117661570228418) (lf 117661570228418)) (node (lf 6375989279) (lf 1135007170112225334) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552966797) (lf 3359023) (lf 9224047653772882788364) (lf 112711552966797)) (node (lf 130854635831471) (lf 102263037648954) (lf 134153707094086) (lf 130854635831471)) (node (lf 131406606491847) (lf 6641602572536254922782) (lf 131406606491847) (lf 131406606491847)) (node (lf 909419) (lf 1135023662786642004) (lf 909419) (lf 909419))) (node (node (lf 1243039678521868309) (lf 3473755) (lf 84665750994964) (lf 1243039678521868309)) (node (lf 8120639529) (lf 6862900443329807499280) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726248130400632852) (lf 9150512894450206359592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 1071945231530573838) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120409073901723) (lf 3441023) (lf 107762206408726) (lf 120409073901723)) (node (lf 12819292319) (lf 8043555118842196099096) (lf 12819292319) (lf 12819292319)) (node (lf 14564384981) (lf 8855419035764380090414) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048913114) (lf 1318950) (lf 1135045111048913114) (lf 1135045111048913114)))) (node (node (node (lf 84122371432581) (lf 3162391) (lf 1071984262045827105) (lf 84122371432581)) (node (lf 57727649128487) (lf 963857187447791646) (lf 1108019656671526950) (lf 57727649128487)) (node (lf 114912455614661) (lf 8043591149838238384156) (lf 114912455614661) (lf 114912455614661)) (node (lf 729169) (lf 9298113878533520130106) (lf 729169) (lf 729169))) (node (node (lf 9961593105863934074890) (lf 3440961) (lf 7748524300655548481548) (lf 9961593105863934074890)) (node (lf 11879702673) (lf 963883583041880142) (lf 134156391448686) (lf 11879702673)) (node (lf 7583965261) (lf 7822230222052832739358) (lf 7583965261) (lf 7583965261)) (node (lf 138554573144236) (lf 725156514947497992) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 118208171548823) (lf 3342691) (lf 130849266090004) (lf 118208171548823)) (node (lf 3959840795) (lf 819734305474789392) (lf 3959840795) (lf 3959840795)) (node (lf 65426915254355) (lf 7600869300864496861228) (lf 65426915254355) (lf 65426915254355)) (node (lf 1684415537923153974) (lf 115454224113684) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 51129237020685) (lf 1080943082922860560) (lf 9076743922658138800150) (lf 51129237020685)) (node (lf 1564861) (lf 9297978751853001097240) (lf 1564861) (lf 1564861)) (node (lf 67626072694811) (lf 7822257255745224917044) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980549853) (lf 409633) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1006739467) (lf 3375389) (lf 882780298318872584) (lf 1006739467)) (node (lf 7181033517) (lf 1135014319756378152) (lf 16509747250) (lf 7181033517)) (node (lf 8560262142083443769540) (lf 8855274910680699322396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105561) (lf 9150539933640156676168) (lf 2105561) (lf 2105561))) (node (node (lf 927837191354310794) (lf 3424585) (lf 7305604285601620901902) (lf 927837191354310794)) (node (lf 11363464596172608782356) (lf 1117012562409111619) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 50033618231379) (lf 9150422816960100646942) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080995317913600174) (lf 1157560353292206088) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 84628054144109948558278664) (lf 3178869) (lf 1107994367903711252) (lf 84628054144109948558278664)) (node (lf 4094124061) (lf 6641530511643681980440) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415315) (lf 954857687458938924) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 882787998994300950) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 52228882915351) (lf 900827138058944536) (lf 1071941381091901466) (lf 52228882915351)) (node (lf 1597507) (lf 918817895323631640) (lf 1597507) (lf 1597507)) (node (lf 1126020867820241050) (lf 8043744285419708792884) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056881) (lf 13153894433) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9887652997286160605194) (lf 3309863) (lf 130851011411976) (lf 9887652997286160605194)) (node (lf 1450157) (lf 963877534721294388) (lf 135253084520516) (lf 1450157)) (node (lf 14027432077) (lf 7896161312436369653788) (lf 14027432077) (lf 14027432077)) (node (lf 1621361844068098120) (lf 963882478899740748) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 114908697059465) (lf 3195219) (lf 135249460641806) (lf 114908697059465)) (node (lf 135802505322647) (lf 7822104113566684741648) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206032956583854226) (lf 1134993975972691998) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 1098966829160628236) (lf 16846332147) (lf 16846332147))) (node (node (lf 50029859659787) (lf 3539321) (lf 693636809342795798) (lf 50029859659787)) (node (lf 16980091037) (lf 7379409281792660979736) (lf 16980091037) (lf 16980091037)) (node (lf 9076798002144061571222) (lf 837765196658720814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 891797393312587802) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 105014031999119) (lf 878288799225069596) (lf 137449289236506) (lf 105014031999119)) (node (lf 117111747289221) (lf 6420178592157042720796) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853149) (lf 900819989488533558) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 13288611910) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1155205) (lf 3375377) (lf 17248993398) (lf 1155205)) (node (lf 98967590600836) (lf 774706001822973982) (lf 1107994367903711270) (lf 98967590600836)) (node (lf 57729259987013) (lf 8043555121041219354652) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070879) (lf 9298059835337991585850) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046286980976582794) (lf 3227955) (lf 882782497342275596) (lf 7527046286980976582794)) (node (lf 130854635823246) (lf 1080973874818842696) (lf 8781695123058330501190) (lf 130854635823246)) (node (lf 1071978771065200838) (lf 7600833264370896437278) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16846282987) (lf 1135024762298269782) (lf 16846282987) (lf 16846282987))) (node (node (lf 30238650343447) (lf 3375457) (lf 1044919782924828692) (lf 30238650343447)) (node (lf 12416639129) (lf 7895918111459421437968) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 981877086199955496) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641074869) (lf 88520752545812) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8043492070650799079562) (lf 684626312694005776) (lf 9076680872263355498518) (lf 8043492070650799079562)) (node (lf 516145) (lf 6862999526919656341528) (lf 516145) (lf 516145)) (node (lf 14564368585) (lf 9150666020136072118318) (lf 14564368585) (lf 14564368585)) (node (lf 9298289549712696230074) (lf 141301337702438) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 110511187370117) (lf 3293463) (lf 1126027458849489000) (lf 110511187370117)) (node (lf 10920724719606218145800) (lf 1135014319085289502) (lf 945863679390810162) (lf 10920724719606218145800)) (node (lf 128107132035271) (lf 7379517370382741323804) (lf 128107132035271) (lf 128107132035271)) (node (lf 663585) (lf 9150566947541339553850) (lf 663585) (lf 663585))) (node (node (lf 113809185431691) (lf 3547567) (lf 134149814779916) (lf 113809185431691)) (node (lf 16174686381) (lf 963886881576763476) (lf 137455329034356) (lf 16174686381)) (node (lf 7583965201) (lf 7379517371482252951582) (lf 7583965201) (lf 7583965201)) (node (lf 1957999) (lf 725162012505718792) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 3309929) (lf 891820483057057812) (lf 118209782210711)) (node (lf 94905178124558541550665754) (lf 8043681215233716191248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65427317907539) (lf 8855247897879028072492) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775538359) (lf 141303216979988) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85837127663781805736230924) (lf 878287699444989976) (lf 9003083047152732979222) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 8043618169236979400728) (lf 2105535) (lf 2105535)) (node (lf 12765696389844770185242) (lf 7896107282434980642868) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69827243729007) (lf 141301337702450) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 122891) (lf 3490077) (lf 82472499068936) (lf 122891)) (node (lf 7181033483) (lf 954870334929666092) (lf 1108013059601662002) (lf 7181033483)) (node (lf 8560262142083443769480) (lf 7822320292945868685340) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9445732885817342951584) (lf 963880279876485192) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 44531361898509) (lf 3375437) (lf 9529868302) (lf 44531361898509)) (node (lf 16443220149) (lf 1117024657037197379) (lf 16443220149) (lf 16443220149)) (node (lf 1522266157846519874) (lf 7600977379558972555294) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 13577380161132323209296) (lf 141296639574028) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 101715094462601) (lf 3162487) (lf 15972810772) (lf 101715094462601)) (node (lf 4094009373) (lf 7526974227183351070744) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631495) (lf 7379517380278345973806) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 10805755926) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 34636696838159) (lf 954846689523949592) (lf 8781532969282489057306) (lf 34636696838159)) (node (lf 1614019) (lf 9298113859841822457880) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 1080962875072053300) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 945863679390810145) (lf 3162371) (lf 3162371)))) (node (node (node (lf 86321394720907) (lf 3457321) (lf 8781596009781667708936) (lf 86321394720907)) (node (lf 1433647) (lf 900827140072210486) (lf 9076743947946906239044) (lf 1433647)) (node (lf 14832738445) (lf 9298122869240100470812) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803273) (lf 1135019264740130892) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850316) (lf 3342675) (lf 9003083042754686468110) (lf 7674638256168252850316)) (node (lf 135252279746710) (lf 9297843639466133225488) (lf 135252279746710) (lf 135252279746710)) (node (lf 51132995625029) (lf 8043564134837543878696) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 141296773791758) (lf 16846315731) (lf 16846315731))) (node (node (lf 10404369013426366930954) (lf 3309947) (lf 9076491721079005593622) (lf 10404369013426366930954)) (node (lf 4228341791) (lf 7895918115857467949080) (lf 4228341791) (lf 4228341791)) (node (lf 1777753) (lf 9298059828740921819182) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 17248239642) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191210140627843104918) (lf 837755297094647836) (lf 9224317877447106904090) (lf 8191210140627843104918)) (node (lf 954873085387358340) (lf 7379409283991684235292) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16980353229) (lf 9298077847537477845046) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 1071965570347876385) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 17314627594) (lf 3293449) (lf 14093918290) (lf 17314627594)) (node (lf 270365) (lf 954870333855924252) (lf 9224480007033692536858) (lf 270365)) (node (lf 1468216364308684866) (lf 8043492070646436053020) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 6376087631) (lf 9298113876334496874550) (lf 6376087631) (lf 6376087631))) (node (node (lf 86321394720901) (lf 3244331) (lf 9224011624975863758860) (lf 86321394720901)) (node (lf 7449468967) (lf 100064014393398) (lf 9076870048736472842308) (lf 7449468967)) (node (lf 61029271330831) (lf 981870489130188828) (lf 61029271330831) (lf 61029271330831)) (node (lf 136355549880488) (lf 8043744303011894837332) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 14161240211) (lf 3359063) (lf 882787994900283412) (lf 14161240211)) (node (lf 3825655849) (lf 7600761199080276983824) (lf 3825655849) (lf 3825655849)) (node (lf 48933972254741) (lf 819747499614322728) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305913909) (lf 10805690382) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194837147) (lf 3441021) (lf 1071939182068547606) (lf 120407194837147)) (node (lf 4228243487) (lf 711652312464211992) (lf 4228243487) (lf 4228243487)) (node (lf 5973385289) (lf 8855364992568851546158) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 1157560354500165658) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 40133852274697) (lf 3522833) (lf 1071972170840522834) (lf 40133852274697)) (node (lf 30239724216359) (lf 878300893987373086) (lf 16375513126) (lf 30239724216359)) (node (lf 57729259970569) (lf 783712105525526556) (lf 57729259970569) (lf 57729259970569)) (node (lf 778329) (lf 9298077849736501100602) (lf 778329) (lf 778329))) (node (node (lf 43432789811215) (lf 3424565) (lf 7305793435686459179020) (lf 43432789811215)) (node (lf 3288702993) (lf 954875284275494988) (lf 130855977467986) (lf 3288702993)) (node (lf 1071978770998018190) (lf 7379481342685233922078) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980467885) (lf 1135043453995942008) (lf 16980467885) (lf 16980467885))) (node (node (lf 1252047977422454807) (lf 3514795) (lf 134148203528212) (lf 1252047977422454807)) (node (lf 12416524441) (lf 6641602564839673528336) (lf 12416524441) (lf 12416524441)) (node (lf 990910679573217476) (lf 7527055302971760164908) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1135041812513849524) (lf 107760797122580) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1286173) (lf 878294295977984016) (lf 115458787917846) (lf 1286173)) (node (lf 499745) (lf 8043591147639215128600) (lf 499745) (lf 499745)) (node (lf 16711884953) (lf 1135002772065714222) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 141303619682342) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110512261243017) (lf 3473689) (lf 1157562559563251828) (lf 110512261243017)) (node (lf 15637815465) (lf 918826688061136936) (lf 945864778902454322) (lf 15637815465)) (node (lf 128107132035269) (lf 9297978754052024352796) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105567) (lf 1116994970625966138) (lf 2105567) (lf 2105567))) (node (node (lf 113810124955787) (lf 3342661) (lf 9224416948942327840780) (lf 113810124955787)) (node (lf 168228903354419) (lf 116556688949315) (lf 9224480049914646020200) (lf 168228903354419)) (node (lf 14027432137) (lf 7379535385880762466334) (lf 14027432137) (lf 14027432137)) (node (lf 69826438324303) (lf 945844441561317384) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 963870386419851410) (lf 3375473) (lf 1107993268392067092) (lf 963870386419851410)) (node (lf 1126004373065261210) (lf 1080943083862753296) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65427317907479) (lf 7822239236948668891180) (lf 65427317907479) (lf 65427317907479)) (node (lf 1117028513516011702) (lf 137449758998548) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 990879889489084556) (lf 878297595049787416) (lf 84665751093274) (lf 990879889489084556)) (node (lf 1515697) (lf 9298059816646293913624) (lf 1515697) (lf 1515697)) (node (lf 122610245066907) (lf 7896125296833490157620) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457138711704186634616894) (lf 141303619682354) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 84671925944459) (lf 3473695) (lf 9127215112) (lf 84671925944459)) (node (lf 1342130966965354506) (lf 963865983540813870) (lf 9002902928456405270596) (lf 1342130966965354506)) (node (lf 1495245659191222340) (lf 7822338307344378200092) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1990851) (lf 1117002667207360584) (lf 1990851) (lf 1990851))) (node (node (lf 82208726765350394861289480) (lf 3539277) (lf 108861181181966) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 138551552360572) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410819158163) (lf 9298113863140357341214) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194321) (lf 882782501436162060) (lf 16175194321) (lf 16175194321))) (node (node (lf 972878685320454280) (lf 3342711) (lf 1108000964973576212) (lf 972878685320454280)) (node (lf 12685107357) (lf 8855139800492854706200) (lf 12685107357) (lf 12685107357)) (node (lf 135804116164759) (lf 9150404811357684154414) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 1157559254720086038) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664369572614550798350) (lf 981891931351760920) (lf 8781541976481743814682) (lf 86441664369572614550798350)) (node (lf 11953868503918762827842) (lf 9298140881439586730008) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6241820701) (lf 7822257256844736544822) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 1157559257807093828) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 15972810785) (lf 1204363)) (node (lf 1319069) (lf 981891931620196380) (lf 945863679390810150) (lf 1319069)) (node (lf 963883583378350274) (lf 711654511487467548) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604055) (lf 981884782781349942) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552868493) (lf 3391789) (lf 82472767504396) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 963872580610580538) (lf 115462009143366) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 6862945487022662680606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621220008) (lf 981901275455766612) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 46732801155093) (lf 3359067) (lf 1098960780235292692) (lf 46732801155093)) (node (lf 3825639449) (lf 6346391609265000529936) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 900812292907139112) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407238955171892) (lf 1044913185855119374) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120407060603019) (lf 3359103) (lf 1044917583901769750) (lf 120407060603019)) (node (lf 12819325103) (lf 7527046284777389129752) (lf 12819325103) (lf 12819325103)) (node (lf 5973286937) (lf 954858786970566702) (lf 5973286937) (lf 5973286937)) (node (lf 139105067163867) (lf 141300398063654) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 1188989885655154697) (lf 3277077) (lf 1157560358258262098) (lf 1188989885655154697)) (node (lf 161631833538599) (lf 900827138461597726) (lf 1098993765584617510) (lf 161631833538599)) (node (lf 99135164195684672269221896) (lf 7527082315773431414812) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 761937) (lf 927843786276061242) (lf 761937) (lf 761937))) (node (node (lf 43433863667727) (lf 3350935) (lf 9076680866765797359628) (lf 43433863667727)) (node (lf 7583703057) (lf 1135019269370642508) (lf 130857453863016) (lf 7583703057)) (node (lf 7583965263) (lf 8855220868584682405918) (lf 7583965263) (lf 7583965263)) (node (lf 16174915757) (lf 141302814277665) (lf 16174915757) (lf 16174915757))) (node (node (lf 100615582834835) (lf 3228003) (lf 409620) (lf 100615582834835)) (node (lf 4094124059) (lf 783705508455759888) (lf 4094124059) (lf 4094124059)) (node (lf 1098999269854716100) (lf 6862999537914772619308) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827109511223) (lf 270356) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537051025421) (lf 963877532305375248) (lf 135249997512726) (lf 33537051025421)) (node (lf 401441) (lf 7527091320773662916632) (lf 401441) (lf 401441)) (node (lf 67626206978075) (lf 7822239241346715402292) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067245789) (lf 141304022384678) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 900812294652502148) (lf 3244315) (lf 76974940848136) (lf 900812294652502148)) (node (lf 128105521160329) (lf 981877083783847976) (lf 15570108466) (lf 128105521160329)) (node (lf 128106595131529) (lf 7600896313666168111132) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105565) (lf 9150512912042392404040) (lf 2105565) (lf 2105565))) (node (node (lf 927828394321764490) (lf 3293511) (lf 945833992576466958) (lf 927828394321764490)) (node (lf 31339638579221) (lf 1135024766928781398) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 7896044219945569435678) (lf 14027399313) (lf 14027399313)) (node (lf 132507191861423) (lf 1098966828892192776) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 48929945346069) (lf 3482023) (lf 1044943972181000212) (lf 48929945346069)) (node (lf 1548349) (lf 6198808653873847435288) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 8855364991469339918380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393833) (lf 88520752775190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 837753098071392280) (lf 1125984577425555482) (lf 1302559)) (node (lf 2105521) (lf 7896125281440327368728) (lf 2105521) (lf 2105521)) (node (lf 999920078253867162) (lf 7896161325630509187124) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1056895) (lf 141304022384690) (lf 1056895) (lf 1056895)))) (node (node (node (lf 42333143965709) (lf 3211559) (lf 108860778528776) (lf 42333143965709)) (node (lf 4094009357) (lf 1135014320159031342) (lf 127556503011396) (lf 4094009357)) (node (lf 12249052440094493409292) (lf 918820094346887196) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66528037642281) (lf 9298113888429124780108) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849055752) (lf 3457359) (lf 127552879132686) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855638) (lf 6420151563962208682000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206034056162730178) (lf 9298140884738121613342) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175145137) (lf 1157540562351046668) (lf 16175145137) (lf 16175145137))) (node (node (lf 50029725442059) (lf 3449251) (lf 1126027458379579412) (lf 50029725442059)) (node (lf 16980091061) (lf 6420178589958019465240) (lf 16980091061) (lf 16980091061)) (node (lf 135804116066455) (lf 7822257252446690033710) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 1157562553255018518) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606218076311) (lf 83571339976728) (lf 130852219371546) (lf 122606218076311)) (node (lf 117111747322053) (lf 1134990677437808664) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 837769594705231926) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 1157562556342026308) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9463472261) (lf 3244303) (lf 16375881844) (lf 9463472261)) (node (lf 11611218053) (lf 85770363232284) (lf 13288128550) (lf 11611218053)) (node (lf 1646665) (lf 6641602571436743295004) (lf 1646665) (lf 1646665)) (node (lf 8523603999) (lf 7822320309438543102010) (lf 8523603999) (lf 8523603999))) (node (node (lf 6346382602072256233604) (lf 3522863) (lf 84671790792716) (lf 6346382602072256233604)) (node (lf 130853696299150) (lf 954873085252239432) (lf 135253218738246) (lf 130853696299150)) (node (lf 122609439662223) (lf 6862963501421172195358) (lf 122609439662223) (lf 122609439662223)) (node (lf 1007723) (lf 9298140915524447191126) (lf 1007723) (lf 1007723))) (node (node (lf 1243039680132481045) (lf 3490139) (lf 891797393312530452) (lf 1243039680132481045)) (node (lf 8120639513) (lf 7379409277394614468624) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400518164) (lf 927833890671411240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706483601589) (lf 1157555955648282638) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 120409073868947) (lf 3473791) (lf 7748515298953851863062) (lf 120409073868947)) (node (lf 12819226783) (lf 774702707247513624) (lf 12819226783) (lf 12819226783)) (node (lf 14564384969) (lf 9150566940944269787182) (lf 14564384969) (lf 14564384969)) (node (lf 1135045111048913082) (lf 1056806) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 92918464454789) (lf 3211543) (lf 1157559260223012968) (lf 92918464454789)) (node (lf 31338833174537) (lf 963877533244899358) (lf 1126035154961088550) (lf 31338833174537)) (node (lf 119310502125765) (lf 9297969746852769595420) (lf 119310502125765) (lf 119310502125765)) (node (lf 1056857) (lf 954865384040333370) (lf 1056857) (lf 1056857))) (node (node (lf 9961593105864873598986) (lf 3473729) (lf 115458116829196) (lf 9961593105864873598986)) (node (lf 16174686383) (lf 981897981551394894) (lf 135255903092846) (lf 16174686383)) (node (lf 5436448785) (lf 7896017198347805163550) (lf 5436448785) (lf 5436448785)) (node (lf 131957100478636) (lf 1157502079175065608) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 118209782161559) (lf 3178857) (lf 134148203626516) (lf 118209782161559)) (node (lf 8254873651) (lf 7896044212248988041232) (lf 8254873651) (lf 8254873651)) (node (lf 48934106587159) (lf 7822230229749414133804) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684412239320891446) (lf 115459526115348) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 51131384569877) (lf 1116971880478695440) (lf 9224317875248083648534) (lf 51131384569877)) (node (lf 1564857) (lf 819738703521300504) (lf 1564857) (lf 1564857)) (node (lf 12765696389844770185298) (lf 7896044232040197341236) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 16980549821) (lf 1318962) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1812045835) (lf 3391773) (lf 9126969352) (lf 1812045835)) (node (lf 7181131821) (lf 878297596391964716) (lf 16778215474) (lf 7181131821)) (node (lf 7969930299079227113608) (lf 9150422815860589019164) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777825) (lf 9298113886230101524552) (lf 1777825) (lf 1777825))) (node (node (lf 1187857) (lf 3457353) (lf 84671925010446) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 1135026965952036954) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12470404365078758056002) (lf 9297996769550045495326) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 131957436039342) (lf 1125988426656464904) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 84628054252200188107210772) (lf 3277173) (lf 1126008766681628692) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 6715317487938654404632) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 963864886713696300) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 891795194289332246) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 34636696870927) (lf 918817891968114712) (lf 7305793443383040573466) (lf 34636696870927)) (node (lf 565315) (lf 7896134288639582126104) (lf 565315) (lf 565315)) (node (lf 1126021967331868826) (lf 9298122882434240004148) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105597) (lf 13154656324) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9887797112474236461066) (lf 3326247) (lf 134149546344456) (lf 9887797112474236461066)) (node (lf 12684992653) (lf 981891933230809140) (lf 137452107808836) (lf 12684992653)) (node (lf 14832738501) (lf 8043735265026314502172) (lf 14832738501) (lf 14832738501)) (node (lf 1621361844068098088) (lf 9298140910026889052236) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 97316510998665) (lf 3227987) (lf 137448483930126) (lf 97316510998665)) (node (lf 104465954168982) (lf 7895891089861657165840) (lf 104465954168982) (lf 104465954168982)) (node (lf 8929206034056095482002) (lf 6641602578033813061672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 1157559254048997388) (lf 16443662547) (lf 16443662547))) (node (node (lf 50031738740763) (lf 3187075) (lf 84672461881366) (lf 50031738740763)) (node (lf 1564735) (lf 7526983234382605828120) (lf 1564735) (lf 1564735)) (node (lf 9076770979996205891734) (lf 7600959373956556062766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056315) (lf 10335035418) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 783712101566103580) (lf 8560235090792355086362) (lf 122606218043535)) (node (lf 954875284611965122) (lf 6641539521041959993372) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832804045) (lf 7600977392753112088630) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 17248600134) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 13221601413) (lf 3408145) (lf 16778535034) (lf 13221601413)) (node (lf 12081004712) (lf 878296495940796446) (lf 1126008766681628710) (lf 12081004712)) (node (lf 40136939708425) (lf 9297933718055750565916) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038159) (lf 900822188511789114) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980775231620) (lf 3277107) (lf 9395552268) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 1117002666804314179) (lf 9224444002425929318470) (lf 3288719405)) (node (lf 999913480378695822) (lf 7822194193255813709854) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16980517099) (lf 1080983765792981082) (lf 16980517099) (lf 16980517099))) (node (node (lf 47830836387863) (lf 3408225) (lf 107756703236116) (lf 47830836387863)) (node (lf 16711622839) (lf 8043492064049366286352) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319301) (lf 1080956278002286632) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 141297310679060) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8043618172539944263826) (lf 878285499884830736) (lf 9224254824853300346902) (lf 8043618172539944263826)) (node (lf 516129) (lf 7379508360984463310872) (lf 516129) (lf 516129)) (node (lf 16711885013) (lf 9298239972726016966702) (lf 16711885013) (lf 16711885013)) (node (lf 1130536563082215610) (lf 127554154201126) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 110512261111941) (lf 3326231) (lf 1157562558757945448) (lf 110512261111941)) (node (lf 10920940896786848227366) (lf 86869874860062) (lf 1071964470836232242) (lf 10920940896786848227366)) (node (lf 114912455614601) (lf 7527091322972686172188) (lf 114912455614601) (lf 114912455614601)) (node (lf 106390194915959185433296928) (lf 9298140900131284402234) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 96217938927759) (lf 3178821) (lf 135249326424076) (lf 96217938927759)) (node (lf 11879653521) (lf 981901280086278228) (lf 137455463252086) (lf 11879653521)) (node (lf 14027448525) (lf 7527091324072197799966) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574827) (lf 1157532865501102088) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 819742003801809042) (lf 3342697) (lf 13153894420) (lf 819742003801809042)) (node (lf 138001394393243) (lf 900799098767605776) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232641470487) (lf 9150395803058917769260) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775308983) (lf 134148203487252) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386186381) (lf 711652308504789016) (lf 9076870023447705403414) (lf 103914386186381)) (node (lf 1548473) (lf 7527172385566955733016) (lf 1548473) (lf 1548473)) (node (lf 138003542139091) (lf 8043681235024925491252) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243728991) (lf 127554154201138) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 221195) (lf 3522845) (lf 8781325793804024987656) (lf 221195)) (node (lf 7181131787) (lf 819750794189783086) (lf 1126030756914511922) (lf 7181131787)) (node (lf 8560262142083443753096) (lf 7896107269240841109532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 876611) (lf 9298140907827865796680) (lf 876611) (lf 876611))) (node (node (lf 26939175854089) (lf 3391821) (lf 107761669537806) (lf 26939175854089)) (node (lf 134153036562613) (lf 131949851967555) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953392339) (lf 8043699237328807100446) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323012656) (lf 1157507577001721868) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 828750302635278472) (lf 3211639) (lf 16375513108) (lf 828750302635278472)) (node (lf 8389107757) (lf 7600761203478323494936) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068499) (lf 7600878309163263246382) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 945844442500841494) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882882575) (lf 954870333587488792) (lf 9076680874462378754074) (lf 52228882882575)) (node (lf 1630403) (lf 954846692342661144) (lf 1630403) (lf 1630403)) (node (lf 8389369947) (lf 1116991672091082804) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 945863684692525124) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95117487743115) (lf 3506473) (lf 9076743914961557405704) (lf 95117487743115)) (node (lf 3288719399) (lf 954870335600754742) (lf 9224317900536851087428) (lf 3288719399)) (node (lf 990906280989720716) (lf 963856090620674076) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905372803241) (lf 981897976920883278) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252850312) (lf 3375445) (lf 9224443971639603740686) (lf 7674638256168252850312)) (node (lf 1107989974287310998) (lf 684626316653428752) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158341) (lf 8855220874082240544808) (lf 64327135158341) (lf 64327135158341)) (node (lf 1126035163149394130) (lf 1157507577135939598) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10404369013426501148682) (lf 3342715) (lf 82466727837718) (lf 10404369013426501148682)) (node (lf 8523341883) (lf 8043492068447412797464) (lf 8523341883) (lf 8523341883)) (node (lf 5973401685) (lf 900815591442022446) (lf 5973401685) (lf 5973401685)) (node (lf 68727732002907) (lf 945844442769276954) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8191210140627843104910) (lf 878304192388087836) (lf 9076843004048964386842) (lf 8191210140627843104910)) (node (lf 954875284410613892) (lf 7526983236581629083676) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832738461) (lf 918834387998048310) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 1071965571623272518) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1138821) (lf 3326217) (lf 17248698450) (lf 1138821)) (node (lf 270361) (lf 963856087936163868) (lf 107756703334438) (lf 270361)) (node (lf 1468220762355195970) (lf 8855148809891132719132) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8523604059) (lf 954863185017077814) (lf 8523604059) (lf 8523604059))) (node (node (lf 112709673787525) (lf 3260715) (lf 882782497342128140) (lf 112709673787525)) (node (lf 4228243471) (lf 107214598553654) (lf 9224444001326417690692) (lf 4228243471)) (node (lf 12322920488879407095878) (lf 1080949680932519964) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 131957033337000) (lf 9298122900026426048596) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 115459056910483) (lf 3424599) (lf 891795194289242132) (lf 115459056910483)) (node (lf 3825655833) (lf 7822122127965194256400) (lf 3825655833) (lf 3825655833)) (node (lf 64327672045637) (lf 8043618178033072422952) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 9530515470) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102814874558611) (lf 3473789) (lf 1098960780235423766) (lf 102814874558611)) (node (lf 8523341871) (lf 756688308737998872) (lf 8523341871) (lf 8523341871)) (node (lf 8120901717) (lf 9150512897748741242926) (lf 8120901717) (lf 8120901717)) (node (lf 13946306041455445884986) (lf 1157562553523453978) (lf 13946306041455445884986) (lf 13946306041455445884986)))) (node (node (node (lf 40134926016521) (lf 3178773) (lf 1098993765584617505) (lf 40134926016521)) (node (lf 1324087980348211239) (lf 819741998096760862) (lf 16509747238) (lf 1324087980348211239)) (node (lf 57729796874249) (lf 6715425576528734748700) (lf 57729796874249) (lf 57729796874249)) (node (lf 778321) (lf 918836587021303866) (lf 778321) (lf 778321))) (node (node (lf 43433863553039) (lf 3359031) (lf 107761535320076) (lf 43433863553039)) (node (lf 7583703085) (lf 963882483530252364) (lf 134154512400466) (lf 7583703085)) (node (lf 1712209) (lf 7527055295275178770462) (lf 1712209) (lf 1712209)) (node (lf 15772262573) (lf 88519813898248) (lf 15772262573) (lf 15772262573))) (node (node (lf 1252047979033067543) (lf 3539297) (lf 135247849373716) (lf 1252047979033067543)) (node (lf 16711622825) (lf 7600833256674315042832) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269854716114) (lf 7600842279266732589100) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982617780) (lf 141300398063636) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 15944730714125) (lf 900827137522073616) (lf 127553416003606) (lf 15944730714125)) (node (lf 466993) (lf 9297969744653746339864) (lf 466993) (lf 466993)) (node (lf 1794139) (lf 6863008549512073887796) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227422780) (lf 135250735710246) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 756688309946753156) (lf 3490073) (lf 1126035157578367094) (lf 756688309946753156)) (node (lf 12416524425) (lf 927833887450095656) (lf 1071965570347876402) (lf 12416524425)) (node (lf 114912455598217) (lf 819740902544556060) (lf 114912455598217) (lf 114912455598217)) (node (lf 1826977) (lf 1135009369135480890) (lf 1826977) (lf 1826977))) (node (node (lf 113811198697611) (lf 3162439) (lf 9224443970540092112908) (lf 113811198697611)) (node (lf 168229171789875) (lf 116561319805012) (lf 9224471046013926146158) (lf 168229171789875)) (node (lf 16174948557) (lf 7527109338470707314718) (lf 16174948557) (lf 16174948557)) (node (lf 69826438094895) (lf 1157540562082611208) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 3408241) (lf 1126007667169984532) (lf 1253401)) (node (lf 1126004373065261210) (lf 1116971880881782800) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426780905495) (lf 819749698637578284) (lf 65426780905495) (lf 65426780905495)) (node (lf 136356019486902) (lf 141304022384660) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 990895282853224602) (lf 810731500307120152) (lf 882790193923670042) (lf 990895282853224602)) (node (lf 1515681) (lf 900803496814116888) (lf 1515681) (lf 1515681)) (node (lf 138003676356763) (lf 8043699249423435006004) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186097745982) (lf 135250735710258) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1155085) (lf 3490079) (lf 1107960283043086344) (lf 1155085)) (node (lf 1342130966965370890) (lf 963877534318641198) (lf 9076689904751377694788) (lf 1342130966965370890)) (node (lf 12249052440094493409292) (lf 7896125283639350624284) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16242262210) (lf 1135017065716875336) (lf 16242262210) (lf 16242262210))) (node (node (lf 82209907356971112272592904) (lf 3359055) (lf 8781541969884674048014) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 5756068777307456864272) (lf 65424633258023) (lf 65424633258023)) (node (lf 133604958691475) (lf 8043744273325080887326) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194289) (lf 10805673996) (lf 16175194289) (lf 16175194289))) (node (node (lf 1269787) (lf 3375481) (lf 1126015363751493652) (lf 1269787)) (node (lf 16980091067) (lf 9297861658262689251352) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068487) (lf 9297978763947629002798) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238745) (lf 1157560354231730198) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86441664369572614550765582) (lf 1116976278525206552) (lf 9224263834251578359834) (lf 86441664369572614550765582)) (node (lf 1459208065542299714) (lf 981868290106933272) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8389369933) (lf 8043618185729653817398) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 1157560357318737988) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597579) (lf 3293453) (lf 15973228654) (lf 1597579)) (node (lf 1319065) (lf 1080949679992627228) (lf 1044942872669356070) (lf 1319065)) (node (lf 113263121064130) (lf 6862945485923151052828) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376054815) (lf 1080963974583681078) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049477) (lf 3457325) (lf 8781325796003048243212) (lf 95118293049477)) (node (lf 131404458745999) (lf 981891933633462330) (lf 127556637229126) (lf 131404458745999)) (node (lf 131405666967751) (lf 8043537107742221467678) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925227) (lf 1080980467258097748) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3391835) (lf 1107967979624251412) (lf 46732801187861)) (node (lf 8120639541) (lf 6420178585559972954128) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632900) (lf 918826691416653864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028083) (lf 1157552657113350158) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 102815008776331) (lf 3383707) (lf 1071939182068645910) (lf 102815008776331)) (node (lf 12819325087) (lf 7822194189957278826520) (lf 12819325087) (lf 12819325087)) (node (lf 8120901657) (lf 9150548926545760272430) (lf 8120901657) (lf 8120901657)) (node (lf 138005018534075) (lf 108856349081633) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 1188989886728896521) (lf 3293461) (lf 1126015363751493665) (lf 1188989886728896521)) (node (lf 1384489) (lf 918841536971112478) (lf 1108000964973576230) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 7822230220953321111580) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1056861) (lf 7896161328929044070458) (lf 1056861) (lf 1056861))) (node (node (lf 9961448981879765196810) (lf 3375425) (lf 9224254819355742208012) (lf 9961448981879765196810)) (node (lf 11879702701) (lf 112158642372675) (lf 135255500439656) (lf 11879702701)) (node (lf 5436465169) (lf 6715425577628246376478) (lf 5436465169) (lf 5436465169)) (node (lf 16980222125) (lf 134151224172660) (lf 16980222125) (lf 16980222125))) (node (node (lf 118207768879251) (lf 3260771) (lf 115454224252948) (lf 118207768879251)) (node (lf 67624193450035) (lf 7822230214356251344912) (lf 67624193450035) (lf 67624193450035)) (node (lf 1761367) (lf 7379508371979579588652) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 1318932) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069837) (lf 981863889644314640) (lf 137449020801046) (lf 51129237069837)) (node (lf 1056817) (lf 7600878297068635340824) (lf 1056817) (lf 1056817)) (node (lf 67626341195859) (lf 7896026217641687826484) (lf 67626341195859) (lf 67626341195859)) (node (lf 16980599005) (lf 141300398063666) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 900812294652559497) (lf 3277083) (lf 7748263089678137262088) (lf 900812294652559497)) (node (lf 1044936280432255112) (lf 1080956277062393896) (lf 15972810802) (lf 1044936280432255112)) (node (lf 128107132035209) (lf 7822257242551085383708) (lf 128107132035209) (lf 128107132035209)) (node (lf 1810593) (lf 927851482857455688) (lf 1810593) (lf 1810593))) (node (node (lf 927837190414786698) (lf 3342663) (lf 1098956382188765198) (lf 927837190414786698)) (node (lf 33538661834773) (lf 117656200593475) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948497) (lf 8043618172535514284062) (lf 16174948497) (lf 16174948497)) (node (lf 131957436268750) (lf 1157559253780561928) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 31337759285257) (lf 3506545) (lf 1071965570347876372) (lf 31337759285257)) (node (lf 4094124085) (lf 6346382606463792283672) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215052822) (lf 927836089694666796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393817) (lf 141297310908438) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 17044242358287) (lf 878304192119652376) (lf 891797393312727066) (lf 17044242358287)) (node (lf 2105505) (lf 8043699234030272217112) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675162) (lf 9298113875234985246772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056893) (lf 891820483057057825) (lf 1056893) (lf 1056893)))) (node (node (node (lf 42334217707533) (lf 3227943) (lf 115457848393736) (lf 42334217707533)) (node (lf 1351112876781576204) (lf 900827139937992756) (lf 130855037943876) (lf 1351112876781576204)) (node (lf 14027432133) (lf 8043708243428550230044) (lf 14027432133) (lf 14027432133)) (node (lf 62129453998121) (lf 954875279644983372) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724190736521) (lf 3490127) (lf 130851414065166) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 6862873421732043227152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8043744303020015894674) (lf 981871588641816606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9445818464106941382832) (lf 1157552656979132428) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738724379) (lf 3473785) (lf 1126034055449444372) (lf 50031738724379)) (node (lf 12684992669) (lf 6641539518842936737816) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571270) (lf 7896044228741662457902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 141297579343898) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 105014032031887) (lf 107212585287704) (lf 134150754304026) (lf 105014032031887)) (node (lf 112713432342661) (lf 6198817663272125448220) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853197) (lf 7527172402059630149686) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 13288128545) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1122437) (lf 3260687) (lf 17248977012) (lf 1122437)) (node (lf 12148088965) (lf 107212853723164) (lf 945864778902454310) (lf 12148088965)) (node (lf 44535120453701) (lf 6862963500321660567580) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070935) (lf 7896107285733515526202) (lf 14967070935) (lf 14967070935))) (node (node (lf 7526974222789667537028) (lf 3162419) (lf 8781343810401557757964) (lf 7526974222789667537028)) (node (lf 1071961176731410574) (lf 963880284506996808) (lf 137452242026566) (lf 1071961176731410574)) (node (lf 131405532684431) (lf 7379472335485979164702) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958123) (lf 1080981566769725526) (lf 1958123) (lf 1958123))) (node (node (lf 1243039680132513813) (lf 3539291) (lf 10334978068) (lf 1243039680132513813)) (node (lf 12416639157) (lf 7526983229984559317008) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 954855488435683368) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028053) (lf 1157559254183215118) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073868939) (lf 3506559) (lf 8781532967083465801750) (lf 120409073868939)) (node (lf 860289795624386718) (lf 7600842268271616311320) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16711885015) (lf 9298140893534214635566) (lf 16711885015) (lf 16711885015)) (node (lf 1135045111048782010) (lf 2105382) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 110510650499205) (lf 3227927) (lf 1157560359734657128) (lf 110510650499205)) (node (lf 57727112241161) (lf 981891931754414110) (lf 891820483057057842) (lf 57727112241161)) (node (lf 128106595147973) (lf 810733703289798684) (lf 128106595147973) (lf 128106595147973)) (node (lf 729121) (lf 9298122885732774887482) (lf 729121) (lf 729121))) (node (node (lf 87420906365067) (lf 3506497) (lf 127552744914956) (lf 87420906365067)) (node (lf 11879686313) (lf 1117005965339246659) (lf 137454926381166) (lf 11879686313)) (node (lf 7583965257) (lf 8043591150937750011934) (lf 7583965257) (lf 7583965257)) (node (lf 138554170245292) (lf 74775447896072) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 100615985488019) (lf 3211625) (lf 135247849472020) (lf 100615985488019)) (node (lf 67623924949019) (lf 8043618164838932889616) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426915254295) (lf 7896017206044386557996) (lf 65426915254295) (lf 65426915254295)) (node (lf 1684415537855774774) (lf 141301337702420) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 85837127663781805736280084) (lf 79173293465616) (lf 8781695096670051434518) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 7527109335172172431384) (lf 1564849) (lf 1564849)) (node (lf 12765570287955625000986) (lf 8043618184630142189620) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16980353213) (lf 2105394) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 106507) (lf 3440925) (lf 675614713446580232) (lf 106507)) (node (lf 3959808011) (lf 810742495423397932) (lf 1071972167417741362) (lf 3959808011)) (node (lf 8560226109437932765320) (lf 9297996768450533867548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2105553) (lf 8043744296414825070664) (lf 2105553) (lf 2105553))) (node (node (lf 9346855575561) (lf 3490121) (lf 9529769998) (lf 9346855575561)) (node (lf 11363716799950966136852) (lf 119855223881795) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1522263958689046594) (lf 837756400565698590) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 131407344681134) (lf 725157614727577612) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 84628054252200188107210760) (lf 3309941) (lf 14093533204) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 6862891440528599253016) (lf 4094074909) (lf 4094074909)) (node (lf 119311441649815) (lf 1080958477025542188) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950943288) (lf 1157533965952270358) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882915343) (lf 918841536568459288) (lf 107762474844186) (lf 52228882915343)) (node (lf 581699) (lf 7896161310237346398232) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 963869284760207412) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 13154394180) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9887797121270329483274) (lf 3375401) (lf 135249057988616) (lf 9887797121270329483274)) (node (lf 1548461) (lf 98964502765620) (lf 8781596042767016542276) (lf 1548461)) (node (lf 121509793800333) (lf 9298113862040845713436) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621357445551554600) (lf 1080976069211586636) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 114908697043081) (lf 3277139) (lf 9002956941965119864846) (lf 114908697043081)) (node (lf 135252682408119) (lf 8043465042451602014224) (lf 135252682408119) (lf 135252682408119)) (node (lf 1744981) (lf 7379481348182792060968) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 1157560353560641548) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738707979) (lf 3219847) (lf 8781343815899115896854) (lf 50031738707979)) (node (lf 4228341815) (lf 7600770210677578252312) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061472918) (lf 8855337970971087274030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979499) (lf 10805788698) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 7010483411371519295630) (lf 810733699330375708) (lf 9002956948562189631514) (lf 7010483411371519295630)) (node (lf 7822338331541218279556) (lf 6715326497336932417564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353237) (lf 7822338321638029361206) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 945864784204152902) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1613957) (lf 3440913) (lf 17249026170) (lf 1613957)) (node (lf 11544100996) (lf 783713201077731358) (lf 14093533222) (lf 11544100996)) (node (lf 57729259986953) (lf 7527055294175667142684) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038111) (lf 7822338323837052616762) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980976582788) (lf 3309875) (lf 882782497342373900) (lf 7527046286980976582788)) (node (lf 3288719401) (lf 1135017070347386952) (lf 9224471024023693590598) (lf 3288719401)) (node (lf 1071971074416623758) (lf 7895981169550786134046) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175161549) (lf 1135026961321525338) (lf 16175161549) (lf 16175161549))) (node (node (lf 47832447000599) (lf 3440993) (lf 108856349081620) (lf 47832447000599)) (node (lf 12416622761) (lf 9297870661063897497616) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 1116985075021316136) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982863572) (lf 8657354772) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8043618172539944263818) (lf 702640711203520528) (lf 108861718052886) (lf 8043618172539944263818)) (node (lf 1056831) (lf 7527082313574408159256) (lf 1056831) (lf 1056831)) (node (lf 14564368537) (lf 1080959576537169966) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 141302814277670) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92919001391241) (lf 3375385) (lf 1157559260625666158) (lf 92919001391241)) (node (lf 89464347826477860678582280) (lf 107212987940894) (lf 1107993268392067122) (lf 89464347826477860678582280)) (node (lf 128107668906183) (lf 7822239228152575868956) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827037) (lf 981886981804605498) (lf 1827037) (lf 1827037))) (node (node (lf 113810124972175) (lf 3195205) (lf 137448349712396) (lf 113810124972175)) (node (lf 16174686377) (lf 1117009263874179139) (lf 9224471030620763357266) (lf 16174686377)) (node (lf 14027448521) (lf 7600878300367170224158) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 1157533965012746248) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 963857191877664914) (lf 3211631) (lf 945863679390810132) (lf 963857191877664914)) (node (lf 138001528610971) (lf 7600977371862391160848) (lf 138001528610971) (lf 138001528610971)) (node (lf 65426781003847) (lf 810742499382820908) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 141303619682324) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 121506572230797) (lf 878288798956634136) (lf 9224443976037650251798) (lf 121506572230797)) (node (lf 1548465) (lf 7822320290746845429784) (lf 1548465) (lf 1548465)) (node (lf 121510733439131) (lf 9298059832039456702516) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243663455) (lf 141302814277682) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 9597722763) (lf 3359007) (lf 84671522357256) (lf 9597722763)) (node (lf 1342104577880981514) (lf 878301994572759086) (lf 1108019656671526962) (lf 1342104577880981514)) (node (lf 1679437) (lf 8043681221830785957916) (lf 1679437) (lf 1679437)) (node (lf 23757406274) (lf 981894678385999944) (lf 23757406274) (lf 23757406274))) (node (node (lf 44531361898505) (lf 3440973) (lf 8781532962685419290638) (lf 44531361898505)) (node (lf 1499191) (lf 131954482593904) (lf 1499191) (lf 1499191)) (node (lf 133605092925651) (lf 918821193858514974) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991730552880) (lf 141296639721484) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 972865490711134344) (lf 3252619) (lf 16509747220) (lf 972865490711134344)) (node (lf 8389107741) (lf 7822122132363240767512) (lf 8389107741) (lf 8389107741)) (node (lf 122609976631447) (lf 7822239238048180518958) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554793) (lf 1157540563022135318) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86440483642843358226989070) (lf 963853888912908312) (lf 9224254827052323602458) (lf 86440483642843358226989070)) (node (lf 1728707) (lf 8043744270026546003992) (lf 1728707) (lf 1728707)) (node (lf 6241869853) (lf 1135006070600597556) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 945863682545041476) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112709673787531) (lf 3522857) (lf 7231763265011608305676) (lf 112709673787531)) (node (lf 3288719375) (lf 963877534855512118) (lf 9003056050843736145988) (lf 3288719375)) (node (lf 1695823) (lf 8855419025868775440412) (lf 1695823) (lf 1695823)) (node (lf 132506789159081) (lf 9150666037728258162766) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7674638256168252833928) (lf 3391829) (lf 9076897040647423164430) (lf 7674638256168252833928)) (node (lf 135252682399894) (lf 5829873768000938803216) (lf 135252682399894) (lf 135252682399894)) (node (lf 46734814781461) (lf 9150368779262130241576) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 882783596853862414) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769747) (lf 3375485) (lf 891795194289373206) (lf 87421711769747)) (node (lf 4228309039) (lf 8855148807692109463576) (lf 4228309039) (lf 4228309039)) (node (lf 5973401673) (lf 8043699246124900122670) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002875) (lf 1157552657918656538) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 8191210140627843072142) (lf 900827138327379996) (lf 9076870025646728658970) (lf 8191210140627843072142)) (node (lf 1630279) (lf 7600770212876601507868) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 927841587252805686) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 1098987171535028294) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 1204357) (lf 3178765) (lf 15570575464) (lf 1204357)) (node (lf 270353) (lf 963877533110681628) (lf 409638) (lf 270353)) (node (lf 1468220762757849154) (lf 9150296715071022415900) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 6376087583) (lf 9150548930943806783542) (lf 6376087583) (lf 6376087583))) (node (node (lf 95118293082253) (lf 3309867) (lf 9395404812) (lf 95118293082253)) (node (lf 7449468943) (lf 900827140340645946) (lf 9224471022924181962820) (lf 7449468943)) (node (lf 12322848423588720590862) (lf 1116978477951549468) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136355079848104) (lf 963886876946251860) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 29139004497941) (lf 3473751) (lf 10066509844) (lf 29139004497941)) (node (lf 8120639543) (lf 8043483056850111528976) (lf 8120639543) (lf 8120639543)) (node (lf 51132995510293) (lf 837761898123837480) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675407239156768852) (lf 17248141326) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120407060603027) (lf 3506557) (lf 1107967979624382486) (lf 120407060603027)) (node (lf 8523341855) (lf 6641602569237720039448) (lf 8523341855) (lf 8523341855)) (node (lf 5973385241) (lf 9298086850338686091310) (lf 5973385241) (lf 5973385241)) (node (lf 13946306040904549089338) (lf 10804936742) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 40134926082057) (lf 3195157) (lf 1098993768604794962) (lf 40134926082057)) (node (lf 161631296618535) (lf 837756396606275614) (lf 16778215462) (lf 161631296618535)) (node (lf 57730333745161) (lf 6862999529118679597084) (lf 57730333745161) (lf 57730333745161)) (node (lf 778273) (lf 8043708259921224646714) (lf 778273) (lf 778273))) (node (node (lf 25840603750411) (lf 3424567) (lf 8560172032700990390284) (lf 25840603750411)) (node (lf 3288670225) (lf 981896882039767116) (lf 135254024044626) (lf 3288670225)) (node (lf 5436465229) (lf 7600842271570151194654) (lf 5436465229) (lf 5436465229)) (node (lf 16980517069) (lf 88520082333708) (lf 16980517069) (lf 16980517069))) (node (node (lf 1252047979033116695) (lf 3162467) (lf 107756703334420) (lf 1252047979033116695)) (node (lf 16711622809) (lf 7527055287578597376016) (lf 16711622809) (lf 16711622809)) (node (lf 1098997070630109380) (lf 7822203208151649861676) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 108862456250388) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 954842291477438480) (lf 130851950936086) (lf 33537051025429)) (node (lf 466977) (lf 810731504266543128) (lf 466977) (lf 466977)) (node (lf 67626206978131) (lf 7379517383576880857140) (lf 67626206978131) (lf 67626206978131)) (node (lf 14020102025498824769596) (lf 141303753916454) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 900803498022609028) (lf 3522841) (lf 1157562559697469558) (lf 900803498022609028)) (node (lf 15637881001) (lf 954870334661230632) (lf 1126008766681628722) (lf 15637881001)) (node (lf 128107668906181) (lf 7379535384781250838556) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810649) (lf 9298077857433082495048) (lf 1810649) (lf 1810649))) (node (node (lf 113811198828687) (lf 3211591) (lf 9224479999337111142412) (lf 113811198828687)) (node (lf 168229171806259) (lf 981902379597906006) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432081) (lf 7600896314765679738910) (lf 14027432081) (lf 14027432081)) (node (lf 13503584176538449985582) (lf 1157552656710696968) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 13745439023113) (lf 3441009) (lf 13288128532) (lf 13745439023113)) (node (lf 137451571470490) (lf 1134986279391297552) (lf 137451571470490) (lf 137451571470490)) (node (lf 103367511432038939215151174) (lf 8043618180232095678508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928128694) (lf 88520752676886) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8117414157133615939724) (lf 878300893584719896) (lf 10335076378) (lf 8117414157133615939724)) (node (lf 2105529) (lf 7600977376260437671960) (lf 2105529) (lf 2105529)) (node (lf 138003407855771) (lf 9298077846437966217268) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711701987074490430) (lf 141303753916466) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 15944059559947) (lf 3522847) (lf 107761266884616) (lf 15944059559947)) (node (lf 1417261) (lf 981891932828155950) (lf 9224263857341322543172) (lf 1417261)) (node (lf 1495239061920055308) (lf 8043699236229295472668) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1908841) (lf 7896161338824648720460) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849072140) (lf 3408207) (lf 9224263827654508593166) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 5829855753602429288464) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605361377491) (lf 8855419026968287068190) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192074417) (lf 17248124940) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 32437673631771) (lf 3408249) (lf 1099005860212703252) (lf 32437673631771)) (node (lf 12685058221) (lf 702645113209454616) (lf 12685058221) (lf 12685058221)) (node (lf 122609976533143) (lf 819750798149206062) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641107641) (lf 1125982378402258966) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 87421577519247) (lf 1134990677303123992) (lf 115459056353306) (lf 87421577519247)) (node (lf 1459212463588810818) (lf 1080947481909264408) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6241755165) (lf 9150422830154240180278) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 1126007667169984545) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 17248927854) (lf 1597587)) (node (lf 1319057) (lf 1116978477548462108) (lf 1098986069003108390) (lf 1319057)) (node (lf 117661167575234) (lf 8043537106642709839900) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604047) (lf 1116992771602710582) (lf 8523604047) (lf 8523604047))) (node (node (lf 112710479093893) (lf 3506477) (lf 9076473701182937939980) (lf 112710479093893)) (node (lf 104465417232526) (lf 1116994970222878778) (lf 130855172161606) (lf 104465417232526)) (node (lf 114912858267791) (lf 6420241643651337650206) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255299691) (lf 1117009264277127252) (lf 8255299691) (lf 8255299691))) (node (node (lf 1243022086335823893) (lf 3440987) (lf 84664945688596) (lf 1243022086335823893)) (node (lf 3825541145) (lf 6641539514444890226704) (lf 3825541145) (lf 3825541145)) (node (lf 102762089264516544363790356) (lf 8855364989270316662824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320661) (lf 1071934784021995534) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 120407194820747) (lf 3408255) (lf 1125982378402398230) (lf 120407194820747)) (node (lf 12819292335) (lf 7895981166252251250712) (lf 12819292335) (lf 12819292335)) (node (lf 103972048106303450790821912) (lf 963865986225324078) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 138004481663163) (lf 311329) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 1188989886728962057) (lf 3326229) (lf 1157562557281550418) (lf 1188989886728962057)) (node (lf 26940786663433) (lf 954870333990141982) (lf 1071984262045827110) (lf 26940786663433)) (node (lf 99135754527527676485861384) (lf 7896017197248293535772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 761889) (lf 8043735281518988918842) (lf 761889) (lf 761889))) (node (node (lf 9961593097067841052682) (lf 3408193) (lf 108861046964236) (lf 9961593097067841052682)) (node (lf 11879702697) (lf 112163273293900) (lf 137454523727976) (lf 11879702697)) (node (lf 5436448841) (lf 6862999530218191224862) (lf 5436448841) (lf 5436448841)) (node (lf 138554573144268) (lf 137449759055994) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 100615985504407) (lf 3309923) (lf 127550328553492) (lf 100615985504407)) (node (lf 4228341787) (lf 7527091316375616405520) (lf 4228341787) (lf 4228341787)) (node (lf 48934106587207) (lf 7527082324569524437036) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975031351) (lf 2105364) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 33537050976269) (lf 981891930814890000) (lf 9002956946363166375958) (lf 33537050976269)) (node (lf 96718788214909369626001440) (lf 7822239225953552613400) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 52232909905947) (lf 819754096684089396) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980598973) (lf 108856349179937) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1138699) (lf 3293467) (lf 78074452492296) (lf 1138699)) (node (lf 3959808045) (lf 1116985074618228776) (lf 16375513138) (lf 3959808045)) (node (lf 128107668906121) (lf 8043618171436002656284) (lf 128107668906121) (lf 128107668906121)) (node (lf 1777873) (lf 7896161336625625464904) (lf 1777873) (lf 1777873))) (node (node (lf 927837191354318991) (lf 3408201) (lf 82472901722126) (lf 927837191354318991)) (node (lf 64324987412501) (lf 117660831432790) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 8855274911780210950174) (lf 1728595) (lf 1728595)) (node (lf 131957436268718) (lf 1107974028146950152) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 48929945329673) (lf 3539313) (lf 1098987168514752532) (lf 48929945329673)) (node (lf 4094124077) (lf 6420169582758764707864) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748167) (lf 7896161321232462676012) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440295513) (lf 882787994900373526) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34636696870935) (lf 900803493190197272) (lf 10335174682) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 9298077831044803428376) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126021967399051418) (lf 954862085505450036) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1056889) (lf 1157533969039278148) (lf 1056889) (lf 1056889)))) (node (node (node (lf 42334217805837) (lf 3260711) (lf 127552476479496) (lf 42334217805837)) (node (lf 11879686285) (lf 918841538447507508) (lf 134153572876356) (lf 11879686285)) (node (lf 114912724033677) (lf 927827293601644572) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500509225) (lf 9298122895628379537484) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316511015049) (lf 3162451) (lf 134149948997646) (lf 97316511015049)) (node (lf 135802102669463) (lf 7600743184681767469072) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 1080950780444147742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1157555955514064908) (lf 16577896691) (lf 16577896691))) (node (node (lf 32437673615371) (lf 3506553) (lf 1126035154961088532) (lf 32437673615371)) (node (lf 16980091053) (lf 6862900447727854010392) (lf 16980091053) (lf 16980091053)) (node (lf 8191327264458147414166) (lf 8043618181331607306286) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 882790198017556506) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122608365592731) (lf 711654507528044572) (lf 135250265948186) (lf 122608365592731)) (node (lf 117111478853765) (lf 6346391615862070296604) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353243) (lf 7896107283534492270646) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 13288874054) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 13221568645) (lf 3326223) (lf 16510099574) (lf 13221568645)) (node (lf 12148121733) (lf 878294296917508126) (lf 1071965570347876390) (lf 12148121733)) (node (lf 48933166964805) (lf 7822194192156302082076) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070927) (lf 8043681238323460374586) (lf 14967070927) (lf 14967070927))) (node (node (lf 7527046280383705464964) (lf 3195187) (lf 9224065668171392303116) (lf 7527046280383705464964)) (node (lf 1071961176731410574) (lf 981894675969933379) (lf 8781596043866528170054) (lf 1071961176731410574)) (node (lf 131406606491791) (lf 7527046288075924013086) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056427) (lf 1117010363788755030) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 3318163) (lf 945840589646282772) (lf 1237015)) (node (lf 12416639145) (lf 7822131135164449013776) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 963862687690440744) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028021) (lf 1157562552718147598) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6862900449933387776138) (lf 3539327) (lf 9002893895968383074326) (lf 6862900449933387776138)) (node (lf 516153) (lf 6715425574329711493144) (lf 516153) (lf 516153)) (node (lf 14564384921) (lf 981880384734838830) (lf 14564384921) (lf 14564384921)) (node (lf 1135045110511911098) (lf 115459526115366) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 92919001325701) (lf 3277079) (lf 1126027458379579425) (lf 92919001325701)) (node (lf 57727649128457) (lf 1116979577060089886) (lf 13153894450) (lf 57727649128457)) (node (lf 110514274869385) (lf 6863008536317934354460) (lf 110514274869385) (lf 110514274869385)) (node (lf 1056849) (lf 8855419042361449857082) (lf 1056849) (lf 1056849))) (node (node (lf 96216999387275) (lf 3522881) (lf 130851279847436) (lf 96216999387275)) (node (lf 11879686289) (lf 113258154016835) (lf 135256305746036) (lf 11879686289)) (node (lf 5436416017) (lf 6863008537417445982238) (lf 5436416017) (lf 5436416017)) (node (lf 138554572898476) (lf 141296371138568) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 118208171532435) (lf 3228009) (lf 137447141163028) (lf 118208171532435)) (node (lf 8254873627) (lf 7822320286348798918672) (lf 8254873627) (lf 8254873627)) (node (lf 52232641470535) (lf 8043591158634331406380) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775538391) (lf 141302814277652) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85837127663781805736280076) (lf 702645109250031640) (lf 9076843001849941131286) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 7822257240352062128152) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357961242) (lf 7822320306140008218676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 115459526115378) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1812062219) (lf 3473693) (lf 675614714251886600) (lf 1812062219)) (node (lf 7181131823) (lf 878300894926897196) (lf 1098993765584617522) (lf 7181131823)) (node (lf 8560262138234951729288) (lf 837755301054070812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1712289) (lf 9298122893429356281928) (lf 1712289) (lf 1712289))) (node (node (lf 26939175854093) (lf 3539273) (lf 945833992576614414) (lf 26939175854093)) (node (lf 16443187381) (lf 119859854688346) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157712302146) (lf 8043681222930297585694) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1974385) (lf 1157503178955145228) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107194376) (lf 3342709) (lf 15570108436) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 7379400274593406222360) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415255) (lf 1135001672554086444) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950812216) (lf 10066599958) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52231030431771) (lf 927825091357073432) (lf 7748515301152875118618) (lf 52231030431771)) (node (lf 680003) (lf 8043735262827291246616) (lf 680003) (lf 680003)) (node (lf 6241869909) (lf 981883683269722164) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 17248583748) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9887797121271134789642) (lf 3424553) (lf 137448081276936) (lf 9887797121271134789642)) (node (lf 1417357) (lf 107214464335924) (lf 9002956971651933814852) (lf 1417357)) (node (lf 13758931085) (lf 954848891365916700) (lf 13758931085) (lf 13758931085)) (node (lf 1621361843598065704) (lf 1117004866230616140) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7674566190327676371080) (lf 3293523) (lf 9076842997451894620174) (lf 7674566190327676371080)) (node (lf 1107989974287310998) (lf 8855121781696298680336) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48933972369477) (lf 7600842277067709333544) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 1125988426924900364) (lf 16577880275) (lf 16577880275))) (node (node (lf 10404224882845128286218) (lf 3244411) (lf 9002704744784033169430) (lf 10404224882845128286218)) (node (lf 4228341807) (lf 7822131139562495524888) (lf 4228341807) (lf 4228341807)) (node (lf 9076798001593970114710) (lf 9150485876150976970798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979483) (lf 10335821850) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191075032088930599054) (lf 878300893853155356) (lf 9076743924857162055706) (lf 8191075032088930599054)) (node (lf 918844288368394372) (lf 6862900449926877265948) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14832803997) (lf 7896125297933001785398) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 1157552660871446598) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1122313) (lf 3457297) (lf 1044950573076250706) (lf 1122313)) (node (lf 12080971908) (lf 878297595452440606) (lf 15570108454) (lf 12080971908)) (node (lf 57730333745221) (lf 7600842270470639566876) (lf 57730333745221) (lf 57730333745221)) (node (lf 14966972575) (lf 7896125300132025040954) (lf 14966972575) (lf 14966972575))) (node (node (lf 1171471) (lf 3326259) (lf 891789696731332620) (lf 1171471)) (node (lf 3288719377) (lf 109959619084355) (lf 9224480031222948347974) (lf 3288719377)) (node (lf 1071978771065200782) (lf 8043555122140730982430) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16175161517) (lf 1117024657439916144) (lf 16175161517) (lf 16175161517))) (node (node (lf 47832447049751) (lf 3473761) (lf 311316) (lf 47832447049751)) (node (lf 12416622745) (lf 756683910691487760) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206597) (lf 1134999473530830888) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982863540) (lf 17247387668) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 8043618171440365453450) (lf 878288798419763216) (lf 8781541974282720559126) (lf 8043618171440365453450)) (node (lf 499769) (lf 7822230218754297856024) (lf 499769) (lf 499769)) (node (lf 16711885001) (lf 9298276001523035996206) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227619420) (lf 141303216980006) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 110511187435657) (lf 3408153) (lf 1157560360137310318) (lf 110511187435657)) (node (lf 10920940896786848227336) (lf 783718698635870248) (lf 1126007667169984562) (lf 10920940896786848227336)) (node (lf 119310502125705) (lf 7896026204447548293148) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827033) (lf 1080966173606936634) (lf 1827033) (lf 1827033))) (node (node (lf 113811198713999) (lf 3260741) (lf 9224317869750525509644) (lf 113811198713999)) (node (lf 16174686353) (lf 1117009268907638868) (lf 9224444021117626990696) (lf 16174686353)) (node (lf 16174948559) (lf 8043600158137004769310) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574767) (lf 10805641224) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870386017198226) (lf 3244399) (lf 1044942872669356052) (lf 963870386017198226)) (node (lf 104466222637210) (lf 918813497277120528) (lf 104466222637210) (lf 104466222637210)) (node (lf 47834326425623) (lf 7379517379178834346028) (lf 47834326425623) (lf 47834326425623)) (node (lf 136356019716310) (lf 141303753916436) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 121508719730843) (lf 878296495538143256) (lf 9076897045045469675542) (lf 121508719730843)) (node (lf 1548449) (lf 7896107267041817853976) (lf 1548449) (lf 1548449)) (node (lf 138003542139035) (lf 900818889976905780) (lf 138003542139035) (lf 138003542139035)) (node (lf 69826975227999) (lf 141303216980018) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 10403029131) (lf 3408159) (lf 9127116808) (lf 10403029131)) (node (lf 1342130966965370924) (lf 927848737299611694) (lf 1126035154961088562) (lf 1342130966965370924)) (node (lf 44535388872717) (lf 9298059818845317169180) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990891) (lf 1080973870188331080) (lf 1990891) (lf 1990891))) (node (node (lf 26939175837705) (lf 3457357) (lf 9076680867865308987406) (lf 26939175837705)) (node (lf 34638307680295) (lf 1135043453861691459) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211795902611) (lf 8043708244528061857822) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161131920359472) (lf 141296639819788) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972878685320454294) (lf 3277175) (lf 16778215444) (lf 972878685320454294)) (node (lf 12685107381) (lf 7895909108658213191704) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164807) (lf 7896026214343152943150) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 1157552657650221078) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86441664234464075638292494) (lf 963877532842246168) (lf 108861986488346) (lf 86441664234464075638292494)) (node (lf 1613893) (lf 9298122867041077215256) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 7379535399074901999670) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 1157552660737228868) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95118293049483) (lf 3162411) (lf 78074720927756) (lf 95118293049483)) (node (lf 4228243495) (lf 1116992771199623222) (lf 9076843027138708570180) (lf 4228243495)) (node (lf 52232104501263) (lf 9150566931048665137180) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835670185) (lf 1080977168723214414) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403111059) (lf 3424597) (lf 9224480000436622770190) (lf 10403111059)) (node (lf 1515577) (lf 6420169578360718196752) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 9297942731852075089960) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 891790796242821134) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87421711769739) (lf 3391869) (lf 10066640918) (lf 87421711769739)) (node (lf 4228309023) (lf 9150296712871999160344) (lf 4228309023) (lf 4228309023)) (node (lf 8120901719) (lf 918829989951537198) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 1157555956453589018) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1318945) (lf 918841536836894748) (lf 9224443978236673507354) (lf 1318945)) (node (lf 47834058006599) (lf 7822131141761518780444) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 7896161326730020814902) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 14093533217) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p39561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222c44687f10fea25144c287a70c5617a42ed86db0dbe31147058dfd0cce4f1c977845aa7eb3e0434b865f0faa383c3eb8e0d0fa638443e486550c960f341e081c9188a17a41ae87a712fe1fc44a293330e3a50049db86b71bf608442588d03055219ac36f4f818cbe1f5470787d31c22192c1e683c11b5e1c7c38093f71e7a3bcc0e49317188a4fd40d28f80a8030ee41e083411bd61f5470787d71c1a37c4340866927ff3ef4199903aa7fb0d046f553fb82da1dfc7c253f9a0860ccc7e153f780ca1f5470787d71c1a1f4c70887c90ca2192c13b8d450d6e0a941ad826d08ee223429587f51c0a261437f85e10f4d22ee32e88bb12e6249a6fec7d71c1a195432183cb07721ae414a849f1ace1b046fe53178782192c1e681c9188a3bcc79e81a5262e3e029f9cef327ee4fcc62253f78c960f341e081c8a7e74fcc9fac651079a0f1c1e080ff05b6057c79e8daf020e2eca9f9cf81034a3cf298bca850c960f341e08f3d039231149f980110ca20f341e39317002a38140b1810917654fce7d183cb0772018478a828f0502359a9f8c3c107721be41a053ef80c206829f6c7d70fa61a5435748f589b21f9600188f512821f929f5c1e703314fa632a86510036004c22d53e7844e00b49f2c8690ffb25cc3fe48c7a65608aa439c873118e10129f1c2e326314f862b08410a7bf040c0308010a7bb0e340c681faa7b719ec3b84c1ba7b60d4c1a78c1aa7b730541ad8c54a7b31f3c2bf86010c754f5e1d78759273a22c2208c3db08214eee26193baa7374e6c0dc41898772190c0fd41858312061400853d580be025a9e9c36927a3082c0e25397a72e18ea9e7c63b272e144a9e6c7cb0bae1e0c9e4c63b27921f0a9e5c63b26d24f264508918a78f0da4105818703894f161ee856e9317262c4c6897ca787082c1b18389079d4f069d785caa77f02940518b6aa77b1bc433253bb87d6114a0cec5990a49066e0ce800b03354ee61ec8617276a4e9a9dbc3eb0be611ea9dac5eb0bda0fea9d9cb7501422e529d8c8af075d4b5e32e92d704c14e9e25e93a70cb14ebe27684ef0df2173a9d6c00d081e126a9d5c3d907f14ea63778740a74f10cc24d53a587b600429d1c05f01254e864508850a73f1fe4492539d8fe625a29cdc63b10a6260448d53998bae18049cc42d186ea0b429ccc57b09a218ec2879397923623f64c088fc92431fdc490863aa72b0d6c9c853938c7e126a9c8c5e504da11ac44788e1924623829c7c3010e5e0ebc9b488ad114326344c5483392ea20ca168c34d06020b041d788a105a14e3616a83af114322844c088aea717167c3b7484b92ba212a9c4c4cf02094e1e34b86b4a70b19fc3b8538397021c045bf53818d2e1aca9bfc20d26e619441e7537d85aa2154451c96b11454dee37a866482b708340ad41f5841207d29bcc6970cc94dde1c4833ea6eb25044424161841a16840b05373841a05829a0c209071a07d2435d34110d54dc61ec90a49027257440947c78f96182c3e3453b8a7614cc31d536f8d321992205c3db08154db646f894b10ad4dae3e5860f0f8d4da63e587c6a6cf260442953658fa21b749b1c3af1292252c459536192ba25da9afc00d0821240e4c6890291cb2634472535da656089a494c9290cb920de4a08836a6371bdc98d535b922e232a9acc05b26aa4baa9abc05905020992728c7d50ca2192c37e852b0a1639423f0c7e110954c7602e931c9113099c35847ef8fde22229aac7e9110d4d4e3f78872a6a321cc20388c78fde23323efc7df07aa231c203534587ae4d12424c849102325d4408534f8ac2050a98cd31904554d361ea87d70faa1a043418413045a100c113934b9196245c43847e791361f9c9a4c7e500054d1e34c87d70d994d1620384d92687231c9a0c97511e14c8e3e983c107721a5c991833f0f2d4cfe1f487db91761f6c3ecc7d900054cf645d897311294cee2928e04a6730f5c27d892ca66f1a4496f44d787ae135a99ad2f911dd01de0298076a6670f1c1e082da904b25cc412417980a606940bc533187ae1c0437f82c5264e135a47bc91711ed24b632e84d7125a4cbe4a088f4a6474c8c32586430b954cb621a8680a6571974435897512514ca61eb84d9058e4c9e47b891711394c96144822aa6471a5c3e986f925fe1e4a990c2e5261d4c7e17293078cba4c1c163531d8036004298dc7d5078e0ee439f87410ac60bca98cc86b0fbe225c16353178ca2192c00e852aa62b069408a5313a59e225a988c2c3112e1f7c4358228a61f0b8c7b2530d85ca0b1a985c92d0cb9201e4b98806a6130b3c32e82c5260f24b4982c94111351f864ae87e0a60703b402e80cca6031cbc6d052ff87820ee419f52fd91021f7c4358226a5f71f8400152f992e622ea97bc7d50abe1cfa97ac6550ca2190c1e683c7020215842078411027e050c24f80c3002200e40b152f384564b96972886aa5e3197449787e98fd61fa40014077834a01da977c0130cc24bb602e8010a5d7016c13252e9880e4b9e46392e58fbe1f763ee8002a5c724a4970c975118d4b7e32e92d704c9220e4ae88828fc71f8c495c92b0cb94b763ef886b04554b6e2b084f2a5b3197496bc88325ab257449552d384564b4644092cf92ea21aa966c2831ec14b2e02d82830d220992964c3d51fe5134e1eb84d2a58f12d4154866d0db9) (ReplayFast.packedGroup 6 0x3a843ea8e9f0e02508a966c71f1e2f1f5c3288643078e0ee437786f305f615c4a2c4efb8fa61f5c750864b0c860f041dc805d00be4c8c1a285cf1e2e38fc3bf8e9a91971fac3eb87fb17ce190c1e683c70772027c0fe8cef02320bcc31847eb8fd63d243eb88cb1df6516c6ce92cd092a1b4aa2dcf4911963bec3eb83cb07720a447aac49528d1232e3eb83cb0772027ca3147eb9e921f5c1e583b90fd6518c77d47eb9e923d543fd946704f2516c04f87d50fae3a7c3fd8be706261634102806515b6007c00980ed02aa2d0c0228047108208b420987f3044e207443880e50fd612b44658402a8b70ee41e5829104f23d247aa87d728b64d3423e94698d2a1b32a33cf490fae367496694658d2a1b3aa31c28f05023672a30c20502ae03aca2fc84112d62072a2dc6550ca20f2c1e3824d08b2509aa2cce95023a18c23fdd4570ff61f5c3ea8e9f02525164096812b01fe33bc6428e950c621d1439694631f051feea2d9457022e01943eb8add079a0f041dc801100ba017ca0b8189190a33bca2f94650c6204cc74a860d28c21f4c3eb8ea106ba17a410187c907820ee40db885110b21fec3fb885d130e07843d183790ee60d1471f54658fa61f5c750835d0bd2080c3e4864b0c860dfca3281b710a221643fd87f710ba261c0f087a30c0e1dcc2e78e9aa8cb1f5ca31c3c1077251860b3833f1c7d22964c688a4a8bf1f5c3e98ea10faa3a7c1e383c10dfa1c0416d8dd8a8bb05a47bc545b8ca20f341e3801302c5516632583cd0782515c07f81c4a82f192c1e683c1282d515e1e683c70ca2057aa2ac65528a7192c23d545192de513e4918844a89b0a8436f54338cda50caa14c37f075d3f3e1ae81b89a071c046814ebba8523aec7e7841d1fbd508e7e18fa3078e0ee47b182f3284550d63eb87d50fa61c7432f86b09a171f5c68586692869342e3eb8d0b1cbd507e335941ea897511448c54498c76511e420896b12391fd63fa881ea88b263442e53c7a78e23faa21c157282206e2a20c89712b725d44ad543f8faa1f4c377873f0e821c7c29682dd05921354a1ed327058550ee02f8188a8731f541e383b905e60bd4377856b0e7d50de03d8010a8533aec2119428a86b19bc68d4d0b8cd6342aa19c0251d8d50c65f4872d17c150be3e987d51d461f5c75086550ca2116c732866900463b1aa16c7d50fa63a8c3968e98a8571f4c32183b9079a07f467887d51d461f2432a865108a23c347ef8ff71ebe39940ed84170c761d6c9ce891ca853106c7fb54278fae1f543448e9f17ce346c72f866f004e3b1a987cfc7261e3e9aa12c44b07ed508e1718630a8431fe4411541f80423b1aa0ec1cd1e19506e3ea87d30ca2192c38f87250de6148aa0cc655079a0f2c04e809b00ba03eaa0bc05f03894ffe32a83cd0796010407e4e7785ca18c273ac8bb07d1249e493865c9aff15fc3ad4d0d8faa39dc3eb8e750fa60f041dc86b71afe1abc34b82110d0634341a0866b27fe38926bfc7d30faa39dc73c8dc928261c049f68d7ea82b040c2924d7fa07a0f2c1dc82911f460a0c6bf54138fae1f543e9871f0cbe1abaa08c853130220faa07c7f5129150362c68b30a8171f5c3ea868300861a02a04c7d70faa40cca03c2490d113af63ea87409d773af475d84191d8d50160818010a8071d6c217896d2803252c46953fd84ee1ac29fcc10b021230d29fbc01300214fd61e583c7049a4fce00a8010a7e310bc1ef852aa6771fe443e4f81803a0fea707c0ff002135161f5852a918b4be44624945855612e407546319a8a1f5470787d70fa6194432586af0c6225142c285891c0a37c4706c3eb0a4537ae15584b90dbd340e1ab87a6928b18c43eb87d31a8a1abc358864b079a0f047c08945188a02440e449459bd61f5470787d71c1a1f4c70887c90ca20f341e385e906ba1e9c598897f074a0c4418987f11a062ecc4a281630dbe010c25a8df09f031f5470787d31c22194432586fd0dfe4cea598c35d0bd21d6c3d38a8592ce1a2e4c0897e8c631a2c3eb8e0d150a340c15487d51c1e0c446f587c90ca20f341e38b310eb618c42c686df1766251c0b187f3003e21dc11f468b950a35143eb87d30d5e37ac3ea8e0f1c22194432586fd0dfe381429583eb0d164022598c7d71c1a0aa43ea8e0f06221f4c6a286af0d6237ac3e48655079a0f2c4b4896d0fe61fd44a388790dbe08fc25c801f1662022c07e48c1922e2302542c7d70fa6351435887d51c1e384454283c107724c5c33286f9042236bc38093f927f937ae6a28a851f0237ac98bc6f30cc937ae7c087d71c1a1f54707866b1a0635143e98e11150a1ac41088daf0e0219949f886f927f237aa814c6b905293e063eb8e0d0faa383c3348df11a8a1f4c7c086b10d5e40a423b83eb262d4f1e4b58982a62f1f4c70887d51c1e381437f93f3262d40a63eb8e0d0faa383c3358d03042240a2977c7f9108d40a63ea8e0f0fa638446d787012052194432585211fc6381427e8f3c9f031f5c6a287d30d624bbc328864b0a461f5470787d71c1a19ac68187d31f014bbe3eb87d31a8a1abc3588e0d0faa383c3348df10cd6340c1f58f8184221c92705c669201135161e383c11f02351437e82da9bfb3cfc3a58f369a8b4fd47c086970fae38343e98e110f921954328864b00ca09dc6a286b728020a941ad826d08ee)) (q (ReplayFast.packedGroup 6 0x25fc3f8891b12ce1d5c39385711d2a15042a18eeb1d8a038431d437f8fae1f4c75085e906ba22bc5f387d51d3e1634189837f0dfa00dc08b87c9078e0ee43d3897f0fe2259c3ab872705ee18c417382e91f110dfe3e987d71d4217a41ae801f0d123a341bf88af17ce1f5474f858d06261e3c08393331bb11e3e1018a8486ff00dc08b87d70ca2192c32183cd078e0ee40b281f919de059c0b48e3f1d36173c3c7837e8d1300dc08b87d30fae3a841ae85e90faa3a7c3e486510c96190c1e683c707721bfc2c28d0b02ca07e467781691d36173c2e58773099e1e8c4c187f311fe144408486889a171f543eb8e9f0fa63a8401b811706ba17a432883cd078e1a2456ec58504060c4c0848a8582ae50440da48af806e045ca2b437f86fe1a260af8be686ff1f5c1dc8643006e045c1e681f919de2b74328811b02323a5431884db0ae21cf43324189950a1d5a06dc7d70fa61ada01bc0370fe225fc3e987d71d4217a43ea8e9f0f92062406d41dd80c2383a0c4c1890dfa4cca0c4c7d7006e1fc44bf87d31d420d742f487c90f4d036e6818dd8806f1f4c3eb8ea106ba080c09b87d51d3e1f2432a86510c960f341e5883f12ce036c6ec803717ce1634189815502a6007c08480fd1d1a2d0c01080231a36397c1088d5500d2077422d81890a55077615183df07d63434259939083131bf4333875a806f19441e683c702be259c09b87d50fae3a7c3e48655079a0f2c0ee8e950afe00dc5a180fd1a1600f401f8d1b0d120c447768f370eb20694a2140378faa1f5c74f81dd1d2a036c6ec943b03120c4401b8d1a83131f5c06d8dd903ba3a5445782030fa61f5c750835d0f92259ca1d83af123619441e683c702c600dc00a83cd078e19440b180d30faa1f5c74f857f15ba1f241e0804903120044a1482db0dfa1d5a0c4c7d50fae3a7c2bf87d31d4217a410181370f921954321818919de18341c1863b1b3a12cc2568d0d1cfe51540628437093506263eb8643079a04bc318837506fa38fc6ce80c127b900de1e683c70ca2058c00f87d50fae3a7c2bf891b10361f4c75085e904062b743e48043006e397c25b863b27b203a43068e9b013e33bc0948189031e00420eec7d7115e1f4c750835d04061f5474f87c9026204cc6778631060e0dfc1d787d701b6376442f8203026e1f5474f86550ca20f341e583c702c63b6ca1d8b43007a03e46858689013e3cdc77681a503b950ee3eb82a70546346ca11c2111aa93b6e3eb803f00862d0c1538d1a81b722bc42f883f0fa61f5c750835d040604dc3ea8e9f0f9219541e683cb061a4fe45f394230c4615fc2c48e951cbe515c098813319de18c41bf83af03ca027c07c8b4301b61f5c32883c707320a9c06b8d1b03ca010c677813126e5036e3eb87d51d3e508c2c48e5f0afe3a54311883f27f22f9c18688af10be1f4c750835d040604dc3e48edb026204cc677863106fe0ebc0f282a701b6346c0218eb2a8471f5c3ea8e9f107e4fe45f3830d0fa63a8438089671036080c3e48651079a0f1c3ad9423021a058c746801f2876342c5a1945b28b203aaa2dc1370fae12cc25b8d0d1cbe0faca2a5459803e1f5c1e583b9054e0a7c68d8d9d0086397c25b80e5013e0a3a685c03d007e342aa1dc3cd078e1f5c3ea8e9f107e4fe45f386512846057c18687d31d421c043e489670eae22bc42f835d040604dc32a83cb034a510c74a8131026633bc318837f03ba0ebc04f80d72875510e48d885f0fa61f5c75085e9040604dc3ea8e9f0f9219541e683cb0e5a18c40978cef0c1a18ec0ef809f01b250ee07c8b42a8531f543eb94431d3d508e3ea87d71d3e0c343e98ea10e021f244b387570eb620fc9fc8be7059219441e683c72846058c79e943b2851510e096812b1d2a1cb4318543b807200dc68554298fa61f5439283cd078e19440b1801f0e4e246c46787d71d4217a41018e9f0f92190ca0d83df0a363cd4a1483eb1cbe342c01e8b43096e18ec215853907fa15b474a54298fae2b7468683f700d600fc5a15423826e3b629fcc30d040616340838152a75308142f481071f9d37f66fe8f3ca647252c43c52cd840a510a7c1c7d527513c5e3ea87d30a361bcc38e4efb81fe232e02f801091170ebc45787f1111609b2458c3af02aa22c4420c96b1081214e45883ae8ff73b340a38f3c8fd70f3402e943a846f192c1e683c102fa071209bc7d715ba1f5474f80190fd63bec00880ff046e33bc09a81370c623a543a2872d1f063f1c99192ff208e0cd471f42378fa61f5c75083c10fd6006456e8efb002203fc32583cd038a32141ae87fb17ce232c37e81170faa3a7c189858d040a1f241e583c70772214c3f8883f115e259c0aa875b0eae007c3338727049a0bd468d8631046e50a2429c7d30fae3a841e087eb00322b7477d801101fe192c1e681c5190a0d742f487fb17ce232c37e8101040a01943e4864310a625fc0db87a302d21dcc2e68e9a9df71f5c3e983cd07960ee402e805f1df60a3c0c48d9d19de02845a1807d00f61ada465c7d30fae3a843ea8e9f0ca2192c1e683c70782040407f82db0a4a07146ec8e8d27f21c0479e47eb80321f5c3fd8be715ba0f1c1e087eb11963bec00892cd05b61f5c3ea87d30ca2190c1e383b91e2e0bcc38e8631023a3a5426f8ebd0ae14b363eb87d50fa6376496687d30fae) (q (ReplayFast.packedGroup 6 0x506c39283df15f62fac0b1801f12fe2c7e25a86690b12500a57dc7d50fa60b24a0d87251d4600dc0838f370cd225fe73283eb28250d6e17b835a8fef3cdc7ef84fd20410d6e1ad8e108f2b50cc73242178fa61f5475186510c860f1c1dc857105ee3a64318872d023e3d920c4c5e91f9e320c3d34137842e1e5409b83db0fae1f4c0c480ff0fee1ada42cc56102791fdea2a87f1803a00420c4c189287218c2183c3db002e10dc1fb4189842e062478b87d30fae515435b418985ba3e0c1e683c70ca2057c1e0864b0392085c37e87d50c8615c40c48307190e31ec3968b1e860f0b747c186510c8615c437e82170782192c1e681c9078e057c0c4835b040a1e540b283db0fae1f543e987c9060e32140848e8f0a462cac35b435b8fa650b458f8e98860f16341828205006e1f24328864b190a17a41ae8c2302121e9c335866912fe261c3f887f712ce21643ab81b70e5a354c7438d171cb201a4037852327fe0fac59f41898faa1f4c3e48b9316ce2fa45f58be116760d6c2f483070afe06243d342178f2a04dc37e83db0faa1f4c3e486510c96190c1e683c70782072410b801101fe040c685815f1a0e2d9c5f48beb0bd20d743d3897f0fe2259c57d86311f060c1c2b88be1167615fc3ab4afb879a0f1c1ed81370f2a0f041e58651042e004407f815f0c9607246858d0716ce080c3e98beb0bd20d740b286fd0f921e9c4c387f710b206dc081865507720bdc5c286ef003e199407e86a515f601ac6864d0b8f2a04dc1ed82170022040c07f87d50fa60f1c1dc8f4d1eba0f5c6858f4d05ba3e0c9908f489a0f05141e083db026e1e5410b801101fe040c683864b079a072437e80370faa1f4c3e486510c86051c5c286311f0604742b88e991d2e31ec61181070cd637541088d16970b085c3ea87d30ca2192c1e383b905ee1bbc38f871d0422148c5c28ec09a0f1f543e983c707723c7c78d8f3507ae341c685c63105ee1bbca1f84f50e39341e16e82e71f063cfa677c205062616340a994510eb532162f4835d0f4e06d4641c98718df248c42c4c2386265032608c6ef0cc92f9e3eb87d50d052e1621b804a96771f54a184b2b87d6103a10bc217003a506a58fc11d1ec91e5697f8794915f22bc6418c5702e6302a457c8af19aa05a471e48679dda3df40d28f368f2b192c32187950b9e1f4c37887f38d2e1e4a3cac7f30fa61bc43ca47f385a2192c1e083cd038e1fcc7bc8e3d0c860f341dc816919aa07e43fd901d0b623bac0d28f348ff70f6c08086f325b50b46595833705a11fce3e98c891906315c3bf8b2b05a30cc47e541378dfa192c1e683c1077204dc0e387fb067e2d0c5a288670fe60b440608b1f1906315c605817316552c7e1e083b9067e2d0c5a28b3b163d1fce1e083b9067e192c1e681c7006e1f5c13c86d30fe62f9c71586c11dde2e147bf4be78c960f041e681c707720cfc3f987d704f21b4c01b8b2b02da39ec3608eef170b069479c47f38fae09e436980370fa632246378c8318ae1b043f9486787820ee419f8b43168a027c3e980c3018a0b444338c891816320c62b877f02e63e125a2c7d306fd2d0e3e9864b0c86173c2e586970df21e4a433c3c107720cfc3e9886706fe2cea433c2030fa61f247228e3d19aa17a41ae87a70c0e0e0c0b4898903c61fe63fc8866967722bc595cf8506663db258fce3d28ba3352584d3630dbd2a1621b8048915f05b40b38cec8ff704dc03142d185a2308a3f9c77f20810b463e98da31b2e4fec6b84137806e1f5c3ea87d30caa192c32183cd07960f041dc806101f2072409b8d0d0962504c35b82110d5e4fb432f8697093e0a541a08683287218c43a082d1040e0aac3f9806b1dba3b7c1728ef48fe700dc3ea87d3190e322462b8c1118de308c183835306ea19ac360936485a300dc3ea8b45163e2cac33582231f3904de1e0864b079a072432a83cb00c203e40b2800507b600dc3eb87d50fa6194432183b908f63c5c09b93b70ff61ac43f9871f0de21bbc340840f0b920d042b8819b026204e4318900905a219a47518ddb168a321c5f485e906ba041c180858b00461e3a168c0370f922cec6308bc51c3636fc10382ab020e0b423fdc3db0caa190c34a849f08191fce38983db0d4a19923cbcf9d206a0b947de41378c96195423d8f1707820f340e486fd07b61f543e986510c860f1c1dc8725286a0fe438e8211086e10d437881630b920d0409b87971d463a3c5a28d1d17d217a41ae858702120084187878e8f2f0f341e3865102c600dc3e987c90ff616341898797168e1fcc58f47fb806e1f4c3e48bdb170a2fac2c283110fe719ac5984797806e1f4ca0f8d191a2a347c683877f02123d1209bc0370faa321c6088b09283e2d9a01bc7d70c960f341e08137006e07246424689886e011a1bfc6970f2d00de09b87d70caa0f341e583c707820ee401b811706fe03f49bf8b4317ce1a24686806b1d66051c76c46898faa1f5c74f83cb07720f041e38037022e0dfc9bf8be70caa0f3409b80fd16861f4c75086890dfe1c047468dd9276e397ca1380231d6601a4a1146898d121f5c1e583b907820f1c01b811706fe4dfc3fd8be68d13195409b864b08f61f543eb8e9f07960ee41e083c7006e045c1bf937f17ce0c4c2c683cd01fa2d0c3e98ea106ba17a410187c90ca2190c37e8f170f4e) (ReplayFast.packedGroup 6 0x1f4c73284b5003e1f547518589022e08141898155108e22e446b842f07be1f24422892312de1d6c04186510c9614144bf45098fa6399400f8083079a190c1dc81fd19e2515c5f588d320663c342848f5e91a71f5c3ea94068a13076c10087d30faa3a8c2c480370cd212d404187c90ca2192c321831302363a642ba87270eb225a44b6896f12d6252c491891d11a6211431d842f02ae14241ef897f8a563a424a2c4a1052e1f4c74080371b461b043e98e810fae368c36980a51e251fde4918820842f0aac25c80e6826f07f40ed8cf08107020c33386fd0fa61f5475187d70f92085c3fb813717d60c4c2c6875b12d225ac4a3894527fe1a0a4a2c667006e1f4c3e48deb168d04de041940b026d21e6491894d1bd51fde04181370fa61fdca058bea8fef019409b801f0106199c37e87d30faa3a8c01b87c9040a0c4c2c6875b12d225ac40e87f7128a2d1a3fbc7d5026e020c10b87d700821a0a2d7c5751d3108563ea8214826f020c33386fd0fa61f5475187c9079a195432883c702c62fac10b85af022e33bc3fb8453026e00643f5c7d317d62b8c1e686510c960f0477d81c51912042474885230202158400887eb02791fde3e987d51d460f341e3865102c62fac2c683130dfa020c33387c90eb625bc4918845040a16bc08b8155042e259c4c088db15c6195432583cb07820f7c3fb887907d639e44bf81c901fa32245a393f90042377468f80db8422036a4bfc03709621f4c57183cd0c960f040328efb038a32242f3846490f31f4c57182170fee1f2437e80830cce0f341e3865102c62fac3ea8ea30b5e045c677864b07823a441fd8109191207140e4808101fe1fc23fbc3ed07de3e022d7c2170fa61f5475186fd079a0f1c328816317d60c4c04186670f9216343ad896912d6251c3fb843517ce16bc2048e81006e12aca0d80830cce1f4c3e482111aae0a9436f45af8fa60f341e3865102c616bc5f547f7842e1f4c1e683c70ca2058c5f5865508a63c5c3fb48678faa1cfa3fbc6510c8615bc2d7c7d506b61bbc39f435b8fa60f1c1dc835a842f1f5404182158fae1a02041c7d30faa3a8c5718037079a194432583c7078208540e281c900be16bc0b18beb042e39943348f371d8e008c0a38b471ebe020c70742178fa61f5475183cd078e19442d7816317d6163418983c10c9608540e48065038a017c37e8ae3006e1f2432a845b27d20f7c78b8011046e061c07f8cf11d3a085c39386ef0eae1c744b383eb130239e446d84b10eab176423245af8782192c1e682150392071402f81650dfa1f4c3ea8ea315c600dc3e486510c860f1c00f8013002206140818237030e03fc7228cf11d3a057c10b83790402181c5f587270dde0c4c2c687570e3a2594291898d07be217458f81e11cca046c21b8b2a8a77507c68f42158fa625fc6ee87d51d462b8c01b83cd0caa19441e583c70a7616bc0b1845b17d63994a1786691d762d1c79b87551d8e04dc07d8027028e017468f8f5f0202085400845af8a761f4c4bf8ddd1912080c37e87d51d462b8c01b87c90caa19441e383b9003e16bc189858d0fee19a43358e651a3e114401d8041026e2d1c03282ab097203ac410881f1246252c4b788430eae0554393811710ce00443f58cf102320bec70848678016084404947f78fa61f5475185af0b1a0c4c00f853b1912080c37e8ae30f920f3432183b91e6e1d543ad810912de3a44491884502aa045c3fb801310ce004408184e303f23df474e816919e1219e3e987eb00be0174678941d1ef91fde3fb87d30faa3a8c2d7858d0626007c64482030dfa1f243ad896f124621140aa81170a761d547ef8f3715c61954328813710ce3bb42288ff7020606c47328415285601849fa47f78fa61f5475186fd0b5e0c4c2c687c90eb625b44a58879003e00dc68f82a9047d16be00f853b0fa6322410186fd0faa3a8c01b87c9079a195432883c717d6057c2d78451007e010c09b8b471a3e019415584b90cd60c440758755104215844918e9912de35fa2d7c7d30b5d1d563e986510c96148c3fb8e908a771f4c29d85af9cca00dc3e987d51c163a8a29dcf170fa625fc6ee8c8904061bf43ea8ea315c600dc3e483cd0caa19443258643078e14ec0b1845917d604dc189858d00361d5473c94190962179c1088d1f0cd6507c79b8ec720421d6c5a3814712d201ec7af896b0022247407f863b1efa16bc2e58e9c8eab1f4c1f58e9102123cba29dc7d30faa3a8c29d83110626347c0218bea8a7710dc00f8f170dfa1f4c3ea8ea3006e1f2432886430eaa2fac2c6853b0cd6347c0208b47055612e459d87570e4e15b474c8b3f1cf20fac74881091e6a2bec7944b3f8406179c03580eb1046207c45c894b124a210c31d854302a92cee01b84b905561f4c3ea8ea30b1a080c4b4896f12d6248c40e884501d6055c03581091cf20fac748453b8fa61f54751875517d6163421b801f1e2e080c37e80370f9219443218f3720421d6c084896912de3a444b5892307d624744228e7902aa12c42f381170a762cae2b78e988eab10dc00f8f1704061bf43e987d51d4600dc3e4803f00862d1c68f82ab097219ac8108ff715f640d43aa86ef12d21c744b583eb103a39e403580ea95f71f4c32886430e4e14f42b68e9892ff1f4c64486fd0faa3a8c01b87c9079a19441e382c9061a)))) (q (q (ReplayFast.packedGroup 6 0x19ac7328d1f08b20fac1f78041003e251473c8011168e12c410380e9104622e4492852509be138c74c8e9d0bb24f6206dc1b3011e027c3e987d51d4600dc1e686550ca2192c1e0805d00c2071c644820303b219a43358e651a3e1164020801f128a010c5a38beb09720c4c2c680e9103e252c42181570212041c74880db1bb906ce01b87d30faa3a8c1688e650cd2020c57186510c96076400e83f90022505401b87d30faa3a8c73286691efa3ef43e983c1077206ca168c08f0fa62b8c1e083b9086e007423f801100c20cfc72282d116862d1223fc0830fa60f34328864b078e0f043f580ff0206057c3ca82db0a4a11fc5f547eb81061f4c1e686510c960f1c1e081630f2a071416d894917d507667de808f0fa60f041dc806103b106ce19f81b28a0f020c81987d3078e0f0479b82db1f7a0b3c6ee41d9867e3df40d9c3311c8904de3eb87d52659023e04780830fa61f547518ae3006e0f3432a83cb078e0f0409b8b4701f603e400a81b31cca19a4a04897f07ee022c16d82208367020c3e987d51d4600dc21b8441008225fc68f866b206504de04780830fa61f547518037079a194432583c10366005409b81c91912076421b84410a5625fc74890331e7a3bcc086866b00d2377468f82111aad07663e981b3003e00dc25c808f07fa1f5475187c91cca19a42c4842d10f2235209bc01f006e12e41558207011e0ff43e987d51d4601940758823103e22e44a5892511ae210c09b8e650cd216242164137803e023c04187d30faa3a8c01b87c9079a19443258643077210dc220852b1d2216140ec897f1e2a40cc7f1866b0a0e347c31d804317d61fac189813702a925fe3e987d51d46020c328864b0a563a44284c3c7078221f20eccf3d1e4a37f427d853b1e6906ce04780830fa61f5475186510c960f1c1e081b300ca00642848e6503b23cf43ca84350a56234e748887d8e06211e16d8ddc8f2b020c79e87d30faa3a8c328864b078e0f046fe82db1bba1c0c74885250a771bdc97b41d98fa601942848e65079a0f1c328816317d6034c04780830faa3a8c01b864b033a32240848e910a5610d40ec853a8a131f4c1e683c70ca2058c5f580830faa3a8c01b802311a63b344238eb683671f4c1e683c70ca2058c5f58083006e192c1e081c910fa322408481071d22377429581b300d201ac6ab8e7904220fac68f8be70f2906ce1ef87d30faa3a8c01b8eb311a600847328d1f01b70fac06d408f8fa60f3432a86510c960f2c1e383c1036603ec5a3808f02c607245f58c8910fa0424748897f27764fb4284497f811e1f4c32a83cb079a06cc07d8b470faa3a8c01b8e650cd208547868ec701aa3bb243eced91d6e035477c408f8fa62b8c1e686430772023c67881fd03f6211600c8efa811f1f4c0478c8900ca19541e583cd036603ec5a387d51d4600dc3288643078e058c5f58019108a0f7c4698e6512fe008468f81d91df2028c43e497f83661f4c32a83cb079a03ec5a3808f1912211432880370faa3a8c03283c702c62fac1ef88d31cca116400c87d71d6e076434148d38b1a12e415582070cd2008c075842f104622e446b48458fa60f341e3865102c62fac04186550c96114c2958e651d22008c0848eb6811f1f4c5718845282e0044047808d11a6355a422c7d3108a399432a83cb079a06cc07d8b47000e020c3e98ae3079a19443258643078e0f040b181c517d63bec0818187004614942b78e9d1d8a3a442688e98908b06cc328865508a6006c0ce87d3079a2b8c3258643078e0f041dc8163038a2fac77d81fd1e3633c408c82f31c21067604187d315c60f34328864b078e0f040b181c517d6017c0088103033a0b6c23fce91021637720d9c7d30faa3a8c5718037079a1954328864b0c860f041dc801f08fe199c334866b1cca347c4a284510086010401d8beb168e0814189858d0972211407594611042208c40f89231172252c45a89251086055408b81fd19e2046c74c856f036607640e289698206232a0ecc7d3191204240838e911bba0fac108809c83671f4c32183b9079a045c0fe8cf10f92192c1e08ed7039207640ed8c89075e06cc31d48458fa600dc3ea8ea308fe19a4732866b1a3e01045a3804317d6251400f83cd0c960f0403285090d7221140e48c8900d2041c6ab82111bb9211601b84b90fa61f547518beb0b1a0c4c10287c902ae2114491894d0db5252664481071bb911fe23f87d31292092468f4949845a2f9a469c7d30fae099c35b45af8212178c966447f88fe251401b87d30f9219543218f0d1fee234c2d786dd095621f624d8e808b5f11fc4a2801f0fa61f547518949129e252c45c887d0b5e2fac0218d1f062208fa2d7c84312da3aac7fb87d30faa3a8c3e486510c860c4c2c6875902aa1c9c2a281170b5d251601b87d305520aac68f8041168d11fe00f80830fa61f5475180370f92399425a858908fe2fac10a90331e1a3fdc79b8847085e2354491894d11a61b7496382ab1a3e00f45a348d38fa6195432186b909021284740484781061f4c328864b07be142c4bf45098caa190c1e583b9128911fe3ea87d7280e11fa282cddd0e063a4223fc7d30faa3a8c3e483131cca162400f8509022e08140aa8845124600dc25a88471172235c2168925129a19543218f0d0a0a18ec23f8e8109421ae436c4505806e) (ReplayFast.packedGroup 6 0x163a1d7c8b5075d1fb645983ae80071fb40014d0f8f9a18143bb85db1a1d13561eb84d489b30f5c26c494587b24c720efc20103bd078610081e083c708040f140e9840e03a2203c3d5080d079610081e491a712d4469485d84162172046c08d1289219e30b88668e371f4c38d4dd98faa4e2a43ec20f10f9208e1078822811f083404743f9803a0fe20ecc35703b1085e103821688ff177423f4da38fa237aa6cec3d92769365e2cc93ba9b1f08249ee4d8d89864eda07ec20f01f903de10780f681f7083c07d43f787b20fda07cc20f01f1070e10581c28383082c0e041c78416071a0fec20903f907e610481f88ddb1f5c37643f587b20fd21fdc3d907f513be1ee84ee89db0f7427644eb87ba13aa6c5c7d1258d0fce1ec83f2881f0f6c207440d87b61032278c3dd09e113ce1ee84f282c708340b1415d841a05720afc20d02bd1dc63ea87708edf1f543b7476d8faa1db23b5c7d50ed51da63ea876883ef08240fb41fb841207ea3dbc7d30f6d115e10784568f930f643e44795841a1e5243bc96b10ed3616163889b04c522de1d7863b273e22da456c8ad075d360e1d788b9116d35fe163826511374dd444d4d7783ce032a6b9c49508212e1602e80ed012d24fe07f81e727dd128e0308b84893b197496a893e8533128c320849c85270a4c1da82988d8f1a3c3634d7187aa06ca448c98d1121357e80c853d2009355e00b845899f733ec7834d558d1e403a6a9c13b0e7a04f2168c7d305a1347e7df82e5207d34760098efa88074b9c20148179156205a684cd091f55346e3a5873297d31f5c5f48d1b0cde19ac7244d1b8fae1f5473e866d1c95346637f8d8a92bf25044af4cf78fae1f5467b8d850cd6360a67ec6550ca20fb42284cf18faa33c25f4c7d70faa2fa267dcd19201d33d696c935699e333c467d8cfd0cd233d268cc4811fe5345e1ea84029a2b40142d88f789a23192c32185cf020617225a1cb43167e1f4c3188b430ef23822687c5b30f86244c4918994968f0f545a34afb8fae2bea686c7d31cb239543bb8e5692ef4b3c45e47e38f0e1f8c4bb4cf18fae1f546784d0b9f3e3efc1718f609a133f2c1718f6a9a0f1de498c4cff866a4c6263dcc7b1e924c3c1738f8899f719ac3368d7699f31f4c6808cff0eee33e2678cd9919f619bc6ba4cef81fe079c0a14cab96561f5c71486bf1c55321e16e930699070f549744c7ba61e0b941748f4c98474cac1144be99a1e34443348d0897cf0b8c98346c78f721b1a43cc7d510f12e4e3eb87d51b0a360c3348d7290f321e45c9872b0e52357a5c9c7d510f218c43968d8e970b079c068493d92ea24f23cbc3c707720bd43cb8630968f4d441154931926219725a1c7d30c6237943bb8de8967f1e0c3bf8082967b0cdc9ac4b3b8106365c3bf8d7096531af459480a319552cae36286c1006d2c9e5938b3d01562c5258fc65d25c6100a57dcd731c9a1afc724497f8406042418781569293008c151806928c11c463888664928b0db440f48d38fa20aa433686de8393194c3238369039121f615b80f890f3358c9808d8c90e74b4412f4457899a0afc07d445588aa193c22b48678976126a42ec0130385211e26185ed0cb11b763e886dc9047132c07c471b8e3617d43db48218fa60c8438b876c903f082c0e447eb86ba1e923f0c6f526f11f2600b94248f2b04cc18c808e8a13164c30d84bd0cb1141e34a86d48a0b0f84257846a89cb18eca2581e488ff080c1a8816d03690f362c0811b02a50d6e103806b0bce06e211bc20306b201a40dc41d98f9a178438287a6838b000c3f08176833b0c4c2c680db8c76511c0a9408f8b2e057a041c19d0032023c02e809f0fa62b8c01b83cd0c960f04041801f01da00445a381d9040e0aac25c80e9191220640e28185046e061c4c681651c8a33c474e885d06f2181c0f1408381060f1c1e087d30ca2036c325852b1d221f54751887d0fa60f341e3865102c62fac04180db0c9614ac748801915c60f047668f3d0212051c6448f631df60712168c6f50f25076606d80830fa6194432583c7078214ac74881d9021a211a0ecc7d30106194406d864b0a563a443ea8ea3078e0f0443e8f3c833b1f4c0ce83cb07724fb41488da31f2a0a0c807419d8caa514c06dc08f013e1f4c01b87d70faa1f241e686550ca2192c1e583c70782036c3338137003a067402e8061038e322410182d101fa2d1c15584b91bd62534491882101d2085c0358e7903b2058c5f58023021239949dd8e9085a3112c34041d9811e00740ce805d1db2020c79e87d30c9601841e083cd038e322406d81370faa3a8c32a865107960f1c07e81631d6e2d1c5f58021004601ac0348d1f1cca39e46ab93bb042214120cec7d315c6067400841b390e608a20cec19d01b6020c3e987d51d460f3432883c7078206cc79e844b02c62fac0ec88d2833b036c3e983cd0ca2192c1e383c10366112c0b18beb03b23a440848c89033a07220ecc0830ca2192c29284e509be0404433835a8367085406dc08f013e020c3e987d51d4600dc32a8651078e0f040d980db1d2216140ec86690cd6399468f84590082010c00f8945168e2fac10384b901d20c4c40f894b1086055c085884683b31f4c06d8e910faa3a8c04185092065036e28380db0366023c04f80830fa61f547518ae3006e1954328864b0cd2)) (q (ReplayFast.packedGroup 6 0x3fcc96486550c8612643eb87d50fa61adc133943f082634447ca828319ee0984595888125c24b3c202822b0a5a1cb439f90189a231a44116941d1f2906560ca901c92bb514ca2b900f07b2195432184990fae1f4c328801b08ee1abc1fb869708b2407498181959e0e25741438194868b503c4c941958fa6361c6c483c107721de43bb8d691b020d146888195002136663bc92de96572cac3eb87d51b321af46d054578caa514c32184990ca211446a58d4d15f535d634b93bc9a9b40247f984191fad352ea29900e99e32cac3eb8d4b0d7e35325f4ccf116562fa257dc7d715f62cac6ba86bd1af5515602a8260a8a71f5ca32545186361dbaa26c207123224243fa884101d20e940ab544b800a03e407b82bb0095511e323863f0b3a165c9e054438bd6173aa1fc01d07ed50f61c981faa877010c1918162a86716642c8840aa8630404277542f8df2171c08184f08ce71d2c339542d88261a12a15d2d3259550a606880cb284f0ac407e5425802a0882a11c14500953cfe1988f3ea83f104c2074eeb8a823baaa0ec28326b9506e34593b0a8330b94114541785d208a2a0ac52d282713d4277540d8b8e040c7fb4ef984ce3be2a05c3bd07860b6aa04c2e7058d25a61ee8968a7bf0f749ef540783f2034297fc26725fe0872112c2e50449500e27d870aa7ff0b9416153fb84c2099c10e822d044d4fe621b824ca7eb15b409e53ef89f6448a9f4c21f043a0b2413382c3113609829eec59d02bd4f6e164821ea7b30b949e6c229277f08b47e753bb8492087a9dbc95f10dd3f3e7e7821e9f0315047c053b58a7a10129d9c4bf08194ebe18e824ca75b091c9cfc2d7043d4e6e2d284d6a723131c43e538f80324bb29c5c52d09a94e1612484410d094dfe26a937588264d96296840ea6c714b42034f6188963d8299ec56127c2103c25e840f1fee10f496c409da67a0b1204cc09d000a02629acc6f909e213bc2a792d8a6a312347b653438bae0fa2999c01300954c8618d876ca63b098c987c89b05893a3e21b840e85fb13c427580070a5a3a3a17cc2fd07660be2980c33126194bfe116935ca5ef0ba42a28732a5eb08d411452e98a360fea125c24b0ed94b8e81f84f0a5b713242cc8450a5b316ec2e08658a5ab006c1fb52c78a364106277903f800e0fea7fbc6f909e53f7e3ed83e49f9f0b241614f898332082c0de86589f0b13fc26a4f838eda1a0a7c0c2e9024d3dfe00b843727553df618988b69edb10c42064f6b886a10327b2c28725ad3d8600b93aa9e9b12ec1fb4f4985d208aa7a2c833024d3cfe1728d7e9e7b21941d74de99bd2258279cc28104553cde21a840e9e6b1a1434083251e5316543b64f2587b2199278fc41309ea4eaa78dc28104c13c5620c84049e27383c3e24f0d81da012276cced907f13be6116821c9deb1d2c3844ef39bd21972777c4051ddb4d0c26a4eeb828e049476fc83726913b763f4889d05853b6e0f380c89db313d426a4ed792564c2c44193051c953ace19d8eb29d9b1bc4763c6990f353b16161810b09a93aee16782c29d6f131c07d4eb3867a0f3a755c5fd06e2207a751d2f907c53a863848e9f923a225223ac47507f53a6e44f82c29d2f0e440fe4e9585920b12747d3ab08261012746c2c90e413a0620d84049cff11f42084e7d89fe0b3c73dd43d09a91eae37887ab0f31397e13c86d70da1396606a92fb101601d272ac05f00360f640084e4d87b24ef2725c3311c930b141318e458592099c1104e3f8e9638f6494895b0e6538ae34c8e2987b64ef2708c4fb09a9383e49089949c170b743994e09803a0fea6fec74b09fe1c226f5c3d7000521161ed88449bd323dc26a4ddb803a0882681c7dd19f74b842024c858e0a0b12598c6db1653503c48c4add87024e3a542c3dd25e92636101939a93030dec9e64949896e25224bfc6c516510676102819c8313080c0c449758f9a2cc24b9c3d7287d25ae1ee93ae92bb1ae467d45af8b0e16ba4a9c5e315b925461018c84929701849d64941a77e4eca49ac58712fd24ce00b8a84879b08141e645058bbe14123f5c7cd0fd524be3e78d0292471f44a2649178faa4f6a489c31705e522e63ea938487d30f4c1f4475b8f9e1d6a3acc7cf0eb106de10181b6836b080c0da41b9840606e23e1c7cb0f851f163e587c48f831f2c3e040e3840e038a072c20701c90f8e1e983e287cf0f4c1f343e587a60f923abc7cf0ead1e863e687a088030f54200440587aa1012075c20701d5039e10380e68db31f4436c46df8fa21b7a0abc20502ad0546102815082a708140a94155840a05523d1c7cd0f451e9e3e687a68f3f1f343cf47a58f9a1e9236dc7d10db522a645c88a8912722e4449485b9172216a476c9231225235649188ec9157248c46a486592462192001c8ab0005227e455889e907722ac41d482f915620ba402c8ab1009213e48b884e9073245c41c482d922e20b2406c9171019200e48b880291d7252c47548df9296237a446c94b111924164b5890491ff25ac47f48d192d62342453c96b114d24364c0890c91b7260446d490b931a242a492c94112a521364a0884c90572504415480b92ba202a2c7c9750b1d247e4ba89348fff25d43ff491d92e6254248dc97312651976497865c8c77249431d4919923e18ea484c91d0c7522d648d863a9167246431d458f9212) (q (ReplayFast.packedGroup 6 0x2d142d2888711ee1364655c88917252cfe34b87d70fa61ac435784771dce099c01b82790652015400e825d110222147da891f260a19dc1628a97845a4f6a1f2c3c107721dcc1f28a9706822cfa43cc03704f21f5c3e9826504be015413388791dcd2d0e34a8664967f1a4c01b82790fae1f543e98b4320321d2c59f87b9201e1a549f686b108ee099c7739455110624ac547877915bd2d0e5a183d7200a3c5c80a4b438d2600dc13c89310fde40544ae8b4298f70f5c80290191e2e1d2c80a4b438fae1f4c35b83eb28692cfe3ea8b431c852a5e1f286670caa19442288889806e1f5c1e583b905223d5414747758fae1f4c9fe44d38fae1f4c32a864b08f61aba1f2c3e50eea3f5c80c874b1ca23cba1f2c77507ca0f6c3eb87d3081e222434a84d30d6122263ba87d52032403c3a587b91cc5134ea1f86fd0ca2192c352866509a60fe23bad0150ee60f041dc888907ca2cfc379840f0faa1f4c38e84db1e2e2a5c3ba4b3f8ee6192c32183c10772172459f834118f52cfe3b983c1077222261a08b3f0fa6222263dc7d31c2e39743bc8e5a9113386c3bb8e1887cb0f9463d92c9006e09e43eb87d50fa61a4c49890190fde1d2c7308e630f721de4807825f0d2a222263dc7730ca2192c32190151e2e17242b68d0d1727357c7f943e587ca4b243bac693006e09e4493893125f21fbc7eb90150eea099c12f8b4386663ed23bac7d70fa61adca1a845d09ea0f8a1f2d019259200dc13c87d70faa1f4c3a58e611cc61dd43bc892712624be43f7825f04ce1adc1f28fd6868b0d1436d4b3d9dda101a58fc419163d2cee348945487cb11741f24a858512089a436c8bb07cd064e0c988ca806f00dc5c946318506089a01bd453006e403a1e3c01904ee0884328864b078e0f049ef82db0a4650d2041c03501f900ee34588b4806f514c6aa8037010600ec80c8ebd05ba3ed47eb833307a64c1a01dc727078e0ee417a803b0ee60f041dc83410e4e1ee4a29864b0c8618c463d8a850b9221b459d4037878e0ee459e872705ea00da43cc4770d6d00de5c98b3d10f200ec1ed80830cca1a5c1e083b90682514c3ea864b0c8600dc6558fbf16860ccc2e48de71e2e1d2c81e4037967a2e4c43c803b0f7221b401b4b9380760f6c04186650d2e407259ec03b07b6020c3328697203a406401d83db01061994346808300763af416e853b1f6a401419983d7260d21e601d8137201121b61418f948f2f4dd433b46fb850608aa335c3d71dd5020e7ca8d4b0506020a269c4dd0a49020e67e803b0faa194432584d30106368437d853b0dde21b401d8137201200de09b87d51b4200dc1e583c70cd51bee3ea84d31b4200dc67e803b07960f1c37d8fe5026e19ac81a46fb8faa134c6d0803719fa00ec1e583c70df604dc3cb866b8cd619a468093f91af521b67f185211a311bee7c583c707720bd473b8fac89a733f46a587d70faa1f4c328864b078e0ee426986f10df21bd417a86fb1f163eb47f285211fc60b9459e8d630dfe359237dc03b026e1bd43789015078e0ee417a8f950faa3ed480c900905ca1d2c6b144d399fa00ec1e383b909a650e437d82f505e614ec208840f203a3f5c3e987d70cbe1abc01d83db28a61954325864307820ee41f6849f0b9207741a18d151ade1de46ca44d399fa352c01d87d70faa1f4c26988790a5a15ac2b08b931ac635846b286bd10da356c7f58409026e347c6ac4879807633f43e987d70cbe1abc1ed94530faa1954325864307960f1c20888790e8a103c7f290471f4e10dc1f681371da2093424f9035046a07742e78cf89727352c01d856b17261ee480c4b939f56411c1728fca90db352c68583d70fae192c32187770b9213646ae8d9089a733f46a587d30fae00ec3ea864b0c8621b429d86ef0e8a341c5c98d0909a6366c3bb85c91b21134e684852d0fae1f543e986bd09a6367c6c384090d0235e43348f9d1ebe0b8c7de44d38faa192c321877709a617246c94b939f863d8c1718fa289a71ddc37f8b931f720f5c2698d5d91ee33da5c9c77717263d741718f989a0f1f5c3ea87d31ac635846b286bd1ab610243408d590cd240ec81090331f7a1ddc5c9486d8fae1f543e986510c8631ec6b18d651a0e1ee443c8feb0ae2137478b886d1679341e63d90471f8e341c7d34d1f8cd240ea59ece010d7e357239ec2db043d1bee39e8b3d0ac21bea688c0511cb1342e81587b9205d33f61ef87d30fae197c35786550c964ff423d4cf78d761972678c33300aa3612655cf9f05ba1f5468f8d0b0ad61d125f4d32709ad2e4e3bc9330967b0f1c1dc82f6965724a448f86768077514c01d900e95f74b94114486d8dfe410a01dc03b0d221f543eb8683045a1a0496487d30caa19441248f9508a60a0c113887110da220c4ae86b708ee3b9c02a87e892bb099c13b94551dcd00ee96494530fae1f4c807869112ba3b9c02a803b0d62099c7ca819585064b5a01dd453201e1954321849907820ee434b8cf70d4a00ec678824f068232aa01dc697203a2574773805528a6403c34890092592195432184990fae1f4c01d8afb17262cac33480371b32366a01dc65528a6190c24c9457201e33dc3528be90d2e407434883d92592194422c803b008206540668061167a3de25f4d00917d233f410e4cf7a8ae197c4ae8ee700aa514c80786912012) (ReplayFast.packedGroup 6 0x192e325889ca6b31f9c1634eb1841e08341168021009a3ac27f2c4c11fc94d3632f836706d61ad29a3c01904ee08820d9c3d3083606ca99ec06103ce24fc07f9335832e4cc62f8881ea637110420652eb808a012c265887ca5b33e441748f58a5af0c5410f52d5809601142c984cb079d4b2624084191a2d411e15584b90db915de189858d02aa517c07445738aee18fc2b9504381420e0c0f2503d87b612f424d503b87a6498281ad341071a07ec2ae861909e540ce2cc8591081d40be31e8649093d09ce13a8271069109be1378273069140ae26a9021a66a0f9a38dc36b0e3540767da93b30dd940661598ed91f6a103280acfb50dda1334024500f8ffa00b2804c53f09a9401622d840e9fe74364926848124813fae26080fc9fcb0ac405f80f89e2f13ec78b4fe38b3e166c1fc4fd7921616d27e5c615079e164c2c883f89f1318547c44fc78bf6207a7e1c5f7103d3efe110831d04393ef600a824504393ee600a8245043d3ed626486ec9f5b17cc1e74fab843a0d9c10f4fa78ad604fa7d1c35f04413e7e01e81629f3b1d043a385950ee1203e01687fd101d3e660a3802e9d833b0433b4f958b4250ea7c5c41907cd3e262c988469ef3514439c86649ec70e4409c861d03f93d7e15a836106913d7628583e69e2f3c5c1f44f5591f21352797c05900053c5e99a84d69e1b14fc9a24bd38682065a5bcc20f041208345e98af301462de2783c3d503653bae00e836b0d4e1c6c1fd4ee79db212fc376849905320afc30f80c89db312fc36582b30dd93b4620c86751a2e3b069ad89389d7b196c3ee4eb38c3a07da73bc83b11990ee634983b89cc7051416e813e901301d401687ff10112bee1718afa9cc3017407680130fa6396604a836d27a13946990873926f1390e39d93209c8316543b74e3d8b22136c2b84e1b8d324ef2700c1010ac61bdc27748b9864a22e26f3c1070b02054a6d0c5e90d164d9c3d28337036d367e097815e9b37168c19381629b330afc07e4b93846a19dc5c982289b2b168c0af4d938026207a6c8c15f02c61f24293852b0202158c37b85eb09e536262b584109b0f168c3b84d8588ee4b526c0c6e10da135ee37086b2806f00dc99e4d79806e3e226bbc03726b135a601b92d89acb00dc7594847806e211a284c0370a11358e01b93b89ac300dc9e14659806e4e9a1e7c0370cb10d2601b83ce868f0d1c1d883488fb71f6c1f3495d92ba33aa62ac16918a9357e77c825e9abb23dc4aa4d59913e0b126aac22d043d35361e992f09a97184c1c393c89a3f0e1c3e24d19859e194268acc0102322d7a686cbf502362d4a685c2dd0a5a39f2684cc6719b6059c7104d078206171c0cc4d0197de327c0b68c9299fb03b40234cf9842e1fd442b4cd5a81e25b2655c235044d321e00e821c8367151417481b299031fbc1314c7b809e1fa25c2c0611aed2d161e98930967f15ac17a495d9c76059c6404879866635fa3ebc56109e51f5640880b08fa7004c5c24775a73a242224ec49d0d8d195627d83e68ca34c2c98282c28c9723041f3464380b202c229dd32b2649134e1ea92f087cb332c65b811d16dd0f1e97c83e887831ddc66a43b986664c1a168c2e71c79085639387c2832707843fc863a826f24744934037842a40243e983c7203a1a5c1689019006e1e4c1bf86f10df2169480a8fb5200a134c26c88f112b6346c1728f94806f3ed419482d120320f1c80e8697006e09e43eb87d307820ee419f81930cc61be435786b1200a0f94348900f168a11f426981371fe63e541728b46826f134c5a28267200a0b4409b8413006e09e432a86510c96190c24a840f1e0e15c402c80ff04ba14ec443847b11ee3b62269c2d11955064e1e3901d0d2e1f4c3c88f25078e407434b8215201204dc6a68fd709a60f6c21187d503250f961eb83c7203a1a5c495888310f21dd21e3c3e50d2600dc13c87d70fa624ac44183c712ba1ada444c0131e190f1e349892b11060f1a29dc215201204dc23b805f1a9a3f5c1ed84230a751f560098ec08a774fdc76043c78d2600dc13c86550c963ed4199887904ca4bac23d80591ef20f1c78343e58ee6085480487d507820ee41eb83d3259240147eb853b18f63ed41a08333151d0f2e3fa8862842b04dc2098214826f00dc1e5888907ca04dc1dc8291168a11f413c8f95269a3fca1f2c3e5201122261f290090fae1f5432a86510d061a04444824908a525ce99a84d487cb0f94168c973167e3ed467c901505a24c6c80242d185a240743498333006e09e43eb87d50fa6321c3a2852d0d62099c12f8887110a23dc98284d5058a1c143818e40990f0f5c6434cf98faa1f4c1e083b906520d0419f86f50f221cfc3a085a50b8e14b416e932920092cfe01b83cb07722cfa4b9c03707960ee44b98b3f8d2a0a424b9c7d50fa61bbc38e84f5167e40144b98fb497d32fa41624b93a6a624ea5a2c7d728d12cfe1ee866487cb2cfc1f2901d0d2e1dd63ba84d2967f0f9480e87d30d2e40641ec87d70d621abc23b93bd202a1d2c59f87931f6a1be45a285a51dce1174133803704f2015400e8cf904c21a448079347172623c447c891f113e19dc116821f059233f25c9d00507ae0f6426c84d7172613d424a83f91e0e10dc72c8ec099fb4ffc7ca4cf98fa60f9480e869720320f649de90150e962cfc3c986f9200a))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc11b92cd10aa31bc01088411a0a054c45c81cf18fe1f3c1d7488fa72a31fc37f8e2f041a2ee41898eb1041e2cd43808d4700d20a8c37e81a72966194c326852b07d609b470b94ab111d4e5637e820f166a1c046a382a303a638dc3e681a7041a2ee4a598653078a07fc3b894af122e19e46828e17061e52ac1d74eb18dfa083c59a87011a8e0a8c0e98e3700d208345dc8653078a082c7108099272a31fc3b889170cf23ac46825395841e2cd425987011a8e01a415186fd0ca6193437f8e2f0a560f7c9ca47018dfa083c59a8653078a11a44ae93a9054e0aac6828e37122e31fc38082111b694ea6234895d041e2cd41048ccd0c8a195c0e98e370d563884259806b27521fd4073809f0142028c6b78e270d96127a9d4c20f166a11a44ae81d31c6e1aac710806b041a2ee41e283bf10ae4ea416d8db483a717a43e6820f166a08345dc8209199a52cc32983c503fe082c0e984b918fe1dc4a5786671b4625344a7940f0fee532468288b91c2e22bc2c58613123111a60d3820f166a08345dc86a90d5a38dc710806b0bce11a442b81b928c2041c6da5461878a0efc16d4469841e2cd425c88df08d1069ea59839f07420d640d58355034e0d746a38db51c761aa471b94d7041e2cd425c820d1772194c07594610fee161c2c6894d1c5e31fc36f866728ed535e6a38db5041e2cd41068bb90042084468254d591fe144aa69c7a7096600ea584c2ab09722c22a68c20b041e2c1c62794b305460aac60c86a918f9533e3538cd2965312e45948da2a99b12cc03594cb916a236c2344ed3841252cc6738ecf02d2526c38a8cc902123cb2767d4b319ce526ca3186fd0412082c4578ecf0e2a1c5c6268c2702163cb2767c20904162fdc1c38607041e2c04a4d8653078a083462a8cd30bb61e7c4be89851142503c3e187c50e4e1ae43b786671b46314433d86791da63032673d4630dfa52cc32983c5041e0824105820d02da05cc57e8b49115e1e0c302837b19ce30241a987a112fa2614450940f0f861f1439386b90ede199c6d18c050cf619e47698bec99cf0824106820b16921c5438b8bff17e632360858f4298fb08241058c7d02ce339a59cc209041652cc4578653078a1dbca4b820f041a1b8433d8679009a32347678021004e2ce2646c2090416303c0b38c8ca98f5314a6354c980420c3c07581ab1b05531e32983c50ede083c59a820d17721b8433d86791a0a3b4e02680211d9f3b4c76787b91d91531632b83c90dde1d745a186ec9c731a546084c7fa96631fc71c495da9660824105895ca987195c32682771e4a11eaa60c653078a0efc3268109020e0b6c2928db09bcb059c6184c7f8412082c63f4cb7a96608241058de5196e05a461b41958d220652a5fc92b11063c6aa5ec6950dc21b3aa5dc6f70abe13caa5cc2ab0db552de34d866496630aac25c8b309efb16347be54b58f721cd2a59c2090416066c7ba54b184f20322a54c5db0efe16e29ebc24904394b9e3ae868299db0c4c2c693d687830f043bf877919d90f061e08ccc88034b9c2004d1fa5de5084a544ce98c26347a0ebc1d709720aac45b83af035206b43fb944f042e07340a941d78556075a0e9c2ab0b1a0c4c1ae81d303af075c0ea81d1075e1fdca278ce883a70d742f484b90556163418988b70c76074c0e79421042e06940ce54af8412333410594ad870e22baa55d44f0fee162ca5553218ca60824187830b191a32d438c88b8a08b194c1e28209132e26243e187270eda1bf438a94ac8f7f08241058167115e083c58d84b906a2194c1e281ff10421dbc990949919d60dfc33386fd208a1e8c4c28987281e24843df9046a95b1e8c67554ab804612dca54c157034a03aaa53c71918e5529645282eaa9472424a50c9050a95527e107820916220aac667549d8412082c668816918a53156104820b18a9526e104820b041a2d540b48b6e99d3085c0d2815298ff31fc0b38ce8a933059c2f48ceaa92f0824105820d16f6059c5b054958f9e0c4c2c687750eb1524e08c83051e7a0792a48c20904161e0c3bc895c99a70824105877718ab31546694f3f85063cfaa47c53d1f0952362f893d0a057103420884130a5a40aaa45c7e509ad4016a3790049e37016478d54898406081c1008afd007e2fe2a43c6150add521610282010a7e048aa41c203040e01540385481863e51fe2ce81629093080c103820104a609440bb8849015951f60c185f1038d51ee09c861d03f151e62be86090c754cce07c933301f551de19087190ee151d615b80fca8e7015c001451f8a3a147c1e7547180b6000aa37c40f097a1042a36c87d09821334369546b8dea519e34b879aa8c71a5c37887a90f31517e00b83f49dd709dc9a384770d663bac35a53eb800e00149f5545d89f63bd2a2dc6910cb93f2e2f683f909863f2a23ac01b08e9516628a93aaa8af13f426b43f987b20fe2a2ac01325d939d61e98e74925b0f5c4965453a8724f0aa1dc4350d0950e6107820b009e09dc00c80928fbf1f7c4784b3f878a08241db820d02762cfc09e54358026011aa0ec53f05c639f29fec413045a1a1a9fcc20f0412032a9f6c0591e054f26104820b077e0edc8008bd38206341c5e94859841208340808858a787015477253b9836a0784a228850a767184c1c381e28fb70f4c3ed53a786ba1e8a9bac377075d) (ReplayFast.packedGroup 6 0x82c0d38b610352083c58381d10042303c0118c5d03a631fc18987cf189e52cc1048c0302de28243f4837903fe0ebc456885310ca22849ce832f0416069c627820918060de41068b6129660f140ff83b7115e51ac30981e52926045c10a432f841a082c0d38b61181e31740e98c7f0626163449c8c4f0412300c1bc8a0929660efc32687b70dfa1d6c45786130f8a33dc33a41d3841a082c0d38b610ca622e4a3187170e2a30c46468c7283a306a40e9820b034e313c1048c0306f2083c5838653078a07fc07487f703a20cbc63f876d04da2084a318c311d5e0d341d7432f8416083c0d38b0703a60824601820d16c20f141db8577022e046410ac2f718810746105820f034e2c1c0e980e9103222843fb8c4f0412300c1bc820d16c252cc393821518fe15dc0e887c3115d08560d4820b034e313c1048c0306f207fc136832f075e0d3410a432f841652cc10487cb115d09b6106820b034e2d841858215835a30c20d4c1d30416069c62794b30412300c0b78379041e2c1c4ae81a90c4217942f08d0918e6075c457837f04da0ea40748819065e228410a43a9841a082c5b0820f160e28240118c5d1fbe0d161f58fe8865f075c10581a7189e25741a987cd0412300c1bc820d16c2194c1e281ff10361fdc34583af0f420c4c37e876d18fd09b6104820b034e300c1078b070c8a195c04f80a318da127c0d3820b0412300c1078b07014631b40508c21296622bc0eb81d3189e1ae43658ce9068a31f20ebc20b034e313c19b94b28353082c0d38c4f12ba0824a5981a903ad08de104820b296625740d381a9189d075e10581a7189e0d4c3e681d30412300c1bc820d16c252cc32983c503fe1e944be8987131222846c18313061631fc61888af0c261f0c49087270b0e529c3b641d38416069c627820918060de41068b61041e2c1c50594b30ca607fc31b862b096612e46848c7d0d561a74353895d1836074c3d289891b060c3c1828313181e310463f867b1ef1074ea598209041606a63bc88ae834f52cc0d381d303ae0cbc0d441d7841e0824a5981a702ce2c6c10587d10f9a31f467586a70d52336c04c806b1d4d074e10782092966069c0b38b1b055631f410582a31a021aa44ae837f07820cc47e441a9841252cc0d3816706a2525c0ff820b077e19340d486230c52161c2c6858b19c231fc66b9321115e360c822877329221c543db41a9841252cc0d38167292e082c0d4830506260c2c65f8c7f196a22bc0d6895d29320dfca4887eb130e25f445081d30c16339439d8b390f7e31f20e9c20f041252cc0d38167163607fc49084b90f8631f43938b38835b194c1df864d10421c5ca3587b68353083c10494b3034e059c58d8351292e194c0ff820b0cae1fb46c193b1075e2234a078989289e52ac66b81d3035a075c45b94990bce06a42f18d0902ae3384353801f07d631f422d86671611075ea5981a702ce08241a88621046e1b6c63e81d7041e0824a5981a702ce2c6c1a8820b0d523404034826c846f027c10494b3034e059c32286570d72120c24f8cde835b07fc0d383512762074c6c189890fda1fd410782092966059c58d820b035a039c310806900d6340468486ad03af25741e087a483a7083c10494b3034e059c58d8351041612cc25c8d0918fa1a9c355895d1a0201a46d041a7a9660f14107820903fe082c32b83c9076e08345468ccd17722cd40d3823703a60ea463f87cf0b1a11a445783870c26075c71b86330cce1bb434a888f1c4e3b646b78c11053e0284a4982f5196d223e0ff94b3041233341078b35041a2ee41d48c7f0f9e16340e981a7041622bc1c381d71c6e184c11b84ad014606b41518d470d5225742f48921130e1e9a0d6c7ed116e1fd40d680e688d308345dc83a918fe16343e781d3034e083c59a8209199a52cc0ff820b08d238dca5681d688d3082466694b3041652b41d48c7f0f9e074c11b81a7041e2cd40ff820b08d2360c9d489891a8e01a477880990d4e2574380c5e90f4d11a61068bb9075231fc2c687cf046e069c1078b3504123334a5981ff04160a8c6a384690d56257471088af0bd21e9c2598613007518ce3e789750eb638ec4b886a91b060a8c6a343a983a608dc0d3820f166a08345dc94b30ca60f140ff94af07523ab43b88667161238dc48b86791a0a01340108eca875352cca5781d3046e069c1078b35041a2ee41048ccd03fe082c45787cb075238dc15581d71b0618a42c389891c5e1e9c38a8e3a8753082410594b3151a518ca6388ae83a708dc0d3820f166a08345dc8209199a52cc0ff820b07520c4c1858c7f1b6a22bc30981d30e2e1c644ae8e2f0bd2161c08487a70312261c034806b1242351c68484b90d5638da0e9c20d17720c4c63f8305196e0c3c68283a5151a194c1e283bf0c9a245c7288e370f6e074c4ae4237841a2ee45468653077e193437e888f1c761edc11b8305062632dc7288c7e846f0efc32686fd111e38ec3db8697041a2ee45468653046e042471793950a4908de1078b350e02351c15181a7296607fc70b86330c5208dc63794af075d385e1df864d0dfa223c71d87b70d2e083c59a87011a8e08345dc8a8d2966194c104820b1292385c75885e70bc6342471783eb0a424e5637c86649d63083c59a820d17721c046a389491c2e01a415186fd034e082466694b30ca6)) (q (ReplayFast.packedGroup 6 0x195c151806d01d611ac00f802307be311c33e845a87cb0ea410586ab0d4e306c3d28c54865f069ca59837f02d2082c1078b010352526c18987cf041212cc62486ab182a0a8c4578387065e0e5a153d4b3034e05a41d4820f04162c0430381a929360c4c2c687cf041207fc1d284b318921a9c62a82a707831ddc45742a782d2082c1078b0103fe526c30383a9074a12cc62486a718aa1aac60d8021054e0e5c3d281cf130621040aa43a98416176c2ec8c550d4e31221d2c021054e0e660ea863b284203a21cbc20f04162c040ff862b0966312435586a7183631546c189890f490dfe0d494b3034e526c1898653041e0824105864d16222fdc1cc8c8b004222bc1cb832f096612e46628ccf0d561a9c680837f06b201a477b85af08ee14ac66443998412083c58894b304160e64a4f82a31a021aac66284b3072d0e660d3820904162fdc2ee820f162206a4a59949b062616343e781ff115e181410a8cc303a20cbc1cb84b3097212b46628ccf198e1aac3538ed91a02315465083590f4a0e14a0d4397a966069c104820b115e0cbc3028bf70bba06a4a4d858d0f9e194c32283c503fe0efc32683b7041a24844c387eb18aa1edc34b946b0f361be4a60819d022e0bdc2b883e4865f0efc32687730f6e334a0e8c209041e2c440ff86670cfa074210ac023096e075e68f863a83a32ca466741a9834e52cc32983c5041e08240ff820b041a06a40b485dd02da2c445b78cd103ae0cbc45c8771122e330c33381d1199e162c3e88da3129a0854490432f83ae069ca5981a902d208240b68cd10bba082c32b83c90dfa3b4c4578c550c0a334c1ae87a712fa22841978399293e1f1433d86b90dd90cbe37e81a92966069c0b68169041233447698c5506ba17743d38985281e25f4450820b115e334c30281d7041e2c4432983c5065e0e5c3e187270ede199c33d81d10dbe333a197c6fd035252cc0d3816d02d208246688ed318aa0d742ee87a71312261c10588af03ae1f2c1048a29041a2dbc1078b110ca60f140ff83c9076e52ac6c18cc3070a19fc650876f0dde2d0c14841d7834e52cc0d48169041205b4668820d16de083c58885dd0416322c01081d70dfa518c76988af18aa334c1ae87a71306210449a8cc90e3232bc0838f4283af52cc0d381a902da0834104816916de083c5888021054e33445148653078a082c3b6877103a2075c075806900d6340466286ad0d4a199462a87390e6e1bd41e083e502823da20ebc209041e2c441e286530ee20744333820d16de0084153864d103a1fdc42088d1129a24d436f8cc9199e19e4661858b27e1074625c84b7199e19e466141a9834e52cc32983c5041e082c0eb8ecf03a21dc40d483a529362c0419783a9097212dc6288679188d0ea6107820b1602303401082a7075203a2197c20f04162c046068021054e0c3c1048bf7078a194c3b88667013e07340518c4b09060cbc62844838c8a083c32b820d0cf21b8402684a11d7211a62b5840e8753083c1058b01181a0084153820917ee181c1e286530ee2199c0ff864d041a20743fb942111a2253436f8c510cf201346238ea50b1610bc31d83df0bae14ac62643a5878a194c0d38ecf0ee2199ca59820f0412082c106817315fa2d245f6830f054e00841d28c050cf21b840268bf91d920ea443d823e8753082c107820915fa12dc1068b490b16191432b87f7115603a4216809f07fa12042508bfc874b0824106820b2966069c0b98b49041e2bf401082a7061e0cbe6d1826d929e08de99d823e835352cc0d381d7078a194c76787710cce06a445c8237041e08240ff820b29362c044fc8bf718a2311c0b886070fa212e46d1858b004625344558921085e17642eb933e846f0f1432981a71d9e1dc433394b3041e08240ff820b041a05d40b98afd13de2d246028bf90fa212e46d1858b00462534a0788ab085e000c4618237123217649a14237834e52cc104820b042b181445741d78412082ca4e8173180d07460d38653078a3b3c3b641a9834e194c1e2820b0352314c76789168353069ca598653078a08241058173180e339c48b41a7a966194c1e2820f0416069c5058c4f160e06a415382ab181e31f40e88c7f122e19eca62876e83a3069c0d494b30416313c1078b07055631f40e882a7181e0e941048c03041a2d841db858d03ae055408b8119122631020ebc1a7035253444ae820b041e2c1c1518c192966313c1558c7d0d56319c2f283a1107e1a2c11b87a483ab07340ea81d3a89205520e8c20b041e2c1c1538c0f041a2d841e283c9003e008c62e81ad8cfa09320d4c2090416069c601820d16c2083c5838c4f296606a40e881cd03a60e7c1a7834d183230c40d68c7f0b1a075c0aa80210422303a0ebc20b034e074404f82091806083c58380a11842313ca5988af03ae07541bc883d114208520e9c209041652cc0d381a903a2300c45787cb03ae07540e68c4f06f208345b08653078a07fc0e9832b18fe09b44568853114221043e181550e4e161c3b6871518e50cae2c683131161074e0eb820b034e0824601820f160e07440508c212966075404f81a9189e0de41068b6103fe00840118c0f18ba074c63f87cf062622b445088af042b0f241db90290f89074610581a7189e52cc1048c0302de28240e888af0f024bc20e8c20b034e313ca59832b041a) (q (ReplayFast.packedGroup 6 0x36b4656811b172d334e3f382c49967334c65981191741335e18c815e99a7047c08e8b6c999f13bc66784f299a30ac407d4ccf8bd614aa4b8d3b30ff225c2666c3250ee1331e2a7840e997f0cdc9654cb79cb2025a650c41b07cd313e2098c4f081d323621e8555081d322e3a48708981f0ba411493b71a352fe66078bf921e9303e27d8c0e98ff0f4ca384805900a24ea63ec41b18db0f9c462840498bb0f4c62ac65d1182312e6278c4a98a710642e84c518e922082627c52d168d21ae43584d49897507c1f345298882103a293c5290c8e149a624c97707cd31064a8893098630b74610c52d107d306e19a85b1265130662e6816a982b35743844be9866a16c45f44c0f8a16432a606c69325e1300e29f94711ea92fe627d84fd21992fd602d8e4a977308147be4b4787ae3bca59cc3d31fbd2b763e58adc96531f44594432b840a0caa352c6a529852cd61028cec9093016c4244b318b3a3642584c2011a95260602f8d78860718144c041d186060742583c20529292c0602d8f3e92eb12a4a3c496787b23f2a4aec3d325f525262c58948833b1f3c0ce418986ba0622235c4bb08d50f9637983e492a30f54001494f862e4b5a49ac0511d7924be34c937a922f0c2c6f34913802633f247ec7cd12a11d56253875486ff1c5c1bf42ed864a0bb20d3c58d034d22e625c94b8916317a49d348af8d321b32452c44728b11f5e08087d6911f1a546c0488d8632367a429c6151c7920fe37a874690431bd439f47eb8bd21faa40ec325122d1fde1c789128f7f0e44a3d47a18b3651da3c0c3d520751c4e2cf88b88d870c9c6c3467f87b23f8a31bc5951c8518ce2668d988ba70c9c6ca408d8bee02322e8c4fb0b574ed429e8eec8b53108c1f345778646057a250c4c101f1120e370868288d712f41fb43e58a3613bc1e0c00727550ea62408289168d0e962e9863d0ba10e8627f892c8733151420243978b1219a43ac437f86d60c841a7c7b70c8e1dc21a2c5ef0f6d0bde156828e85db166c48b42a7840a0c2c9d842a3803209dc10e4215855e075e1c7828e83ab4fdc07c41d1870a160408e872f0446055417688a5107906a69bc87b6834f0c4c3ac416b8412082ca5988af035252cc0d3816b02da0824106820b02e62d24189858d041e2bf43e781ff0f0618141bd81d11812176c1a987a5130e26244908d83096612e41518bfb180a1aac68041d182d60dec0d386050f0606a4a59816d04120834105817316920c4c1078afd0f9e194c0ff865703a217642eb8bfb17fe1a9c3568c051a020aac1a78b091b06199c334899717f21f143e183eb0d7a1ca42288bfd081230020e8d4b3034e05ac0b6817303aa0dec302878303520824106820b169216340ba87cf03fe07445fc88b31142242c3e287c30e4e1ca460081d7099e16ca0ebc209041627bc32986450ada10245fe86c325e10756105820f04122bf425984b917f61a9c60241d182d60dec0d386050f0606a4a59816d04120834105817316920c4c2c6820f15fa1f3c1e281ff076e008c25b88b30c76228497787c302aa1c9c395811705ee2fd20b5c1a90f9e069ca59820f041207fc105949b0b1a0c4c0ea86fd054e05a42ee8b11115e18140b58023096e08540eb892107420a8c4c387a71a021aa462a416b834e082410594b3054e05a44578605041e2c442ee81a9293616343e781ff299a069ca5982a702d2082410581d5145222bc302820f162205ac2ee86fd0352526c189858d0f9e33140e881d70d561a74680835900d24b340838caf0b5e19943898cc883af08241078b1103fe333ca4f84b903ad07461048cc51986289c1078b110b1a1f3c3298657003e008464587e91fbe07441cb845b12ce0fac47e8cc90212144a153c1d528c652cc0d3949b041e08241058b0113f22fdc0b882a70046311c1bf85d90bae16ac6248fdf068a31321bfc1a7296608241058bf7041e2c04a4d82a702e227e43f480230042075445783870c0e1bf40d483130b1a1f3c0ff837f072e25bc4b889211b0612cc25c8c4918a21aac3538c1a872f24e4189858d0f9e07fc3ad867519ee2cc21bfc20b041e2c04a5981a729360a9c0118c47004230341558c510cfa0ea2153c209041652cc0ea88af034e2fdc303820f16021bf40d4949b062616343e781ff054e0dfc628839707420a8c60a86ab0d523124a698c54872f082c0ff949b041e2c041048bf70c0e0dfc6288387073212cc1cb94cf18910dfe15584b907310a9ea5981d528c6069c2d5901a83ab082c0d394b306fe05a40b8949b077e19340ea85db0bb2175c2d48c55189231343db86a1078252cc0d381d506fe05a410585d91892175c626820f16020a9c62884b9055627e40b881a929360c4c2c68209074a07340aa8843281e22bc36d86bb25e10f061058c4913f627e41078b010046311c7ef866507d61be47ed43a5841e082c58084b90556194c32680e90fee25346d186690a560fac62341d5841e082c0d394b306fe05a458082a718a212e415586070352526c189858d0f9e07fc1d28b290c76303433394210752075407443a9878a0f24197c01f04990a9e10581a729660dfc0b486070352526c2c687cf041207fc1d482a7181a0cbc31d89191242508446f8987090630542358c490d4e0f941e08c5489070ea410586a918aa24bc1088c2688d7083c1058b010ca6) (ReplayFast.packedGroup 6 0x200c7cc4105820a0274007949f0d1a199437a9543aa3655063499226aa7b1a4c83b551980aa41faa4fcc4f02094bfe34992a8989717bc3574105813a045c0828c4aa57b2f9c90e4c4b98964f8a4aec4fb2a3105ee19a85b100b60f4c4ae934911ea212c982817aa3f30a1c132510189f652ba625d10118961a4c00786650dea457a625d101001e199437783d30cba23048ad84fb189545de349915ea203027434a91592202356488f5101aa6a457a6acc2e31ab1366627d8d989ab30ccca4f48f38a164a92325c9030a990276007954101fe11a420988f31ab2199437a86ef013a44043254cf58d2633d2880d2ff27e1192e8b292bd059e142c325409da20247e48bb82cf0a160f9c199809c9ab323cc9fb868d1ab14bfe19a805b1c5f53cc9524d5987a6001ca8248f3aa82003caa186650dea1bbc4794be98d224bfa479c3df0a4e03fc1d2953d1ab20cd42d88e2f09fa515c5f488f305920b3c4258179268e42e2717c5b1066a456c27d83471c5d35668af92b9059e3564a76553d81fe47c4aa2953d23d9551607f9114aa87550407f868d07a6313c70b9114aa83468c08295352a8133d61998cf4aa8346b49d48693189d30662fb852286870edc32683bf06863062a9fc693235954f6a7682cf2a77227ca9cc333058954de34891a6aa6b003c3f055338d1a19728fbc699272946c68fb91b0a45b0b8c173922c9d1b456c378915e85a3194416884f51d1954c616e814090d73d242a0886aaa5f4bbc4cb552d91e223e4967889f04522a5c9ff4e8d8e923a32a95c4fb1bd154a64439512aa4f15046849408aa4b0794a91c7f9132d40ae27e902aaa431d74390550391e6540c47c551f801e4944497924caa3b4acc24a90f0aa37001c17194ed26a6227c9e65519a8e252ba9fdc28327f5545e3ae873eaa2b092422095151b0d46ce8fc80ff236554562e98686aa2722745fa5511800e0f4ca8546fb92520ba496786faaa1f3554114550ba656542a97fc05b05064bfc0ca550d85b208828fbc0ff23ed542e1718651152e08a2a84c7230e3a541e1908e40aa0b24ac49895039106227c5fa55018cca1be48f854ff877247c2a7ec333281150ae19882e3050650aa979c2e325e553ee07f91dea9f3225448e8ef4a9ef15ac6b954f58f9e0caaa79c2cf07a6334aa78c8df108553be19482c6a9db13f4a5754eb85c63b7296ec27925b953a60848120a9cf016ca72c33126b30b8c9ac54e386c60702a70c3d30fcd537e3488d4c9b4311c46d054dd8d224a8aa6dc1470225536608191dea9af108c7cc448f8926123c1e745038926104220fc41f0a060f9aa69c3d3298553469958f38a99f068c08a54cd8aca53262488410893b1a3c24e54c780aa424aa62c0552141530e00194aea67f0f4c99f54c186660b1a0bdc17b023e0b1a6f4c54105ce37a468d52cb86624b2aa5cc55319d952ce0eb86cea95f23e44618d98a95b230447b8d98989f13f41e98c4f10d952ae2a08b46a94f0a0498c549f85064c62a4ec2e72969526e2a9840ea93313fc26b5497a31204049245495a31203fc8e7549386361dc2a48d2490206473aa45c8df123145de8fa810122ed04160b28104a8f7234446e547988fa0342a3bcf45058d4e260b281172711518620c886d89fa21b2a27d2a1020647a2a24c8910515508e27e8b46a83713ec5a353f7a7ee040c0809172a7ef479c07f91a29e7f016c79f53f1a2aa040488353e3a2aa040c88a511788323882880d3b7222e040488053b782ca040c88b53b191fe14429d4d11501fe441a9d3d33b0c754dfe1168afaa6c70b3c16253438a164cfa8fad1af01fe47d288bd10901fe445a994c61f03f14c9e23e9362a643104c02552d780a6000a71dc3d51c75459e02a84d2a233209444a50f5808a208c0254c8b923a322a7a1c4fd1e854336476898693134bbc4c450cb89f63e2a822c0530fd140ee05788131255408640880ae9fd322741624ce7859e339a7f1c28127c53f7e48d86769673106459c4fcb80b24bc27e4c22d284535661988d589efb09e47a44f459e8a225a7b4c0ed01253d0e27d91669e7f0cc41314ef7845a5062779c5a526513bc60918127060a055a776c2e51ae13b4e0a2811282df23c4994883302de049a767c2cf022525ee44f897a9d97106c7ae4ec9883613ec4624ebd88363ae627e88c49d6f165c0ae491381da001c4894eb18836345a757c4ff29153ab627d84fd22b5244e48985778aee0122753c63d0c921262752cde70089396615883489ca314fc2034e4b80b64462721c05b18811f7e29f87df201138f61c981f89c771f948044e3789fa389e20c88c587ce2314710c53f0809385ea3889309bcf056c0af85a1009137962c885229b6b18f4323856e9b47024c04b85fb27a1368623c83ce9b3f185ca214d99a6fe0f9a6cac561081d36460498eb70135361e00384410095360619087709af31a4c8794d6f8416083c0494d5d8b2214aa6a5d009083640826a3c693124d347e1e9886c9a134c9c26a4d0588e203d404b4d01a8e233f6348893099ef510468d4c0d80b6303265ad471119932be1c4834897e732bc67b8bf302da32d267bc1731bc932be6138db502d232ba676c43f081d33ae1b193d099d31a448764ce786620b12325c3310c960b12672c11d0225338631e863f0a55337e324864f0a55336e46183e6995b)))) (q (q (ReplayFast.packedGroup 6 0x25c627d8eee8fbf0ed419f4735859213de378951a873b0f4c68042d18e6a13f41ce82d10a7e13dc007825f0d1a4dec92884cf1c2e045c2b983df1c861bf4293920705f20ba46ff4735a25613de168853f27121cd44b884fd1c6e3ae43ef90091c76105c47888f92ad620cc4ad889f244a0b9c73e84f692e3447c168839d0e6a14fc12f82e312e213d427d8e2e9ca34c149a995689c5f45748ad86f11a1125c617182591c751cd6007825f073a13e6346937a873b0b4429f9423073913de17387350e660b0c093830d015225c43ad439d85a214fc9c4825f0ee60f4c5a3930b0cba4bc427c84f7106e4cbc9ad948509b2394471086030952106c2dc891512164bbc3fc88b31de20e7405481e290db0b8c49492f1260e4b3c12a822a85a3385c92095632aa613f416893891c2e0f4c79e929285a30b443468e2e85a3447416884fd1c2e21b45a342d19c2e44748a8825f07a63d14168914ea23b54d412f4f459c2e454400384fb29fa4472724c22d1ae105ce41b8173024d390e00793bd249d38be007937b04bd357e29f82e72a8605bc0ba81711e8a50220b7c53f02de1362684c7a91689339602d9542968b1c8c38e82c90e920b0ca20873285a31bc4168486d8a824a4a3c2cd0909aa23c447c92cf113e46149ff425f9c86097c3c291ad01fe47c23c2c25f24a61e14436956b04be489a496c4130e921a1a436c25f22bd1e1670b825f000e0f4c3c2868d2a16486a3c2c25f1c2e454c27e800f07a61e1490d82e31c5d1e165a387850a820b3c94f8c1125391e164938b470ca2209467245ad91064c14724425f9c8616b412f949485c30a0c439425f866655c46af868d0b5a0b8427e8e43000e0f4c5a2882f0fde227c16282c705920b2c16690550442099c12f837d0a5209ec436892b168e24b420b841526c214dc2d38785116d41561019054a30b0b24160950ea0ab08140884d5f9abe03fc19986931c86001c5a287ef113e0b14164822104ce098c02a93472125357eab883330d2616b417084fd07a62d1444f82c5059e41546af946123494156199889f058a0b3c349800f07a64c7c8d48c112355357e0078007230a30448c3853d09aa23c447c92e1113e3a0416293bb20a9342629e8d09261921ce43982c9058a225c44c92cf1106357c1134873843e0884116826710e6089aab8c5ad1c8655be70b94faa7770b249dd54fba9f64672ab6c24920c555ae27e900911f2227c47892cf000e55a617193ccaacf080410281208b5b16b4170869309fa559c29f8b46aacf385c92045ad85c213f42d6853f0d262d1a2d6c5ad2ac7385c90945ad87a60b8c1dc42e19c864ea489595530a7e1a4c72183d306660ee432e892b12622d1c170935b107223dc9b08f2f09f213dc710948509b2106c20a85ad0f0a18ec97787f903c63bc23c2c7cb0f9a1e12aa9ce17228d390eaa98e4324a5552629e95489c870cc4ab1805b2aa6003c1e9915f09fa390c34894f3256a4ae44a88e3911f24aecab2c53d09a9558eaa98e17252955861648114aabf1a2c3d352d787a64b5a9d0d3a126d15576377875d0e39556e4a88cdaaab31a34332555787a6300aaaac2490545554e02d86931a99545e3499294a5371a4c348929aaa2336d46f254e18b624a5270bc4cf1c2d50b63d486aea6331504607522d8d2e494a8d8c6910d264ad270bce17013a46c28fac2bb01f546c68d891b38d2249328d8cc4f225540ae37795169c2f027489583d3205653b424a8f2f21b125ee370868492bb25ec3c3409da85a02744ae8e17245a0f4c003950b1c5f544412cc25b04b24c6270bd42d29c2257404e83d31c5e46cc70b91b0a3670b941dc8e171a3247d4a9691b2a85b257490e53f7845a50b2717d4e112ba4fdc97f805b2a5a0cc4717555187a64112aa7d3470546552e164822d262154461e980072a224d22a70d54b2a9e25749f1805b06625384a04554f92ba4fc27c0d1ab01fe47ba79ec2e30a82135447888f910664b3c4ad889f00063e040928f4904521cd49ff940904020de40a480a7053a1f2c9d982cd1e7955361e994e6aa9702748ae46fb8d221beaaa4cd092601550e2a082e7269223d441b9305024e05cca0454abaa5a4ada168d4ab05ce1504168552d801e35d2112c22d044954763d48790a8e70cc4a39551b8f521c8a580c6911601529e9729324a8e70b94a534d878d224aca4aec95d1b0e027400394732a364574a7e84fb001e456c3498d7522bd51ce007911f2a8653b46ba889f244a0b9c75d92229d1b1a44910495d9b0e02744ae8e8d205653b444f935307a654b4a39869126025472a96c00f0d2654b407f91ef23e20b946ba8ebb23d954b6a9b91ab092a0b9479c90ce9d1b25746c3809d22ba4ea4346800f0cca1a4c9808e8d113e440283fc22d054641fa4aecd8712ba003c294869300b60cc491394f31aea488a4aed3a90d1a003c33283d30d2625747465511a60a4efc57d54fd8a8254b426a4d87a9fa54446c3552d85c654b2a7ecd87013a003c91282e70a82447c27e8e7d09aa488c47c8d75113e53f49135547828e0492aa2d0711c5641caa8ac67d0d6d361e62795448a53471c07f917e825b54542948249025a361aaa2c3d3000e54149d452bd8b4a518a669c5cb02d504161998cd2813b0414007809d0d1a199437a92fe813b041404e83d32a6a4aa419992bca93f) (q (ReplayFast.packedGroup 6 0x261603f8205040e08045738b6d01de538c5b7824f16d60e3c64981c30bee17ec5bb8b73040208141b88b8103b225f44c2890b11be070c100820506e22e0431c862f0c4e17c45bd877f1e5616cc27e8462992707fc0e383490bee17f418d872527064042040c07f040a081c100805d0102324c57380b716d6093ca718b6e99270204133807f00ba0014649803d29a60702651ccc3049e328a654ccc9049e32a2652cca5049e3312649c201040e01fc02e879503862c642fb85f1162e3cc458d84d11ffd020603f805d040e08040408b0b14330db40e04081a70e01fc05c80ef040a08045b48319007e35841008c93192a32641028b69009e0b747b9833101023d5c0998c9d08160ffc7d740818402286476f407fa90a020401e803100fe0c641008ceb00f203cc6b0902529560ec49e8864702be04aca6b824f14360042a6bca29002152ae18c81ff29a60d22812c08119d603cc03c948500624ea41b49024a7530c640ff820127a20d24323838f02be287c7f0502580fe52140408ecd807a00c410c4ceb8382070c1de864901f1020603f9485040e080458580810f2a07040e18b1907620ef41b1837106d217dc2f88b11163a2c3c58b8f311636093c38284d10efe2c3481690251d9a0a52040c20704024ea458a80810bf6004c03f8b0b1b4633ac1d883bd1622093c1478b0ca753081c10094ab27522c42a55c07f0026521410082071616093c5868215063252aca69c369043152ae22e81ff05664f44a4ac5fd0d6d01fea428319040e08041b69495133e0704009807f27a2191c7f0815ea90b0814103820115ce5214a4ac36d010e51dc32481c6a90b081c100820515ce2da49d48b6f049e2dac1c782b1051d51de043887ca8c3093c5b553ef8c7a070a0eac0ed01e607520c1c391030618642f881f910ba4fbaa20c045062e4e32a11c72509da3c8457841d5872207d40fd81350c82075294ec4cd2539501610382010bf617c458a8b1b27ef0f842688fd89fc304ac0084f3b87ba5012798c7950632070c32385f102be04ac2764f219e423f64798850b20493c8679d8f2109fe3f8279dc4fb09fa3cea9f7c13500214e361b68349056a4e329f2c2b704394eee0c093a986c64dda9c6c2b700893b7e76f9566a713559c41b886f04514e1e1b6807f03814e0e102820127062db29b0c369103d4d6628c9232a6530814101820704022d240188afca61f0e0c0f152f380aa1f72657c315195d3cfe198930f1e7d4bb61eb87e89ddb4bd411a93e529ad32ce29e8eec995b32cc65645b1a3aa49a42d89272a457007410f520ba43a489c2d891c6927b17b42e746c7927a1b1a890d1212416483c27f911aa24348ac9f79120a457142c27e922aa58f0c7c09d529f81924ca40664309869a0c2445648939126265a94ec2bf01f148ce37984f0a4530b0c44b92e107310ace1c782b30691486e2cf8768a2db00549c282490d3e08728a9c6e10d661abc1b785f50f6d4546379851b09dd453e34c8790880710742015123863e04fa88ec5eb09b6379288bc5eb0b2218541e74f819f024eaa7d6c4c90d5d1d9e3b385a3027e04f41c882f49f030fec7c484f09ecb4eac1fb85911f593d561408287245125de1e986fa8167072c059486d85c625dc12c886c95bb182c56e4ea387aa1fa247ac3d711e92ca61038b289d2b0f542014b098f962c22678c69319e134160098d0492cf259c70441898f9a0622344c0170d1132d637992c6918f0a0c34888c6846708cc117938c981b0a0402c92f298071a447b24977a5e24d6412b92f282df0f4c4bb8cb512ee05bc1e98c0d180532d665a91169a130f6c9764c1b8442552c10e497792ee3d52606c4fd22ad25de0b783d3181a3424a7392250a820b9ca95833118363e04a9392270de225da6afc63f0b9530361ed83d3181a1bd402d955925e10d861b0833e981b0f4c606911c9a13539c90f4ce5913e3a8a4bbc4f51a111cd697a89770b5105ee27d94d282eb1a34498417385c6553a0b7c17302f605bc29f83d31abe016c60183310fd223d427a84fb113a16c491882c50e6a48ca0b7c3d302dd05ce0bd83d319ca1bbc02d8c0306621fa427a889d1d2a54820b8c4fd223d05be29f82e302e605bc0ba817128ed05ce171853f269223d40b9935899cb05ec67283d309f6300a672c3d32aae13f4a73912282f705ec1e98ce52a9a489288ed4e7244d31fe27e916c82f705ec63f8f549e7b092400a821e98ff0f4c63f94af09ea13ec79e8f8180b653949114f55aa9a484a79ec7a92ab905ee0bd83d3252a016c0018ea3a9da457a168cea311dd097e12f82d1292a3d54168825f1e7a447427e8f810a52001c3c24f5584be0b449d44f3d84be0b44ab74ed78f524e1a75cc2e51e71385e370868084bf3ae412f84fd2255097e70b805b1d72097c6a686912a3e254429e8f549c2f385c9208eb9800e0f4c02d8eb90d1a3b5a75cd14f001e097c9bd91510662016c75c84fd000e3cf4a79853d2446135470d8e8d2a054546198805b1d7213f412f954929e652aa8a7c00707a6453c3469504a29f0cc402d8eb904be385c00794f3277a4a427a2c691251d3cf69bd92249de305140a04eb984be1a5c88f8eb907a61f9e02d87e726013ae6007825f26f6457273ec47d1679390e46488cd260a38be9a993d88f0b14f43c24d01a5c24b3c68b93f7044d) (ReplayFast.packedGroup 6 0x14fc4b48ffe80ff080c102820715ca03e443e82bb043901ee0218079040608141008b491ec62d7c044820715ca26e409a8011016a2d3415b807b0942208c5ad840b00fe2d5a05ac2050406010c4dc8201169204d403c80890022081c57280b50996030407c83bd05622d3c1278b55031a4dda060c203040a010c4dc8201169204d403c80890022013c16e8d1d1e023dcc0608fb1066221246bf40c185023e3a05ac2050406010c4dc8201169204d403c8f6316be02240088b57009608545a7824f16aa363c30f8b5b081601fa044c203040a081c572801f002600cc01a929d16962d5c0e48b6280f3080c1028043040e2b941008b49137202d403c813527e501e62fd8203040a010c1008b4907220bca021c043072201e4044813502fa09b2044c21900f2010c1c8820503fe022418a836906924eec06082b701de04e40bf818500860e44044836903fe0c541a480c1057e0adc03c8d931f8e525209cc1fb0c7a071a060c0150432010c1b48205040e4eec1c881ff062a0d244c2938d0d81022603c804307221b4c04480c10382079c17940c181121b4c1fa821900860e44102820706c60dc4179813903ce06044cd86c10182060c008801710ba17dc276818683030fd410c88d3008502261fa821900f208141038181077a0d8c1b881d701121b020c0c0431ec61b4c1fa821900f20e4410281ff28fa06040e0834902fe061400b8d931f8e17dc2fe84ed0316061e102820715ea2bb45798af115f21344790877f28c640b20c2c185030e0ac44c2c2af00891b4e1fa821900f2010c102820707860eec18d831728fa1b4c7b190f5002e364c32485f70bfa03e4a1146d38da606060c081c08da71b4c469c0bb016a081400a8185030f061c00846d3802a0112360caeb15d2093c57643f58432010c1c881ff0bf64e340ff8043072201e410c836d0bf651f4102820706920adc57a862f074602346c981c115e217f40b2818115f20bcc576877f0f4a04e44be8af312160fd22fdc015129d08660218391043109b69f781f880f3010c1c8807904330c640eac12f05e50206097863f19ad01e6009804307220814103807901da01744cd8045002204d40be81f90c3e1fdc98140798086020407993bb00f2021c0098391040a07540be818500220a3c0c341d581e6004c1c8820503ea04d40eb818503aa061e4df824f138506164e680108103004c0218391040a07fc1039441008a2ba418b821515d6093c57681811ac207ec15e861f15ee1b4c57786c1201501fe1ff8fec808708140218201040e2b9c040808716d203cc076807f002626f40c28b6f049e075c5b54081840e0804102804315ce26f403f8015129e08645b4836d056e35845b78b830102087c9908b711046061c9ef8b7b0f06207c7e382db0bee3824a318b771fce40b427e8f40810308141008043002a253c1038ae704322da415b81ff06da0d245c18d6116de02045b589bd00fe08b40208249030e2dc45bd878304da03fc0ee82f1027a4a74250946d1c822df45ba8b7f0d8219a4818426d85ba0be4a358fa927123d9a10cc0150402081402189bd00fe08640c28b6f04da518210cc267002a253c1038201040a010c57389bd00fe07fc10c836901022dac127818516dd09b610a81dd0fed07261d583a70cda09b44694081871e3962021c043007a00c4040821e811303e494e84c70d6d0206021803d0062020418c807f06d24d840e486490112057a0c5c2bf0d6d02260ff821d28ee09cc1c4933c808702043ca831900fe081c1008b1900862c3404483bd06c60dc41b48b11031616740af80150402081c1c7899f03ba0a3a0c5c201040e2c3c58e899f02ca18bc1d18b170e0a00540c38b1b0efe0fd486687a2830f062c0c3801087eb18bc313877f09a216da044c38f03fe207c7e382b3069217f415686b6808702043ca831900fe081c10085fb103e191c0af812b07ea2c4c01c804301110fd640f85f71f8e104ca2f83f48bf70db41b18b0b049e2c421fac201040e2c6440f93310bee2c5c27694048113080410387951632267c18c81650c5e0e8c31381851bce2c44095824f19262c2c0c5836d1636207c2fb85fd162e2c74268877f0b6e242c4be87a4810301fc18c8795010217ec0098207040202244cf8efb030a379c58887f7049e2c32044c07f06321e5404085fb037607fc10080ed007e03cc0448d6106920e3c1fa8a29049e287a1fac20119463294009831905ba0fd4654859d1a3a057a1fac4f507c20fd477d89691e9e3f6477e83d700b23b7a2fdc05f0026081c1008b0b1436327401f80891a3a25a40088c95192e061c9ee8c9f19360fd49fb409187c23f62040c07f00be004c3ca8319040e08040488087162a267c58c8d1d02be16842ce8b1307ea3cec58b83e11e9e3f6429f840f1f9901fe103820100fe02042fd89851432004c07680c9161609e4156836d2751286604085fb130a0c6410382010382070c1b686471616286c0af80311fc126162fd8205040e08045738b69010e28622fdc07f04ce26141b493d1038217ec3e94985810201fc10282070402261400980ed15ce0324649831902561fdc6f34985930a070a649c2070402267c00849858bee191c4c283190102081c10087951e62057c0958c93133e2c5c58c8011002e00e4a028b129927099c7664b73945e00425b6ca2b0021))) (q (ReplayFast.packedGroup 6 0x8ac296953083ab05f411e826727da3c0c0ea8f9105024d541cdcf7504ba0cc47d941d59e063e44140817d27da08f413382090416075412e8329032e03fc7d9886d1eb107560be888727da08f43f4418b8412082c60f80a117f9061e08082b682fb0e6c0c3900d076e0eac04f82f707b6194c10783bf0cae08340be83a7000a1a5433286f906821b3ca5e816b0dae1aac27384e1081e0fec209845b008a08b404f93ed200e3f4c1e986750fd224e20bec3db07ea24bc1fa8e2b076e0eac04f82f70316001400594bd0c8a194c59f8571081e095404f93ed041e195c106817d08b6011411681d509163d6c57d8fb68917122c7e28f4b1f764c647e0448b813e4fb47e9800315f653b478c41d59f0e3e947cb8fa11e8e3e6c8908de882fb0efc1e483c502fa1cf20c5c3db07ea38ac3298645078a0efc1e4818b000e03fc2b882db081e087c0be8fd304be07521fac645077e19341db83410b9205aa1d5c3ab030e0fd4781820f0412125406543f5841e08241e483b705223c4411fc0610191065632283bf0c9a0edc11f4187830e0e6c0ca83a707570184781418b8c8a0824105864d033217240c59378874f082410583bf076e2f4a1cdc3b707b619141df864d067e05ac2e785cb04db1be49bc419584ce09b40278255032a3e42136c18707920edc35c8291041e08240648f02830f191432b86b9013e127c1368d89078a0efc32683b705e60e6c1a081870e8e05ac2af85c8873709b415fc3db0fc109b632286570d72027c24f83db0ca60afc136869f0cca061c37c839a830f1914104820b077e19341db834102d617242e7818709ce4d7c0cb439b8ae2104215fc209041a216415b813b05ba0a1c04f93ed04ce1a441308881259e4c947c842b78c8a0efc32683b701fe08fa136c3b70c8a1ae41438657013e127c1e48291078a082410682fb04da2e546538d5b02323d62136c3c5076e0bec107820912fe405c96c8d668393191432685cf039109561eb9000847f0cfc669423d87aa3fba11bc3d32685086637a914e840f0f7c32b864d04ee11ea0ebc281044d075604e8fb6839305ac1df83b70681062e3228209041619342e585c90f1a065a0c3c3bf076e040c2748185867e05aa0c1c8c3117e230444f89250cba0b143be870a83030ad4126417f8cfe1c4c21a8d81245505f621b8435049904e62ce815c826b17cc292404d803a09049f2804c82671064636412f9cee1012095c2bb01f903c6108872281df16442fa83ce8183017c2e740b7872204fc0fb40b586d61eda044c60b0ef21f0c4c587a281030fdc291407fa3be5384945407b8bb201e645a890d0b71010e03c831900860e440ea404380f601e40218203040e080457e932913e201fc05b801102560e3c18c82f280ff080c021820100f2081c57e803d17da01ec07880ef291227c4994809f0c7218d41d583a70c4e007c03f8c05025e23a404480c10e4e02d40408bfd0172004409582f8816b10b411b88d681130c643338089016a1bb46008bfd0d720ffc24540c1825e260c10082030086007c03c807b265252241038afd007a2fb403f8c0513e20c6431c86350c5e0e9c1d180c117fa02e4008812b27ba2ffc099842f07c22fec2e98c070d4e302437f87a6826704ac455896f0265030609788e91322010c101820117e201e41038afd007a2fb403d9489013e18e431a83ab074e0e6c313801f026a25b43ac8c070182235c99d823d0506020424540c1885a03041ff873b180104d6991823d05064da4605412f8402080c021801f00f201ec9949489040e2bf4078803d17da01fc60280ef026a2ff40978c0a826b080c10089f1040e2bf405c8011025602d409a872705f102d64f886670cde02d209ad39d0406080431a83a702671d642e98c06825f23449ce8043040608045f88079040e2bf401e8bed00f6522404f83190c7218d41d3839b0c4e007c36280c10e4e4da44c988eb09160ffc60080890e761d6460340c1810210b4333866f180e168ca28408186320ffc6008133011d01fe101820117e227c41038afd013e18e431a83ab074e0e6c313866d00fe08f414186dd1286253445088e5115610b40408011017212245fe4081850627bc18c812b18161f149b486930e4e0bec620838904aa2fda03fc877128e362c35f8c0a80f701e402186390756080c1038201003e01ec03f8afd291200f494e8bed180a19b40408877128e1b7a040c3ab074e08fa03dc07900f602041c8812f0c3e07f2040c07b00f2010c101820704022bf44f89489007a03d40798bed0102199c336866f180a02d660386ed0b461b247bc40818406010c1008079040e2bf401e80f3007e522403d801f0102075c5f8828105063c2c4bd8f0e8103080c1008bed0c7218d41d583a7047a21d443d8877114222444558947085a0ff414c820304022fb44f7847d07560e6c31382070d72362c60286cb17e2302c14587c500b21a4c81d407b8102080c100804300f201ec3ca8c008113199c3378c070e763902040c52d082201e40218203040201fca448bfd07fe3bfc10380430402080c040805913e20b740568815106e21340448d1d1ee23ebc19881768113081410081211ea502061408f8c80ff01e403dc391025e02040fe407980860814101820116920e4403c8f6316be022403d81fd03ea190430f807f1eae02d42088fec816b) (q (ReplayFast.packedGroup 6 0x3c0c0608fef0d123afc0ea80d513321f743ff8029045a2122060c18500d20184781806d0cae3b94a2983d90c8a082c1e483b707aa0ff497d849b102603043138b43052a403420382871806205432140c1830a01a4030945307aa000c46686450cae0ff424d817d000a212c0c38653041e083480b85750a8a0e643178413008e0752034c069018209541948fb3030e19141fe8653099e15bc425853f28a60f543f4889d0412082c1068e3b06860b1468a810d1e590956034884b018214fc36940c1a7920612034c06928a60614104820b0b4a066408182550fd22274036819b065205f47d983a7058901a603480c11fdd0efe00d877c818314b41df817d01810efe79b806c81830834036820f0d120f141e4824d043a0074036406981820614104820b00d20efc03093c31a0e0fd2034c0c11fde0834036820f0d124fb40be818507ea040c2e3884b03aa01a21fac8f5200103062fd8fef27da05f4106806d041e1a240c283f50206212c322864d1e06075403486351dca006c0608d6e8c6b0834036820f0d123afc42581d5030e03544cc8af30fba157c42987ff0f2a00aa034c1850ca6191410782090416195c106898116c22bd45c880691dc918be107820b041a2d7c5798b8f16f201a476a45339a2a30fa1dfc06d0036017434f43a78592376a1cdc6991e490d0637c84ea846f1a5c7924185877e0edc0c286450c9a173c2e586f9046e3c9403642378c8a193434b85ce832b001c0ca4207800e138c1fd41c9802a4f5a036c1c90c9a195c036943908f507267e981c900da117411b8f2c8393404c326865700da11ec0e4805f073608241058197077e0edc10383408393072480982078cae193403686971fa6081c23d885927790e6e107820b000e1df20ffc28125fa3c6a036c06d1fa505ae01080ac80db0e6c31a83a707a605ac3b9884b0ca607fc326862f08be11847548f751e5a05f40368ed7000614ac80988f9285e142c80084d528ae18342998078874f01949e1406d80da0e9a317c16b02fa3b5c317406d841e0824105806d17f601a458a406d841e0824105806f00da2bf231ac16b02fa3b5c0be839b0ca619342958053041e082c79690130c5e069428587a316090e9e10782090416325c5f7806b16150e6e107820b02fa0264772426b8a7e23d20b5c16b07e9062e32f86b482d70efc1db834102d61914104820b0c9a0e6c0e48197074e03047728fb302fa406c31a8f030d260ccc425816b28a6169432281ff0cae1fa4443889d12f2098c13294c128120b143c3826904d609e41438add03161a9480b855f09352176405807090b300340048d6e909b1a5c726484b830e3d62424c01d02fa087240ac069183d1e8e0368c168f2b104c1fc477d82fa4e8a36ec6f50e851b2e23e8c828d930f54360d2e5044d1a9610782091ada332c0508b328317083c104820b03162c9c3528d2300d23072352c0a1014a33621d5c3ab26ad1a7e13b8d6e8c7305e442592fa830f061c7d944d9882608fa1d3c061074d0ea61728eba856f33ec44b423f87aa340a0c3c18702020f1410483b7041a04f409d856305e906561f884f0830f08fc0ca90270ca60f141df864d0a4a0b6c79982cf0d92061c11f8f9701fe19340ca86530a4a08241068d5302760b74360801d1c121a9460d423f856e08fc3658f2c868723d43f485a5113a53bc0b5423f832a404a0c3c34307fa061c3ca419586860ff40ca80ff0f2a0fd4104820d032a03fc09d813d0e7614b416e834307fa13647cb869f1d8618e41ec892f1f2e083410480ff027a14b409d82dd041e0f241db902305220ea411f8f0889b3082410680ff027604f429682dd0dde1b740069378868713643be80ff2a5a0d0a3cac6530c8a082410693f48efb2cfc7f746dd8412082c0cb819906523bca26cc4d91e4e1b740ca473d886a4eaa36ec0ff167d13660ca80ff09b20b3c59f8ffc8da705ac2d2945311e9136607f900107ae0824105820d027604f416e852d0586227447b84d90b4a31ec0cc46cb8412083409d8d0b02791b267bd820b077e0edc106833f06622e646d88109184d1b067ed8653078a083c10583bf0c9a083481385211e660b6c75d82cf0a1622746168b2d173e23041f483e700d6104c0118ee9286a3b0a1a1c64506851a7e104820d027604f416e852d0ad63e5c7fa8015041e08340228047045a104c6b846399fea007c329865708a63f6c20d8d71045a08d4343901e8c6b0f4c7e9462fa0263cb411b8fd28317083c104818b0c5e18d40378b0b01562c8231ac20f0412082c57f80ab15f918be104820b00da028c0358bee831718bc035818a8c5f083c1058b2500de2c0a1cdc00b0735189e37b86f507e917ee0e48061073515c61ed937883ab3afc0a38f2c82fb07540be8f9083ab0754006800b078a08241db820d027604f417a85631aa64de41fa417d82fa3d6211ec6f7168505f60ea800502fa08f40278fb30ae20b24a754571a6fe087a245c74b1725101e7f7848120190eae9688f38873707241d383f483ab07541078209296207540be8fef1f220eac7ac839b11024b3c11582e31f650e6e7ac8267080e4fe412e832902d616941308693203611f41cd85c71e1a4002203c27727850eae133820f041203249fc827908fa0eac44094530412082c12e8329073603fc0cb43ab8412083497092cf080e) (ReplayFast.packedGroup 6 0x35ca2288b30b1215fc2c68d2d1a6a2e1c261808f162234ba06bc4a50c9234ac1bc81670f9e080c0f180d726ce22d42c4857f1a5a34d41db84cb1a62028c59140d79a560de40b381e303c2129421684f50f9e29541a581b7036a01440ad87e9170e25545dc858d029228a406b896f164613342658d391a5a19a4385875a885b34ac0b387cf04060d2c6998585116a18ec9b387f9036a056c582421586de0d941b58d2b06f20dc460981670f9e080c1a583bd085a34d42a6821510a24d9ca22890b03c6027c0518b2301f6007c3378d330b0a254c45a8b87095200fc696466f86de0d941b58d2b06e2304c0b3862f0b7334dc69e87830b7115361b5836f085a34d41b88c130bc619bc2c88d32842b0dac1b7842d1a6a0d94695837906e2304c0b387cf04060eec1a581b50a9a34cc5828585011e056c08b821515ee2c8a2a6c36b06de10b469a83651a560de41b88c1302ce1f3c1dd834b0bea18bc2c880ef1a6e34f42a6858d170e023c08b855d162915361b7836506d634ac3c1837906e2304c0b3820306960ef458688bf0f8a34bc35e8310885b0dbc1b2836b1a560de41b88c1302ce1f3c10183bb077a15fc21694450a9a22cc25584a70eb124163538d2e8a9b0ef41dd836b06de0dc460983651a56059c1bc842d10c224142bf85e31a6619bc2ce8599170e34b408d83ff116e1532337c36f06d60dc460985dd1a6e175458b8254885b15fc3e7820303c6078404f80a3022e046c5918b8701f600f400f803f19e634b433784a907fe10b4a0089190bc64f746994b0d8406263c4ca936710ca24840db81e3095a019404f8b0c962f0dbc1b2836b1a560de41b88c1302ce185469a8d3d0afe1ca458b936b132a21940f08117023e046c6948cd7170d2c5e1b7836506d60dc460987cf04060ef435c86bd1a721bb435386671a5e179c25388b3160e51140ad8b86962b078442f9367288a1f3c10181b70a462c5445985890b1a34b45c383eb02c634bc01f806b16452c5625484a71a5a0fac6974b138e2a1db2588c11706de0d941b58d2b06f2078442f93670ff2511432784a50c920dc460982030696179c0db806b1646133426584c11a7234b469887d112ea22cc69a85890b1634ec5c3871515d2158c2924b0b82ce05b46488d370c3207ea10ac34b10be4d9c0db80650ff251141b7836b021a295c27a8b0507760ef410a815f02c600fc0188d2d0b0622b431d87d11a72133494e81dd0d4e2c2a456c36f06d612bc25a87599a5e0c463538d38842b193c2d185a10b2e03f469d8d2d1a6a00f43e78cf312ea0c4469888ad1fca0a74690415b9a560de40b383bb06960ef40f081e3022e027c0af815b0ba6023c32785790b4234ec69a8d2d023e34a410a8b23007a03e46798065062219bc0db8855273a1d6445bc7291a7908563e7809f1a560de40b382010696028425b8d21116a4d9c0db80d7116e0c4410a8cf2961f12bc45a9367036e01940358b0d81f22c8a585cb05021a34bc42f944526ce06dc03280fd007e517c69684af07c2160c7b788b2960b2c145c381091a652c16086810717192c0e5818b0518c6175c6334b058bb2177c6394b038bc6179c2ee8e6895ff04641828154861b16141864af7840212b40518af695fb134430094a295f3058c12a83190c36050a57bc61109c92bd61c681fc95e74fac0ee4af18be6130c12a4aed8be6365c1f584c304aa15646f24ae98b460c9c3b64ae58e5e1f0a514c2050b1a248250dc60d023e4ee243dc1d90216178438294d5130512e625c887a91d30c2c4744789823605520d4c1a90f120d1250ccf5521ad27361af838b041d26fe3709468937b145412a49b985d21514092499f8bb608140858705119526162cf84bd04a926060f3813a92ff130c7d64979a2724524882912902de444a4b6d17d230e14f48c042a786aa041c2f381b91e3a4d9c153475782121e3a186c703061a1d5a4b3c48d04a9251e23b83fa924b16940cf48f589a23f749cc40978976025a05bc0b703f523a6085815691af1b8435748d386624752465c60109a215ec9d88908917f180c253807a9157160445a40bf915602f405f8c8e9157326405d8d2491230a849ba487b855603a243bc617082121d630b85eb0a2a123c12a83491e99030609e81430b3a030242cc1e702791df69f087d70ac200dc64686170efa51bc2de82549097015484d4835906a20dc441930b0002099229dc68f0a75212644b88f11d89211e2fe837127a1205637a8ec68f4712ec3c3c44307ed1df62778d9f09e51b4e379851b00d11a961ee826c8d3f0f6c00981c9049204b4a1b86598882012232bc41907c501a603484ee8ca7002c066464d897a1324457464580121992034c0691f0118d60348f6481df01a407742b380d20aca317c069222d189e0348cae8bf701a46d0448f80d2123a28fc0690a3d09be034826e84e701a4139457580d24b52284c0691f11101e034896687eb01a47af403780d200da1e7c0691aed0f260348d68878b01a46b243bf80d2211a1dbc0690a110d260348d62868701a432c425580d20f3a107c069069108362968d1a8417007410e943f0d561a12104c271057a08720ead347054609dc38d9514830f004c465418583ce33bc0bec13d01830c640b1406d886e3652034c18500da082c10783bf030a01a40308ee528a601b4425820f041a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12bc18140d986de0dac1b88c1304060eec794876d15d234d42bc859b170e2c143058027061e055c42088ad121101ee1b5836f01f501d61b7836b00ce34b41b88c1306ca34ac1a583bd00ea34bc06c807b01f71f2c69e40d98c7e18f41b7836b0776160c2c4857d0b1634cc69d8d35170e1c5458987710ad2156c9b987c90a4101ee257852b0bfe080c587863b013e1fe43ad8c910c3234dc69e878300f501d61b5836f06ca34ac1b88c130a5617fc0338d2d04060d2c22e80d9164601d4648837901f6265c0c981ad0c7612d418841ad86d60dbc3e88310832718fc2ff836f06ca0dac69583bb0b0616242be8d331a7634d458986150e4e34dc69e87830f8503ee1a583bd10b61fe40db875b00ca027c07c40758a5617fc10186190c3e187469b8d3d1a6234d43c187cb06f612a44ba857d124222a442d8995067206dc5728055058601d4403889481b30dac1b783651a560dc4609852b0bfe019c6968203077612dc07d80d9170e162c0c98c910c3234dc69e87830f9601e20c9c5ff06f206b40518d310c3634f469a87cb0236064a0d6c1e310c651143fa88b3075a03a206cc37106de0dac60983651a56019c69683bb01f612dc2ff820303fa32440ad81ad01b107f631f85ff0c3218744468d371a7a34d469487830f960dec2be8e0f15c906b625b85ff0406028c0ad8d31288a186c69e8d350f9615f445940fb8c7e037e00f802302c62e1a033c37106de0dac60983651a560eec1a587b501f62c8c06f82550a5606b40da81b700d634bc033801f02c62c141f587b319c1019e1b5836f00ce34f206cc21710c5019e1a5836b06de0d9469583711826080c3da80fb1646037c12a852b035a06dc033806b1a5e03642ff87cb03fa186430b8509192234c469a93b3042a12b443194451a7622cc3fa857b0b0212e46998b871a721c5433c86c283fb0d2c1b5836f06ca34ac1b88c1304061ed407d8b2301be095429581ad036a06dc033806b1a5e036403285ff1a6e1e0c0fe85b7065634d46c6861d0f661ebc699819b09fe48020fec36f06d62454a1081fc81b3019412a85ff14aa03641e68c910c32187469b8d3d1a6a0dec3c1832b122a23b4454899506722b9476e43cd84aa17fc1bc80a31a620edc30b8d351a7a34dc3e587830656245448588ed0ff222cc4ca81e10a6a1f0a195c5b709a2363469941ad9a56304c12a852b0bfe21444509445121606b41958c9106f2028c0f08d31076e185c69a8d3d1a6e1e0c3e185410b6d0cae2ff86190b7106b6428890b288a228442d8d2b182614ac2ff82030f1234d43ad8c910c32187c69b8d3d1a621f2c1bd87830f8612b42db85310c75037e1b5836f01f62c8c1b88c1306ca34ac1a583b10c7e15e42cf85930b42138c69d8d35170e0c4c0d6809f01be4b340ab806b108634bc10bc7f503fb12e418841ad833a06d442a884102a60f3408b81fd192106760b28b0a81bf0dac1b785a1170e167c69d83130f9e164c69a83711826138c2bc863f04060d9469583bb06960ef41d8809f035a037c0708217036a05940b38c9103f2045c0ce860b1a79085e42a8c6f26ce21041d788b5079a0ddc3048c911a42031c69841ad8b422e1c0108cf3003e138c0dc88570fea085c0d68d3881f70dc41b7836b1826080c1b28d2b06960ef41d8854d170e12c431f85790b3e164c2718d3b1a6a1f3c189832b003e03f407d806503722154637885b10820f3464880bb017a348469888910c1234e431d84a712090cae18987cf0f1e4b340b2816700ca2c2c64880fd017607e40208d21022e33cc1bb829d065512c61b5836f0a9a2e1c3da837118260d941a583bd04aa140c41180fd013e007c0208cf3061e16342588b048b1b34ac609852b0f1e06d42c088511a6a51143c4452b82ce05b464886191a6d12c61b7836b077a140c07e8041003e208c3da82550a9a2e1c1b2837107760ec43d9852b07d61f2421b8d2f0ee234ec3e7858d0b5e129c2588d311a7202e424b8ee68b5f33cc187809f0bfe304c10188b30c765114977878902aa34d408b811d05e634a2281c7b504aa0dac1b78a570a9a2e1c1b88c1306960194281801f006a01040768cf3061e16bc699866f030e017c0818e0d013519be1b7836b06960dc460985af1a660d9469583b1161606dc4288855288a242c420866f192218740fa8d35022e16040aa466f8bfe0dbc1b2836b1a560de40f0811b0cde34d2281c7b506d60dbc2a6837106ca0eec1a583bd01f61d6402e809f04aa304c52b8011128a021422985031a5e187430a85590f122fcc291885f26ce18a23acc7b504aa017404f806506d60dbc1b88c1306ca0d2c003809b0eb22c140dc8851288a1e2423b85038a06114a3c4c5ff1a56187430a8c9117e61d6e1bc81e28eb32bb42818d968a9b0eec2d0854c8c5306dc0da806b160a2c8c2a6c03f02c5138e2cc85a1160905261b7836b01ae085469883651a560de41b88c1302ce295c1de85d50c52178c2f385dd1a6634bc69b86170c5e095469a859d0b322e1c696811b0626078443088410f12007c0118b2301fa021403e801109c61ebc2e440d786de0d941b58d2b06f20dc460981670c82193c06b85e70bba34bc69b83bf098e131425d8d2d164634e469886690146078c431940f208e1af469e40d7894a0dbc1b2836b1a560dc460981670f9e080c1dd879d085a) (ReplayFast.packedGroup 6 0x34dc09881292781036e69985e30c9e188c2c185850b0e15ec6968d3b170e34d426184bd099613246978d31164634e469e837b0d7a0394314816701b63242072c85110ae2284a079369208e1c9c333876e80f7019c327836f06d60eec03d8d390992131469680e50b12162c69d8b870e2a2c4c59886c281cb0dc41b7836b1826019c03d8d39098a34bc2f384cd164601ac2648d2d0c9e12941b28d2b07760d2c1d880df01b2238c07283df08c903961d8834b06d60dbc1b28d2b06e2304c03384a500f634e42668b23098a34bc03585e70776193c2648d2d01be036425f8d310c92080c66f85230e2a34ec3e7863b12ea180c69a84db1a6d036642d9421036e039406bc09f033901ee1b7836b00f634f205fc00707ed01ee1b7836506d634ac1b88c1300f634dc0b685dd00ce193c32483bb06f61e0c30280bf1a761c5458987270f86263c48685b7099e149205fc60506de0d941b58d2b0f060dec1b88c130bba1f4403384a504060eec06b8c91017e26544908a290afe2e1c06d8d34817f1f0c3e287290e561af435f8d351a5234c469080c71ec501ee3d7836f06d601ec69d80670c82129432480bf098e130c25d8b231a5a34c415585890cd21b7c2e48943099e136c4818d3507fe182445b8546817f0dc41b7836b182634bc2f3807b1a761f4436b80670c821294324820306ca34ac1de83b11a7a0dec35986950b92136c69a857f0e52182c06b93cb19221af435f8d311a42031c14a407b8fa21b5c033864f0c821294324836b06de0dc460983651a56295c1dd83bd07621c5458987710e4e01ec05f86b30d2a172469e84db06f634d430580d926d21afc1488d2081b334bc2f38203132a24842c08b31170d02fe32086490d421724270866480f70eec033864f16260dbc1b58a570f164dea033c36b06de0dc460983651a560eec03385d50c4218ac2f185e70bba34cc6978d371a7a0dec05f8d3b0b361c5412a8b130ee2185c39386671a621a9c69c86bd26d201ec4c940bf86de0d941b58d3d06e2304c03385dd1a6e178c699862f0bce34bc31686210baa0d2c1de83b10292324430c82550b3216745c38311062634b469a87291a560dec3348397166a259415582a111422c8c6909369017640a203dd40f0db1019e1b7836b00ce34f203ac5530931019e1b7836b01b234e403a80671a5a03ec12a807b0b3634ec33480ee80f701d407d82550af206b41b7836b00ce34b406c8d39096a01ec1b88c1306ca34ac1a583bd0762054469d86690f5e02fc3058d350b2e2e1c582916b0f761ef40d38cd50db102fe10183bd076224842168b29129a2c8c36c89230d721af469080bf052905462bc82030b2a168c69a8b87160a182c484863b131a210442d8065036a05940b38c9103f2045c0a8801f004603f459141ad86de0dac0338d2d01b234e425a807500f60dc460983651a560d2c1de86670f6a095469e86810b3615e410185950b4634d4582860b124218ec4c68b29129a216c0328b230db2248c0da80f90d7a059c05f40fb80f60dbc1b580671a5a0dc460983651a560d2c1de85f90bea17bc6978d331a6e160c07d40ef86de0dac0338d2d01b234e425a80750bea03bc12a8d350b3a182c3948b07170d03661b7836b01b234f206dc131011d03661b7836b120a01d43da825501b60dbc1b580d91a76019c696837118260d2c22e81ad0c26183c3058c911a6234d407785971a662e1c58283e103c634a439583f32285078e7b187bf017a0594591802312a506b61b7836b00ce34b425780750f6a09541b28d2b06f6036469d858900f60dc46098203069618ec459885b114206b435c93690e521cac69a8d2901de165c2168b05192206d40b287be835b078c1b8836f06d6304c101807500f6019c69680d91a76162425788b3114211743da825506ca34ac1bd83bd0dda199c0fe93690e5206b20fec36f06d60dc4609820300f6019c6968589095e246446f87b9160e2e1c2ce8d3307c2118a0f1c37106de0dac609820300ea01ec0338d2d01b234ec2c484af1166228422e87b504aa0d94695837b0f861ca469a80ef0b2e1ebc6998b0507e6064e1f0914481f712bc101816d0f0622fc3028b0f1a6218ec04f885b0ff21d6c0db8c9100d602f459140db86de0dac0338d2d01b234ec2c4807506e2304c10183651a561c9c06d82550bf217d42f780fa81b7036403381931c2e064c33386470e4e0dbc1b2836b1a560dec0338d2d01b234ec2c4807500f60dc4609820314ae1ebc353869b1a5e199425786f703c607f469a860b116622843e1878301b507f61b7836b00ce34b469784af00ea0dc460980ef0b2e34cc1f98b87160a0f8458387bd2289078e1b7836b00ce34b469784af06ca34ac1bd807500f60dc460982032796182c0d6cd3501de165c69983f3160a0f848a041938c8e1c9c1b7836506d634ac1bd80671a5a036469d858900ea01ec1b88c130406295c1de86ed0d721ebc3538b431a5e1bdc25793cb0c0a036e2e48d3681b301ec1b7836b00ce34b41b88c130406295c1dd83bd01b21bb43d986a71a7a1dc4361876b1a5e15e42cd8595170e2c145a18739095e34d4694860b060a047406d40d986de0dac52b94b706de0dac03a8d3d0cf633cc03d80671a5a0dc4609820306ca34ac38680d90e4e1d8439b82551a6a17e42fa85ef0afa03ee6978d331a6e)) (q (ReplayFast.packedGroup 6 0x11fe5e88dfb1c4a0c2c0a9811d06ea0b04a52883c81bf178c08687cb0c16037c6a08bab1bc20c2c1bd894926d24f2c10a8b2f131e12a465d93671be602f40dc80652539037e3e585e3021a1eec56e898f132226549b3884101be06d43fc8bc702ca2e2c5da8ed90b9a0a6c23f8d7c85d70bac3ca8c6b16b230ec08587bc85d7318461c8c4705d62d5a3cac5df095e0f842828b67188a315c08582c1224d14163e5860b27960dec1c08c3680473c841b883650696008c3e187a30f2a37245d38daf1b7e01bc3fc94f10a091f0e6e18c2f174236e42ef806f021214149b681b8865f1ae419787e51b950cbe35c832f187a31c463b8b5d189a0bae18087bb070204741608991114e0baa197c6b90fa2206c083832f0f85206e1018bbd17b62f245db84af0f96182c2f3837b27950cbe35c8107065e39b43de8df4865f041c18585e700de0cbc96647d19a9e399c5ea8e4f1bfe38b42f3806f0616041c16092cd225e108c89347a3986a30ac61487cb0c161e8c3e847958bc61f2c30587a326d2263c4c8936710821e5408487f9037201bc6d44795973a2e6c03787948ff304240a947e5973e37046168dab1b9e36dc10285e707021f1e3e5860b0f8d1f462ef87c7895e4f2a3dbc6a906fe1edc323881d04351f0e6a187bd1aa11efea9787ba8f7b1eeca9781528f770e043e3434f877a0f0c1a7470d8f761dac38694b68f770c8419286a904351ece25783e1021623d23d1c37b070236923cac4af1e4214142ef948a8f170e1c3e147898b26130c2ad955d0bf209523c1c5930b2a385a3bec6410c9e15ba3b6d3150e1620bc4ab475b88323d723acd21b28b21da239ec6f10d2e5472340cd890ad61bdc2a68e010fae21d434047158a3648ca380c4f309e21b8e2ac851704a918e6029863888e309dc2388ed68dbf007439e46d9897a132c06546bd8f3a4cbc98286990dea08643c985a50652321426b430388320c0c78a469b881e10343d184b68d0340cc802867d82021df2337c5eb04a9065628d86f307e606549d5436395e624fc1b1881e8cd308b4915463b8922259a316cd1b024e18ae41d89628c530e241c881968c4f1bcc390462385ce48a22fac0990d6a4f54423455783ce33bc09d855702c516e6251932719dd16de121821c8b5f1be41ee936e8b1b0f5420c8d028b0b016ca6345818c9e4e4a2bfc05101aa40843ee455380a60f5431c454d800e15262af853589e614ae2778525882251bc30b85eb206609521e5c6f70abe333a073c0e707961d6a290c5a10b3a193c32393ab08f5054e182811d02a514261c583f48a07081445544e386be189a270c10706aa245ca0881b4899b185c25d82548973167c3b644b78c3618d225ac4350abe103a258c3db0cc912b63f284d489170b3ca7c93fe88cb0b0c88c94da885f0ec41de828e885b01648fc440189ea1e521e6c2af051e0ecc12643ad8e962caa1cbc28316750de617292f486b7108c188433983322bd40cf432b8dc61234366431386664aea188c2e509150c0e296941307cd0a862aa8cec826f04dc3844295851646ac2b092928517157c2b1919c842f50440dc421586a2059c08d93b883fb1a6436741f987660ec40af881f27a234740b141e183c2217c34585270dfa22c20b0c03f02c1078e9b48893051506de15880f8835b185c24f41a78de64b8a087c2cf058a4464087419d8a2e38220adc3d50801054681f84ec82934cb4a1d83251e523cda094c6950f62235a07dc3fb1aae0fca077c38907e903ae1b2820e81cb0d7438040df8c1e12a449040db840617a401d87ea81b30af433e8fb481af160c1f093ce80f719e46ec406784061774490402386de0dac1b2837107760d2c6958c130406019c252864f00f634cc2f180db00462c8c26684cb0982131c69c8d2d1a6234bc3e883e101ae2c140af816301d6007c01e891919e65004336842e81af0dbc1b5806700462c8c2658d2d00f634cc2638d2f07c2133469c87d106960eec1b28d2b06e2304c06d85e30c821294324820301ae18ec484885b11fe06d423f850f02ca34dc26785ca81af0dbc1b5806700462c8c26080e4804701ec033836b06de0dc41b28d2b07760d2c1d880d90046035c69684bd01c9035e1d8834b07760dc41b5836f06ca34ac033807b01b2008c6098d330bc6035c0ce81b510ae237c06f8d31097603ba06fc36b06de037a077cd2f00d6141206bc3b106960eec1b8836b06de0d94695806700f603640118c13013e035c072cd3101bf183c69e40d7897612fc6978d3900d633e41ad40239826036c69985e30c9e035c0b18b8701be1f4475a8d390046132469640df8c9e1294101898d0c7601ac42d8d2f036a130c0ce8d2d013e037ca2640d7982634cc2f184a50406007c0728d390fa2246431d87f510b612e406b81b481cb034c6998c1309921314696945f1a5e02641f0806b2109036606983b106960eec6958c1301b634cc2f1864f094a080c582815f02c6007c0728d39099212fc2628d2d28be34c4697809907c203ac0358ee301b218ea072cb050776193c0b1801f02be045c1a58d2b01b634cc2f184a504061f44072806b1a5e130c25d8d2d1a6203ac4598919288a240ca00815b192204c469a83ff085613f42a440eb8c12184469a8131192103961558d330bc61904252864914ae03ac40d9367036e05940b3816d1922) (q (ReplayFast.packedGroup 6 0x4da46dc8da71b762644268811d294113963e581df279618146e843a387464da44c8884109ca081410b8327095e36f2272cbdf01122f8c5e184d10122077a1d1c6050c163a4a180c3011d3a2fac1cfcddd1cca3a6410287b286031f341808ba71bae37546df8daf040a12bc08e8afc8603076438289831082085c5f08be5178a13441f0927683a7074c6e48bd105d639e20e9c1d31b8e39bc5e78df90f7e085a0e9c1d31b8a2f34175c217131207620e9c6050eee4da44c789910d1621043d281d9073e370c5ce8da9023a0552098c36d041e0dcc35c81311cd239b47358dc10bb618143bb936906ae262c3d2413186da083c1b9801f0d720bac0e98131010e207a0e9c1d31d0a3a0c7438bd50f9a181410293ca83a70e8c7458e9117b638146e786010f9a0814180811d03a50e8e30581df26d208141d1898f17ae2f6434587770f490bae2ec85e51d110206100820516ed00ce15e86ed0d56191c31f85c9049a007c1f986b9160600cc17583f5071a0dcc04084e50a0b318c6388c770f8e3162272c37106fe182c0ef9369132221041c084af18762d6457f8bfa87032d5c10b8c2885d70e04790837106fe0bac2828c2b095e30a21c0c32f16ba318c6388c7718b208143e3403380660dd61b98272865f0cbc1ba837b1c090cbe71983811bc500ce10182bd0d56191c31f85c916061bb4126801f07e61ae42728033268e21f404f8273051a141c05e80b9072a00441a38165065e0c1423f858703c20d540868b8114362ec22c3cb9d17361f1c5d3447f82ca0504084833b195a4edc12f910286770d5423f432f86761f941aa8587065e2f6a2c3c3550c164da44c7899526ce21940da93b3020e2dda272c2bd049a0054023430589ca374c6d68ba106ba0c143ab44e583c20d540868bdf08ff0c2c3c7437f985e319463c8b5f069e316a1b8cc6b16ce318461a8c89069f0f8443d433b9d0a372c5ea835d065f0c2c083878e832737546d98c2f174236e43bc810903250786382810d11f9077e305832682cf371c5e78e6f18d237e408e84e082a7054c0b385e10bc631a20b3c15318c617a473541538bbe17942f38c74826312bc2598b3681132f3c2578bc2810308041028f2116ed01fe5e88e711bf6372466e8c6b023e1382033c2bd0dda1a5435c83250046198c1ee832f0d56019c39186c30ed61dc438986470c7e15e42ca834f00fe17242e581df06761e4a03fc00f001a01fc1b693d11ac2054c107407f8e4e198c39183dd07b22c0c05d807f1e4202045678aa115c629dc5578ad713da1f34257899e8103003c004800d03c202049b48327131e1a2c04481d9153a12bc555408994da12bc537408186e60dec1c383f529ad01fe0078009001a2a4c5518ac1158a2aec5b984af0eee2c22033c2bd065e1aac1ec83db0dda0c9401186d70b364b6c176876f06e202042ea85eb00fe019c178827280cf0c943b780bb0e761c9c37e80090d72174c098837307120934023847f02ce1f2c0f09369131e2654345806713ee2844503808913f5019e0728acb153a2aac56984af0afa019a0f0c6050c2628d20b3ca77142a041c4f64131864a09ca05dc39104e501fe15e86ed065e0c942cd876f010218f41ee800f0cc60f6c34a87471b6a01fc7cf813b012a1b541c980bb04de21f204ac3db017a126a03fc3dd01020f6c192859b0ede198c15e86ed065e1d1c6da81170a5a003c01185eb04321aac1ec92db06e20024006822d012a09cc1268047026206641a3839504f23b640b385b1241601fc113887126b63c541e891e9208a42d20b3c3dd07b22b4c5468a0b15ae2acc51a837f0ef2183c0b381e088ff0c943b782190e4e1bf41ee800f07b20f6c0068325045a09dc13980f906e60a34283847d017a06641a3839505ba1cec178897908fe29cc5698a8d15ae2b1c044c357011111fe1ee83d90b62482c1148ed110e2458472592ec81030cbc355859b07b60f6496d83dd001202021bfca8d06f62b5a1b8c3dd001217dc040434f8cc63e743b54025804a009c4cd432f857a01ba0a9c3910341008e0a980230d5200241104153804600241b5832106fe1e8438b81530d861dc42ca859f0d4e1aa40ef821c8583285c4d180a11481077e2bc863f0c8e1c9c3b983dd0cc60f6c33082bd0dda083c35c883f06e60e3c1c482f107221b543cd824d0b02172c021809f02ca077c1608acf0c1a28f2160c6250c422c243058a3283bf003c004800d05820d3c1978ab916e62b140ef89da869f003c004800d152a2db455081df13a10cbe2ef83d9095e0f841938acf147a27b408d8f5109c90c9e3e593ca85832a944ea8a2d155e077e08d878b2a46077a10bc58711d1035e25785df01ad06e6304860b1a25054e19087170ed5037e2d183270edd01be19294250499008e38680230dea52da011c70d0e4e0dfca5b86ef0dee1cdc39c86c30d4e1aa41a786ed0d721edc1a583bb06ca0dc43da87710c7e15e42cd859f07e6086c197802300de037c086810b16bd037e06f81b9058238540a98e1e837337dc0a98dee81bf44b489984fb224d01be79082eb021a037c037815387c244fc1108015081e414420e913880df178c0dc8d49178a37c4037821702a506e62f1860b08fe34fc6ef806f06f64e840dc447f8bc61eec4c7899126ce21040dc87f900de2e2206fc10d08fe037c5dd87bd1bd9) (ReplayFast.packedGroup 6 0x1e4c39e83c5036908162cf845083c31ea4378871d09ee0c840f0863f0e8e1dba0f0cd7500121a5c3d486b10de21c7433d821c83bf25045778ae701562baa0ecc5331a1a047c08e8b4883ab178428993c70f3d06d6262833f03a606d41c5850683a717b430b85ca81b7168c2e981430c32095201dc03b023e04745ba8b711692074c5c0403b9a1a0754306811b00762ea45d68bb10f9612a406d41d5997a32e466081d38c1212a43e680da838f17140dac7df0dd9064e1af937683131c040b3c5c304a9055e22483f90b3a011a098c95d2811043600384b7081d041e347842d050e1b1c44040f98dee13ca077c31f27b9039602e80ed253d02f61718eec81770074a854091854611dc6c2827701b23824359869703a90226124844b0415020631892d1072d01fe1ea840280f710d434d406f819638f4066406787ba08f2021c00b000a1b4a01dcbb3023e2e0a019c0332216465c27e91ae806700cc884850b232500ce27f84fb2205008e15e806f00ce0af437683250066008c2bc881d1c721dba019c32500f638e43894023857a1aac03386ed064a008c01986fd0076024439184f70dde1bcc3b78e410c8e037c098804302a601fc6e68dc1173e36dc6e58c2d0f9a0d743d38205095e261c490860b1b9d01fe15e86ab0dda01fc0408bdb17b22ef45ae8bd517922edc3e587790c1612bc06d4081857a1aac0a983f30dda1ae4040834d011239ac7298e9118ea3a1425787cb06f61cbc3058107131a380c10a806500d6074c6718b410a0e02f407c4089869a0c2c3d3897d1306228442088a301123a1c6388e4f0ef2041c8b591450846055a044c08918ee0dec3bc860b0f8902261a6830b020e245c47e82d30a820cd48b2408182a631347198e1d1c5a38c470983550f96182c3d384af0d16140a03fc6b90d5601fc5ae881b17a901fe355815307e6081403f8107228645bc8b49135010202247488e33066a23f2044c107040a02243bc83351ca6108c19d40899c3a38b43e38e1281030cbc19681d31c660e146b5407f98ee14141bd8c4c8087024427b8723064a0d1c0b283f506e60e34377876f0c8e390437e86b900fe0204044813102a614140218bdb177a2f543e38bc881231c3c5a140899b9a37046588db71b9e179430984af064d01fe19280ef0dfa1c9c3b78e410c8e166c09884f702a60d1c0b2807f0112010c6e58dcf0e5e36aa044cbdb17aa1cbc5d7407f987a31c43978c7680870c2c1aa8107011100ee01986fd057a1aac03386ed064a008c27a872307e613dc37786f301be1dbc72086470c7e010c098803b0a12141c1a3894b00fd02269be81b480ff13d4323813107ea03bc048816504260e340a9863f0022093400f847f060a01fc5d3872f172d01fe04884f502a6022427a8153038e01fc0b3872f03c230ea01dc4f502a600ec0c980e501762ed45e781e102ca05b42e68bcc8177064c27a815301ca071c0868355061602ec0c48e2303b205940b685cd1ce50766723878f0846106c207914a838f2f2c05d8e6e81cb04341aa80890176039471a8e5707c2144c8a281d9224d039608683550406039470c81c70a22459489681d992020cd442d81b4838f13442a08e5b09c205942e64189821a144c89e89010a824bbc48b40e5895e0622044c10d040603940448bc317be06261f08f23279e14e489e40e5821a080c3e681e101ca06240b289830b9a23fc28983e108be2efc4658bc08327080c27a815303262e745d28b9b17421f3407284af07c2260c4c3892111fe14e4286419389ea054c08481931b9237740e388fd1b6605940b685cd1ba1071e6ee80e511fa260c0b288ff0b9a144c28883e109a239720c9c109040613d40a987cb0326371c6de8dd30c16035a0c9c7cb0212039447e818913061a2c0b288ff0b9a144c28881c70326117c3058502838f37142688dc2807713d40a9837f06e21f2c305803b185630cc6148b51184e12bc1a9955f0a0500ee3e5803b040a042c05d8c6901ae317a05dc10b061607641ab898311460b5201dc7cb09ea054c5ac8b5716ca2d5425783e103b21de47f3803a81230dfc048872f06e1024661d8c3916a6310c1a78c2480870c941ba83250066008c27a87230dde1dbc31f86470de613dc04880bb00860db49a381c68087008c15e803309ea1c8c37783251c8202443b786f301be1aac1f986ed0d72093402182f92286458c12f876683a709d415940bb81de172405d404389ea054c00f804303a6043408485871741074e27a815306e20dfc30581df26d226444208381095e30ac0858b58817702ec0cd813186da04c2048c3250066008c27a87230dde1dbc72080df0de613dc0484131a68e207a048c63f0c8e0af435584f507e61bb42e486b9049a007c2d881d3026202441d1839f05d9024610b80910c0a07644c59368842f0bb41758dd5042e36fa176cbe1178a085e26883e124f104c62d881d30262085c5f28dd7069e397210bc09103b225f44c188a110824da410b84e4826316c41d18e9c80670af435580670dda1ae419280230d861dac3b882ed0e4e191c31f859507e62d0c37a86f70e721724126801f00660db4107837302620c042d8c5d70bc2177c739430183a60c041d1809103b225f44c188a110821f049b482170eee13963058bdc812313945d08ba317361344048858689cb08142728625095e)))) (q (q (ReplayFast.packedGroup 6 0x22d424385b50e9a0a540e68122840f27940ea80b509b6278427a83d525220f4c9308fed1fe20f5c29683f108da0fac31a84b7139e17fc2ad82b10aba275c2c489eb0e964674254872b08520494a008831123220942ee8110816b0f5494883d324c2276437f870313ce271470485f908ee02d48578eab285e26dc0d291de83ab0f4c1ea92610de61a6c28d871d0f62164c1f992e3040e274c30a85cf1caa07548578eab133201ac4db459387a60f54930859108ee11b48578eab042626dc38a81a529b116462c9859107f20f4c1eb87810a9e49a2158d2a70ab24a4a041c1dd00c2128c06582b101051a6e28d8024846f1be411b468b8df211cc28b85bb25c519ee452867908da1e1a33cc6f904aa0f242ae84f2887b51bc21e840e85a30b4426b464ba132412411a90a68c4b17cc291460b9956397c305462186663f8a307c4fd267d183648f874b0ce21b5c366460b846a19d22dbc5b7041d10f621e82548bd30a04655439785064b4c1cb45e59f32051c209936502491786346873f1916249a062c0c500c5177e5748595027d04d69d5813507ed173600a821c8b8b388478f9008807300e42d0845a8b630f5c934458789f6305470845838d2642f22bcc22b08fa15e2106c95b041915f60278ea28af309e42514553a5c23c5210bc53d09fe085a280c69305ca0ccc1d544178a02105c1f3454d8f9a1f3c38345418b4a154a075c38b01d514ce1ed93c48a2743343f54511807a04ea284c08b272103de26380f68a0b1a546bd44f780b20a0436044e580aa4bc2270c3d319f913464248124899b10cc66344c5846a18c2256c3d71d5d11fe219949a88d73acc0fb861f0821114e747843302b91146301948b0ea910b62968f8488070b7476e43f58d2649ca1d1c89705850e7e965889b19cd0e1e2d28814870b016499b43818e961e5c68d437fa5f23d721bac6e70d050dc6005813e83a7185c18481d30bda25aa156c2ad0562368a1b6c75d25ce1a1c264845286c3005c747843706ba12dc206435d88d63db20d4c5ef03510d5e02c8c0283bf0e1c0ef43558dee1d0a1a9c4ff0915061607f8184869f1a548a942f385e6376a19fc5991a89055e00b8156812b187c04a40238cf6008a0d3c51b034d0cf6348842c867703fc42c4209803a0822197c617127900de0808036865b125420643278dee1532185c5ed09990c262cc8af0860b1a449fd43019b0a11dc13b82a3268e03649c082f28083132c02091f485e7321c00e83fb287e1c6c35b86b50d2a036210bc3d709590746003800b01a2032c10b81d1284d009e970802708090bb602d91c685d71d1c3a08db50efa187416ac59504a90b4e02a90868583051c89d42b38826361210bc00b0db250a2013d2cf106604940138228842b17b430b85c9020624f2105c393071e04ea102c61b0da9080619892de83c7186c36641e1897e1b5203ac61b00ea09520eac593099609520e8c4c707ed07064b681c10a82151490a41c1a54e14fc90c41b5844e4c4c162419185020a1c917415ba88a0c220a9c3c91fed035e32588b280770b9c5a240259aea13dc0c886f10f521c7434b83db07b20f740da802501ae1fcc01d852d02a60ed41b041558c8e193c23d415386421bc4271873d0e8e1dbc3238d5e81bf0ae437640d792fe081201dc191036a00ec1c683608077009437887a909ee1c741908191036a00241b386970dfa1dcc13b821103a2070435781530572083c27189cd06e61cf42d2803b1b36037c2e9901500921c9c08b86b90a0e4a7423e809f03aa056c0aa81df15c62a8406b8aae83bf184ca9287c083ab2b1453d8a2f14c2291c3098223053a078a0adc15b13e227f450a89ff0b0612bc584415b87ba0f641ed815b034a4dc427e90b10b0a320a0adc15b23ae4d148e9415b89fa47cc8f084190b0a056a01dc00f0de21ea438e86fd0276078401d8ab9140e04244ef41d184ee0f741ec873d0bda172c320847a82ab28bc51c8a2d1456035e2c183e103a900ee5198aa515962ae454a8acf0402184c3e680d6804b1bc43d486970f26064410a86ab0f5206d427b83670de21c7433d82a30382054c19082b9041e19e437486e10eca55741ee800f0dfa1dcc1c684e307161cf40e885cb0bfe185430b814301b6082c99980250f3e25f44c19445108200ec5198a6514fa26ac0aa89de83a30f7400783db064218f4753856d0416050c94e85d3004a1e7c4be8983288a210401d8a3314ca29f44d58acf13be184c0aac119208500ee01d8a9313fa29e44e8857b0ff100ee2be803b219e077c1608027061e0552012ca9d15c629ac5288a81159627a401281d0842b1bc43d4819107b21a5c35780f105461a14261847b0bda1cf20dac7a90d2e1bc438e84f7064206443c9833d04e5064676b8d7507ba06d434b87a90de21e4c39e85ed0c3206442e541c785b2083a0dac6f10f521c7476b86970d6213146ba8215001e13dc19081c7036a1e4c1c482f2838f131434b87a90de2050c09e85a30f261cf41af84e30bda1bac37281c704a908562ca873d042717b430a8254836b1bc43d4871d1aea07840da420b801a034406582b1139907861ee83db0b2a521c39e41b59dae1a5c3d486b1098a1bc438e81e1036a1d94a8e85ed04a906d66ba87a90de21c7427b8321036a35d4004821c836b0f7476b86970f521ac437882bd05b2) (ReplayFast.packedGroup 6 0x1644046806b07a616c42ac85612322157c93881290042048c37985190f621c743919507088200d2091c3d30b621bcc08881250e92038412a85190f621c72070c83710de0f4c21c843b24d6419c97a9208806b0b048334021811a01ac1e985b10ac246442af92710252102420985590b2214b4937802120ce4c6c21d926b243609543a5862d1a36175455a8111039625844ac8145101a246c33b8671045a0c3c25582a901c200d44d980450146001406590da806b0f4c85280d3006a048c04f80ab036e29a2091c61107a63f447ea85b100020f5486d848727be239c46a91d511b6073c23183af035601ca070c3d30b62004c4b4804523aa03b40e690da80430f4c035926f011a16c42b091910abe49c409484090ab23f447ea85910a5a007c010825508b6048c2ea86a50bf644ec75b80e1028e275c4e989bb0222129c23186110e9a522a010c3d324de104c9388439099649ac90d874b1a3604444d9895900423f7a091c3d300d6429400f808d0b6215848c8855f24e204a420485910a5a116c352812301c2049a094c3d305ce48da093c06b07a616c404686a524e610242b091910cb614b409380d521b6032c067806104f2475489d8337106a551a093c06b07a649cc04685b10abe49c44df89b50f7249b2091c0fd025618cc1e18f8281c30f4c93992710396049c4df883924da2584a5a406b811a16441eb83d500d611cc23b846d042609542ff85650c36187415885592166048c952840d086a10dc6c692a1243641b43a58ab515a22b8451b8139157a04a42eb8a690b66509c48889b311d603840518486824702342c8806b08da11cc12a861b081a0f5c046859100d611b423982550ab2159c8d1856507aa0ac423b852d086a10dc6c6906d024605b439282c924920b9c16188971066551c8aa416d811a1644035846d08e609542ac83d7086a4a842b283d50562084c30d873d2552159c8d1843720da048c09c874f08ee363437e90031ffe17fc1e986a70d42078c95187b9156e2b545618adb0bae12ac9cb850c82730f5c5688ae10eee1ee456f92a30d4e51a2091c3d72542104c3a4921d05d22e4a07dc74b028e2792035ce09011a0c1c2c883d107ae0f5409183f7086218bc371906d00d6147c8aa85650562159c39e91a302724aa40a389e113d61ddc3dc89e725461a54388406b80d60194046812307ee10c431780fb07ae4a940b6817f00ca0f4c1ea8ad1156a2aa430184a70eaa236447284850d720c020b6c08d02460fdc21a83d725420c1c83690031ffe10c431780fb0b220f4c3a8874b254e15ac2b291a304aa17548aa8139028e275c4e989e1094e1142035c08d02460fdc218862f086a03ec183859107a20f5c0bf816d04aa175428b85f722aa42cc83692a1254a07543a592a70ad61f848d1813905e6051ca3a89b700d6274a0eac3d307ae2b4455a8aa9141e180c2538463034a3f5c46c416d811a0f4c1eb83d50bfe15941588559216641b495092a50e962b445708ab515521764253812908c629a446c942711ca26cc06a848682530f5c13c85070d8a4a8a091c0fb011a0fbc206410b87ae42cc83680d521d103ee0468409287d02361eb83d525160f4c1ea9261011a03ec23682071c120f541e99261290251fc191922a81f702341e983d524c216441eb852d01f6145c28d82550ab60ac42ae81d5027103ee1ea83d324c2382404683d307aa49842c883d70a5a11cc12a855b05621574920808f0ba63adc18f862702d902361ea9147024602341e983d524c20a2c379869b0a364a5407d820720d6051c14a83d507a6498423683fb003619241e8810b0f722d0c947410b9586042c0848a7526c2284a07dc3d507a6498434d92950a36164412a847508e61ec485780fb034e557409485f10b7a4a4c94791df0f720694509428b82460f4c1ea92610b220a2c159825508e63822159c3d307aa49842368e0885170f54091808d07a649842c8851709b60954252846d040e41ac0a3814f052a0a2c159844309531ba479a42b387aa4a447f68ff10b220f4c946874b0ed22b4455485d908c6236c45a860515c1081e2368445002e0fda091c08d07a60f54930859107ae14b4320855b0c2a0ac42ae919d0246146c8a3814720d60756920816d87aa451c948919d07a6498417380b501124a32091c3d307aa498492082e7228e051c8358f61251a02d494886f30d3648cc01d810301f60f5494a924123be0cd48a383d324c211dc8578eab068e06944fc40b599ee3aea046c3d5228e0f4c1ea92610b220f5c29680b50e920234239846d04aa156c158855d233a04441739240822304943158732811b0f4c1ea92611c12274c05a874907aa3fb47f883d324c2164428b811113ae0edc30d858907ee361412a808d136d044625383d307ae0f5429684f509be145c26d84dd13c21764301846311b2236c472890b116a121c2da809f02ca048c08889b7104e070c159858e824705940b4816d137640d44e540b587aa3fb47f883d324c227940ea9291016a13d428b84db13c2081c4e984a90b12275c0918831104a3b3c920458987a60f549308591076e186c6c28255215e1304035c06b133112a64e984db13c2145c27a8591022226dc41388330246275c1db861b07ee361412a808d811a3aac25f86b6824717641e983d707aa14b430184a708c6236446d88e51216)) (q (ReplayFast.packedGroup 6 0x25ac1fc813107da4f7a0c9c03f02620f44274936f042905fe1ea82a909da13ac0d59291228e040437b859f089216848ce929301f641aa091c03f0976125c2398254818b17cc4de4035807e12ec010813107aa03140bf83f10be60fac28a851b091e0c2c9479241024604041d7803482470f5494880f902a64a4c0919294806b0f5485791470016040c77391df038600d20bfc03f0976008409883d508a205fc01f8131004202160428450818b00fc0628085007e12ec0108131018a0f540bfc4991d4e490431f861708b20aa4204929108ee064a062c6d7007e12ec010813107ae0f541f2845109ea0fc42f98515091e0c2c12a9147251e4a4430f9241059e11dc85780c50202040c8ce81d123be070c0708727034a05fc3b681cf1a1e2822062c3d5252200fc010813107a2004407c8061018a4a4c3ac874b03a9114625d83c109da185c18584cd093104c61eb83d5251604c4220c021081d10ee56489e50793046c51b413187ae00fc1ea928b07a616c4042c43308e6123a01fc3d707aa00fc0f9928a807f10ac04281f3007e11dc09843af87aa4a448a382cf09ea467432d81031226477c83594db105220b4441951282630f54920851b2522451c27a919d215e0f5409882e3242504c616783d5026107461ea919d24824a4c173813188ca0b0c835889d081220b498a91de807f10ac1fc808507aa07cc8ce9241004210ac261803f088e112c835806b252a11dc23990af04aa04c4276914702ba040c0a383af23bd04c61ea865b0b4a18642e181d1137e477c277928f066a1bdc098929280d70f241a0403f83e60f54215802108764a448a8810323be0aa42f6914700860fb42618085233a11dc01290af038601ac2e781a50c3228144f780cb023600fc4db443b83e60f5421583ed09864904042802108ee11cc035844927be064e1ea91df215e1bf494691470386069416789f51b02283c3a58331252627e40c9874480d7116431f93df12d6002c03541f380421042042c0210822021432081f2810b10ac010810105620f442368084856317b42f984ec810b040412a851512d6018425181e7010a032a0f9c42b00420f54080915125224904000865b0c7a18fc0f98679027a050c94a814505ba043c068827910f1043e1ea924100c201748ef90af0562451c0d2810e868f0f54920810122a20f441f583ed09da13bc70085ed0df24a4c0ee929523be4f0419a81f3068e04f45458a9115d21ca4547442b80420f4c1ea841124c110a6a1591d48813005c9ef4085898e0044042847b002e509a1d7c1c3034a26da195c9bb0146275a192c4c719a10b061eb83d50c12151a098c7b902610ace010840a85630ac41988337248d0ac68e6833323c90aa628d86f309d50a2e27984ed0de63382109c2e308c902361e982f9042648448349143247a0b8c04642138f72076c566872d1505076e5708ac90e5e29fa0eacae114d21afc56c41ab8a2a069e1e084ec832b08d490e417f9476284c0b48ad482db1bcca8485f90bde069a0a5d1a920e6051c8ad413987a616c400d8017021504a61eb828324390446218811107e5049e1908f28822312ec7b640fd888a0952070c3d523be451c85781c3034a27ba050c435032902360a389c880d701bc07e9427076a501a01ac1a514190086035808d0b220f4c1e883d50b6215642af927100420284070926f027249cc09382550baa0444935803509622d0c79a926d0d3a1ee45568a9f13d612bc2318ae911ba2b84468874d08510446296808d00d60f4c2d885612322157c93880a101c249bc3a58129022104e61e986a50b61038604683d300d616c42af856101c20094429873c824b1ee44f540e187a601ac2d886f3011a157c9388561232214b491b80e10a321ec401d40a180d60f4c04685b10abe49c42b091910a5a028409286f30a321ec401d9236824b02842ea802100d60f4c04685b10abe49c41e883d5024a49ac3529273006a12c45a18f3524da1a743dc8aad153e12bc2c5846328f610a201ac06b07a649cc9378021011a16c42af92710ac2464491b82e7027218dc794832512f600d209cc3d300d602342d885612322157c938923705ce137493980210a5a385c93687b9293a2b8456189630e063a6a092c3d300d649bc05085d5004202342d8855f24e215848c8859107ae14b4333874b0ed22a6c2c58139024a0cb486d814b09ba139c91b8abd15a20b9c05a862d0a1e07340ed8fd711f5052e1e88b428273028403583d30b621a5c37c85bb020f1eb43c840a1804201ac1e9808d0b62157c9388561232215642c8852d04aa041c93784a924d61da43a58a9b081a123c25f84c10252436c56c89b30c5a29fc33680a1149e1fdc534412780d60f4c04685b10abe0084254926b024a1a54195412580d60f4c939926f011a16c42af92710b2249b4091c7b90cce1d2c3b48ae0820f164404683d300d616c42ac8255094a00842af92710ac246441e883d50de6041c429913b028e052c5a1926d0e7a49cc3dc8ad5153e10ac46788db02462ab42ec8462824712ec2064107804a038603583d324e648dc07083d300d616c42c8808d0ab209542af927108fa123c24690db24da0ccc08340e1811a00842064035a4da1ee4541402180d60f4c04685b10abe49c42b091910ab2164429681290042095421d80e120ce551c89d40218a5a) (q (ReplayFast.packedGroup 6 0x207c30f81930c7e186c0468199243a447c84d917f238e058c07c82fb01f5064e141803e82fb05e4035803502520fcc0588517091d021625f806b007e1ae404286ec82f301ac0b48017003618cc002803f0d7209e41ea92130512438c06680c9097e05de30f849882d301ac01a83f700d600fc35c8167086a08247da4129825200fa0b3c03f07aa0a0c909413185ba3aec920406b87a600fc1419208807f0f4c035926d007e436c1409208807f0f4c1ea803f24c10496080934e80d701ac1ea928f01ef0f5490983d507a20f5c94591f7252a00d434a80671dd60bcc94990af04ce49041728cf080e7081c12a406b80d600d404284410042043403980f6821b32d4058921b0ee21bdc18d874681ef00d40428413086210dc0108cb50162043407b811f8dee1cfa07bc51704aa532407b410f8202030430f93e0821b00d401080b102a2410432f84110c2e312c12a40f7821e4aca058c51508660fca039c06b010a01cc104901c811b05f40a14073899a4d4401a81f30922067412a406b87ae4a8c01f83d721d20a0490e403f804235ca01ac3d707aa01ac9458035010a00fa01ac02107ae01ac1ea928b007e3a3c01f847707ae01ac83692a100420f54945803501ee042c046822d00e61b5ca0f80af8cea2014016408d87ae01ac0464073806a03dc010806b021626a401f810d07d6269c2bd83ed082626c41eb90b320da4a8487490031ffe0f54945845d07a60004116802d1012200440182a51016204c49c80730cee178c1ac841108fa0d2405780b1135a181c1c181690b6a24544878d8311fe1d4c286410d80d603861eb802107aa103c945408d832a2682035c021011a01ac01f840f018b040c15884c307d610cc0b384ec811b008404640a5a99e067a046c3d5007e01ac081808d0e2a4a4401a90e3281a13b407c92952482451c27a83eb25260b3c19982c5112a226448e88830e123bd43a4928d1c2e0cf4947408d80d6040c010808d0dee0294277408d87aa4a4c01f808d018a01ac0c7803f02060f441f68010811b0f5401f806b0206454494885c3006a219c871808d01c20fb41df88a50b3e11242d0928d024a1d2c0e740e1807e03161fc80a580d6170c052803e811b0f5401f806b0206170c8ce808d07f2029623680c4811b0efc2d0813c80d70f540468021007e029401a914700d6043494882a90bda219c2e7861901c104361ea808d004200fc08683eb2482477c0359295066a00d48718001059e064c1628897113a20cc427811f0b4a13b427581010dee467494981cd05ce53a40bb411f807e0f540bc813080d700fc08683eb014a008401a83d5011a438c37c806b06821704277858108921684080906b233a07dc0a38124821b00841ea808d23be00d4871803f07ca4a448a3810d2482069c27a8193252a1be47fb8101233a073408f934128cd047e1ea919d2522451c92082cf23be28c4510940b01de26ec08f833109c6289a0c9c2cf007e0f5419a82c5113a20b498a813188ee42ba086c03f0042029404683d1021a186401a88670bda00fc070c47707aa451c8ef803521c642bc0e180e1034a280405180ab133a06dc4f9410d8bda03141e093c0814b02341ea803f08de42bc26384bb0c8219248ef803521c6451c0e181a51402267405180a501c250f44f9408d804200fc01a8411011a04342f686170686103a086c6f7097652ec27583eb0219023601f8f37011903ee0d281d8811b00fc04680fb08a6103a07dc03f082200d40468131219e064c2078e8f08660efc154876901f5064e01a90f121d600fc31f861f0c2e0aa43b490ef0e9610ea098c03f1d1e04c20a5d1ab02fe076a098c411006a00fc046840f08260fac1f6834909da11ac154921b0326052c09891ab234a41648c4831122fd04c60d581cf0e9604c20e7c3c9159106ae837814722ad064e1eb89e5137605fc0e691ef289e1d2c8f6417fa35646943a591a8826341d40a3915c824b00d44eb89bb065602ac4cc8325138103ee01a90c9209e43ac87890cf01f643ba08fc11d02362892087d2ab20e249349588311244102369f081010ac2103c1f581d309d900fe1e983d524c20f5c9348021085612ec01f9191081e0404158847b108a0f4c21583d724d2008401f919102020ac41ea926103a61fec19f84ec807f0f4c91b8021006a436c90482e307a60f5c934865b0c4249cc1d5940d11a500e61958998806b00840988039020200d4098803f09760f44158938f08f500e601a83d3232204c401f83d524c2124c0878309092a49b425d83d1023e0ac427783cf12d611ec21e89850dee49cc9ef81870072023208fc3d3006a04c401f83d524c248dc8c89209092a49b40818428821f0f4c1ea8035081e498201ac131007e12ec1e883d502fe00d427a83f10be60fac28a851b018a12dc8a392910c3e4904167811f242604948ce81010cf204f40088145021d04961718ebb112e2274967882d04523f24767411f87aa451c27a906b024646740ae814708ca277408f89ba824704040604035824a00d4091844707f1049601a8f6107aa05fc8358131007e12ec24c928f0c7e186c30b806b08a213ac94a8347228e1bdc8ce815d2526051c092417f806a02160108f36806b04c401f84bb07aa008401a928d092a124c0628084806b00fc25d8021026200d46b98497018a048c323817f0326) (ReplayFast.packedGroup 6 0x1be4a7f412b80020b8c09540a78962000434691e7006e45cc05391ef064e542a053c00122da417434691e7006e45cc1718727126219449a99417222a0b3c0534037a38e158433e86f323da1bdc8f7803723e204c48f58d730a02434a098c00105ca1a3c095cd1922290486aa39114814f47bc00091e723da1bcc33e9173222a051c2588f731eee471c174822f01523d248e7812b10721fa4aa381210262150c1c180a7113e4c3ca04815b058504ae0009532819f0b8c97a91e9028e477c115841b019e227475d91ed205647bc1cc8e771371033e00082790836051c9ad880310721fa4758802b0242029c23e80d30396033c86940a9800245cc0a391c710e221bc9a9935b100620e43f49305009e04ac09091cf03963aec8f6813123be106c758802b08fa02a406980cb21a504c600086f302ea12c2095c2e3239d04a637b8548823f15846b9411d80de167c549410f88fa182a07ec44901f90436410859b00dd042e1438001070903de1148871100620e42f240df8452106462440dd8ac2040427640478aee011a06cc61505a902de9288621257502c6000935c815f193c0af4099a66a0682048c54f091d021625f86ce810314048d6403f87fe0f9a01cc0b7027900d63488021a5e200061e98035246e0f4c01a9209007e196c00083d3006a00846bf83d524c2020417282e324e2464414a803908d100861e9803501020cc419991d524e60084a06406b893e06b41454039810204041e983d5006a49843408e011b1252eca37843f0c2e19ba01ac08501020f5401a86a5252900d632d8001007e00d4132808507aa0ccc92040358122099c05780b1010a0f5404080dd0a364a448a384f500724a4c01a888710fe20b448e81150e163bd40d1879d251a01ac04c86b70f92017422b4091815e02c404283d50102037428d929109ea00e4949803f006a000432d826110fe247477a928d012202fe13b8504815f0084058808507aa020406e914709ea00fc000865b215e02bc1338261110e22144169305262a477ca0692952a724902057c085015e00d406f8c8701ee0362058c08507aa020406e851b2522451c1679240807300840408085006a0f5465a9291228e00e4080919d2482484c01f82e304564c4c75d406f8e7e524c3a34039810a0f5404080f900721bdc27785150a2e09542e191df02a64a5401f874705ba484c67f92408073020437b803909de042c05840398c9e190404283d5228e020401a800b017e040408184bd099611148ce815d00de07dc83581470072438a085c035088650fa058c4f5094a00d40408cb5010a0f5494680af097a111483580b102161e84915410b810a0f5401a8081228e32d494887271fe23fb401f9213046a32ac5218a4f1492291443887510c120b0441689031166179cab0922a81630f54946864f228e4a44040803f199a484c655886f260a04c41aa40af806a50fa042c081010a0c9c2af84b5006a0fdc086811e810b00842088081006a0674010803501020214058848f023a095430f8035010202c479b8769015e0c1c085815d021e00fc17c814b003a48ac7d5940b05b60ecc14b8a631382046c50e411d8862103a085c03501020c1c058856101f64f8430f810b28de0952087c035010202c4085863b03e5042e01a819d010103ee2b08101011903860b1815d0632049206ec0351c1102be01a8021010202c4704851702a2020401a80b100423cdc65a8ccd287e38242188517023e3a3c12a810f1f2a00fc1e68a6314d227040bf811d05f2296a040c03507a60f5c1ea928b0b620204a1f8437086202bc0108041025635cc18040af87ae0f4c2d883d5251600d4057943f086e41b420992a10102034c01f80010cb6321c0ca8267005a09844418800815f0f4c2d883d707aa4a2c21a80e081030f5c05783d5251600846b992a3006a0f4c2d8943f060242cc06e822d01b2020406fd38105e503761eb80af07aa4a2c0108d7307a616c418090b31e6e4a849518e8f20da321c0ca808184ce020490e40af87ae0f4c2d883d5251602bc499906d21d2400c01f803500423cdc9508195147e290c52489a10272042c06e80d507ee0fec23384130862236447088db11ca253406f90190822149407d849f149622042ff85d90ffe140c01740df807e28fc1ea86b91172293476c8a4503721212057c3d707a616c41ea928b007e00d4000865b045a00840708e8f1e6e104c83692a101be1b5c06c80af0cea04e408589370d2a220c13082670be9037e06f83d7006a08b4874865b0d2a1acc13381ff2439037e1eb83d30b620f5494580211d1e41b40708413045a43a4180810b1cfe037a07dc3d7007e00d4000865b04ca0984133938127aa4aa419b91e681bf00fc4078642810b146c65a83b707e501ae00d809a807f059c094806b0042021401f80350162037c21880fb07f6145c0668151891e104207dccb5000e0fbc0a9904102a2197c35986af06de0d1206fc03500d60084058803f07e6145c205848f019b0a1c14190d4810b01ac0b480050036005c31980850992037c01f86b904f20f54909828921c603340bb80c881bf01ac0b4808507de1324003803f0d7200d421a84331f6a037c0108129077a32d4820815302a20d140c5408582f20acc0bc806b02d2005c00d8007000a00fc35c83d7097e02141da83bd078605f481781ad093e))))) (q (q (q (ReplayFast.packedGroup 6 0x417412f80a923be3b2420d8eef22e6195429688bd11862304967889f0cba1a34067864501760b749e640cf80021bd48f88183059e445205dc7430ec21d8c0b1813e8153009c27d825f00e602ec37a80a880e7009c27d825f05ba0b8c8b98fa7295e05144178ecf222900ee01391cf006e475482e91c7019e47a403991df00761cd471382dd22e6034611a8423004e097c2d48eef117a14b43ff802f028a04fa039d05d23aa033c8f482350dde009c12f83db18221a3402182dd05c601cc8b940cf80021bbc013875d0076033c8ef841b1dde14b43a182dd07ce22f446188c1259e227c32e82c3058e1a343229184819f00ec37780bb804e12c43468c5c80e715ac7d390050b461d0a021c001184500ee0258026806f475482e91c7004e47bc8e782e5008647b427d803723be00ec000802704b2530a021d1c720ba010c03991df05ca009c12f86f1015347c41ed8001298233d444e90d30fd24e3c2c2404380e6477c258868d008501ce013853d08363bbc025c4fd2229010e00086fd05ca009c7b98f770ca24c1c494834d259e5064115803b06ee13f4119403b80023154013403788361742013d1c70002473c01391e70076005437b83dd006e012c8b940378002473c8f39115008647b4167803b002a0f740808011009e100c01b91e7004e380428a85170076040409380f9028618640394043a39e009c01b91e70076005437b812722a2010c28d82a907ca32d40808d9d089203f418591730c320b8c60d86ad0e3a1c8c07885d3059201141618509112e4b740684037a38e00048e7803722e600ec00a91e7004e1bdc1ee804baab2542a01bc03723be475402591e9083200ec00a91e7004e0f740808e0109ea0044027955a809700ec00a91e7004e049c12491c7015245cc025902b23d902a637b810101f240ac0b3844f199d00ee82e91c7007602a48b98001239e009c8f386f701763c92054d05d015200ea05ad31325e902a600091cf004e479c88a8127020245448f682cf1c0213d437b85e11e4900ee88a91c7007645cc8ea91cf024e00dc8f380a9019d012e8f383dd004e1bdc332868d0256473a01dd1d50002479c0138e0109ea00dc8ef841b0dee0f741f388c12ab21972013c04b004e00548e791ef006e477c09391e7238e0b9409891730a8a306c04491e9016a47b4379851b196a1ab401d404ba38e47bc01b91df026245cc2a291cf05ce47540138015009647a420c8f151e0e232411693051f9d012e17380151e7a092416486230586104c44b804b106605144dc41318002479c1ee8027002a0404008804f239e47bc8e3812185ca1f743f48edd259e22748c2930c804f471c098801d20ba473c8f7803723be0b940ba91730a8a009c44b956910e220e409041758002473c8f782e50262007409391e707ba04048a891ed222a0b3c76e804f002104c68f791d520ba00dc8ef841b239e05d48b982e7026105d6000905d239e00dc8ef91e7222a05d437986f923da47c41678ecb0a16060a0bad1e70202049c1ee84ef09e6030430c9379288504c62a28131073105b600088bb1d95059e1ee804b288e333a098c1311191049e29691e707ba471c09391e902ce473c0b691ed016a05d48f7416d82ee475429691c7024e47a40b391cf006e477c0b691e70de6146c203806905fa040446488cd1ca245ca0bbd1cf02ce049c8f4803723be471c29684191e2a35c4464822d260a3f3c0b6c015003a41748ea8423046a35c20b3c17d238d049e8e3816d23aa473c093800123ce158c37b8f2522e602ee34680ba824f00dc8ef816702fa14b4093922b1bb64d1c116824704ce424c6b88f29072e104c70b91ea824f00dc8ef816702fa14b4164812702ee0e8a0bed1e702fa473a0b6d1c702ce47b48e791e707ba05b40bac5630dee05d20b6d1e7239e05f40b391ed0a5a00dc8ef817923d605b482e8f3d0492049c241416d883605b4636417d85ca0b8c8f7856322e505e600088c682ef4b84967840527fa08a209bc001026d05b6285911482cf479c0b391ef02da475428d8e090f120fe20b6c52d239e479c0b391ef0ac645cc171875d0ab6154401b8177049205e4343851902d905e60b391ef006e14b48f38551239e158c8b982e302ee072437983dd0cca1a8caae417787be477c82e836d083639220b6c44d04a9059e00091e70de60f74332868d006e477c29691cf05ca24c4985892926a6257c97082290e661014116892c828f527c4384037a3ce00dc0a391d5238e059c8f483dd1d1e41740b491ed239e05b48f786f70d0205d633291730d1a04aa0b6c2e506f221bc9828ebb222905a61548cb5099a0c2c20841678002157c8f7856122e60ba429691e907ba05448f68c0f1c7e08d4346905d0cca13747bf41518abe15642a7851b02da044412a4147806e479c8e3814702a1054e00094a682a347a48e7815123da054c8b982e307ba04ac346950102b700041dc41538202054c8f78e010a4a52ea0a9d1cf222a142c24541518002473c1ee93170d1a44540a59173017a542c00a905c82971bcc080852b0ff5051e8e391cf23ce15848b9855f23de0ba4296803723d2051c8f680b5816a44520a3c00107ba4c5c346950b2616005441b812120b90246048840c82731a4c8f84131906e048201bd1cf006e4754053c01d00f500de8e3800123ce00dc8b982e3014e) (ReplayFast.packedGroup 6 0xac4282834f0d5e0dbc0d480dc80734f846ca81010ac201b426680c5007203840fd816283134d440c44263863a4d3416d412d913a221c1998263058a099c1d34073825a0f6c00a807300210ef6080867a821b1bd408642ad877a0ab2034c10100d107e62fb81f88873185443b4095898202521a1d24f0dde4942170c69105c1057657c815c81b7036406d420180b608020c4c1030311024637983430a6a153c04841ad859e0ae20cec6f7069206b20c4c1890b7a1c02062c56100da133406280fb0c3e0672035c56128de4f8479b810100d5052637081488687040c2de9358833b06741a141119e6e3dac28d85590222127a0c2c5a1030910d6060802482f30b8c0bc443391924b8441b84d08863158c700813f09ea3b4a200c5c7080250ba041c6d90105047e92491892482047c926442ba2ba24bc8ac442987b62d0a213c01301da3a92212c05b004d1046030836c881b13d427f802524dd10263488e2b20e1101e49792508123156404844038b5e4932200caf30bee0d8a041c1e701050fde70d923a87e718c492643d387a6120a1f8c52d1d010a566b98295234653dc95343efa5ae06521f6cb3d07d711f44df43e5925e41d21ebc059067b0cf475c43d5895e01e21b6c3d906d90f4e38c802486eb0dd425c897a82a701640a943cba0f224bc83d437b8a5a1b2a034c0170df2081c34580690a2a0dea0d6c55f29760f2c277864f035a50ca0f0c69903c207f21e8c88325950f3e30d8532879b0bc441f43c9897e126a1e0cd99249d0efe19482fc87730f6c6ba43b5a01e06da1d7c691247507ee1d981fa875b314433b43ab839605021d1c2e505710e66ab28f1f27690e5e141869101610cfe19f84d6870b1a441c1c05b00410dee080867886f30b94188436d802e0042154c5a50551055e173815686cf0b9c0ad435d8dc21ac21acc6f902090d5e27e85a886ab0714880434d9686474212ac3330565024612a843901210d262af902a868f0f646084345a59e4b8434c8229044e0b7413c883f264e1b521a0c1311fd10cfe99781a6867b04c4438432f8006230a17ec28305f900060008b1e8657000427243258002351a18cc00109ed0c4600094d086170004995420180020802184c0010c710bf6000933685f700042bf42f380020eb216ac0010fc50b06000853a8573000476e42b380024b7a152c00125e50a5e00087e685170004a75426580022f9a130c0011819092e0008cfc84670004a73422f8002541210ac0010df507fe00094be83ef0004a8541f380022fa20edc00119e90766000835683ab000468c41d3800251c20e8c00128b5073e0008afa838b000479741c3800212720dcc0010fb906de00087d88357000497d41a780024d220cac0011261064e000930a831700044934183800224aa0bfc0010cb905f60008928800700040014177800234420bac0010389059e000930882af0004983415180024c7a050c4350a3602847b5832f07e5052e1ec8b42827325ec1258e16826b05440b4413180021fa2095c5a51a3e13d406e41278ac2052a048c091081d04861728178820b15843eb81010a5503f629e8c7c81f30c0434a8eea81e300047e540378a7a3a02013c0f901e200dc01383d901fa38e434a91ed239e24bc0009115059e00dc8f88eeb0b0a041207ec001006e471c8f583010b0a1f74967863081f300dc01383d90d2247ac497813881e3009c01b83d901e21f848f840f1a39e00dc00e91c7045a321c1518267212633c4199822310e5033e29f82e31ae1010e00b8437008502ee29f82e31cf502e6000886c8087103c1ae85650c69009e0218037004e471c8f791cf0096477c21b9365008600dc01391c723de473c02591df1efe13d41728e7b09aa0b24478922b259e3bda026c017086e3dfc18381350aaa055c2ce840b00fa013409e80c30941010e01391ef238e00dc7b98f7720ba02e48f691cf05ca012c8ef80bb23d20de411a83110e9621c4434886f0086104c212842711ee246c48e930512be056c1fc8673261a346c39884f50d760dec29c84d70e0e176c789404b803a390c02540bb814e00da05cc037003a471c82e91cf017247a41bc886f260a4ffc16480a9268e161205cc037003a471c01380b9045a5064438935b009601ec8ef40b9806e471c013922b05924ffc44b92e10096477c21a86df0e321a1a025c01d0f0a10049da4037a38e009c7b98f7723aa097c01b804b222a13f48e780bb23be033c8f682cf283a45cc01d91e90eb604cc461852d0a5e20bc05c8e631d9d00ee12f81c91e7a09241b3803b05b614b418a9122819f02ec8ef802709fa005412f80cf23d238dc20c813307ce45cc29688bd1186247c417889f01a20b749df80de81a31bbc09f8743028a1d240898a970ced033e3778015004e072479e82490eba4eb41b392e70d0e0ae4209820f118a3bbc8b9852d05e21d0a05dc001004e005412f83db0022013c00194ec807700ec4b840b9800213ec20c86510586225c44e889525c2230447b891d1a2e195c26b94030ef622fa025d1ef004e471c8ea80370172477c00a91cf00961e1205cd1cf07b60054013825f0022013c8f780a980020482039c01504924c6c34f93850cb202e494e403b925a161a01bd1d5238e009c82e8037239e00ec8f684fb015247a439a82dd05c645cc068807323bd02a6000802709f6)) (q (ReplayFast.packedGroup 6 0x30e048803901864f8206ec091020215841ed813d01f6048ca2380dc8063079c03081dd067633bc0ac803105ea0e3c06440c188a60244080856100721bcc3fd84ef0872510c0f380c0837f49fc97a9068812300e4048855f0dee0f6c3328d73064e4f7c013868d045e095490341ad87ea00820cec84b0041062613c947882f306fc0cf41698b52487a08fcc81032902de910868f244d028619a8458812302840489250814302448c480a1007202dc0b48091023d05a604892068243055c010411f842a4932048c0390122028405bc495137d0246048811f2355024605080b7023e54dc172812101220752090c121234d047e05c80b681c3109401040b7a44a45fc35280b6818b48843dc9226814300e426783fd01421ae407080c5023d055e3499252824b0f9c30688bc818b038492880a100720384062920724a61a4c24a8695032a4d4c7be86d481c30284070812502ae00e426783fd052a0b940ad91ac82af02e409241538d264aea092c0e122fe02dc91240e18142031637c8428814300e4050812501c203149264135803a07ea070c0a100720384092c01d27bd03860708135256604941198026826b0284070801d026a04840a99179221a0e7c8df41538d2207da090cb01004d03860508121020639548bf80e1109600d2090d22105da00d2050c039014204848c6917b2316054c9ef824b26a6131400a905682a746341ed917100b60bf419b826d231d0486050924d014200e409093df02a61a4410a92590616131400a906482a702849034121814204840a9897724a1054e10a923c82430284902839d2385028601c80a1024246548c191bb236a04949ef815323720d6c00a905a82a746ec172844f02b646f2092d175066254dc0a84121814246ac0908124824f1be4a0685c7285e1a5c083c1071ab90496050917e820b08b42e640a18142038605c92208143028405c922501c21be42e386910d2e0412050c0a102f2049491891c92422138444f8ce72249049610a81248143028422780e1244a356495d40e1842a02de17380e081430ee405092252856356490140a1842a0b9c05b80a12396227ca60412585da02dca6f91c4821709042e640b78d2202da082c15706521e6a048c103012200e2062c385004d02de1988156814313848e24081866e0bf2035c1f507221d1a01cc03921b2114c8798d79066600e486c806b21e21bdc08290cf04ca4352035c03921b201ac86790d506b243cc1998d7902a101ae01c90d905ce114c223403980d600e40509189014201ac01c808102d246aa040c0a100d600e4229808122fd0286035845302d2028492892bb00b21a4c098812c8143114c22b82e700d6114c05b80a1018a1a4c8af92b900b206b2062c2e708b502de035845302d2007405b92bb2566494434781f7244902de2298153240e114c05b80c481c3056c91340c585ce46c422d40b781c201aa059c3db2ab101ae085806b0d4a02dc05981250cfa049c0624125831246aa059c10b06ce1a940ce8501231211049f0805905021a4c16e847d032a049440b80b2833b042c03583670d4a02dc92991ad088619f4062c65f0189042e1b386a5021506262af86f7064e0d240c4873f043e3eac3b182da821710ec130925280d706743528367016e01cc14082b100d64624926868127c2070c928406b816e1a940ce82b100d6042c8d342b180d646b20cec0b70d4a0d9c8d884cf00b20a041589253249a0dbca4882c1033a4942150d40d004d09560f9924c816f02dc2298367099e095437b8105235a0164140823d292e04a212ac45305420d9c95d80590502494411ec69304a902de174845305420d9c1ed823d016d0ba622991b106ce0a8426780b705620a04929805906de524409442b1a3620b8c18841d5a352075488342a186ce114c23582e90542494c8c48561081e049c3498413249e44ac1bf818a85430d9c229846b05d211442218379010215849f0840f299211f408082a1200a191c2cc85a112d604f442281cb0d26119a150c1010ac2103c20993e107b62d0c00a82a1002218ec02782b104c6018c2de80dd09ea1f6a131d34704c60a8a221c6fd0a02110a235d2370a0249ca174c36708a60ba405c84418882494a228c3670d4a1144926924b072e0764116823504ce17348314451a3620de21b3c3db06ce114411e9224888b16a40e288c286cf114c9049207244e0d9c91183330d260c940ca92f9113e50248bf8561081e104c2224367824e0d9c8bf4467a0ee0bec85e445b82b6116695c81d522bd115e21d925288a3114c228922088a71be42b8444f8b8e1cf20a9c2e902a6113a228d2070216489a227c44125691136349802088930cac850444782b643ca222cf5d223d110e8d68127257111063498310838711f40e1443f8dee199221ec4b90d050b0617482c088771a4c078410b8666042a1d3c0f5008d05a637b855f096a05a423f806e80db0a041998872807300e4036436f866e0aca1a7c2e5183500e62b094c9007107ee09881cf90e2221c18241898dee157c20787130e7d06060e781890515057610f8181044101f61ed8437060e1a2400884c700fa512a036c06d02021584a3793e100721334817861f02ba04f20d4c3a3283206261648668822307fc77c831881431bcc09a80a1099a0622070c111026903169f08c8d020215841ed86e10c76) (q (ReplayFast.packedGroup 6 0x15418243ab80aa42ca1cfc2bd049902fe23b80be873b1a449554385a1d224bc02590f0870709cc2db4381845e0444868437fa6962a121bccd1d004d0dbe9a981d686cf467492092951ab24a3a05ac2e3016a0b1a1b1c33305c105f60be8193265e4b842e240a1923e4b3c9709295255e028483b42a990e22274ab44289a5624a4483990b905120aa20bcc3bb02f10d6e34583bc846703fc11943598d2e50b2111c0592a310276018809c80771bf401d411d820210c2035ceb300d50436086811c824714b416e81b70ffa06ac40980d502460ffc016802b044605141d580ac82470b7402881b70ffa035409182fb0446072c778802886ab23dc2e2434987d606e43708d0104f252f219ec4fd22bd0cd63489070856f151415b94088607230c4668302865f1a4485b432786564272188c75d09050c2e296858c85fb000c058c8cd01610bd61978ca085db518c76b832904ce047a174d0bb216e24bc85e42d58dde2d0c92642c187ee48fa103c20700490ac683b841b24e50aa62408122852b545c0104041808217d2052c5a5014909b634980dc84cb055c22442638072418a12ac05104a9006e00d894684c33d142d7928a84ab03541da424f859e37f2125c42509a508f60ab84d28467079c0cb41d58d2207520bcc5bf078a05e2112c69124d9085634b86f10f521e4a062c4f5004a3ab4062408d811a0d8a106c24f14b1081e27a8ca0806b00d495141ff8d260caa0fcc695068d07d62f685c883d703b4009804483ab1a4c92d412f825e551a0e1c43d0d0906d620c841b20dd023631e86470ada02320c3c46100f106162cd873e82df04a43a141678f521b0a091c0510245056e1c18103004d049e2278126827b106409e4151883604f60be92e1080a505468f41078d2e1be47fb84f10e7a041a095c3dd080104a62968eee824b106c03641058612041411f412381aa1f540dc410f99ce009a070d3df01c1041629682a881f70ccc0b340ddaa760652058c8f90731028620e810f1a2d020602a8d4c80fb1064036c4fd1a3d018e20e823e809b0b9c3354043a5fe008201cc03100da492406e806d240e005401892490072009c1ed801100c243641408063086e0fe403e804309ea1674928886b23120204026406380da481c01c802707b60054008806121b20a0405081570162018c0ff40a180da00e401383db002a004403090d9246e00c49248d750141037612f8361246d02861aa924e8103081c0ac80810a3d01b61b08039004e00c4050806d013a03fc048c0b9232101b601c8027014201cc00a83db0022013c03080dd00da03ec1ed8091020a432427e94ad02fe1f846bc410587b6076c0e2802111f2230ca76868d1b32456c9de915e81f70b9419e90c921d60d4c877815b01f638ac87940fb85ca0cf48768ce9050613849f49353044902461ed90f10502000c11e88f911864aec6ba8d99256d01b601c802707b600540088061014201cc93590db012249c43f0927307ea01b2048c3db05ca11ac75c80911aea21bc49d896324de4c149df838081bb00e401383db002a0044030804f030e028401890e921660a0411e92a9054a4b3c75c87e1254d028600a8039004e0f6c06e801100c2435488f920901420714a7640dd8062027490440c5881a44ea050c0312439020623480ff07b6159c0f5840b0286185c17a838903f2066a031c267020900e61b080a100720f6c1c187e102ad00e604080a124a248dc12f816507b6016c903801500e6004492580c50d1a055c348924d1c56493c27d8039065a1254209812480734364031803905020a8c164822d28ba089c9a98956818b02846a692368183117c06b40a18102059401883db07061a3406080c5013a05bc34980dd0dfa005400880fb297202cc33291b1235a53dca6680a081f70f6c018809d002a0044039808109f61a44198816501f6048c094832d1ae6104c29689730ca904a6878806300720a0415182c9045a06d2091c1652602225c44e92cf11ee384429694191ae608b4151806281f74aac959835322b1037634683db01ba02cc60880b681bb1a4c04080fb01ba4aec672930081f7020495b9301113e53b48ad40b38dea02ca06ec68d1c5103161ed83f50d2249b44978e2b00e649c4937926b05ca51cc98090db112e08346b940c187061a3404083db24120cc433280c109f6550437a8073244a487c3a580c3059e447a061cea10589030634683db0cca55043789222816f1a4c95c40818062492405b921d010201cc950868d00620f6c97f83311c5624bc95292a728e64c348748897065a1254209860c810300c40409248816f00c4951869100624a8c924921d07a2060a005c00b002a03b413b93470fa6024c23c93d28143018c2fd82628123227c7174081802a08ba01cd34700c500c60188081004d00c601880910ac200e419d8185081d0206018809102020f6c0b28081003a03740618010810300e4048810107b64e3c22985611ae602049299237249a428434783ee810300e40488101025215846b9803108a603041ed938f1b2a104c04080390122040409485611ae6114c9049225244e02dc062833502560b52040d1b102fe02849389551217500c601c8091020204a42b083db0062009c01c809108a615846b980152362016c07d812324a602049264123a36208ba07dc22f240d028617280a102a1) (ReplayFast.packedGroup 6 0x41684a908d03ba420206bd1bd21f607748ff4063803a0f6402a8223084a42bc84390b303ba422c171853f08660d54154402f86524cf2016c02d005e018c34d81052142009427a869b0de2007402a8ea30006073c47c80d707364952082c02509ea427c92180551bd623e406bc4d70b4a1cf2031c02d214200bc00e83d9005a018c37986d3020610940988b43110e007428d93ab08261b4c08186f307b21bf40e7834d03fa496c922807f866e0412031c02f003a00b402a8131039e018c0ea84d32489018e02a800311f2233400e8695068e490403183992491018e0ff925e805f00b40178773006a427402a923500c60f7403f83af064d01fe35c82c080c7000c47c802509ea1ea437892392aca135c91e85a5030a518c1df923a805f00b401a923f005a00d43498326805b00d406b884d088600b4851813110e20b2c32590a70452506403182dd184242aa016c69700aa000c09888f90596074405c80a9039e00b421f8154805b01540988871036e1ff493f9199037e499411a807f00c6107465585e905ba00b423e852d005e09e40fc90de82ab009427a87a90de205549388185044a49d49cd82ec830b08642f5911d030a148a165c131004a1a5c0e880b90152073c9d682cb02aa10fc2d7928285971bc476b835904e61b848ca928304ff0bc43ae874083a31bc434b864481af00d40e880d683f3034c0a281f881af09fc1ec801d01ae160c85e842504460ccc0ee887305c2422c13c82cb016a42d2165d4bd216d0ace0988583113a221c0c0801d07b22fd4088812d212e420c0ee909084ff42b48428ee11dc61a4c199844305660d0408f827b04fe0b2c166888a85cb1a341a38152831308d403f81890d91098e03391948497470490181dd21fd01b6098806c83f3194c09f41d180aa00d406bc44d004204c4438889d036a0fd48d881f9257501b6930812d252900d603680d7006a098c83040358496035c036906b2096414c02a8035004253b444f8409016641cc1d49074806b00c401a904c81af035c850806d0496035c92080550062000c01088f9118646cc9248e2b0781035e12580d705ca0f7c0e8804f084a088c84384fd0172422c041832f18b9020e0f383db065a125404141d187b61dcc0988871113a074401081b505d10f7e01890b285cb015401a813110e222741728021036a02cc6c342e580aa000c46188f907b61a64715892f1b3201540988871256e0b941eb822b04f21b5424a90ee806b0154018803500aa04c444e887100620f6c4978021065706d495340d780da42bc125806d01ad0986098889d10e20a5c17283d707465064986822b059208b419482830436467c8f190e504ea4cf206bd14704c201540db88250006230c47c877309fa515c26a90550c0202e430783e71fe2117c230842101ae0a5c03c426184c20caa0aac1550c49092e036824b215e421c2c18031189e42ca125c06d04950cd62b1902a849704bc12591770655092e02a800300620caca7692fe825f545c195408180421a3421f406d8102412c040824b00da459c2d783348103092c03680812142106c097841b0df2000c11f88c30a5a0f9c05c84f52862422a097c4250446421ca06812b0a5a04bc8454081849601b41ef80810b5e46ca1efc41b0172015437c84cf07de08fc461852d07ce503427a802709de13ac198854127e1092e125904b2a7a459a1e3c3250a160f1a125c06d07be160c1258583210e05b408190b90de605421efc06d00aa459c346869302ae02e421f91ad02a60a5c1eb82e50372009c22b8d78825f0b8c09741fd87ba44dc8999111197e1bcc5a1913080db01b412f90b300da097c228800f000e0154098845b01d7227443894dd249224bc9ec92a680db01b4075906c836b0b949868257045503ae036845107be0fdc346833520a6412c062805507de556c30788f9082606d422e94572aca25ec37082470d5e169483a824303fa03ac40a43f788b201b6228841b00da42cc8aa80552ab613d42858025254901b6228806d08360fdc27e8ebd1dde0f9c29688c3113e25441f7825b21424d8c21a43f787be421c06283f6886b1094111908b2172079c21a445188a24bfc228845ba2ce42ca228c3df08b61a4c228445b80da11668b3904a80db106c0368081210d115e97092cf0af23ac2229c05b0681114685e915f05620154224c4fd2ab5111e27e805507de069c1a088f910560ca405294568887015485244418ac638043d08744887f0f7421f406f8c7e1854037443d834e06ac19985ac80471a5437785070d9e12fc35480230e3d10ee2b485fb0d6910e695083ad254d10c66aa8318872f00c41ee90e303ba4672182d24d23660e5c0ca822d060a0a8c8504429809e4e92206c05900aa41f2202c26f0439100675c8319255a08d483a43ad8dea0eb21bfc37f25910ffe37a8f9c875b10641d682dd107e1d0429687491d823c521d6c2291ae221a4296891b07590ff687b91b70b7247ea1fbccdb07df01544a843eb851a07c406443d180aa07ea1dec5fb013500fe34b803f26f60ed408883d71b0d0ed687490f121de0ed43c2403f85260ef411294dd19d21a4414080592562297c27d895111f2230c01f8e10877b04440ca90ed060a41fc1cb43b5a1d213ec86d430183724b3c0d4420988ee09dc1518fbf2702082412640bf817e0c02182c7ef26a6)))) (q (q (ReplayFast.packedGroup 6 0x515c30784d50c021764060402380aa04c443881a7265e4c140118021036a095c11582dd25264a2c062938b107d008e02a81a7260a00541a0930d058e0b2416e821f045a0c648718fb92526008c1ff4043800e00541e8928f006b3cf412483d3009500be01a802f000e00540218081034e04c403f930510e2073c8c2930d218a019c863408180b2016c84193df212d01fe84480b9034e0ae41d1909110560b7408e90c68087001c00a80b1007710949ef8222806b00bc003803500aa005401d81a702624c1443893d901024a2201dc055002a02c201ac007002a015405c84cf025e0fbc1e880b1034e06ac09888c312764c14405887127b200d401d84191672163474a83e708be11842bd86090a96241c475940f09120c6411682310b9a1b6c133867129061f3ca51403ba57e019c9614035800e005402a80b107a24aec01a92b4805f001c00a802f007642b422180b0807700bc00390af007642f4349804300fb0eac843807d2169010e0038f3d059209b201dc0150162254409890bf211223e446181cf09fa559486290c7006a3e2c861402f807601540038015008625440db8131016223e44ab882510e2227493d914527b24a240179287059e13fca4c8f850e16339c1a081150a6e144ca54402f802a02c409881cf250a02e48cd83f5022254a487091dd00460b2416c802f0681008e00a821f04423ee4139828d004500d601a804a8087015422692668077001c00a83d1000e005402a8043014a00ec09783ef026202c447c88c3113a01fc20c90cb18fe0f9a03fc0551e864b0481b903922d6556c26b84d507d2105c67384150a6e061a01dc007002a02e412481c91e7a012c7d58267059201fc05891bd00764b1203fd29b00fd029600380a500aa005405892b4814b01540038015014a0a541f788c301624abc20c833d07cd02c6349843c81530d04722811e814b015400380151e7a00d416480a906260d0203fc0b902223cfc98e8329066646848f2933d21cd010e02a8042809700541248f3d1f560b6c1908482806b09241884007800e418c03f8007006a012c833904b00aa007434d83dd20a641cc1678131074602c2025c07f000e00d4833904b00aa00740c0804b20da416403d80a520a6009c83782bf20ea2c041a99544814b00741ec81dd021d012e02a80a5003a0f64835804b026202c60e783e520e1029602a801d07b20a9409892cf039e06a41e5407f800e412c02a844d20ed01b6349812c805b104c03f400780da001c01694c5026221c405280b101ae00848d990d9016605242f4924a81af00740ab811121b102c600188f90062008492491b3225603ac92740a5814a01b6003802d006a01b406b801d016203dc087c01d026221c40d48021016601ec20090f081ef007405882bf026221c40d4889d000623e401880211b0e0cac95b915d01d710b46b940d780da110c0988871113a008405981b524e101b60c2801d016201b4098887100421a4c6bc85e900f64aba058c05501ed01b60c0813110e206a401086932362054ca7b91ac800f035c00e800700da531409881cf0806001ca6280d7003a01b4016810f016244a489682fd226902c600e813100060f6492080b124a2085c0758020816349740589256821f53141ec892f003a04c40e7924c81af001c052c035246d001e0528035005a01b400380d7003a088c0988871039e06a4087915c81af02941118035005a01b4003801d07b21dcc0018181026223e4438889d039e06a406b8ebb01420ba408790f125664a4c08881230b5e3e14075410f803a0f6449790ed09f2044206bc3d9021e035c144410fa1f224bc87e40a5806a00b40368007003a0f6405282d3026221c40e781a90855029600e83d9014a10940988871113a073c0d4810f2562035e49792b6814b00741ec81dd014a015403190b9211650bc16782e309ea1192052c01d07b204c40c08871039e06a4050d1a7125e46aa003c0a1081a04c444e926f2276339c013869724de0b3c1a08329000e49a437c942f0b8e50343cc87ad1ab9001e16783a3037220440db8825026212b427f80070b4a3b3c08a81cf0346066c0e580a5050205ac18c40a5a1be205486e4007800e00140db8825095a13fc05240a18142035a07dc131113a0b3c67383410746475c8ec832923b60e1c25640d7888649bc89d8131113a043a050c4430262227406b80b9039e44ec05080fb04c606fa07dc131113a000c47c80a10066465c0df919309aa30c475d40a18262227407f81e70142079c03092632502062493e86e1016a22bc1bd833a81af44ec22180d724de0b3c145919081af001c2218131113a079c93780a1859e3aec1a082dd065233bc09d933d0b2e0282036c06d298a01b409040a18776058a036c02d00da01542c190b9210e03ec85e406d835a01b48d8801d07b204c40c08111039e04b4a9480d680db00d434a81b900da008434980a080db01b41a4951680db0d2403641ad805a00d40d68055215a4214854869301f506b601a81ac837f46648cb83a9220502d66cd8e171f2a120a016c02d077202d207bc429084a421c03d80ff216a422c11a82e301ed02d601a802d016a531401a802d024202d60c2801d07b606fc1598223084a42f403d81dd066642d405a908a837f007402a80a902620604172812d039e54a4088824b1c724ad20c2c4430359) (q (ReplayFast.packedGroup 6 0x38634c86f10f5200949a382a304ee03842d786b50be60b5c12085230c7e1cf43c983c50b95041634b87a9268e0a8c13b81050d620b5c1cf41058d2e1ea4151827708e21ac412086ec81ef09bc085829081c31a643d49347054609dc35882d70dca093206bc7a904ee0d72062c07519dd018e03b842680170f7400c93df001500ee1e28080805b008c0169240805f09cca868062805b008c016924d2142001c00a83d0805b00b4850803b0b5e00ba016c02d00464902016c01d07b200cc01190a1298a00b417e813505aa4942016d2490da6146c34d9491275600b4929407d848a4e7a03bc3dd01ad00d691b825f249100ce01a801900ca03149a382a304ee0b24a05822d063a0b6c1b480e1085e03a407b824902e601f401c852700ee0414140822710de4c14162833104a6009c6938a531a3a00ca082c035003235e486d90e321d60eb41da40778222436c86490ef1e023c148718bf900ee43a203ec0e104ee4d1ca0582a3045a0c7416d836901d2006416480f712d2009c19882c5112e4b3c03e86930d4a075c87940f79b22029402f802681d30c6486c40e1a68e0a8c18e82db06d60d7c1b4822d28160b2413b801900ba022404d93af08ba0384074817301ee02940138233234646a412f89251e2d03de8c8823301d7029401340e9814a25a401340e1a256493c91b850b078e0fa491688bd0d624b3c37083f280fb0f7400c81f7045e04440138d1d219d01de03b807c81af04049c740c5806a010600c82a304ee015407c84771b0a1a5c3e98040813b0274684408980ba3da2005c00b28a901a61e1940b02b900d6003802300724284034802f0046493c0349237018a001c01c924122560054044924b006a0c12044c50b0eb604cc461852d03a60a82034c0c50046001c01c9241249e44aca62801507b20224925806924920c1410b840680d300e4920924f00d24624751813512c2493403392510e964bda062c02304c9030600c84048177090c1ba40b9832a4b5c01340b1a902058c29083fa8143104c2d5407789fa01da040c1e9013101f66a6941b2672347c73a805b0a6e14bc2ec83d480ef1a4c1e3832528364ce468f8825123a14dc29785a7095e41542a694ca80c7083c139810a80ab006407c80bf0411012e1c5803e8087006413b83bc807f083c137810a805f01540178023000e490401f9249236648dc062803512a2492c4618f8a807f008c8b392408077531411e402f8046055c92094c509a5008e0038039007e02e434880430ee6008c1ec8007002a007c01d804b004e0cc401780a5052e069c0d582c905d24c1440588831bb60b1c13382df04ba09ec2158309034a01dc0ba8071096603a43fa860710c60792025c007004600ec01f80b90086012c03183010d220f6403480a080c702e4011869107b2001c00a8301014207740318319045a17349158fab25d6056416d8271078a0852031c3d9070a43b2025c16507b23d14a7d892f0822012a021c0430046018c349842522ee009c0528301059e0b9495c4063808610942698043084a0a52021c023000e00fc05c803b0d260f640038015235a077418090f305ca0c6411685cd24563eac975815905b500fe0038023004200ee00a803b00c5008e0038039004500be18c8a970149008e0118043044a008c8528043007e00bc0118007002a01540d38131260a21c40da92710d1a10fc348926912a2255c47c81b9034e0d1411680c5043e0554164926f0d7a1c2a021c03f0046110c269403fa4c2008e0178007004600fc03e804301721a3400a80b10df210fc01d8951034e04c49828871036a4304040908e816302e4058825905ba42d41d582d3084a088c845841909fa02ce0948cee816342d4859908708321122021c07d007e00bc021832e814b0cc4229407d807e008c0178007014a02c403e84d28163005401d8020814b001c00a81c91e7a099c1648f3f008602941ee803b022202e409881cf0209029679e82c9002a09247d584d3216e0eac169842504460b8427e832901764cf48454043806a001a01fc023005e001c01f91670d1a010c1ee9394810304041814043a2ce0fbc461804329ba02cc1ce404380aa069c9828015026221c49ec83ef118606e4021833106820b2410f822d068a030421c4043a2ce1a3402a81a7260a0054098887127b2010c04082c505860ca412b82dd0d9208b405883ef1186015405280c1a55a02ce20c80c507cd02c62e680150dea1e4c3a0816725d5029695392a1061620fa040c2c908620202021d16700aa069c98280150172027c04082c50652095c364822d1f56009c030933d2346010c883408180aa069c982813110e24f640d5880b07de24ec46188cd01720b248c2821f04420b1c116826705ba520c04084191672163474a83e70cee117c230857b0c121f3c3ba830c810306e4364834504f20ff201fc02300aa069c9828007002a04c443893d907de23e41e8802f1e7a0b2416283290662459c346803f0b5e10fc09391fc807f001c00a82491f5602e401780350102537414c915928ae4af401f4081804e4cf4a9b404384be111a011d0af005e001c01183dd0df25564021407fa7b60d02025d29307ae438a021c015022202e402183970701010e00a80e08047001c0178043002a015405c83d1034e000c99788c300464a648a692971ff23fec130841f09fa) (ReplayFast.packedGroup 6 0x2361ec87f0804703fc4c04011800e550400a800705460bfc1e180ff003e0234061802303964354038921d07ba00c4a06942f0a5a13d4008801d242631f49044071802a212c7c98f8f2136447c06a86912442000c0dc81b705f6230c408880708fa02b4447825104fa0a1490f817700e2129c0d881af1b06238c1ab84628047005400f83c305460234061800710960eec07f868d01320ca406981a32662207c2fe8fc71f861abc35a8025285e382413391210046086437080150006028446181688047212c00a8ce9065e035401140d381fe0a8c1dd80990d1a06643c68645043e253c96340c389463fac76d408d85460eec1e183b301fe005400f868d051e0a4404181e70256030c4c082ef129e0024322808d2679030e151812b03ce0eec07f8015003e1a3418f933d043e0024322892f011b1e3404640a18186481200ac0071d1a550482f80d10142417c90e95410dea052c9048077002a034caa086f50296482403b801509aa00e447885532425034e90e86f50296482403b905f243e00e44df8e7d242501de27a84fb00ed0056aa0852d107e00e4909853f22fe0bc4410831b002a487c13981c8802b1bd4497883f05e200e49098821029648243338419002a0432050d21d244a028429e80ce8143489490e868d0142393471580252412484c27a85ab0826106490f824912f50286912921d2446028490f80d324120d84903921301ba523c88f40dda44a4874477891d049e447a069d22318a6033e01c92128143034c9119225243a00e406792132412384427d825f11e2256c0508e1702721d2470585de81a7488c90e80d30072033c909920909f60fb2069d21d22fe488c912921f0e9600e490382f9242615cc1738c531c0e482433f876881a316bcaa040cf9ec2112c70b859b027103168bf90d500b209aa061d20f2422446c906874b059e030a05ec66307660e3c1c9812101963e743a3875f079d02ce1e182af084d0246081813d243d01de01292228067108c12a402f8dc21a543c181e30ad900b600c807d04de543401f4015802a01f4017402390ba06aa003c0072256008c016801900820a8c89d822d063202748644023800e44ac8a38077004600640209347054609dc7df913b059208b41249053083600cc8aa825f2622033c6598319014a0b74883915d2192155c0134033800e451c8958023008244ec03b82a30492414c20d822d04ee006401984cf07ba1bcc5a191590d220a0c318820127ce21c401393e301a64d6c46093d51d021174296941307c501de003912b006600b49a380df0592457c8bb80dc805b001c011912a800f01dc0168007054608b418c9347059205cc048884501d50246016800700820064048809d219d01de00382a3045a00b40208019006200d468480e880bb0b5c123821a800f00b401c8006805b00cc016801900824d1c151827705920174920926100ee042c124906b069e4a4c377875d01664a2c27e8213018a4672059c03300ce1a9419a836680ef49049a382c90066037c94a951701b9017601682a3045a4d1c164827700820064068834f00ee017412480bd020a49c495390750632029460d84fd083643c401382dd0165041605e802d00ba00cc08586ef04fd03161788740817b00b400c827701a20d3c05e8173235502f601682a300ba0924019807701a209dc02080190dde1d740b98c1b2346464482c82dd09fa106c0b7405d805a006413b80d1069e4d1c164803301be01740a980dd25750176016801901a209dc01980df18360b7405e82a3045a4d1c16b82d90082043c01f81112362041402e87d301da07c468284791b46031406541118dde1a543a087470ebe1c5c21d410f805a034405e803301be0a8c116934705ae0b240208019049a0abc15d82bd014a009c02f946523623b6c082c11506c6044205ec033017a037e02080e1020902f69a382c902e646b4a9f80dc80ef00b400c827701a20d3c151822d00660f743798b43017a4acc18c81fb21e2109403b844f01bd02f601980bd0d4a0cd406fc3dd00661bcc05e8b43005a0a8c12480d1045a010400c80df066605cc17091a681bf0ac483b92b5235a051c31840bd805a006413b80d1069e0a8c116804101be49c4956831921e201dc00591ab017a41d206fc0d1005a09dc9a3801900ce037c60d82dd0881037e0168033020a0344151822d0082037c005811502e6076c86740df806600b408280d100820474016804101a20a8c116801906320d8c08740d1805a0a8c020923701a2037c924853d09fa3bbc099841b2ada492a06fc041246e0a8c116803307ba1bcc06f924b04922d0c831924d036618c48c4887100ee4d6c7f98eb081bf00cc37984cf08323c1c8c4949700ee0c0c1b790d881a300b40209237054600cc37e92510686048c92484fd01a2042c3ae824920c6106c6a5918905e205ba068c02d054608b402092370246492427e803524a20064019924b083238dc09980df07ce462429682dd117a230c48f882f01a1048e01986fd068649440168041246e0a8c1168019099e019c926863103e621c49a9949126b60c0c925824920c60fc48154121871e1d02088c02d0032044208ed2ab24da41c405e91a6822304448764115a4e64abc95a837f21e5043e0169273255e41dc87980bd00ee46b2085c019275a09bc06082210486071a06bc69901ad))) (q (ReplayFast.packedGroup 6 0xee3cd81a1241500de00780ed03e200540a180370b2e04ea000c00d000203b401d83eb004b004c137803f004a088201dc00100d2011c1ed800100d23a9c076809f000e003c1ec801300ca01c407b80150716050c03a83b7094a12ec25f88891cc209240b2803b243e484c20c920880772a644d28aa1150e28ac155861301cd000600383db21aa018400083dd0cc60034009804900ce00b4060826f007e0134124822106d200ec03781f50135019e33183db0cc20bc43a386d50d9e08141e4404d802609bc7d1803e80770124000800707ba003c0068013009a00b4137803f04420da401d404d8cc619841788747072a1b540f480788093000400383dd21aa003c331800d085e012c01f839305e21d1c2b48049034201e49058ab3146a028c4d78511054501261ee800f001a0e942e481bd032d000633186610002012c024879a800300041ed866100f6078436a88150432126c1b28205079a00fa000c003000e43541ed8299052601340278a5f00b60004aaa8190809710bc025405f800e019a024c00721aa0f6c024807b0532017a03dc3db0cc2078436a861709350126330800f07b2198c0098293085e00fc3c9812105e2082c2f780db01ea1934024824901c23e7201dc19f007501e61ed800d002615a424d8649098212ec65b407787ba0f6c2b981c1135629f414f80e306fa512440c407187b600341c98095018e187c17b8097093500ee905803a808f0f6c14c80ed1d4e003400980c90c3e126432784bb097a398476d804680d3003400980ed2606032c1c98291055a2e14059406787b64354030c2990526017e027805314bd016e143921680a70334910404fa4261204910404d87b2482201dc3dd07b244842938aba806f0f7400783db001a032c0a1861b0ad900ce5388a230236271a017c3dd0cc60f6c00680ed01ca032400a82ea8053004c014828f01e60abc752402987ba003c33183db001a0e3c1c981210e8e06842ca9486804b0da40444015801a0e3c1c880c8802303c486a400987ba0f6c14c8a1914bd00160108003800a001c9038003000e45fcaa08015001248740089213057e4894026911e8023000c003917f0a7e004427a8077241213641fc40118006001c71d917e8013001c0688e8c800b001c0018015003e481c8bf8e8d1096016412d8055268e006486a9209059202741628037112e106c15b92e11c424894033921c8007004400280290006009c02d8009005e009401b80311c5600cc003803582f6488a019c0072439009600a841b006a00ec27a84fd0066009497f403b802a106c01a823f09ea142c29684ef0de61be405b4037800e484a01ac2f5002900260048007241100ce3ed84fd11e500a600281010d7200240018027006a00a41fa913b2a5a016c93780fb241100a60048101006a000c013811704be4bfc9f880292a5a0b3c952402f800e447a014c0a5249100260048011800e5502004c3d9046e00146ba892f000e000c00a801f004e007490e8055244a488c903909b00a60bf490980a7243e447c6738e9f049d00160038e8c8007000c008800701fe005400f9541000a002413b8055268e0a8c00c884504860f1401481bb070607a40d082db0b4a171c0128ed7243a13d422e80d7002a0894909841b05a100a61198d9080130014003954100060044004802904e209d41e2802e8053001caa08011000a002410e8243078a08b4110800301fe0054346911f005e0ec43d78369006e0d74119819706b60a4486a81cb243a00a40a68070805f03fc04083828013001c00295410006004407f8009003a00bc3f0806900660f1401b8081041d00de34681790f5e1ac435a86e908f500ce3758243038500be00c80ff04e209d401d8272800b000c07f808d000e001486a95410d4a48740018015005e487c904922500ee1a442d49221117a4b8401b9213108a020a017c007000a43540f39541000603fc08b8015003e1a3437a82bf0fc2191422a87272a821dcc00a921f24121a442118b6d03be2a82002c0072a821a9490e8011002a001490f920900ee1112002c015000e550400f868d003a39340194003800e55043b9806100be013c006801101fe059488f802f000606dc47c8825000a1f84034807b243a448419f84d520aa18042968099065e08946c3933f0a623e4c230845f00f102663f08015003e1a3437080b5017652cc09f407b8b8e041a034d5410fc200543468e29004a386c27a9213024e08946c380fd243900160039207002a55040278005002203fc00f815d05920ae41a082dd065200cc012946328fe063c09d403382ba01a416d824d1f5500be0028011002a007c017807b02ba0b2404c402f800e447caa080050022481c01782c9059e087c11082b5078a0854911402f800e481c00a9541009e0034002801f05720b74019892f01320d6c05a802f06e102660039207002a017c027834106520ae416e9541000a004407f801f02ba02c409d818f03d2518c1398069049a321a019c0072a82013c00292130066361c17e86a5243900ce0039541001a1f82014c015065e33a406a80290ffe24d2008c01101fe017c002894f004604ec0c6818f0396018417f83c30766001c346828f21aa5504038921d0df21e6a011c31f0646087a008c00701fe0044116831d062e091c191802321aa4d1c00380152136487c04680332411) (q (ReplayFast.packedGroup 6 0x4824116841905e5000690380012412010400740018006002490e8031242600040138005012100060089223001a426c00092090012487400a800b21aa015c0094015801200bc90e400d8022488c0068165000602e2008c003032a227c673911e80130014004400d802e4822004c0092412003490f911f0006481c0bf88f7031624740ca889f059e093c1d08ebb09fe3e1409b870b058a489416e852d0e921dfc36e9226801b005c9114009804a000c0109213005a097c00f4005801e02fc90480030036488c002921d04be002400680108013006c911825f240e006482f80092426342400e40058046003c00c9207000a4824913803124260ccc0168249002a01fa011c00f0b5e48840189213000a006490493ad00560724124826700c600ca00dc01b0052487200dc4cf0036484c90e8023001d00a60189213005255540074023817e555400492088037029c904807304be008c00d80348067076486a401b802e48240049213223e000c00b8c4f2411005e007800180020152002c51b00350006000800300660014909817f0afa0db2002c0032136005c01986d3243a10dc1838f7f0be613d428e8b470a5a102c2478004806700dc0674001802e00cc90e92070072000490940378006005c019921d240e08bc0be852880674ba423b800e8027000c00940018006000400c81831106064c982817d17ea0de48bf401f803e0034425402f8062484c016c02d00124872016c00320be00a491186f302b60542004c00920bd00ae00186f10dfa417c0a88103004e074c4618207244500a6001905f02da447a012c00302e23172011c84b00b2006401140159096109402c90d5001a4f7c00a40239a124352002d0d500a2001200ed0d500b2447c001801d2412071447c945709fa169426a8023023e076419483332442489c40a8e2b244a14f49094023838a23e400e920928ae13f426a86010a5a230c1ab921f036e1ff47c98f8f04ce008c00c909b01aa09a4012825507c600ac187823b08c2117c0a793a6804b104c20d840f2425008e001805d034e20ac09895290442087401382c905b2090ca6d82b90226083c8bf82dd028a07a40a0401d800604c400e806d0152489c1948214803f016486a401584be4872009c03109a6484a007c0030339003600094548013000c092911e8003000c009801f07b20f74003800107660bfc12280231f7a01f47dc81eb008a099c043852722420c5419082f721aa280c5308a7b148e2afc02c820306fa0a743e7823926461fb41a8811e8003001c1ee83db0cc2000401280090ae6070400a90d5001a0e4c00782990c3e00da007c3db0cc22ac436a804e801b001c1ee801521aa0f6c0008009038215cc012917f001e0f640068013146607340148ab10156028c53289ab00960e3c53e811913be058401e8a95043e0874077808701162ae40cb8aa507c24712014c001002a0f6c00985810052126c81e83a680530f6c00a858107ba00040048573000e0704519802522fe003c331800d0cc2185c563803b071229f408c815f13bd00561ed800107ba001c00481c10ae600940078663001a1984014828d07260e2c03480150c2e00ec563401587b600041ee8007001207042b9917f01da009400a8a7d00520e4c519811913be0a3403480af093100a60768025002a027c1ed800107ba001c00481c10ae6019400f930314ca01dc35c804680130094000800d001203b401480c903da00ba014c00901da009400a80010cc60f6c006828d017a01a43a382491d4e0edc4444009804a0f74003800122fe1984007866307b6003486a800900960e4c090838f00521d1c3be8db501b200ec51a81cd004d00260038025000245fc004802d21aa0f6c3308033053200de042849a80670f6c33086d5009e297a016c3dd001e198c1ed800d0cc218fc0af89c3005a00cc1c88a1f02362994a43803b14cd00ce1ee866307b60bac1ca402d871a0e2450f811914b900261ed83dd000e198400080250cc600241c487410e8e16542b7820500a5002600390d5000245fc13e80250762198c0328033005a00dc31f815f001207bc03540098c7a001c1ee800f0cc60034330800927a200fc2d2803a807f001c86a83dd007e010c1d2403f946a282c4f181cd0212443a004d0d5001e0f6c00686610342169430b86d5001100de1ee83d9000e0194000917f004a43541ed866104fa00cc0169121076200dc01f804927a252343238db50f56057c90589e3146a046c563404987ba003c00681bd03421724021c07b00bd00fe1ee866307b63a5c1754037804a00041ee800f0cc60f6c00680370c520bac0cb4037800e00041ee83d900ca45fc01290d507b6198413e8033005a4484331800d002600dc390871d007e1df46da808f093615d4108809b0d4e1ea4368920b0013013c00480c500b500de3af804280670dcc1ee800f07b2198c006866127ba149c01b803f0ebe3064291863d0bd61eac2f9833900d61d743d0920b0066282c4f182a7154d00fe331873e806f0f741ec83db2a2100b654482770419009600383dd07b200b4137803f009a00942178527224229841068a888003001c1ee83d9001a004c00f8117000200dc01680c104de00fc0268025049208841a5842f06d21dac2939121012629845448a59157e00f41bb829b29ea276a01bc007000200dc86a80590009) (ReplayFast.packedGroup 1 0xe003c0018009243a00c490980010dee489437992230df2001407c82a3243e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39561 : (runProg 6 (evenMask 217) (s39561,get4 s39561 0) p39561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h114 h115 h118 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s39561 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3353,(R (R Z6602 u37 37) u101 101),(R u1 Z14 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4159,Z7487,(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1787 u3 3),Z5067,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2402 48),Z5689,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z282,Z3519,Z6897,Z282⟩,⟨(R u21 Z1160 21),Z4508,Z7763,(R u21 Z1160 21)⟩,⟨Z1996,Z5185,Z1996,Z1996⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z5837 u127 127),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R u65 Z447 65),Z3715,(R Z7173 u74 74),(R u65 Z447 65)⟩,⟨(R u32 Z1414 32),Z4757,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2150,(R Z5339 u127 127),Z2150,Z2150⟩,⟨Z2959,(R (R Z6137 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨Z647,Z3875,(R Z7325 u83 83),Z647⟩,⟨(R u32 Z1579 32),Z4935,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2249 48),Z5561,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3120,Z6340,Z3120,Z3120⟩⟩⟩,⟨⟨⟨Z158,Z3397,Z6632,Z158⟩,⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z4203,(R (R (R Z7608 u37 37) u83 83) u101 101),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨Z1833,Z5110,Z1833,Z1833⟩,⟨(R u48 Z2456 48),Z5720,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z308,Z3564,(R (R (R Z6984 u37 37) u89 89) u101 101),Z308⟩,⟨(R u32 Z1210 32),(R Z4588 u127 127),(R (R Z7797 u37 37) u101 101),(R u32 Z1210 32)⟩,⟨Z2028,Z5224,Z2028,Z2028⟩,⟨(R u118 Z2768 118),(R Z5871 u127 127),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3762,(R (R Z7220 u74 74) u83 83),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z4799,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2183,Z5418,Z2183,Z2183⟩,⟨(R Z2996 u114 114),(R Z6193 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z670,Z3987,Z7369,Z670⟩,⟨(R u32 Z1633 32),Z4985,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2286 112),(R Z5585 u127 127),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3180 u54 54),(R Z6438 u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z186,Z3434,Z6700,Z186⟩,⟨(R u82 Z1027 82),Z4260,(R (R (R Z7697 u37 37) u89 89) u101 101),(R u82 Z1027 82)⟩,⟨Z1854,Z5133,Z1854,Z1854⟩,⟨(R u112 Z2474 112),Z5750,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z340,Z3639,Z7025,Z340⟩,⟨Z1255,Z4668,Z7841,Z1255⟩,⟨(R u112 Z2065 112),Z5256,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2797,(R (R Z6000 u37 37) u101 101),Z2797,Z2797⟩⟩,⟨⟨(R Z563 u67 67),Z3823,(R Z7253 u74 74),(R Z563 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4887,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2205,Z5445,Z2205,Z2205⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z6229 u74 74),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4067,Z7397,(R Z718 u74 74)⟩,⟨(R u96 Z1651 96),Z5016,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2333,Z5618,Z2333,Z2333⟩,⟨Z3233,(R Z6522 u89 89),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3463,(R Z6830 u89 89),(R u65 Z231 65)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4396,(R (R Z7733 u37 37) u101 101),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1942,(R Z5156 u127 127),Z1942,Z1942⟩,⟨(R u113 Z2516 113),Z5786,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z366,Z3677,Z7136,Z366⟩,⟨Z1372,(R Z4727 u127 127),Z1372,Z1372⟩,⟨Z2115,Z5293,Z2115,Z2115⟩,⟨(R u118 Z2867 118),Z6061,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z616,Z3856,(R Z7272 u74 74),Z616⟩,⟨(R u96 Z1547 96),Z4916,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2230,Z5528,Z2230,Z2230⟩,⟨Z3086,Z6280,Z3086,Z3086⟩⟩,⟨⟨Z747,Z4103,Z7454,Z747⟩,⟨Z1723,(R Z5046 u127 127),Z1723,Z1723⟩,⟨(R u48 Z2360 48),Z5654,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,Z6557,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R (R Z6608 u37 37) u101 101),(R u65 Z23 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4171,(R (R (R Z7589 u37 37) u83 83) u101 101),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z5071,Z1796,Z1796⟩,⟨(R u48 Z2406 48),Z5700,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z288,Z3525,(R Z6916 u74 74),Z288⟩,⟨Z1167,Z4528,Z7768,Z1167⟩,⟨(R Z2001 u37 37),(R Z5192 u127 127),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z2679 u115 115),Z5845,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z472,Z3726,(R Z7181 u74 74),Z472⟩,⟨(R u32 Z1424 32),(R Z4767 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2155,Z5374,Z2155,Z2155⟩,⟨(R (R Z2970 u50 50) u57 57),Z6142,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z652,Z3879,(R (R (R Z7345 u37 37) u89 89) u101 101),Z652⟩,⟨(R u96 Z1599 96),Z4956,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2259 48),(R Z5565 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3137,(R (R Z6408 u83 83) u89 89),Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3415,Z6644,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4212,(R Z7614 u83 83),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1839,Z5117,Z1839,Z1839⟩,⟨(R u48 Z2461 48),Z5728,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z315,Z3596,Z6998,Z315⟩,⟨(R u32 Z1219 32),Z4611,(R (R Z7802 u37 37) u101 101),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z5228,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2775 118),(R (R Z5923 u37 37) u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z539,Z3767,(R (R Z7239 u74 74) u89 89),Z539⟩,⟨Z1466,Z4822,Z1466,Z1466⟩,⟨(R Z2187 u74 74),Z5431,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3005,(R Z6200 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z678,Z4027,(R (R Z7374 u37 37) u101 101),Z678⟩,⟨(R u32 Z1638 32),Z4992,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2302,Z5589,Z2302,Z2302⟩,⟨(R u118 Z3189 118),(R Z6445 u83 83),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3443,Z6721,(R Z190 u67 67)⟩,⟨(R u82 Z1031 82),Z4291,(R (R (R Z7705 u37 37) u89 89) u101 101),(R u82 Z1031 82)⟩,⟨Z1859,Z5139,Z1859,Z1859⟩,⟨(R u112 Z2478 112),Z5764,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3647,(R (R (R Z7045 u37 37) u74 74) u101 101),(R Z347 u67 67)⟩,⟨Z1307,Z4683,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z5261,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2816,Z6014,Z2816,Z2816⟩⟩,⟨⟨Z568,Z3829,(R Z7258 u74 74),Z568⟩,⟨(R (R Z1518 u85 85) u89 89),Z4904,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2211,(R Z5472 u127 127),Z2211,Z2211⟩,⟨Z3052,(R Z6244 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R Z723 u74 74),Z4075,(R Z7421 u83 83),(R Z723 u74 74)⟩,⟨(R u96 Z1655 96),Z5022,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2342 u101 101),(R Z5624 u127 127),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3264,(R Z6530 u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z261,Z3498,Z6846,Z261⟩,⟨(R u21 Z1098 21),Z4411,(R (R Z7741 u37 37) u101 101),(R u21 Z1098 21)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5163,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2645,Z5797,Z2645,Z2645⟩⟩,⟨⟨Z378,Z3683,(R (R Z7145 u37 37) u101 101),Z378⟩,⟨Z1380,Z4736,Z1380,Z1380⟩,⟨Z2128,Z5304,Z2128,Z2128⟩,⟨(R u118 Z2878 118),Z6074,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z622,Z3860,(R Z7281 u74 74),Z622⟩,⟨(R u96 Z1557 96),Z4922,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2234,Z5534,Z2234,Z2234⟩,⟨Z3099,Z6290,Z3099,Z3099⟩⟩,⟨⟨Z762,Z4116,(R (R Z7462 u37 37) u101 101),Z762⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z5055 u127 127),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2364 48),Z5661,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,Z6566,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3384,(R (R Z6617 u37 37) u101 101),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u82 Z920 82),Z4184,(R Z7595 u83 83),(R u82 Z920 82)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5087 u127 127),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2410 48),(R Z5707 u127 127),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z293,Z3536,Z6931,Z293⟩,⟨(R (R Z1196 u83 83) u85 85),(R Z4551 u127 127),(R (R Z7773 u37 37) u101 101),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2020,Z5209,Z2020,Z2020⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z5852 u127 127),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3738,(R (R Z7191 u74 74) u89 89),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z4773,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2159,Z5394,Z2159,Z2159⟩,⟨Z2978,Z6154,Z2978,Z2978⟩⟩,⟨⟨Z660,Z3883,(R (R Z7354 u37 37) u101 101),Z660⟩,⟨(R u96 Z1604 96),Z4961,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2269 112),Z5577,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3152 u127 127),(R (R (R Z6418 u37 37) u83 83) u101 101),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩⟩,⟨⟨⟨Z178,Z3422,Z6657,Z178⟩,⟨Z996,Z4231,(R Z7630 u83 83),Z996⟩,⟨Z1845,Z5122,Z1845,Z1845⟩,⟨(R u48 Z2465 48),Z5736,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z323 u3 3),Z3616,Z7002,(R Z323 u3 3)⟩,⟨(R u96 Z1235 96),Z4628,(R (R Z7812 u37 37) u101 101),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z5240,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z5954,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z545,Z3774,(R (R Z7244 u74 74) u89 89),Z545⟩,⟨(R u21 Z1483 21),(R Z4848 u127 127),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2192,Z5435,Z2192,Z2192⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6205 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z689,Z4035,Z7381,Z689⟩,⟨(R u96 Z1643 96),Z5000,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2314,Z5601,Z2314,Z2314⟩,⟨(R u118 Z3201 118),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3451,(R Z6754 u74 74),(R u1 Z195 1)⟩,⟨(R u21 Z1046 21),Z4308,(R (R (R Z7710 u37 37) u89 89) u101 101),(R u21 Z1046 21)⟩,⟨Z1865,Z5144,Z1865,Z1865⟩,⟨(R u112 Z2482 112),Z5771,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3654,Z7073,(R Z352 u67 67)⟩,⟨(R Z1328 u18 18),Z4699,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2084,Z5265,Z2084,Z2084⟩,⟨(R Z2836 u115 115),Z6024,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z587,Z3842,(R Z7263 u74 74),Z587⟩,⟨(R u32 Z1522 32),Z4908,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2218,(R Z5493 u127 127),Z2218,Z2218⟩,⟨Z3066,Z6255,Z3066,Z3066⟩⟩,⟨⟨Z737,Z4084,(R Z7440 u89 89),Z737⟩,⟨Z1659,(R Z5028 u127 127),Z1659,Z1659⟩,⟨(R Z2346 u101 101),Z5638,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6537 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3505,(R (R Z6859 u37 37) u101 101),(R Z268 u2 2)⟩,⟨(R u118 (R u82 Z1134 82) 118),Z4448,(R (R Z7746 u37 37) u101 101),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R u118 Z1966 118),Z5172,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z5806 u127 127),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z386,Z3699,(R (R Z7150 u37 37) u101 101),Z386⟩,⟨Z1405,Z4744,Z1405,Z1405⟩,⟨Z2134,(R Z5312 u127 127),Z2134,Z2134⟩,⟨(R u113 Z2924 113),Z6090,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z633,Z3864,(R Z7296 u89 89),Z633⟩,⟨(R u96 Z1561 96),Z4927,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2238,(R Z5541 u127 127),Z2238,Z2238⟩,⟨Z3104,Z6313,Z3104,Z3104⟩⟩,⟨⟨Z767,Z4124,(R (R Z7467 u37 37) u101 101),Z767⟩,⟨Z1756,Z5059,Z1756,Z1756⟩,⟨(R u112 Z2378 112),(R Z5671 u127 127),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,(R (R Z6571 u37 37) u101 101),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3392,(R (R Z6624 u37 37) u101 101),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R Z930 u81 81) 82),Z4195,(R Z7603 u83 83),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1821,Z5097,Z1821,Z1821⟩,⟨(R u112 Z2431 112),Z5715,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z297,Z3557,(R Z6961 u83 83),Z297⟩,⟨(R (R Z1200 u83 83) u85 85),Z4576,Z7783,(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2024 u101 101),Z5214,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u113 Z2718 113),(R Z5862 u127 127),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z518,Z3758,(R Z7196 u74 74),Z518⟩,⟨(R u96 Z1445 96),Z4778,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,(R Z5411 u127 127),Z2168,Z2168⟩,⟨Z2988,(R Z6170 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z666,Z3975,Z7360,Z666⟩,⟨(R u32 Z1629 32),Z4980,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2279 112),Z5581,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3156,(R Z6424 u83 83),Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z182,Z3428,Z6671,Z182⟩,⟨(R Z1010 u18 18),Z4248,(R Z7690 u89 89),(R Z1010 u18 18)⟩,⟨Z1850,Z5128,Z1850,Z1850⟩,⟨(R u48 Z2469 48),Z5744,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z330,Z3620,(R (R Z7013 u37 37) u101 101),Z330⟩,⟨(R u96 Z1242 96),Z4652,(R (R Z7816 u37 37) u101 101),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5248,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2787,Z5966,Z2787,Z2787⟩⟩,⟨⟨Z557,Z3799,(R Z7248 u74 74),Z557⟩,⟨Z1489,Z4863,Z1489,Z1489⟩,⟨Z2201,Z5439,Z2201,Z2201⟩,⟨Z3029,(R Z6220 u74 74),Z3029,Z3029⟩⟩,⟨⟨Z697,Z4052,Z7392,Z697⟩,⟨(R u96 Z1647 96),Z5007,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2319 u37 37),Z5611,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3222,(R Z6508 u89 89),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3456,(R (R Z6771 u37 37) u101 101),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1058 21),Z4344,(R Z7721 u89 89),(R u21 Z1058 21)⟩,⟨Z1869,Z5150,Z1869,Z1869⟩,⟨(R u112 Z2487 112),(R Z5778 u127 127),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z357,Z3671,(R (R (R Z7120 u37 37) u89 89) u101 101),Z357⟩,⟨(R u82 Z1351 82),Z4711,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5277,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2861 u54 54),(R Z6036 u74 74),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z599,Z3850,(R (R (R Z7268 u37 37) u74 74) u101 101),Z599⟩,⟨(R u32 Z1533 32),Z4912,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2226,Z5522,Z2226,Z2226⟩,⟨Z3077,(R (R Z6262 u37 37) u101 101),Z3077,Z3077⟩⟩,⟨⟨Z741,Z4095,Z7449,Z741⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5040,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),(R Z5649 u127 127),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,Z6541,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z275,Z3512,Z6865,Z275⟩,⟨Z1148,Z4476,Z7752,Z1148⟩,⟨(R u118 Z1970 118),Z5181,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2671,(R Z5816 u127 127),Z2671,Z2671⟩⟩,⟨⟨Z403,Z3706,Z7167,Z403⟩,⟨(R (R Z1410 u83 83) u89 89),Z4749,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2141,Z5335,Z2141,Z2141⟩,⟨(R u113 Z2936 113),(R Z6104 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z643 u9 9),Z3871,Z7305,(R Z643 u9 9)⟩,⟨(R u32 Z1575 32),Z4931,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2242,Z5549,Z2242,Z2242⟩,⟨Z3109,(R (R Z6320 u37 37) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z773,Z4147,Z7473,Z773⟩,⟨(R Z1762 u114 114),Z5063,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2388 112),Z5678,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,Z6585,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3357,(R (R Z6603 u37 37) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4164,Z7488,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5068,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2403 48),Z5691,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z284,Z3521,Z6900,Z284⟩,⟨(R u21 Z1161 21),(R Z4511 u127 127),Z7764,(R u21 Z1161 21)⟩,⟨Z1997,(R Z5186 u127 127),Z1997,Z1997⟩,⟨(R (R Z2676 u114 114) u115 115),Z5838,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R u65 Z450 65),Z3716,(R Z7178 u74 74),(R u65 Z450 65)⟩,⟨(R u32 Z1418 32),Z4760,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2151,(R Z5362 u127 127),Z2151,Z2151⟩,⟨Z2962,(R (R Z6138 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨Z648,Z3876,(R Z7328 u83 83),Z648⟩,⟨(R u32 Z1580 32),(R Z4936 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2253 48),Z5562,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,Z6344,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z159,Z3399,Z6638,Z159⟩,⟨Z941,Z4204,(R (R (R Z7609 u37 37) u83 83) u101 101),Z941⟩,⟨Z1834,(R Z5114 u127 127),Z1834,Z1834⟩,⟨(R u48 Z2457 48),Z5723,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z309,Z3566,Z6992,Z309⟩,⟨(R u32 Z1215 32),Z4596,(R (R Z7799 u37 37) u101 101),(R u32 Z1215 32)⟩,⟨(R Z2029 u101 101),Z5225,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u118 Z2769 118),(R Z5872 u127 127),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3763,(R (R Z7224 u74 74) u83 83),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z4800,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2184 u74 74),Z5422,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z2997 u114 114),(R Z6195 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z671,Z3988,(R (R Z7370 u37 37) u101 101),Z671⟩,⟨(R u32 Z1634 32),Z4986,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2287 112),(R Z5586 u127 127),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R Z6440 u83 83),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z187,Z3436,Z6708,Z187⟩,⟨(R u82 Z1028 82),Z4279,(R Z7698 u89 89),(R u82 Z1028 82)⟩,⟨Z1856,Z5136,Z1856,Z1856⟩,⟨(R u112 Z2475 112),(R Z5751 u127 127),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z341,Z3641,Z7026,Z341⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4671 u127 127),Z7842,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5258,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2801,Z6002,Z2801,Z2801⟩⟩,⟨⟨(R Z564 u67 67),Z3826,(R Z7255 u74 74),(R Z564 u67 67)⟩,⟨(R Z1515 u89 89),(R Z4900 u127 127),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2208,Z5447,Z2208,Z2208⟩,⟨(R Z3049 u115 115),(R Z6230 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z719 u74 74),Z4068,(R (R Z7412 u83 83) u89 89),(R Z719 u74 74)⟩,⟨(R u96 Z1652 96),Z5019,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2334,Z5619,Z2334,Z2334⟩,⟨Z3234,(R Z6524 u89 89),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3464,(R (R (R Z6831 u37 37) u89 89) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4399,Z7738,(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5158,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u113 Z2518 113),(R Z5787 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z374,Z3679,(R (R Z7137 u37 37) u101 101),Z374⟩,⟨Z1374,(R Z4732 u127 127),Z1374,Z1374⟩,⟨Z2116,Z5296,Z2116,Z2116⟩,⟨(R u118 Z2869 118),Z6063,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z617 u74 74),Z3857,(R Z7276 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z4917,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2231,Z5529,Z2231,Z2231⟩,⟨Z3087,Z6284,Z3087,Z3087⟩⟩,⟨⟨Z748,Z4104,Z7457,Z748⟩,⟨(R Z1734 u2 2),Z5049,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2361 48),Z5656,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z6560,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R (R Z6613 u37 37) u101 101),(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4172,(R Z7590 u83 83),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1812 u115 115),(R Z5072 u127 127),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2407 48),(R Z5701 u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z289,Z3528,(R (R Z6924 u37 37) u101 101),Z289⟩,⟨Z1173,Z4531,(R (R Z7769 u37 37) u101 101),Z1173⟩,⟨Z2002,Z5197,Z2002,Z2002⟩,⟨(R Z2680 u114 114),(R Z5846 u127 127),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z475,Z3733,(R Z7185 u74 74),Z475⟩,⟨(R u32 Z1425 32),Z4769,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2156,(R Z5381 u127 127),Z2156,Z2156⟩,⟨(R (R Z2971 u50 50) u57 57),Z6145,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z653,Z3880,(R Z7347 u89 89),Z653⟩,⟨(R u96 Z1600 96),Z4957,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2260 48),(R Z5571 u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3139,(R Z6412 u83 83),Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3417,Z6648,(R (R Z163 u2 2) u3 3)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4216,(R Z7615 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z5118,Z1840,Z1840⟩,⟨(R u48 Z2462 48),(R Z5731 u127 127),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z320,Z3613,Z6999,Z320⟩,⟨(R u32 Z1221 32),Z4616,(R (R Z7804 u37 37) u101 101),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z5231,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2776 118),Z5930,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z541,Z3769,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z541⟩,⟨(R u21 Z1474 21),(R Z4825 u127 127),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2188 u74 74),Z5432,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3006,(R (R (R Z6201 u37 37) u74 74) u101 101),Z3006,Z3006⟩⟩,⟨⟨Z679,Z4028,(R (R Z7375 u37 37) u101 101),Z679⟩,⟨(R u32 Z1639 32),Z4993,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2305,Z5591,Z2305,Z2305⟩,⟨Z3190,(R Z6448 u83 83),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3445,(R (R Z6723 u37 37) u101 101),(R Z191 u67 67)⟩,⟨Z1035,Z4295,(R (R (R Z7706 u37 37) u89 89) u101 101),Z1035⟩,⟨Z1860,Z5140,Z1860,Z1860⟩,⟨(R u112 Z2479 112),Z5765,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3649,(R Z7046 u74 74),(R Z348 u67 67)⟩,⟨Z1310,Z4688,Z1310,Z1310⟩,⟨(R u112 Z2074 112),Z5262,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2823,Z6018,Z2823,Z2823⟩⟩,⟨⟨Z569,Z3830,(R Z7259 u74 74),Z569⟩,⟨Z1519,Z4905,Z1519,Z1519⟩,⟨Z2212,Z5484,Z2212,Z2212⟩,⟨Z3054,(R Z6250 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z724,Z4079,(R Z7422 u83 83),Z724⟩,⟨(R u96 Z1656 96),Z5023,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2343 u101 101),Z5632,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6532 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z262,Z3500,(R (R Z6848 u37 37) u101 101),Z262⟩,⟨(R u21 Z1103 21),Z4416,(R (R Z7742 u37 37) u101 101),(R u21 Z1103 21)⟩,⟨(R Z1950 u54 54),(R Z5164 u127 127),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2646,Z5800,Z2646,Z2646⟩⟩,⟨⟨Z379,Z3684,(R (R Z7146 u37 37) u101 101),Z379⟩,⟨Z1383,Z4737,Z1383,Z1383⟩,⟨Z2130,Z5305,Z2130,Z2130⟩,⟨(R u118 Z2879 118),Z6076,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z627,Z3861,(R Z7282 u74 74),Z627⟩,⟨(R u96 Z1558 96),Z4923,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2235,Z5535,Z2235,Z2235⟩,⟨Z3100,Z6292,Z3100,Z3100⟩⟩,⟨⟨Z763,(R Z4119 u127 127),(R (R Z7464 u37 37) u101 101),Z763⟩,⟨Z1749,(R Z5056 u127 127),Z1749,Z1749⟩,⟨(R u112 Z2375 112),(R Z5662 u127 127),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,Z6568,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3385,(R (R Z6618 u37 37) u101 101),(R u65 Z62 65)⟩,⟨(R u82 Z921 82),(R Z4187 u127 127),(R (R (R Z7597 u37 37) u83 83) u101 101),(R u82 Z921 82)⟩,⟨Z1818,Z5089,Z1818,Z1818⟩,⟨(R u48 Z2411 48),Z5710,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z294,Z3543,(R (R Z6938 u37 37) u101 101),Z294⟩,⟨(R (R Z1197 u83 83) u85 85),Z4564,(R (R Z7774 u37 37) u101 101),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2021,Z5211,Z2021,Z2021⟩,⟨(R u49 (R u21 Z2699 21) 49),Z5855,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3739,(R Z7193 u74 74),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z4774,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2162,(R Z5396 u127 127),Z2162,Z2162⟩,⟨Z2982,Z6156,Z2982,Z2982⟩⟩,⟨⟨Z663,Z3884,Z7355,Z663⟩,⟨(R u96 Z1606 96),(R Z4965 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2273 112),Z5578,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3153 u127 127),(R (R (R Z6419 u37 37) u83 83) u101 101),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨Z179,Z3424,Z6664,Z179⟩,⟨Z997,Z4232,(R Z7632 u83 83),Z997⟩,⟨Z1846,Z5125,Z1846,Z1846⟩,⟨(R u48 Z2466 48),(R Z5737 u127 127),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z326 u3 3),Z3617,(R (R Z7009 u37 37) u101 101),(R Z326 u3 3)⟩,⟨(R u96 Z1236 96),Z4632,(R (R Z7813 u37 37) u101 101),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z5241,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z5956,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z548,Z3793,(R (R Z7245 u74 74) u89 89),Z548⟩,⟨(R u21 Z1484 21),Z4853,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2193,Z5436,Z2193,Z2193⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6206 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z690,Z4039,Z7382,Z690⟩,⟨(R u96 Z1644 96),(R Z5001 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2316 u37 37),Z5602,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u118 Z3202 118),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3452,(R (R (R Z6756 u37 37) u74 74) u101 101),(R u1 Z199 1)⟩,⟨(R u21 Z1051 21),Z4316,(R (R (R Z7711 u37 37) u89 89) u101 101),(R u21 Z1051 21)⟩,⟨Z1866,Z5145,Z1866,Z1866⟩,⟨(R u112 Z2483 112),Z5772,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z353,Z3656,(R (R Z7074 u37 37) u101 101),Z353⟩,⟨Z1330,Z4704,Z1330,Z1330⟩,⟨(R Z2105 u9 9),Z5266,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z2838 u115 115) u127 127),Z6026,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩⟩,⟨⟨Z588,Z3847,(R Z7264 u74 74),Z588⟩,⟨(R u32 Z1523 32),Z4909,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,(R Z5498 u127 127),Z2223,Z2223⟩,⟨Z3067,Z6257,Z3067,Z3067⟩⟩,⟨⟨Z738,Z4087,Z7444,Z738⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5030,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2347 u101 101),Z5641,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6538 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3506,(R (R Z6860 u37 37) u101 101),(R Z269 u2 2)⟩,⟨(R u82 Z1138 82),Z4452,(R (R Z7747 u37 37) u101 101),(R u82 Z1138 82)⟩,⟨(R u118 Z1967 118),Z5173,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2650 u50 50) u51 51),Z5809,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z391,Z3701,(R (R Z7151 u37 37) u101 101),Z391⟩,⟨(R (R Z1407 u83 83) u89 89),Z4745,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2135,Z5314,Z2135,Z2135⟩,⟨(R u113 Z2927 113),Z6092,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z634,Z3866,(R (R Z7299 u37 37) u101 101),Z634⟩,⟨Z1572,Z4928,Z1572,Z1572⟩,⟨Z2239,Z5543,Z2239,Z2239⟩,⟨Z3105,(R (R Z6317 u37 37) u101 101),Z3105,Z3105⟩⟩,⟨⟨Z768,Z4135,Z7468,Z768⟩,⟨(R Z1759 u114 114),Z5060,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2385 112),Z5672,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R (R Z6572 u37 37) u101 101),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3393,(R (R Z6626 u37 37) u101 101),(R u65 Z68 65)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4196,(R Z7604 u83 83),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1822,Z5100,Z1822,Z1822⟩,⟨(R u112 Z2432 112),(R Z5716 u127 127),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z298,Z3559,(R (R (R Z6963 u37 37) u83 83) u101 101),Z298⟩,⟨(R u32 Z1203 32),Z4579,Z7793,(R u32 Z1203 32)⟩,⟨(R Z2025 u101 101),Z5215,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 Z2762 118),(R Z5865 u127 127),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z519,Z3759,(R (R Z7217 u74 74) u83 83),Z519⟩,⟨(R u96 Z1446 96),Z4779,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2170,(R Z5414 u127 127),Z2170,Z2170⟩,⟨Z2991,(R Z6172 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z667,Z3976,Z7361,Z667⟩,⟨(R u32 Z1630 32),Z4981,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2280 112),Z5582,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3157 u127 127),(R Z6426 u83 83),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩⟩,⟨⟨⟨Z183,Z3430,Z6672,Z183⟩,⟨(R Z1011 u18 18),(R Z4251 u127 127),(R Z7693 u89 89),(R Z1011 u18 18)⟩,⟨Z1851,Z5129,Z1851,Z1851⟩,⟨(R u48 Z2471 48),Z5745,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z334,Z3632,(R (R Z7014 u37 37) u101 101),Z334⟩,⟨(R u96 Z1244 96),Z4656,(R (R Z7817 u37 37) u101 101),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5249,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2789,Z5992,Z2789,Z2789⟩⟩,⟨⟨(R Z559 u67 67),Z3800,(R (R (R Z7249 u37 37) u74 74) u101 101),(R Z559 u67 67)⟩,⟨Z1502,(R Z4867 u127 127),Z1502,Z1502⟩,⟨Z2202,Z5440,Z2202,Z2202⟩,⟨Z3035,(R Z6221 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z705,Z4055,Z7393,Z705⟩,⟨(R u96 Z1648 96),Z5012,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2327,Z5612,Z2327,Z2327⟩,⟨Z3223,(R Z6510 u89 89),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3458,Z6775,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1062 21),Z4375,(R Z7729 u89 89),(R u21 Z1062 21)⟩,⟨Z1870,Z5151,Z1870,Z1870⟩,⟨(R u49 Z2500 49),Z5781,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z359,Z3672,(R (R Z7129 u37 37) u101 101),Z359⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z4719 u127 127),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2110,Z5280,Z2110,Z2110⟩,⟨(R Z2864 u54 54),Z6040,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z612 u74 74),Z3852,(R (R (R Z7269 u37 37) u74 74) u101 101),(R Z612 u74 74)⟩,⟨(R u32 Z1534 32),Z4913,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2227,Z5524,Z2227,Z2227⟩,⟨Z3078,Z6266,Z3078,Z3078⟩⟩,⟨⟨Z742,Z4096,Z7451,Z742⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5041 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2351 48),(R Z5651 u127 127),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,Z6542,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z276,Z3514,Z6867,Z276⟩,⟨(R u21 Z1149 21),Z4488,Z7753,(R u21 Z1149 21)⟩,⟨(R Z1972 u101 101),(R Z5182 u127 127),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2672,(R Z5831 u127 127),Z2672,Z2672⟩⟩,⟨⟨Z404,Z3707,Z7169,Z404⟩,⟨(R Z1411 u83 83),(R Z4750 u127 127),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2144,Z5336,Z2144,Z2144⟩,⟨(R Z2942 u89 89),Z6108,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z644 u9 9),Z3872,(R (R Z7321 u83 83) u89 89),(R Z644 u9 9)⟩,⟨(R u32 Z1576 32),Z4932,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2243 48),(R Z5550 u127 127),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3113,Z6322,Z3113,Z3113⟩⟩,⟨⟨Z774,Z4148,Z7477,Z774⟩,⟨(R Z1763 u114 114),Z5064,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2389 112),(R Z5679 u127 127),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z6587,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R (R Z6604 u37 37) u101 101),(R u65 Z20 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4167,(R (R Z7578 u83 83) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5069,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2404 48),(R Z5692 u127 127),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z286,Z3522,(R Z6907 u74 74),Z286⟩,⟨(R u21 Z1162 21),(R Z4512 u127 127),Z7765,(R u21 Z1162 21)⟩,⟨(R Z1998 u37 37),(R Z5189 u127 127),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R (R Z2677 u114 114) u115 115),Z5841,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3719,(R Z7179 u74 74),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1419 32),Z4761,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2153,Z5368,Z2153,Z2153⟩,⟨Z2965,(R (R Z6139 u37 37) u101 101),Z2965,Z2965⟩⟩,⟨⟨Z650,Z3877,(R Z7329 u83 83),Z650⟩,⟨(R u32 Z1581 32),(R Z4951 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2254 48),Z5563,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3127 u57 57),Z6348,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩⟩,⟨⟨⟨Z160,Z3412,Z6641,Z160⟩,⟨(R (R Z958 u17 17) u51 51),Z4207,(R (R (R Z7610 u37 37) u83 83) u101 101),(R (R Z958 u17 17) u51 51)⟩,⟨Z1837,Z5115,Z1837,Z1837⟩,⟨(R u48 Z2458 48),(R Z5724 u127 127),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z310,Z3572,(R (R Z6993 u37 37) u101 101),Z310⟩,⟨(R u32 Z1216 32),Z4600,(R (R Z7800 u37 37) u101 101),(R u32 Z1216 32)⟩,⟨Z2030,Z5226,Z2030,Z2030⟩,⟨(R u118 Z2770 118),Z5875,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3764,(R (R Z7225 u74 74) u83 83),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z4805,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2185 u74 74),Z5423,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2998 u114 114),(R Z6196 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z676,Z4012,(R (R Z7371 u37 37) u101 101),Z676⟩,⟨(R u32 Z1636 32),Z4989,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2295,Z5587,Z2295,Z2295⟩,⟨(R Z3182 u54 54),(R Z6442 u83 83),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3437,Z6710,(R Z188 u67 67)⟩,⟨(R u82 Z1029 82),Z4283,(R Z7701 u89 89),(R u82 Z1029 82)⟩,⟨Z1857,(R Z5137 u127 127),Z1857,Z1857⟩,⟨(R u112 Z2476 112),(R Z5752 u127 127),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z342,Z3642,Z7033,Z342⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z4672 u127 127),Z7850,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z5259,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2807,Z6004,Z2807,Z2807⟩⟩,⟨⟨Z565,Z3827,(R Z7256 u74 74),Z565⟩,⟨(R Z1516 u85 85),(R Z4902 u127 127),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2209,(R Z5453 u127 127),Z2209,Z2209⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z6232 u74 74),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R Z720 u74 74),Z4071,(R Z7413 u83 83),(R Z720 u74 74)⟩,⟨(R u96 Z1653 96),(R Z5020 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2337,Z5620,Z2337,Z2337⟩,⟨Z3235,(R Z6526 u89 89),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z247,Z3465,(R Z6837 u89 89),Z247⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4400,Z7739,(R u21 (R Z1068 u17 17) 21)⟩,⟨(R Z1946 u37 37),Z5159,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z5788 u127 127),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z375,Z3680,Z7141,Z375⟩,⟨Z1375,Z4733,Z1375,Z1375⟩,⟨Z2119,Z5298,Z2119,Z2119⟩,⟨(R u118 Z2870 118),(R (R Z6070 u37 37) u101 101),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z618,Z3858,(R Z7277 u74 74),Z618⟩,⟨(R u96 Z1549 96),Z4919,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2232,Z5530,Z2232,Z2232⟩,⟨Z3092,Z6288,Z3092,Z3092⟩⟩,⟨⟨Z749,Z4111,Z7460,Z749⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z5050 u127 127),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2362 48),Z5658,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,Z6564,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3378,(R (R Z6614 u37 37) u101 101),(R u65 Z30 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4175,(R Z7591 u83 83),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5077,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2408 48),(R Z5704 u127 127),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z290,Z3531,Z6928,Z290⟩,⟨Z1194,Z4536,(R (R Z7770 u37 37) u101 101),Z1194⟩,⟨Z2009,Z5203,Z2009,Z2009⟩,⟨Z2681,(R Z5849 u127 127),Z2681,Z2681⟩⟩,⟨⟨Z478,Z3735,(R Z7186 u74 74),Z478⟩,⟨(R u32 Z1426 32),Z4770,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2157,(R Z5389 u127 127),Z2157,Z2157⟩,⟨Z2973,Z6148,Z2973,Z2973⟩⟩,⟨⟨Z658,Z3881,(R Z7349 u89 89),Z658⟩,⟨(R u96 Z1601 96),Z4959,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2261 48),Z5574,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3150,(R Z6413 u83 83),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3418,Z6649,(R (R Z164 u2 2) u3 3)⟩,⟨Z989,Z4220,(R Z7616 u83 83),Z989⟩,⟨Z1843,Z5120,Z1843,Z1843⟩,⟨(R u48 Z2463 48),Z5732,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z321 u3 3),Z3614,Z7000,(R Z321 u3 3)⟩,⟨(R u96 Z1229 96),(R Z4619 u127 127),(R (R Z7806 u37 37) u101 101),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z5235,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2780 118),Z5943,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z542,Z3771,(R (R Z7241 u74 74) u89 89),Z542⟩,⟨Z1479,Z4831,Z1479,Z1479⟩,⟨Z2189,Z5433,Z2189,Z2189⟩,⟨Z3009,(R (R (R Z6202 u37 37) u74 74) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z680,Z4031,(R (R Z7376 u37 37) u101 101),Z680⟩,⟨(R u32 Z1640 32),Z4994,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2307,Z5592,Z2307,Z2307⟩,⟨(R u118 Z3192 118),(R Z6496 u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3446,Z6724,(R Z192 u67 67)⟩,⟨(R Z1040 u83 83),Z4299,(R (R (R Z7708 u37 37) u89 89) u101 101),(R Z1040 u83 83)⟩,⟨Z1863,Z5141,Z1863,Z1863⟩,⟨(R u112 Z2480 112),(R Z5767 u127 127),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3651,(R Z7050 u74 74),(R Z349 u67 67)⟩,⟨Z1313,(R Z4691 u127 127),Z1313,Z1313⟩,⟨(R u112 Z2076 112),Z5263,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2834 u115 115) u127 127),Z6020,(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩⟩,⟨⟨Z579,Z3831,(R Z7261 u74 74),Z579⟩,⟨(R u32 Z1520 32),Z4906,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2214,(R Z5487 u127 127),Z2214,Z2214⟩,⟨Z3055,(R Z6252 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z735,Z4080,(R Z7435 u89 89),Z735⟩,⟨(R u96 Z1657 96),Z5024,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2344,Z5636,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6533,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z263,Z3501,(R (R Z6856 u37 37) u101 101),Z263⟩,⟨(R (R Z1121 u18 18) u54 54),Z4432,(R (R Z7744 u37 37) u101 101),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u118 Z1962 118),Z5167,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2647,(R Z5801 u127 127),Z2647,Z2647⟩⟩,⟨⟨Z380,Z3686,(R (R Z7148 u37 37) u101 101),Z380⟩,⟨Z1385,Z4740,Z1385,Z1385⟩,⟨Z2131,(R Z5306 u127 127),Z2131,Z2131⟩,⟨Z2891,Z6080,Z2891,Z2891⟩⟩,⟨⟨Z628,Z3862,(R Z7291 u74 74),Z628⟩,⟨(R u96 Z1559 96),Z4924,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2236,Z5536,Z2236,Z2236⟩,⟨Z3101,(R Z6308 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z764,(R Z4120 u127 127),(R (R Z7465 u37 37) u101 101),Z764⟩,⟨Z1751,Z5057,Z1751,Z1751⟩,⟨(R u112 Z2376 112),Z5663,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,(R (R Z6569 u37 37) u101 101),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3386,(R (R Z6620 u37 37) u101 101),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z923 82),(R Z4188 u127 127),(R Z7598 u83 83),(R u82 Z923 82)⟩,⟨Z1819,Z5091,Z1819,Z1819⟩,⟨(R u112 Z2428 112),Z5711,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z295,Z3553,Z6942,Z295⟩,⟨(R Z1198 u85 85),Z4568,(R (R Z7775 u37 37) u101 101),(R Z1198 u85 85)⟩,⟨Z2022,Z5212,Z2022,Z2022⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z5859 u127 127),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3741,(R (R (R Z7194 u37 37) u74 74) u101 101),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z4775,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,(R Z5402 u127 127),Z2164,Z2164⟩,⟨Z2984,Z6160,Z2984,Z2984⟩⟩,⟨⟨Z664,Z3885,Z7358,Z664⟩,⟨(R Z1624 u127 127),Z4971,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2274 112),Z5579,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3154 u127 127),(R (R (R Z6420 u37 37) u83 83) u101 101),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩⟩,⟨⟨⟨Z180,Z3425,Z6668,Z180⟩,⟨Z999,Z4236,(R Z7688 u89 89),Z999⟩,⟨Z1847,(R Z5126 u127 127),Z1847,Z1847⟩,⟨(R u48 Z2467 48),Z5741,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z328,Z3618,(R (R Z7010 u37 37) u101 101),Z328⟩,⟨(R u96 Z1238 96),Z4639,(R (R Z7814 u37 37) u101 101),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5242,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z5963 u74 74),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z550,Z3794,(R (R Z7246 u74 74) u89 89),Z550⟩,⟨Z1485,Z4854,Z1485,Z1485⟩,⟨Z2199,Z5437,Z2199,Z2199⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6208 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z694,(R Z4047 u127 127),Z7384,Z694⟩,⟨(R u96 Z1645 96),Z5003,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2317 u37 37),Z5603,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R u118 Z3204 118),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3454,(R Z6766 u83 83),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1056 21),Z4319,(R Z7714 u89 89),(R u21 Z1056 21)⟩,⟨Z1867,Z5146,Z1867,Z1867⟩,⟨(R u112 Z2484 112),Z5774,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z354,Z3658,(R (R (R Z7099 u37 37) u83 83) u101 101),Z354⟩,⟨(R Z1333 u18 18),(R Z4707 u127 127),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5267 u127 127),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z2839 u115 115) u127 127),Z6030,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩⟩,⟨⟨Z590,Z3848,(R (R (R Z7265 u37 37) u74 74) u101 101),Z590⟩,⟨(R u32 Z1531 32),Z4910,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2224,(R Z5505 u127 127),Z2224,Z2224⟩,⟨Z3074,Z6260,Z3074,Z3074⟩⟩,⟨⟨Z739,Z4088,(R (R Z7445 u37 37) u101 101),Z739⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5036,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2348,(R Z5642 u127 127),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6539 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3508,(R (R Z6861 u37 37) u101 101),(R Z270 u2 2)⟩,⟨(R u118 (R u82 Z1139 82) 118),(R Z4467 u127 127),Z7750,(R u118 (R u82 Z1139 82) 118)⟩,⟨Z1968,Z5176,Z1968,Z1968⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z5813 u127 127),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z392,Z3703,Z7155,Z392⟩,⟨(R (R Z1408 u83 83) u89 89),Z4746,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2136,Z5330,Z2136,Z2136⟩,⟨(R u113 Z2930 113),Z6096,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z638,Z3868,Z7303,Z638⟩,⟨(R u32 Z1573 32),Z4929,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2240,Z5547,Z2240,Z2240⟩,⟨Z3107,(R (R Z6318 u37 37) u101 101),Z3107,Z3107⟩⟩,⟨⟨Z771,Z4139,Z7471,Z771⟩,⟨Z1760,Z5061,Z1760,Z1760⟩,⟨(R u112 Z2386 112),Z5673,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,Z6574,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3394,(R (R Z6628 u37 37) u101 101),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z4199,(R (R (R Z7605 u37 37) u83 83) u101 101),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨Z1828,Z5106,Z1828,Z1828⟩,⟨(R u112 Z2434 112),Z5718,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z299,Z3560,(R Z6982 u89 89),Z299⟩,⟨(R u32 Z1206 32),Z4584,Z7795,(R u32 Z1206 32)⟩,⟨(R Z2026 u101 101),Z5216,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u118 Z2763 118),(R Z5868 u127 127),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z522,Z3760,(R (R Z7218 u74 74) u83 83),Z522⟩,⟨(R u96 Z1450 96),Z4782,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,(R Z5416 u127 127),Z2176,Z2176⟩,⟨(R Z2993 u114 114),(R (R Z6183 u74 74) u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z668,Z3979,(R (R Z7362 u37 37) u101 101),Z668⟩,⟨(R u32 Z1631 32),Z4982,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2281 112),(R Z5583 u127 127),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,(R Z6428 u83 83),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z184,Z3432,Z6692,Z184⟩,⟨Z1014,(R Z4252 u127 127),(R Z7695 u89 89),Z1014⟩,⟨Z1852,Z5131,Z1852,Z1852⟩,⟨(R u112 Z2472 112),(R Z5746 u127 127),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z335,Z3633,(R (R Z7015 u37 37) u101 101),Z335⟩,⟨(R u96 Z1245 96),Z4663,Z7831,(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5250,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2795,Z5996,Z2795,Z2795⟩⟩,⟨⟨(R Z560 u67 67),Z3820,(R Z7250 u74 74),(R Z560 u67 67)⟩,⟨Z1508,Z4868,Z1508,Z1508⟩,⟨Z2203,(R Z5442 u127 127),Z2203,Z2203⟩,⟨Z3041,(R Z6224 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z706,Z4056,Z7394,Z706⟩,⟨(R u96 Z1649 96),Z5014,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2328,Z5615,Z2328,Z2328⟩,⟨Z3225,(R Z6512 u89 89),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3460,(R (R Z6785 u37 37) u101 101),(R u65 Z221 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4376,(R Z7730 u89 89),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1924,Z5152,Z1924,Z1924⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z5782 u127 127),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z360,Z3674,Z7133,Z360⟩,⟨Z1360,(R Z4720 u127 127),Z1360,Z1360⟩,⟨Z2112,(R Z5284 u127 127),Z2112,Z2112⟩,⟨Z2865,(R Z6052 u83 83),Z2865,Z2865⟩⟩,⟨⟨(R Z613 u74 74),Z3854,(R (R (R Z7270 u37 37) u74 74) u101 101),(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),Z4914,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2228,Z5525,Z2228,Z2228⟩,⟨Z3080,Z6268,Z3080,Z3080⟩⟩,⟨⟨Z745,Z4099,Z7452,Z745⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5042,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2352 48),(R Z5652 u127 127),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,Z6543,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z277,Z3515,Z6891,Z277⟩,⟨(R u21 Z1151 21),Z4492,Z7756,(R u21 Z1151 21)⟩,⟨Z1977,Z5183,Z1977,Z1977⟩,⟨Z2673,Z5832,Z2673,Z2673⟩⟩,⟨⟨Z405,Z3708,Z7170,Z405⟩,⟨(R (R Z1412 u83 83) u89 89),Z4751,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2145,Z5337,Z2145,Z2145⟩,⟨Z2946,Z6129,Z2946,Z2946⟩⟩,⟨⟨Z645,Z3873,(R Z7323 u83 83),Z645⟩,⟨(R u32 Z1577 32),Z4933,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2247 48),Z5554,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3114,Z6328,Z3114,Z3114⟩⟩,⟨⟨Z775,Z4152,Z7484,Z775⟩,⟨Z1765,Z5065,Z1765,Z1765⟩,⟨(R u112 Z2390 112),(R Z5686 u127 127),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,Z6590,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R (R Z6606 u37 37) u101 101),(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4168,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5070,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2405 48),Z5695,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z287,Z3524,(R (R (R Z6909 u37 37) u74 74) u101 101),Z287⟩,⟨(R u21 Z1164 21),Z4516,Z7767,(R u21 Z1164 21)⟩,⟨(R Z1999 u37 37),(R Z5191 u127 127),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z5842 u127 127),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z471,Z3721,(R (R (R Z7180 u37 37) u74 74) u101 101),Z471⟩,⟨(R u32 Z1420 32),Z4763,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2154,(R Z5372 u127 127),Z2154,Z2154⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6140 u37 37) u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z651,Z3878,(R Z7330 u83 83),Z651⟩,⟨(R u32 Z1582 32),Z4953,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2255 48),Z5564,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3131 u57 57),(R (R Z6406 u83 83) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨Z161,Z3413,Z6642,Z161⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4211,(R (R (R Z7611 u37 37) u83 83) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1838,Z5116,Z1838,Z1838⟩,⟨(R u48 Z2460 48),Z5727,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z314,Z3575,Z6995,Z314⟩,⟨(R u32 Z1218 32),Z4604,(R (R Z7801 u37 37) u101 101),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z5227,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2774 118),Z5879,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3765,(R (R Z7238 u74 74) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z4817,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2186 u74 74),Z5424,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2999,(R Z6198 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z677,Z4023,(R (R Z7373 u37 37) u101 101),Z677⟩,⟨(R u32 Z1637 32),(R Z4990 u127 127),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2301,Z5588,Z2301,Z2301⟩,⟨(R Z3184 u54 54),(R Z6444 u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3439,Z6712,(R Z189 u67 67)⟩,⟨(R u82 Z1030 82),Z4288,(R Z7704 u89 89),(R u82 Z1030 82)⟩,⟨Z1858,Z5138,Z1858,Z1858⟩,⟨(R u112 Z2477 112),Z5759,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z346,Z3644,Z7036,Z346⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4676,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5260,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2813 u51 51),Z6008,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z567,Z3828,(R (R (R Z7257 u37 37) u74 74) u101 101),Z567⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z4903 u127 127),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2210,Z5459,Z2210,Z2210⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z6242 u83 83),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z721,Z4072,(R (R (R Z7415 u37 37) u83 83) u101 101),Z721⟩,⟨(R u96 Z1654 96),Z5021,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2340,Z5623,Z2340,Z2340⟩,⟨Z3236,(R Z6528 u89 89),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z249,Z3467,(R (R Z6840 u37 37) u101 101),Z249⟩,⟨Z1095,Z4404,Z7740,Z1095⟩,⟨(R (R Z1947 u37 37) u54 54),Z5160,(R (R Z1947 u37 37) u54 54),(R (R Z1947 u37 37) u54 54)⟩,⟨Z2628,Z5796,Z2628,Z2628⟩⟩,⟨⟨Z377,Z3682,Z7144,Z377⟩,⟨Z1376,Z4734,Z1376,Z1376⟩,⟨Z2121,Z5303,Z2121,Z2121⟩,⟨Z2873,(R (R Z6072 u37 37) u101 101),Z2873,Z2873⟩⟩,⟨⟨Z621,Z3859,(R Z7280 u74 74),Z621⟩,⟨(R u96 Z1556 96),(R Z4920 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2233,(R Z5531 u127 127),Z2233,Z2233⟩,⟨Z3094,Z6289,Z3094,Z3094⟩⟩,⟨⟨Z761,Z4115,(R (R Z7461 u37 37) u101 101),Z761⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z5053 u127 127),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2363 48),Z5660,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,Z6565,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R (R Z6616 u37 37) u101 101),(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4179,(R Z7594 u83 83),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5083,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2409 48),(R Z5706 u127 127),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z291,Z3533,Z6930,Z291⟩,⟨(R (R Z1195 u83 83) u85 85),Z4543,(R (R Z7772 u37 37) u101 101),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2010,Z5208,Z2010,Z2010⟩,⟨(R u49 Z2692 49),(R Z5851 u127 127),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3737,(R (R Z7189 u74 74) u83 83),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z4771,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2158,Z5393,Z2158,Z2158⟩,⟨Z2975,Z6153,Z2975,Z2975⟩⟩,⟨⟨Z659,Z3882,(R Z7352 u89 89),Z659⟩,⟨(R u96 Z1603 96),Z4960,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2266,(R Z5576 u127 127),Z2266,Z2266⟩,⟨Z3151,(R (R (R Z6417 u37 37) u83 83) u101 101),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3420,Z6652,(R (R Z165 u2 2) u3 3)⟩,⟨Z995,Z4228,(R Z7619 u83 83),Z995⟩,⟨Z1844,Z5121,Z1844,Z1844⟩,⟨(R u48 Z2464 48),Z5733,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z322 u3 3),Z3615,(R (R Z7001 u37 37) u101 101),(R Z322 u3 3)⟩,⟨(R u96 Z1232 96),(R Z4620 u127 127),(R (R Z7807 u37 37) u101 101),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z5236,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z5951,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z544,Z3773,(R (R Z7242 u74 74) u89 89),Z544⟩,⟨(R u21 Z1480 21),Z4840,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2191,Z5434,Z2191,Z2191⟩,⟨Z3018,(R (R (R Z6204 u37 37) u74 74) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z688,Z4032,Z7380,Z688⟩,⟨(R u32 Z1642 32),Z4995,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2308,(R Z5597 u127 127),Z2308,Z2308⟩,⟨(R u118 Z3193 118),(R Z6497 u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z194,Z3447,(R (R Z6740 u37 37) u101 101),Z194⟩,⟨(R u21 Z1044 21),Z4303,(R (R (R Z7709 u37 37) u89 89) u101 101),(R u21 Z1044 21)⟩,⟨Z1864,Z5143,Z1864,Z1864⟩,⟨(R u112 Z2481 112),Z5768,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3653,(R (R Z7060 u37 37) u101 101),(R Z351 u67 67)⟩,⟨Z1317,(R Z4692 u127 127),Z1317,Z1317⟩,⟨Z2083,Z5264,Z2083,Z2083⟩,⟨(R (R Z2835 u115 115) u127 127),Z6022,(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩⟩,⟨⟨Z580,Z3832,(R Z7262 u74 74),Z580⟩,⟨(R u32 Z1521 32),Z4907,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2217,Z5488,Z2217,Z2217⟩,⟨Z3060,Z6253,Z3060,Z3060⟩⟩,⟨⟨Z736,Z4083,(R (R (R Z7436 u37 37) u89 89) u101 101),Z736⟩,⟨(R u96 Z1658 96),Z5027,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2345 u101 101),(R Z5637 u127 127),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6536,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z267,Z3503,(R (R Z6857 u37 37) u101 101),Z267⟩,⟨(R u82 Z1133 82),Z4436,(R (R Z7745 u37 37) u101 101),(R u82 Z1133 82)⟩,⟨Z1963,(R Z5171 u127 127),Z1963,Z1963⟩,⟨Z2648,Z5805,Z2648,Z2648⟩⟩,⟨⟨Z385,Z3697,(R (R Z7149 u37 37) u101 101),Z385⟩,⟨Z1396,Z4743,Z1396,Z1396⟩,⟨Z2133,(R Z5309 u127 127),Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z6088,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z632,Z3863,(R Z7292 u74 74),Z632⟩,⟨(R u96 Z1560 96),Z4926,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2237,Z5537,Z2237,Z2237⟩,⟨Z3103,Z6311,Z3103,Z3103⟩⟩,⟨⟨Z766,Z4123,(R (R Z7466 u37 37) u101 101),Z766⟩,⟨Z1753,Z5058,Z1753,Z1753⟩,⟨(R u112 Z2377 112),Z5666,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,(R (R Z6570 u37 37) u101 101),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3390,(R (R Z6622 u37 37) u101 101),(R u65 Z65 65)⟩,⟨(R u82 Z926 82),Z4192,(R Z7601 u83 83),(R u82 Z926 82)⟩,⟨Z1820,Z5095,Z1820,Z1820⟩,⟨(R u112 Z2429 112),Z5712,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z296,Z3555,Z6945,Z296⟩,⟨(R Z1199 u83 83),Z4571,Z7778,(R Z1199 u83 83)⟩,⟨Z2023,Z5213,Z2023,Z2023⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z5861 u127 127),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z512,Z3756,(R Z7195 u74 74),Z512⟩,⟨(R u96 Z1444 96),Z4777,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,(R Z5407 u127 127),Z2167,Z2167⟩,⟨Z2985,Z6168,Z2985,Z2985⟩⟩,⟨⟨Z665,Z3886,Z7359,Z665⟩,⟨(R u32 Z1628 32),Z4979,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2275 112),(R Z5580 u127 127),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3155 u127 127),(R Z6422 u83 83),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩⟩,⟨⟨⟨Z181,Z3427,Z6669,Z181⟩,⟨Z1008,Z4243,(R (R (R Z7689 u37 37) u89 89) u101 101),Z1008⟩,⟨Z1848,Z5127,Z1848,Z1848⟩,⟨(R u48 Z2468 48),Z5743,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z329,Z3619,(R (R Z7012 u37 37) u101 101),Z329⟩,⟨(R u96 Z1241 96),(R Z4647 u127 127),(R (R Z7815 u37 37) u101 101),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5247,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z5964 u74 74),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z551,Z3795,(R (R Z7247 u74 74) u89 89),Z551⟩,⟨(R u21 Z1486 21),Z4861,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2200,Z5438,Z2200,Z2200⟩,⟨Z3028,(R Z6212 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z695,Z4051,Z7386,Z695⟩,⟨(R u96 Z1646 96),Z5005,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2318,Z5610,Z2318,Z2318⟩,⟨Z3207,(R Z6506 u89 89),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3455,(R Z6768 u89 89),(R u1 Z205 1)⟩,⟨(R u21 Z1057 21),Z4320,(R Z7715 u89 89),(R u21 Z1057 21)⟩,⟨Z1868,(R Z5147 u127 127),Z1868,Z1868⟩,⟨(R u112 Z2485 112),Z5777,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z356,Z3660,(R Z7100 u83 83),Z356⟩,⟨(R u82 Z1348 82),(R Z4708 u127 127),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5272,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2840,Z6032,Z2840,Z2840⟩⟩,⟨⟨Z591,Z3849,(R (R (R Z7266 u37 37) u74 74) u101 101),Z591⟩,⟨(R u32 Z1532 32),Z4911,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2225,(R Z5508 u127 127),Z2225,Z2225⟩,⟨Z3075,(R (R Z6261 u37 37) u101 101),Z3075,Z3075⟩⟩,⟨⟨Z740,Z4091,Z7446,Z740⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5037,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2349 48),(R Z5646 u127 127),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6540 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3510,(R (R Z6862 u37 37) u101 101),(R Z272 u2 2)⟩,⟨(R u118 (R u82 Z1140 82) 118),(R Z4468 u127 127),Z7751,(R u118 (R u82 Z1140 82) 118)⟩,⟨(R u118 Z1969 118),(R Z5177 u127 127),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z5815 u127 127),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z401,Z3704,Z7161,Z401⟩,⟨(R Z1409 u89 89),Z4747,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2138,Z5332,Z2138,Z2138⟩,⟨(R u113 Z2933 113),Z6098,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z639 u9 9),Z3869,Z7304,(R Z639 u9 9)⟩,⟨(R u32 Z1574 32),Z4930,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2241,Z5548,Z2241,Z2241⟩,⟨Z3108,(R (R Z6319 u37 37) u101 101),Z3108,Z3108⟩⟩,⟨⟨Z772,Z4140,Z7472,Z772⟩,⟨(R Z1761 u114 114),Z5062,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2387 112),Z5674,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,Z6580,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3395,Z6630,Z141⟩,⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z4200,(R (R (R Z7606 u37 37) u83 83) u101 101),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨Z1832,Z5107,Z1832,Z1832⟩,⟨(R u112 Z2436 112),Z5719,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z300,Z3561,(R Z6983 u89 89),Z300⟩,⟨(R u32 Z1209 32),(R Z4587 u127 127),Z7796,(R u32 Z1209 32)⟩,⟨(R Z2027 u101 101),Z5217,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u118 Z2764 118),(R Z5870 u127 127),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z531,Z3761,(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),Z531⟩,⟨(R u96 Z1451 96),(R Z4798 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2179,(R Z5417 u127 127),Z2179,Z2179⟩,⟨(R Z2994 u114 114),(R (R Z6192 u74 74) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z669,Z3984,Z7366,Z669⟩,⟨(R u32 Z1632 32),Z4984,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2285 112),Z5584,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3179 u54 54),(R Z6436 u83 83),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z185,Z3433,Z6696,Z185⟩,⟨(R Z1015 u18 18),Z4259,(R Z7696 u89 89),(R Z1015 u18 18)⟩,⟨Z1853,Z5132,Z1853,Z1853⟩,⟨(R u112 Z2473 112),(R Z5749 u127 127),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z336,Z3637,Z7021,Z336⟩,⟨(R u96 Z1247 96),Z4664,Z7839,(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5253,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2796,(R (R Z5998 u37 37) u101 101),Z2796,Z2796⟩⟩,⟨⟨(R Z562 u67 67),Z3821,(R Z7251 u74 74),(R Z562 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z4875 u127 127),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2204,Z5444,Z2204,Z2204⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z6228 u74 74),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z707,Z4064,Z7395,Z707⟩,⟨(R u96 Z1650 96),Z5015,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2331,(R Z5616 u127 127),Z2331,Z2331⟩,⟨Z3228,(R Z6520 u89 89),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3462,(R (R (R Z6810 u37 37) u83 83) u101 101),(R u65 Z225 65)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4392,(R Z7732 u89 89),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1937,Z5155,Z1937,Z1937⟩,⟨(R u113 Z2515 113),(R Z5785 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z365,Z3675,Z7135,Z365⟩,⟨Z1371,Z4723,Z1371,Z1371⟩,⟨Z2113,Z5287,Z2113,Z2113⟩,⟨(R Z2866 u54 54),(R Z6060 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z614 u74 74),Z3855,(R (R (R Z7271 u37 37) u74 74) u101 101),(R Z614 u74 74)⟩,⟨(R u96 Z1546 96),Z4915,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2229,Z5526,Z2229,Z2229⟩,⟨Z3081,Z6272,Z3081,Z3081⟩⟩,⟨⟨Z746,Z4100,(R (R Z7453 u37 37) u101 101),Z746⟩,⟨Z1712,Z5045,Z1712,Z1712⟩,⟨(R u48 Z2359 48),Z5653,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,Z6548,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z281,Z3517,(R (R Z6893 u37 37) u101 101),Z281⟩,⟨(R u21 Z1159 21),Z4503,Z7757,(R u21 Z1159 21)⟩,⟨Z1995,Z5184,Z1995,Z1995⟩,⟨Z2674,(R Z5834 u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z443 65),Z3710,Z7172,(R u65 Z443 65)⟩,⟨Z1413,Z4754,Z1413,Z1413⟩,⟨Z2146,Z5338,Z2146,Z2146⟩,⟨Z2958,Z6133,Z2958,Z2958⟩⟩,⟨⟨Z646,Z3874,(R (R (R Z7324 u37 37) u83 83) u101 101),Z646⟩,⟨(R u32 Z1578 32),Z4934,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2248 48),(R Z5558 u127 127),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z6336,Z3115,Z3115⟩⟩,⟨⟨Z777,Z4156,Z7485,Z777⟩,⟨Z1770,Z5066,Z1770,Z1770⟩,⟨Z2401,Z5687,Z2401,Z2401⟩,⟨Z3352,(R (R Z6601 u37 37) u101 101),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39561 ok39561)
