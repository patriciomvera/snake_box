import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s23135 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1135009370880311320) (lf 1204363) (lf 1204363)) (node (lf 16980091061) (lf 1157533969039278148) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 7748524306153106620438) (lf 16980353181) (lf 16980353181)) (lf 3424585)) (node (node (lf 114908697059465) (lf 837769598329077812) (lf 114908697059465) (lf 114908697059465)) (node (lf 57729259970569) (lf 1071931485487054856) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 1099009158747635738) (lf 16040960235) (lf 16040960235)) (lf 89619862372368)) (node (node (lf 1302559) (lf 8855365009061525962828) (lf 1302559) (lf 1302559)) (node (lf 16174948497) (lf 76969169698828) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 1098987168514752550) (lf 139104664330421) (lf 139104664330421)) (lf 92369916510248)) (node (node (lf 1482805) (lf 82465788272662) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1125977980355788814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664527069) (lf 112163273293900))) (node (node (node (lf 40134926016521) (lf 837769596718465052) (lf 40134926016521) (lf 40134926016521)) (node (lf 466977) (lf 1157554860700041298) (lf 466977) (lf 466977)) (node (lf 14967038111) (lf 130849265975322) (lf 14967038111) (lf 14967038111)) (lf 3490145)) (node (node (lf 14295670937) (lf 1116994974384062518) (lf 14295670937) (lf 14295670937)) (node (lf 59928551661581) (lf 1107960283042988040) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168844) (lf 108856349179940) (lf 138554573168844) (lf 138554573168844)) (lf 1116982327987077144)) (node (node (lf 1318945) (lf 10805583898) (lf 1318945) (lf 1318945)) (node (lf 51132995625029) (lf 8781532961585907662860) (lf 51132995625029) (lf 51132995625029)) (node (lf 136356019486902) (lf 945863679390810162) (lf 136356019486902) (lf 136356019486902)) (lf 98966986276916)) (node (node (lf 65424633159703) (lf 127554154201114) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 9002956941965119864846) (lf 8120901657) (lf 8120901657)) (lf 1056889) (lf 1117010366271782998))) (node (node (node (lf 86321394720907) (lf 9298113862040845713436) (lf 86321394720907) (lf 86321394720907)) (node (lf 2105521) (lf 1108019656671526945) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 127550328553498) (lf 1827025) (lf 1827025)) (lf 3416479)) (node (node (lf 100615985504407) (lf 1080976073238118476) (lf 100615985504407) (lf 100615985504407)) (node (lf 6375989319) (lf 9003056017858387312648) (lf 6375989319) (lf 6375989319)) (node (lf 13577380161132188991568) (lf 1062958370958917668) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 810737553727979550)) (node (node (lf 22542605918217) (lf 88520081489932) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443482325) (lf 8781325797102559870990) (lf 16443482325) (lf 16443482325)) (node (lf 9445854497302812229816) (lf 1126030756914511922) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 112162669617228)) (node (node (lf 3825639449) (lf 108860308766756) (lf 3825639449) (lf 3825639449)) (node (lf 8255135827) (lf 1044917583901573142) (lf 8255135827) (lf 8255135827)) (lf 3408153) (lf 837753103238496272))) (node (node (node (lf 113809185431691) (lf 102265856262184) (lf 113809185431691) (lf 113809185431691)) (node (lf 47834058006599) (lf 9002650693891923230728) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 1062958370958917658) (lf 1990851) (lf 1990851)) (lf 878288798419763216)) (node (node (lf 12416393367) (lf 131953878614128) (lf 12416393367) (lf 12416393367)) (node (lf 1071978771065200782) (lf 1044912086343434252) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16846332147) (lf 107756703334438) (lf 16846332147) (lf 16846332147)) (lf 89620801896478)) (node (node (lf 892989) (lf 882783596853862414) (lf 892989) (lf 892989)) (node (lf 103367511432038939215052822) (lf 891790796242845710) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1130536563082215610) (lf 9224317901636362715206) (lf 1130536563082215610) (lf 1130536563082215610)) (lf 117660831105096)) (node (node (lf 137451705696443) (lf 141302814277670) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 945838390623125526) (lf 6241869853) (lf 6241869853)) (lf 3424553) (lf 7526974227183351070744)))) (node (node (node (node (lf 1597587) (lf 1116976278928293912) (lf 1597587) (lf 1597587)) (node (lf 4228309023) (lf 1157554859760517188) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 9076743922658138800150) (lf 8523604059) (lf 8523604059)) (lf 3457357)) (node (node (lf 114910844559501) (lf 927843789899939892) (lf 114910844559501) (lf 114910844559501)) (node (lf 6040436812) (lf 882780298319003656) (lf 6040436812) (lf 6040436812)) (node (lf 8389533805) (lf 1126035154961088538) (lf 8389533805) (lf 8389533805)) (lf 756694357796782104)) (node (node (lf 52228882915343) (lf 9150666036628746534988) (lf 52228882915343) (lf 52228882915343)) (node (lf 49483795300435) (lf 1071933684510408716) (lf 49483795300435) (lf 49483795300435)) (node (lf 1135041812513849524) (lf 1098993765584617510) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 107214867431476)) (node (node (lf 64324987412517) (lf 882787998994300950) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 1062927584633176078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445872513899808129212) (lf 1135020366734786638))) (node (node (node (lf 10201727113) (lf 981886983817871388) (lf 10201727113) (lf 10201727113)) (node (lf 1564857) (lf 1157554862176436328) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 3355754522) (lf 778321) (lf 778321)) (lf 3441009)) (node (node (lf 116560313385106) (lf 981884780365283382) (lf 116560313385106) (lf 116560313385106)) (node (lf 130306960629957) (lf 945830694041829384) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211023) (lf 130849266090020) (lf 7584211023) (lf 7584211023)) (lf 819744752848519196)) (node (node (lf 270353) (lf 134151224172660) (lf 270353) (lf 270353)) (node (lf 12544308438262711230546) (lf 8781596011980690964492) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528306077785) (lf 1126007667169984562) (lf 66528306077785) (lf 66528306077785)) (lf 918834390481076278)) (node (node (lf 104465954168982) (lf 141303216979994) (lf 104465954168982) (lf 104465954168982)) (node (lf 16711885013) (lf 8781695092272004923406) (lf 16711885013) (lf 16711885013)) (lf 2105585) (lf 1135026963804553306))) (node (node (node (lf 85771571798154) (lf 6715425577628246376478) (lf 85771571798154) (lf 85771571798154)) (node (lf 1630403) (lf 7231754255613330292744) (lf 1630403) (lf 1630403)) (node (lf 1810641) (lf 135247849472026) (lf 1810641) (lf 1810641)) (lf 3539325)) (node (node (lf 118209782210711) (lf 1080977172749746254) (lf 118209782210711) (lf 118209782210711)) (node (lf 61028197523471) (lf 639588115450806284) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074449) (lf 1062964968028782628) (lf 132507192074449) (lf 132507192074449)) (lf 107214867251230)) (node (node (lf 57727112224777) (lf 1157532865769537548) (lf 57727112224777) (lf 57727112224777)) (node (lf 48934106587207) (lf 78067875921934) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827377979483) (lf 9224317900536851087428) (lf 69827377979483) (lf 69827377979483)) (lf 119859251011674)) (node (node (lf 12416639157) (lf 129749620129825) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139091) (lf 1125982378402201622) (lf 138003542139091) (lf 138003542139091)) (lf 3522841) (lf 837756401773428752))) (node (node (node (lf 927828394321764490) (lf 927833887450136616) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 117661570228418) (lf 675614713446580232) (lf 117661570228418) (lf 117661570228418)) (node (lf 1908841) (lf 1044950569250865178) (lf 1908841) (lf 1908841)) (lf 102265521307664)) (node (node (lf 14563877001) (lf 1080976068271767624) (lf 14563877001) (lf 14563877001)) (node (lf 5436465229) (lf 1125976880844062732) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 130849266090022) (lf 16846315731) (lf 16846315731)) (lf 107214867333160)) (node (node (lf 319503) (lf 1157533965415399438) (lf 319503) (lf 319503)) (node (lf 135804250415303) (lf 1071934784022020110) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366109) (lf 9224480031222948347974) (lf 68727329366109) (lf 68727329366109)) (lf 138549404860488)) (node (node (lf 16778772667) (lf 141303753916454) (lf 16778772667) (lf 16778772667)) (node (lf 8389369933) (lf 1098960780235423766) (lf 8389369933) (lf 8389369933)) (lf 3359023) (lf 837756402310299672)))) (node (node (node (node (lf 565257) (lf 711654507863588892) (lf 565257) (lf 565257)) (node (lf 8523341855) (lf 1157540566243360838) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 9076897045045469675542) (lf 6376054815) (lf 6376054815)) (lf 3391829)) (node (node (lf 7674638256168252833928) (lf 918833288486420532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1679437) (lf 1071931485487136776) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 115454224154660) (lf 139104396091627) (lf 139104396091627)) (lf 102265521373208)) (node (node (lf 86441664369572614550765582) (lf 1135019264740130892) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 120410953392339) (lf 882782497342373900) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 1108013059601661990) (lf 66528440148023) (lf 66528440148023)) (lf 918841538447507508)) (node (node (lf 31339772796967) (lf 1157560354231730198) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401673) (lf 7748515294555805351950) (lf 5973401673) (lf 5973401673)) (lf 115457138711704186634747998) (lf 981901280086278228))) (node (node (node (lf 9597722763) (lf 102265051398172) (lf 9597722763) (lf 9597722763)) (node (lf 1548473) (lf 1157555961956515948) (lf 1548473) (lf 1548473)) (node (lf 761889) (lf 127550328455194) (lf 761889) (lf 761889)) (lf 3408249)) (node (node (lf 30238650343447) (lf 1135007170112225334) (lf 30238650343447) (lf 30238650343447)) (node (lf 990906280989720716) (lf 1107960283043086344) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16108085482) (lf 945863679390810148) (lf 16108085482) (lf 16108085482)) (lf 918823944650850332)) (node (node (lf 1319057) (lf 1157552656710696968) (lf 1319057) (lf 1319057)) (node (lf 121510330785989) (lf 9076842996352382992396) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554793) (lf 1071965570347876402) (lf 136905775554793) (lf 136905775554793)) (lf 963877534855512118)) (node (node (lf 1107989974287310998) (lf 141304022384666) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 67626206978131) (lf 9224443971639603740686) (lf 67626206978131) (lf 67626206978131)) (lf 3547567) (lf 1135039058432458864))) (node (node (node (lf 112160656195725) (lf 102265185173534) (lf 112160656195725) (lf 112160656195725)) (node (lf 5167980613) (lf 8781280757807751200776) (lf 5167980613) (lf 5167980613)) (node (lf 2105561) (lf 1044942872669356058) (lf 2105561) (lf 2105561)) (lf 3441023)) (node (node (lf 963870386419851410) (lf 981902378993926230) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 131405666967695) (lf 9002650696090946486284) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057660081) (lf 1126015363751493668) (lf 132507057660081) (lf 132507057660081)) (lf 954852741804097566)) (node (node (lf 101166882300040) (lf 1157555955514064908) (lf 101166882300040) (lf 101166882300040)) (node (lf 65426915254295) (lf 945833992576516110) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105067229371) (lf 9076861041537218084932) (lf 139105067229371) (lf 139105067229371)) (lf 138550948683900)) (node (node (lf 12416622761) (lf 135247849357345) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967399051474) (lf 945838390623109142) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3490077) (lf 981886983012565008))) (node (node (node (lf 82209907356971112272592904) (lf 918826691416653864) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 44535120453701) (lf 9002686722688942260232) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 1108000964973576218) (lf 66527500509225) (lf 66527500509225)) (lf 918841536031588368)) (node (node (lf 6040043547) (lf 113258154016840) (lf 6040043547) (lf 6040043547)) (node (lf 7583965257) (lf 891789696731217932) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 1062957271447273510) (lf 66528305913909) (lf 66528305913909)) (lf 918841537642201128)) (node (node (lf 1360147564766478350) (lf 1062927584633036814) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 135804653068499) (lf 78068681326606) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672658288700) (lf 9224480037820018114642) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 954875282128011340)) (node (node (lf 8389107765) (lf 115454224252961) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 891795194289471510) (lf 14832853197) (lf 14832853197)) (lf 3359031) (lf 837768496938385432)))) (node (node (node (node (lf 1122313) (lf 8855148809891132719132) (lf 1122313) (lf 1122313)) (node (lf 105015844192414) (lf 1157559257941311558) (lf 105015844192414) (lf 105015844192414)) (node (lf 14967070935) (lf 108856349065242) (lf 14967070935) (lf 14967070935)) (lf 3375457)) (node (node (lf 12147957907) (lf 918836590779400246) (lf 12147957907) (lf 12147957907)) (node (lf 5167947789) (lf 891787497707978760) (lf 5167947789) (lf 5167947789)) (node (lf 1135039063399416012) (lf 134148203528228) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 927831143637172248)) (node (node (lf 999887088878010510) (lf 1135020364251758670) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8929206032956583854226) (lf 1071933684510507020) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775308983) (lf 1126030756914511910) (lf 136905775308983) (lf 136905775308983)) (lf 963869287243235380)) (node (node (lf 30239992635415) (lf 10804936730) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 8781541969884674048014) (lf 8120901717) (lf 8120901717)) (lf 115457138711701987074490430) (lf 116559172321364))) (node (node (node (lf 1946296333) (lf 918820094346887196) (lf 1946296333) (lf 1946296333)) (node (lf 1515697) (lf 1157562559026380908) (lf 1515697) (lf 1515697)) (node (lf 663585) (lf 137447141064730) (lf 663585) (lf 663585)) (lf 3506553)) (node (node (lf 29688827412503) (lf 138550948364360) (lf 29688827412503) (lf 29688827412503)) (node (lf 8707854109071898083468) (lf 9076680864566774104072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 1107993268392067108) (lf 1974385) (lf 1974385)) (lf 1080953531236483100)) (node (node (lf 434213) (lf 1107974028146950152) (lf 434213) (lf 434213)) (node (lf 14295916741) (lf 675618011176157198) (lf 14295916741) (lf 14295916741)) (node (lf 136905775325369) (lf 1108000964973576242) (lf 136905775325369) (lf 136905775325369)) (lf 1135007172595253302)) (node (node (lf 3825655849) (lf 17247289380) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978075) (lf 82466727739414) (lf 67626206978075) (lf 67626206978075)) (lf 3457297) (lf 136350381621368))) (node (node (node (lf 5301739535) (lf 1135009371282964510) (lf 5301739535) (lf 5301739535)) (node (lf 13691822274) (lf 7231763262812585050120) (lf 13691822274) (lf 13691822274)) (node (lf 9445732885817342951584) (lf 1107993268392067098) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 734170311808974864)) (node (node (lf 10330573028833030774806) (lf 1117012566838542426) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 131406606491791) (lf 76968230076428) (lf 131406606491791) (lf 131406606491791)) (node (lf 9445818464107209818288) (lf 1099008059235991588) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 981891931754414110)) (node (node (lf 1044936280432255112) (lf 675618011645919246) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 65426781003799) (lf 1125977980355690510) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135045111048913082) (lf 9224480030123436720196) (lf 1135045111048913082) (lf 1135045111048913082)) (lf 113260637044808)) (node (node (lf 16711622825) (lf 108856349081633) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 1107967979624366102) (lf 1810525) (lf 1810525)) (lf 3473695) (lf 8043708236831480463376))) (node (node (node (lf 79724190736521) (lf 927833890671411240) (lf 79724190736521) (lf 79724190736521)) (node (lf 57730333745223) (lf 74770146344968) (lf 57730333745223) (lf 57730333745223)) (node (lf 16644964585) (lf 1126027458379579418) (lf 16644964585) (lf 16644964585)) (lf 963877532305375248)) (node (node (lf 10478164998020239958028) (lf 1135039055815114824) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16174948559) (lf 1071933684510392332) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028083) (lf 1126007667169984550) (lf 139104933028083) (lf 139104933028083)) (lf 963862690173468712)) (node (node (lf 3624304691) (lf 1157559254183215118) (lf 3624304691) (lf 3624304691)) (node (lf 135804116164759) (lf 1044913185855160334) (lf 135804116164759) (lf 135804116164759)) (lf 139105067245789) (lf 1080976071694614604)) (node (node (lf 12685107381) (lf 141303216980018) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 7305793441184017317910) (lf 16980353237) (lf 16980353237)) (lf 3473729) (lf 7822239225953552613400))))) (node (node (node (node (node (lf 1335435) (lf 102264782962712) (lf 1335435) (lf 1335435)) (node (lf 16980091037) (lf 945863682545041476) (lf 16980091037) (lf 16980091037)) (node (lf 9298154428528259072156) (lf 9076689879462610255894) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3490121)) (node (node (lf 114910844559503) (lf 7896026217641687826484) (lf 114910844559503) (lf 114910844559503)) (node (lf 99135754527527676485877768) (lf 1125974681820807176) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 1108016358136594458) (lf 16846266603) (lf 16846266603)) (lf 734172511369134104)) (node (node (lf 17044242358287) (lf 9298086866831360507980) (lf 17044242358287) (lf 17044242358287)) (node (lf 1080978823360118928) (lf 882782497342275596) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1135043461982863572) (lf 1107994367903711270) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 107213659029544)) (node (node (lf 31339638579237) (lf 141297310810134) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 882783596854001678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104664527037) (lf 963883580894396494))) (node (node (node (lf 40134926082057) (lf 102265050955804) (lf 40134926082057) (lf 40134926082057)) (node (lf 1056825) (lf 1157555960211685458) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 134148203511834) (lf 14966972575) (lf 14966972575)) (lf 3514795)) (node (node (lf 14295670941) (lf 1135009372893577270) (lf 14295670941) (lf 14295670941)) (node (lf 100344827939109294114897932) (lf 1125974681820905480) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 115454224252964) (lf 1957999) (lf 1957999)) (lf 89620399243288)) (node (node (lf 270367) (lf 141300398063649) (lf 270367) (lf 270367)) (node (lf 64327672045651) (lf 9076680866765797359628) (lf 64327672045651) (lf 64327672045651)) (node (lf 135805928128694) (lf 1044942872669356082) (lf 135805928128694) (lf 135805928128694)) (lf 107214464335924)) (node (node (lf 93696104730989123407757334) (lf 141302814277658) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 9076743918260092289038) (lf 14564384981) (lf 14564384981)) (lf 1056881) (lf 1135024764781297750))) (node (node (node (lf 112709673787531) (lf 981870489130188828) (lf 112709673787531) (lf 112709673787531)) (node (lf 2105505) (lf 1157562559697469558) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 129749620244506) (lf 2105567) (lf 2105567)) (lf 3441021)) (node (node (lf 118208171548823) (lf 1135019268766662732) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449731143) (lf 9076842994153359736840) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107241) (lf 1071965570347876388) (lf 132507192107241) (lf 132507192107241)) (lf 878300893987373086)) (node (node (lf 57727112241189) (lf 76968230133772) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443416773) (lf 9076473702282449567758) (lf 16443416773) (lf 16443416773)) (node (lf 9445854497302006923448) (lf 1108019656671526962) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 113262181245006)) (node (node (lf 8120639541) (lf 141300532297764) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 1071939182068449302) (lf 6107586587) (lf 6107586587)) (lf 3424537) (lf 5829873768000938803216))) (node (node (node (lf 113810124972175) (lf 918836589839876136) (lf 113810124972175) (lf 113810124972175)) (node (lf 5235081287) (lf 9076437670186895654920) (lf 5235081287) (lf 5235081287)) (node (lf 1990819) (lf 1098987168514752538) (lf 1990819) (lf 1990819)) (lf 756694357259911184)) (node (node (lf 14563877015) (lf 1135043458022473848) (lf 14563877015) (lf 14563877015)) (node (lf 8781650092566125265038) (lf 1062926485121351692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 108856349179942) (lf 16443662547) (lf 16443662547)) (lf 810740302842593320)) (node (node (lf 892941) (lf 882794047180668942) (lf 892941) (lf 892941)) (node (lf 119311441748167) (lf 945833992576598030) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 8781695123058330501190) (lf 2072701) (lf 2072701)) (lf 119857706909768)) (node (node (lf 137451705696443) (lf 129749620146209) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820749) (lf 1044917583901671446) (lf 6241820749) (lf 6241820749)) (lf 3457321) (lf 7600761203478323494936)))) (node (node (node (node (lf 106663500726410) (lf 6198817663272125448220) (lf 106663500726410) (lf 106663500726410)) (node (lf 8523341879) (lf 1157555959272161348) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 9224317875248083648534) (lf 6376087583) (lf 6376087583)) (lf 3490125)) (node (node (lf 6493974569610265067656) (lf 963872586918969396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 639052) (lf 891787497707962376) (lf 639052) (lf 639052)) (node (lf 7584194637) (lf 3355754532) (lf 7584194637) (lf 7584194637)) (lf 878294296514854936)) (node (node (lf 52231030431771) (lf 1080976069211586636) (lf 52231030431771) (lf 52231030431771)) (node (lf 5772050515) (lf 1098955282677284876) (lf 5772050515) (lf 5772050515)) (node (lf 2023543) (lf 1108000964973576230) (lf 2023543) (lf 2023543)) (lf 98966985834548)) (node (node (lf 11363716799950966136868) (lf 1157555956185153558) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9076798001593970114710) (lf 1071934784022134798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872510601273245884) (lf 113260637438030))) (node (node (node (lf 11275468937) (lf 1080966175620202524) (lf 11275468937) (lf 11275468937)) (node (lf 1564849) (lf 1157555961688080488) (lf 1564849) (lf 1564849)) (node (lf 778273) (lf 107756703236122) (lf 778273) (lf 778273)) (lf 3457393)) (node (node (lf 116560313417874) (lf 100064014434358) (lf 116560313417874) (lf 116560313417874)) (node (lf 130305886822541) (lf 1044909887320375304) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 135247849472036) (lf 8523735119) (lf 8523735119)) (lf 102265521405980)) (node (node (lf 1319071) (lf 725162012505718792) (lf 1319071) (lf 1319071)) (node (lf 12544308438262711230532) (lf 9002956940865608237068) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955258445950812216) (lf 945864778902454322) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927841589735833654)) (node (node (lf 135252682408119) (lf 134151224066074) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564368537) (lf 8781713106670514438158) (lf 14564368537) (lf 14564368537)) (lf 3449251) (lf 119857707204698))) (node (node (node (lf 918820095555379338) (lf 837768497341038622) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1728707) (lf 7305541231908302716936) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 137447141163034) (lf 2105565) (lf 2105565)) (lf 3359103)) (node (node (lf 819742003801809042) (lf 963886880972783700) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 100949364644900102929432590) (lf 639588116256112652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074417) (lf 1071972167417741348) (lf 132507192074417) (lf 132507192074417)) (lf 89620801454110)) (node (node (lf 10920940896786378440712) (lf 1157533965281181708) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 65426915254355) (lf 78068681228302) (lf 65426915254355) (lf 65426915254355)) (node (lf 8322506842) (lf 8707908145663846449220) (lf 8322506842) (lf 8322506842)) (lf 119859855179866)) (node (node (lf 12416639145) (lf 129751030005796) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356819) (lf 82465922514966) (lf 138003676356819) (lf 138003676356819)) (lf 3375389) (lf 837768496401514512))) (node (node (node (lf 113259362508938) (lf 1116985074618269736) (lf 113259362508938) (lf 113259362508938)) (node (lf 13826056386) (lf 675614714251886600) (lf 13826056386) (lf 13826056386)) (node (lf 66528037642313) (lf 1062964968028782618) (lf 66528037642313) (lf 66528037642313)) (lf 89619861930000)) (node (node (lf 7969822190145161576584) (lf 1135019264605519944) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5436465225) (lf 76968364376076) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 135247849472038) (lf 2007157) (lf 2007157)) (lf 92369916067880)) (node (node (lf 909351) (lf 1157540562485264398) (lf 909351) (lf 909351)) (node (lf 119311441649815) (lf 1098956382188896270) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366077) (lf 9003074072938827055186) (lf 68727329366077) (lf 68727329366077)) (lf 10939777096)) (node (node (lf 1548349) (lf 141304022384678) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1107967979624382486) (lf 6241755165) (lf 6241755165)) (lf 3457327) (lf 6715371531134182948888)))) (node (node (node (node (lf 303117) (lf 7600770212876601507868) (lf 303117) (lf 303117)) (node (lf 12819325111) (lf 1157552660871446598) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 2550431770) (lf 8523604047) (lf 8523604047)) (lf 3424597)) (node (node (lf 1237139) (lf 8043708256622689763380) (lf 1237139) (lf 1237139)) (node (lf 7315529805) (lf 1107960283042971656) (lf 7315529805) (lf 7315529805)) (node (lf 132507057873101) (lf 127550328455204) (lf 132507057873101) (lf 132507057873101)) (lf 107214867202072)) (node (node (lf 105014031999119) (lf 9150666037728258162766) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211795902611) (lf 891789696731332620) (lf 118211795902611) (lf 118211795902611)) (node (lf 69826975031351) (lf 1071986461069115430) (lf 69826975031351) (lf 69826975031351)) (lf 927840490224205876)) (node (node (lf 31339772796951) (lf 10804822042) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901719) (lf 8781532962685419290638) (lf 8120901719) (lf 8120901719)) (lf 115457138711704186634747966) (lf 1080980469741125716))) (node (node (node (lf 9530605707) (lf 7822338307344378200092) (lf 9530605707) (lf 9530605707)) (node (lf 1548465) (lf 1157559260491448428) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 129749620146202) (lf 729169) (lf 729169)) (lf 3424633)) (node (node (lf 47830836387863) (lf 117660227125320) (lf 47830836387863) (lf 47830836387863)) (node (lf 1062963875027648652) (lf 7305793433487435923464) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131957436268750) (lf 1044942872669356068) (lf 131957436268750) (lf 131957436268750)) (lf 927831143905607708)) (node (node (lf 3557105701) (lf 1071945231127920648) (lf 3557105701) (lf 3557105701)) (node (lf 134705007206611) (lf 8781713105571002810380) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554777) (lf 1107994367903711282) (lf 136905775554777) (lf 136905775554777)) (lf 981884785264377910)) (node (node (lf 135252682399894) (lf 2550431777) (lf 135252682399894) (lf 135252682399894)) (node (lf 51133398278171) (lf 9224480000436622770190) (lf 51133398278171) (lf 51133398278171)) (lf 3375377) (lf 131952335110256))) (node (node (node (lf 1171471) (lf 981886983952089118) (lf 1171471) (lf 1171471)) (node (lf 5704851525) (lf 639585916293333000) (lf 5704851525) (lf 5704851525)) (node (lf 1777825) (lf 1062957271447273498) (lf 1777825) (lf 1777825)) (lf 3473791)) (node (node (lf 1253401) (lf 1135024766324801622) (lf 1253401) (lf 1253401)) (node (lf 131406606491847) (lf 9076437672385918910476) (lf 131406606491847) (lf 131406606491847)) (node (lf 132506789224625) (lf 1071984262045827108) (lf 132506789224625) (lf 132506789224625)) (lf 963859941058854942)) (node (node (lf 127555698294953) (lf 1098966829160628236) (lf 127555698294953) (lf 127555698294953)) (node (lf 65427317907539) (lf 1044913185855062030) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067163867) (lf 9003083072441500418116) (lf 139105067163867) (lf 139105067163867)) (lf 12483584126)) (node (node (lf 12416622745) (lf 137449758998564) (lf 12416622745) (lf 12416622745)) (node (lf 137453853442267) (lf 1044917583901655062) (lf 137453853442267) (lf 137453853442267)) (lf 3359007) (lf 1135009370343440400))) (node (node (node (lf 10035389081661512728588) (lf 8043708250025619996712) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 48933166964805) (lf 9076473698983914684424) (lf 48933166964805) (lf 48933166964805)) (node (lf 61579698176040) (lf 1062977062656868378) (lf 61579698176040) (lf 61579698176040)) (lf 927831143100301328)) (node (node (lf 51129237069837) (lf 1117009263874179144) (lf 51129237069837) (lf 51129237069837)) (node (lf 5436416017) (lf 945832893064970252) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 1071964470836232230) (lf 68727329169461) (lf 68727329169461)) (lf 927833893154439208)) (node (node (lf 11879653521) (lf 1157554856136638478) (lf 11879653521) (lf 11879653521)) (node (lf 122609976631447) (lf 882783596853903374) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672121417788) (lf 9076870068527682142312) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 963882481382768716)) (node (node (lf 499741) (lf 141301337702450) (lf 499741) (lf 499741)) (node (lf 16980353243) (lf 945838390623223830) (lf 16980353243) (lf 16980353243)) (lf 3375425) (lf 7527082313574408159256)))) (node (node (node (node (lf 1677860873) (lf 9150296715071022415900) (lf 1677860873) (lf 1677860873)) (node (lf 516157) (lf 1157560357452955718) (lf 516157) (lf 516157)) (node (lf 14967070927) (lf 115454224138266) (lf 14967070927) (lf 14967070927)) (lf 3408225)) (node (node (lf 14295441555) (lf 954865387798429750) (lf 14295441555) (lf 14295441555)) (node (lf 7315628109) (lf 1044909887320277000) (lf 7315628109) (lf 7315628109)) (node (lf 138554573168874) (lf 135247849373732) (lf 138554573168874) (lf 138554573168874)) (lf 954852741401444376)) (node (node (lf 999903581619609750) (lf 9298276025712291807322) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8929206034056095482002) (lf 7305793435686459179020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136356019716310) (lf 1108019656671526950) (lf 136356019716310) (lf 136356019716310)) (lf 981883685752750132)) (node (node (lf 65424633258023) (lf 107762944606234) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 9076689875064563744782) (lf 5973385241) (lf 5973385241)) (lf 2105473) (lf 981902377450422358))) (node (node (node (lf 42333143965709) (lf 8043708243428550230044) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515681) (lf 1157559260625666158) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 107756703334426) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539321)) (node (node (lf 47281013456919) (lf 12483280968) (lf 47281013456919) (lf 47281013456919)) (node (lf 1695823) (lf 8560181037701221892104) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 1126007667169984548) (lf 62129856946281) (lf 62129856946281)) (lf 1134996726765027356)) (node (node (lf 3691323431) (lf 1125988426656464904) (lf 3691323431) (lf 3691323431)) (node (lf 16443416787) (lf 675618011847245838) (lf 16443416787) (lf 16443416787)) (node (lf 136904835801273) (lf 1126015363751493682) (lf 136904835801273) (lf 136904835801273)) (lf 100066497904694)) (node (node (lf 3825655833) (lf 107756703219745) (lf 3825655833) (lf 3825655833)) (node (lf 6376087635) (lf 882787994900316182) (lf 6376087635) (lf 6376087635)) (lf 3490065) (lf 138549404876924))) (node (node (node (lf 5301854223) (lf 102265185615902) (lf 5301854223) (lf 5301854223)) (node (lf 14228693186) (lf 7305550239107557474312) (lf 14228693186) (lf 14228693186)) (node (lf 1990891) (lf 1126007667169984538) (lf 1990891) (lf 1990891)) (lf 878285499884830736)) (node (node (lf 84628054252200188107210760) (lf 1135026965348057178) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1071978771065200838) (lf 76969169600524) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9445818464106941382832) (lf 1108016358136594468) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 1080953531370700830)) (node (node (lf 499749) (lf 1157507577135939598) (lf 499749) (lf 499749)) (node (lf 65427317907527) (lf 78067876003854) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135045111048782010) (lf 8707809067571555745862) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 116559171977288)) (node (node (lf 16711622809) (lf 108860308766758) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 82466727837718) (lf 6241869909) (lf 6241869909)) (lf 3490079) (lf 9298239956233342550032))) (node (node (node (lf 97316511015053) (lf 954855488435683368) (lf 97316511015053) (lf 97316511015053)) (node (lf 48933166964745) (lf 882780298318921736) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549880488) (lf 1071986461069115418) (lf 136355549880488) (lf 136355549880488)) (lf 1080953530431176720)) (node (node (lf 12684861581) (lf 1135043453861691464) (lf 12684861581) (lf 12684861581)) (node (lf 14027448465) (lf 1098955282677268492) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 945864778902454310) (lf 139104933028053) (lf 139104933028053)) (lf 981891932425502760)) (node (node (lf 3624304691) (lf 1157560353694859278) (lf 3624304691) (lf 3624304691)) (node (lf 135804653068487) (lf 1062927584633077774) (lf 135804653068487) (lf 135804653068487)) (lf 139105067245757) (lf 1117004868713644108)) (node (node (lf 12685107357) (lf 135247849472033) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 7748515298953851863062) (lf 14832803997) (lf 14832803997)) (lf 3506497) (lf 8043600154838469885976))))) (node (node (node (node (node (lf 1597579) (lf 954846689523990552) (lf 1597579) (lf 1597579)) (node (lf 1564735) (lf 1157552660737228868) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8707809041183276679190) (lf 1826911) (lf 1826911)) (lf 3539273)) (node (node (lf 97316510998665) (lf 102266661568564) (lf 97316510998665) (lf 97316510998665)) (node (lf 99135754527527676485861384) (lf 74769341120520) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 1126030756914511898) (lf 16846282987) (lf 16846282987)) (lf 878287699444989976)) (node (node (lf 34636696870935) (lf 8043735291414593568844) (lf 34636696870935) (lf 34636696870935)) (node (lf 1728595) (lf 891789696731234316) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 1126008766681628710) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 819754099167117364)) (node (node (lf 33538661834789) (lf 141297310908438) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571222) (lf 891790796242960398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513900345131196) (lf 981897979403911246))) (node (node (node (lf 92919001391241) (lf 918836589034569756) (lf 92919001391241) (lf 92919001391241)) (node (lf 11806492702015303909408) (lf 1126015366369067090) (lf 11806492702015303909408) (lf 11806492702015303909408)) (node (lf 778333) (lf 135247849357338) (lf 778333) (lf 778333)) (lf 3539297)) (node (node (lf 98966516727954) (lf 102266796228662) (lf 98966516727954) (lf 98966516727954)) (node (lf 130306155323589) (lf 882780298319118344) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 127550328553508) (lf 69826572574799) (lf 69826572574799)) (lf 734173611149213724)) (node (node (lf 270365) (lf 141303082745889) (lf 270365) (lf 270365)) (node (lf 64327135158341) (lf 8707754992490189996044) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 1071964470836232242) (lf 2039929) (lf 2039929)) (lf 102266796531766)) (node (node (lf 135802102669463) (lf 129753177489434) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885015) (lf 9224317870850037137422) (lf 16711885015) (lf 16711885015)) (lf 2105597) (lf 117658683949142))) (node (node (node (lf 112710479093899) (lf 6641584558137745408030) (lf 112710479093899) (lf 112710479093899)) (node (lf 9445588753034933305504) (lf 630578717038575624) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 130849266090010) (lf 1826977) (lf 1826977)) (lf 3473789)) (node (node (lf 118209782161559) (lf 112162669314124) (lf 118209782161559) (lf 118209782161559)) (node (lf 5302181903) (lf 9003083039456151584776) (lf 5302181903) (lf 5302181903)) (node (lf 132507192107217) (lf 1107994367903711268) (lf 132507192107217) (lf 132507192107217)) (lf 819744752982736926)) (node (node (lf 31338833174537) (lf 88520081571852) (lf 31338833174537) (lf 31338833174537)) (node (lf 9003002018649834406084) (lf 9224047654872394416142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854496202495295672) (lf 8707755023276515573828) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 116560716128340)) (node (node (lf 3825541145) (lf 115454224138273) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694811) (lf 1098960780235325462) (lf 67626072694811) (lf 67626072694811)) (lf 3473689) (lf 837755302261784592))) (node (node (node (lf 113810124955787) (lf 927843789094633512) (lf 113810124955787) (lf 113810124955787)) (node (lf 5771952199) (lf 675614712641273864) (lf 5771952199) (lf 5771952199)) (node (lf 1597603) (lf 1107994367903711258) (lf 1597603) (lf 1597603)) (lf 810737552788455440)) (node (node (lf 101715094462601) (lf 136351925125240) (lf 101715094462601) (lf 101715094462601)) (node (lf 1071978770998018190) (lf 1071933684510310412) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846348531) (lf 115454224252966) (lf 16846348531) (lf 16846348531)) (lf 819747502097350696)) (node (node (lf 7315169293) (lf 1157532865903755278) (lf 7315169293) (lf 7315169293)) (node (lf 135804250415315) (lf 1044913185855143950) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 8781713137456840015942) (lf 68727732084845) (lf 68727732084845)) (lf 131952334995528)) (node (node (lf 137451705696443) (lf 141303082745894) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369941) (lf 1062931982679588886) (lf 8389369941) (lf 8389369941)) (lf 3506473) (lf 8043483061248158040088)))) (node (node (node (node (lf 106505) (lf 6641539521041959993372) (lf 106505) (lf 106505)) (node (lf 516127) (lf 1107993268392067105) (lf 516127) (lf 516127)) (node (lf 6376054863) (lf 9076870023447705403414) (lf 6376054863) (lf 6376054863)) (lf 3440975)) (node (node (lf 7674638256168252850316) (lf 981886985428484148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 737356) (lf 945830694041714696) (lf 737356) (lf 737356)) (node (lf 8389501005) (lf 107756703236132) (lf 8389501005) (lf 8389501005)) (lf 810737553325326360)) (node (node (lf 86441664369572614550798358) (lf 9298276018015710412876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 6040485971) (lf 1107962482066243596) (lf 6040485971) (lf 6040485971)) (node (lf 69827109511255) (lf 1126015363751493670) (lf 69827109511255) (lf 69827109511255)) (lf 107214463893556)) (node (node (lf 134153036562613) (lf 1107967979624341526) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777753) (lf 1107963581577969678) (lf 1777753) (lf 1777753)) (lf 69827243729007) (lf 963886879429279828))) (node (node (node (lf 11275534473) (lf 1116994972639232028) (lf 11275534473) (lf 11275534473)) (node (lf 1564833) (lf 1157559260223012968) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 108856349081626) (lf 761945) (lf 761945)) (lf 3482023)) (node (node (lf 116560313417880) (lf 1080963974583681078) (lf 116560313417880) (lf 116560313417880)) (node (lf 130306960629901) (lf 1062924286098292744) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192090831) (lf 137447141163044) (lf 132507192090831) (lf 132507192090831)) (lf 107214867234844)) (node (node (lf 1319069) (lf 1157532865501102088) (lf 1319069) (lf 1319069)) (node (lf 119311307530437) (lf 8707908114877520871436) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445145505848) (lf 1044943972181000242) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 954863187500105782)) (node (node (lf 1107989974287310998) (lf 135250735710234) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711884953) (lf 9003083042754686468110) (lf 16711884953) (lf 16711884953)) (lf 3482023) (lf 119859854688346))) (node (node (node (lf 112159850864778) (lf 7896017198347805163550) (lf 112159850864778) (lf 112159850864778)) (node (lf 1613893) (lf 8559919828922833928200) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 891820483057057818) (lf 1810593) (lf 1810593)) (lf 3383707)) (node (node (lf 963857191877664914) (lf 981901279482298452) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 131405666967751) (lf 8707502790911056789516) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 1098993765584617508) (lf 132507191877809) (lf 132507191877809)) (lf 918823944785068062)) (node (node (lf 10920940896786378424328) (lf 1062926485121409036) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 65426915254343) (lf 882783596853805070) (lf 65426915254343) (lf 65426915254343)) (node (lf 8456724570) (lf 8781695121958818873412) (lf 8456724570) (lf 8456724570)) (lf 131953878917232)) (node (node (lf 12416639129) (lf 141303082745892) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967399051474) (lf 82466727821334) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3391773) (lf 918836588229263376))) (node (node (node (lf 113260302033034) (lf 1134999473396187176) (lf 113260302033034) (lf 113260302033034)) (node (lf 14362927298) (lf 7231799291609604079624) (lf 14362927298) (lf 14362927298)) (node (lf 66528037642281) (lf 1071972167417741338) (lf 66528037642281) (lf 66528037642281)) (lf 107212047974416)) (node (node (lf 50029859676187) (lf 1080977167783411784) (lf 50029859676187) (lf 50029859676187)) (node (lf 5436448841) (lf 76969169682444) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 891820483057057830) (lf 68727597867093) (lf 68727597867093)) (lf 107213658587176)) (node (node (lf 909327) (lf 1044913185855119374) (lf 909327) (lf 909327)) (node (lf 135804250415255) (lf 1107963581577854990) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658419804) (lf 9003083080138081812562) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 13087260744)) (node (node (lf 499765) (lf 107756703334433) (lf 499765) (lf 499765)) (node (lf 8389369885) (lf 1125982378402299926) (lf 8389369885) (lf 8389369885)) (lf 3522863) (lf 7822176175558769311768)))) (node (node (node (node (lf 565261) (lf 7822131141761518780444) (lf 565261) (lf 565261)) (node (lf 12819325087) (lf 1157554859894734918) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 3355738138) (lf 6375989279) (lf 6375989279)) (lf 3359063)) (node (node (lf 1728659) (lf 1135006070600597556) (lf 1728659) (lf 1728659)) (node (lf 6241755205) (lf 74770146443272) (lf 6241755205) (lf 6241755205)) (node (lf 139104127639757) (lf 129749620146212) (lf 139104127639757) (lf 139104127639757)) (lf 89620398800920)) (node (node (lf 122606218043535) (lf 9298239990318203011150) (lf 122606218043535) (lf 122606218043535)) (node (lf 8043744303020015894674) (lf 945832893065084940) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 65978684325942) (lf 1099008059235991590) (lf 65978684325942) (lf 65978684325942)) (lf 954862087988478004)) (node (node (lf 31339772698647) (lf 10804838426) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 7748524301755060109326) (lf 5973401625) (lf 5973401625)) (lf 115457138711704186634616894) (lf 1117009266760155220))) (node (node (node (lf 1155085) (lf 8043699236229295472668) (lf 1155085) (lf 1155085)) (node (lf 1548449) (lf 1157560360003092588) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 130849265991706) (lf 1056857) (lf 1056857)) (lf 3449251)) (node (node (lf 47832447000599) (lf 119859250413640) (lf 47832447000599) (lf 47832447000599)) (node (lf 1062970472298815628) (lf 8560172030501967134728) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16108085454) (lf 1062957271447273508) (lf 16108085454) (lf 16108085454)) (lf 963859940924637212)) (node (node (lf 335909) (lf 1157555955245629448) (lf 335909) (lf 335909)) (node (lf 14832804051) (lf 9003074034455920082956) (lf 14832804051) (lf 14832804051)) (node (lf 136905775554745) (lf 1062964968028782642) (lf 136905775554745) (lf 136905775554745)) (lf 1080963977066709046)) (node (node (lf 1515577) (lf 10804838436) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 82465788215318) (lf 8255152219) (lf 8255152219)) (lf 3408145) (lf 1135043456478969976))) (node (node (node (lf 2080514063) (lf 1080966175754420254) (lf 2080514063) (lf 2080514063)) (node (lf 5704884293) (lf 639585916427550728) (lf 5704884293) (lf 5704884293)) (node (lf 2105553) (lf 1071964470836232218) (lf 2105553) (lf 2105553)) (lf 3506559)) (node (node (lf 10330428900450345598984) (lf 117660227453014) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 122609439662223) (lf 675616912335618060) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464107210014928) (lf 1108013059601661988) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 963877533244899358)) (node (node (lf 127555161366664) (lf 1157560353560641548) (lf 127555161366664) (lf 127555161366664)) (node (lf 65426781003847) (lf 1071934784021938190) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 9076870048736472842308) (lf 139105067032763) (lf 139105067032763)) (lf 112161125400648)) (node (node (lf 16711622837) (lf 141304022384676) (lf 16711622837) (lf 16711622837)) (node (lf 137453719216338) (lf 1062931982679572502) (lf 137453719216338) (lf 137453719216338)) (lf 3408159) (lf 102264246091792))) (node (node (node (lf 10035389081661512728584) (lf 8855364989270316662824) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 57729259987013) (lf 9224047651573859532808) (lf 57729259987013) (lf 57729259987013)) (node (lf 65977744687144) (lf 1071984262045827098) (lf 65977744687144) (lf 65977744687144)) (lf 954852740864573456)) (node (node (lf 10478164998020239958042) (lf 1135023662652096584) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7583965201) (lf 1044912086343516172) (lf 7583965201) (lf 7583965201)) (node (lf 68177774944340) (lf 1098986069003108390) (lf 68177774944340) (lf 68177774944340)) (lf 954855490918711336)) (node (node (lf 16174686377) (lf 1071934784021995534) (lf 16174686377) (lf 16174686377)) (node (lf 135804116164807) (lf 891790796242862094) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 9076897093423981297774) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 981896879892283468)) (node (node (lf 1024061) (lf 141302814277682) (lf 1024061) (lf 1024061)) (node (lf 14832853149) (lf 1062931982679687190) (lf 14832853149) (lf 14832853149)) (lf 3408193) (lf 7822230218754297856024)))) (node (node (node (node (lf 22541666230281) (lf 711654511487467548) (lf 22541666230281) (lf 22541666230281)) (node (lf 516153) (lf 1157562556476244038) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 127550328438810) (lf 14967070879) (lf 14967070879)) (lf 3440993)) (node (node (lf 12147990681) (lf 963872587053187126) (lf 12147990681) (lf 12147990681)) (node (lf 7315496973) (lf 1071931485487153160) (lf 7315496973) (lf 7315496973)) (node (lf 131957302051020) (lf 137447141064740) (lf 131957302051020) (lf 131957302051020)) (lf 963859940656201752)) (node (node (lf 999903581619609742) (lf 9298276037806919712880) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1744981) (lf 8560172032700990390284) (lf 1744981) (lf 1744981)) (node (lf 136356019716278) (lf 1126035154961088550) (lf 136356019716278) (lf 136356019716278)) (lf 981891933230809140)) (node (node (lf 65424633258007) (lf 115459526115354) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 8707809036785230168078) (lf 8120901705) (lf 8120901705)) (lf 1056895) (lf 981902379597906006))) (node (node (node (lf 5167521805) (lf 927827293601644572) (lf 5167521805) (lf 5167521805)) (node (lf 2105529) (lf 1157560360137310318) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 108856349179930) (lf 1827037) (lf 1827037)) (lf 3375485)) (node (node (lf 387339256781275159) (lf 963882482926272588) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 5436465223) (lf 8707908112678497615880) (lf 5436465223) (lf 5436465223)) (node (lf 13577380161132323242064) (lf 945864778902454308) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 89620667678748)) (node (node (lf 3624206375) (lf 1157562552315494408) (lf 3624206375) (lf 3624206375)) (node (lf 14564368581) (lf 675618011981463566) (lf 14564368581) (lf 14564368581)) (node (lf 9445854497302812360920) (lf 1062977062656868402) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 12483584072)) (node (node (lf 8120639543) (lf 107760797122596) (lf 8120639543) (lf 8120639543)) (node (lf 8255168603) (lf 891795194289274902) (lf 8255168603) (lf 8255168603)) (lf 3522833) (lf 138551552360572))) (node (node (node (lf 42882966880271) (lf 7527082322370501181480) (lf 42882966880271) (lf 42882966880271)) (node (lf 116561924366530) (lf 8559928836122088685576) (lf 116561924366530) (lf 116561924366530)) (node (lf 1925315) (lf 945864778902454298) (lf 1925315) (lf 1925315)) (lf 734172510832263184)) (node (node (lf 10330573028833030774792) (lf 119859250708570) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 999913480378695822) (lf 882782497342177292) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9445818463007429755056) (lf 1126030756914511908) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1116982328389730334)) (node (node (lf 303117) (lf 78073982828558) (lf 303117) (lf 303117)) (node (lf 65426780905495) (lf 78068681310222) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135045110511911098) (lf 8781596043866528170054) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 116561319460936)) (node (node (lf 9150418326558640242840) (lf 141300532297766) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241869901) (lf 882787994900414486) (lf 6241869901) (lf 6241869901)) (lf 3522847) (lf 5829873772398985314328))) (node (node (node (lf 114908697059469) (lf 963862687690440744) (lf 114908697059469) (lf 114908697059469)) (node (lf 57729259986953) (lf 945830694041632776) (lf 57729259986953) (lf 57729259986953)) (node (lf 16108036264) (lf 1099008059235991578) (lf 16108036264) (lf 16108036264)) (lf 1116982327450206224)) (node (node (lf 14832345229) (lf 136347898544200) (lf 14832345229) (lf 14832345229)) (node (lf 16174948557) (lf 1107962482066227212) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 1062958370958917670) (lf 139104933028021) (lf 139104933028021)) (lf 1080956280485314600)) (node (node (lf 426035) (lf 1157562552718147598) (lf 426035) (lf 426035)) (node (lf 135804653068439) (lf 1071934784022036494) (lf 135804653068439) (lf 135804653068439)) (lf 139105067180253) (lf 1135019267223158860)) (node (node (lf 16980091067) (lf 141303753916466) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 8781532967083465801750) (lf 16980353229) (lf 16980353229)) (lf 3522881) (lf 963872585039921176))))) (node (node (node (node (node (lf 1335443) (lf 981868287690866712) (lf 1335443) (lf 1335443)) (node (lf 516151) (lf 1062957271447273505) (lf 516151) (lf 516151)) (node (lf 6376087639) (lf 8781596017478249103382) (lf 6376087639) (lf 6376087639)) (lf 3391821)) (node (node (lf 114908697043081) (lf 918836590645182516) (lf 114908697043081) (lf 114908697043081)) (node (lf 6107553869) (lf 74770146426888) (lf 6107553869) (lf 6107553869)) (node (lf 1941613) (lf 1126034055449444378) (lf 1941613) (lf 1941613)) (lf 734173610880778264)) (node (node (lf 52228882915351) (lf 9298113888429124780108) (lf 52228882915351) (lf 52228882915351)) (node (lf 50033618231379) (lf 1062926485121449996) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004367540) (lf 1062964968028782630) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 102266662314036)) (node (node (lf 64325524299827) (lf 882787994900373526) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076770979996205891734) (lf 945833992576712718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872513900345000124) (lf 1080977171206242382))) (node (node (node (lf 92369178460297) (lf 927843788289327132) (lf 92369178460297) (lf 92369178460297)) (node (lf 1564861) (lf 1157562557281550418) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 137447141048346) (lf 778329) (lf 778329)) (lf 3375473)) (node (node (lf 116558702772370) (lf 954863182198407222) (lf 116558702772370) (lf 116558702772370)) (node (lf 130306155323533) (lf 891787497708077064) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 129749620244516) (lf 8523751535) (lf 8523751535)) (lf 878288799225069596)) (node (node (lf 270361) (lf 141303216980001) (lf 270361) (lf 270361)) (node (lf 12544200349672429731908) (lf 8707809035685718540300) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528440393833) (lf 1107993268392067122) (lf 66528440393833) (lf 66528440393833)) (lf 100066497462326)) (node (node (lf 135802505322647) (lf 130852689133594) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384921) (lf 8707908115977032499214) (lf 14564384921) (lf 14564384921)) (lf 2105593) (lf 1117012565295038554))) (node (node (node (lf 112710479126669) (lf 837761900271173662) (lf 112710479126669) (lf 112710479126669)) (node (lf 1614019) (lf 630578717172793352) (lf 1614019) (lf 1614019)) (node (lf 1810649) (lf 134148203626522) (lf 1810649) (lf 1810649)) (lf 3506557)) (node (node (lf 100615985488019) (lf 981897980947415118) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449731087) (lf 639588115316588556) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107185) (lf 1044950569250865188) (lf 132507192107185) (lf 132507192107185)) (lf 102265521422366)) (node (node (lf 57727112241161) (lf 882794047046451212) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 78067741704206) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9076743947946906239044) (lf 2056315) (lf 2056315)) (lf 117660227756118)) (node (node (lf 8120639513) (lf 141302814277668) (lf 8120639513) (lf 8120639513)) (node (lf 8255135771) (lf 1107967979624284182) (lf 8255135771) (lf 8255135771)) (lf 3490073) (lf 702640715162943504))) (node (node (node (lf 86871083442314) (lf 981886984623177768) (lf 86871083442314) (lf 86871083442314)) (node (lf 5772001351) (lf 675614713312362504) (lf 5772001351) (lf 5772001351)) (node (lf 133056612024482) (lf 1126008766681628698) (lf 133056612024482) (lf 133056612024482)) (lf 819744752043212816)) (node (node (lf 12416393353) (lf 138550948380796) (lf 12416393353) (lf 12416393353)) (node (lf 1712209) (lf 1107962482066145292) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 127550328553510) (lf 16577880275) (lf 16577880275)) (lf 102265857007656)) (node (node (lf 516135) (lf 891790796242821134) (lf 516135) (lf 516135)) (node (lf 119311441748119) (lf 1062927584633061390) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084797) (lf 9076870049835984470086) (lf 68727732084797) (lf 68727732084797)) (lf 136350381572168)) (node (node (lf 16778756283) (lf 141303216980006) (lf 16778756283) (lf 16778756283)) (node (lf 6241820701) (lf 1071939182068547606) (lf 6241820701) (lf 6241820701)) (lf 3522857) (lf 6641539518842936737816)))) (node (node (node (node (lf 303113) (lf 837756402578735132) (lf 303113) (lf 303113)) (node (lf 1040447) (lf 1157562556342026308) (lf 1040447) (lf 1040447)) (node (lf 8523604055) (lf 9224443976037650251798) (lf 8523604055) (lf 8523604055)) (lf 3457359)) (node (node (lf 7674638256168252850312) (lf 102266662010932) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 737358) (lf 1044909887320260616) (lf 737358) (lf 737358)) (node (lf 68177238007884) (lf 108856349081636) (lf 68177238007884) (lf 68177238007884)) (lf 819744752580083736)) (node (node (lf 86441664369572614550798350) (lf 1117004866230616140) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 6040502355) (lf 1125976880844161036) (lf 6040502355) (lf 6040502355)) (node (lf 69827109511223) (lf 1071984262045827110) (lf 69827109511223) (lf 69827109511223)) (lf 918833290969448500)) (node (node (lf 1499191) (lf 1107967980363235350) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 7305793436785970806798) (lf 5973401685) (lf 5973401685)) (lf 69827243728991) (lf 981901277938794580))) (node (node (node (lf 92369178460297) (lf 1135009371148746780) (lf 92369178460297) (lf 92369178460297)) (node (lf 2105535) (lf 1157562558757945448) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 115454224154650) (lf 761937) (lf 761937)) (lf 3506545)) (node (node (lf 1237015) (lf 1116992771602710582) (lf 1237015) (lf 1237015)) (node (lf 1062970472298815684) (lf 1071931485487251464) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131957436268750) (lf 891820483057057828) (lf 131957436268750) (lf 131957436268750)) (lf 89620667236380)) (node (node (lf 1319065) (lf 1157533965012746248) (lf 1319065) (lf 1319065)) (node (lf 14564368595) (lf 8781695091172493295628) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955257345633878072) (lf 1062958370958917682) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 963870386754863158)) (node (node (lf 135252279746710) (lf 137449758998554) (lf 135252279746710) (lf 135252279746710)) (node (lf 1794139) (lf 9076870019049658892302) (lf 1794139) (lf 1794139)) (lf 3514795) (lf 1117024659922944112))) (node (node (node (lf 112160656171146) (lf 837769596852682782) (lf 112160656171146) (lf 112160656171146)) (node (lf 46734412161093) (lf 8707493781512778776584) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 945863679390810138) (lf 1777873) (lf 1777873)) (lf 3408255)) (node (node (lf 963870386017198226) (lf 116560715825236) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 114912858267791) (lf 8781289767206029213708) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856721) (lf 1108000964973576228) (lf 132507057856721) (lf 132507057856721)) (lf 927831144039825438)) (node (node (lf 128105521160329) (lf 1157554856002420748) (lf 128105521160329) (lf 128105521160329)) (node (lf 48934106488855) (lf 891790796242763790) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067229403) (lf 8781713136357328388164) (lf 139105067229403) (lf 139105067229403)) (lf 136351925428344)) (node (node (lf 16711622839) (lf 141303216980004) (lf 16711622839) (lf 16711622839)) (node (lf 122060556427474) (lf 882787994900398102) (lf 122060556427474) (lf 122060556427474)) (lf 3440925) (lf 927843787484020752))) (node (node (node (lf 10035172900632860393480) (lf 92367433039912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 117661570228418) (lf 8559964864919107715080) (lf 117661570228418) (lf 117661570228418)) (node (lf 62129453998121) (lf 1098993765584617498) (lf 62129453998121) (lf 62129453998121)) (lf 918823943845543952)) (node (node (lf 6040027163) (lf 1117005965339246664) (lf 6040027163) (lf 6040027163)) (node (lf 5436448785) (lf 882782497342259212) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 1044942872669356070) (lf 68727597867061) (lf 68727597867061)) (lf 918826693899681832)) (node (node (lf 7449403407) (lf 1157552657113350158) (lf 7449403407) (lf 7449403407)) (node (lf 122609976631495) (lf 1125977980355772430) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658419772) (lf 9076870056433054236754) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 927853684363739212)) (node (node (lf 4094074909) (lf 107760797122610) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 882787994900512790) (lf 14832853205) (lf 14832853205)) (lf 3424565) (lf 6715425574329711493144)))) (node (node (node (node (lf 565285) (lf 7895918118056491204636) (lf 565285) (lf 565285)) (node (lf 12819292319) (lf 1157555959406379078) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 107756703219738) (lf 8523603999) (lf 8523603999)) (lf 3424599)) (node (node (lf 14161207443) (lf 102266795786294) (lf 14161207443) (lf 14161207443)) (node (lf 7315497029) (lf 882780298319020040) (lf 7315497029) (lf 7315497029)) (node (lf 139104396091597) (lf 130849265991716) (lf 139104396091597) (lf 139104396091597)) (lf 918823944382414872)) (node (node (lf 855771900802154638) (lf 1117005965742243918) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8929188018558074372242) (lf 1062926485121548300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775538359) (lf 1108016358136594470) (lf 136905775538359) (lf 136905775538359)) (lf 954870335466537012)) (node (node (lf 65424767508519) (lf 17247289370) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385289) (lf 8707754993589701623822) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186097745982) (lf 1135023665269669972))) (node (node (node (lf 139277) (lf 9298077833243826683932) (lf 139277) (lf 139277)) (node (lf 2105533) (lf 1126029660020228204) (lf 2105533) (lf 2105533)) (node (lf 729121) (lf 135247849373722) (lf 729121) (lf 729121)) (lf 3473785)) (node (node (lf 47832447049751) (lf 136351925076040) (lf 47832447049751) (lf 47832447049751)) (node (lf 1062970472097415308) (lf 8707745983091911983112) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040935630) (lf 1071964470836232228) (lf 16040935630) (lf 16040935630)) (lf 981874339434151964)) (node (node (lf 3557105701) (lf 1098966828892192776) (lf 3557105701) (lf 3557105701)) (node (lf 134704470319301) (lf 9224434963340837355532) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456441) (lf 1071972167417741362) (lf 136905775456441) (lf 136905775456441)) (lf 1116992774085738550)) (node (node (lf 3825655861) (lf 8657354788) (lf 3825655861) (lf 3825655861)) (node (lf 6241869851) (lf 82465922433046) (lf 6241869851) (lf 6241869851)) (lf 3440913) (lf 1135043458626453624))) (node (node (node (lf 43432789811215) (lf 1116994972773449758) (lf 43432789811215) (lf 43432789811215)) (node (lf 46184589230149) (lf 639585917232857096) (lf 46184589230149) (lf 46184589230149)) (node (lf 1712289) (lf 1098986069003108378) (lf 1712289) (lf 1712289)) (lf 3539327)) (node (node (lf 10330573015638421454856) (lf 1080983769819512922) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 131405532684431) (lf 8707538819708075819020) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014896) (lf 1071986461069115428) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 981874339568369694)) (node (node (lf 127555698237576) (lf 1157562552583929868) (lf 127555698237576) (lf 127555698237576)) (node (lf 47834326425623) (lf 1107963581577773070) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135045111048913114) (lf 9076897070334237114436) (lf 1135045111048913114) (lf 1135045111048913114)) (lf 112163272884296)) (node (node (lf 12416524441) (lf 17247387686) (lf 12416524441) (lf 12416524441)) (node (lf 137453853434066) (lf 1071939182068531222) (lf 137453853434066) (lf 137453853434066)) (lf 3440927) (lf 918813497277120528))) (node (node (node (lf 10035389081661512712200) (lf 9150512894450206359592) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 40136939708425) (lf 74769206820872) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803241) (lf 1099005860212703258) (lf 136905372803241) (lf 136905372803241)) (lf 963859940119330832)) (node (node (lf 85837127663781805736280076) (lf 1117024657037197384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027448525) (lf 1062926485121433612) (lf 14027448525) (lf 14027448525)) (node (lf 68177573347380) (lf 1107993268392067110) (lf 68177573347380) (lf 68177573347380)) (lf 954870334661230632)) (node (node (lf 16174686353) (lf 1157555955648282638) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 945833992576614414) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 9224480053213180903534) (lf 139105067245805) (lf 139105067245805)) (lf 981896882039767116)) (node (node (lf 8389107741) (lf 141303082745906) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 1107967979624480790) (lf 14832804045) (lf 14832804045)) (lf 3440961) (lf 7896017195049270280216)))) (node (node (node (node (lf 40133852274697) (lf 837761900136955932) (lf 40133852274697) (lf 40133852274697)) (node (lf 516129) (lf 1157552661676752978) (lf 516129) (lf 516129)) (node (lf 14967038159) (lf 129749620129818) (lf 14967038159) (lf 14967038159)) (lf 3473761)) (node (node (lf 14295474329) (lf 981886985562701878) (lf 14295474329) (lf 14295474329)) (node (lf 59929625468997) (lf 1098953083654029320) (lf 59929625468997) (lf 59929625468997)) (node (lf 138554371817676) (lf 107756703334436) (lf 138554371817676) (lf 138554371817676)) (lf 1080953530968047640)) (node (node (lf 8191210140627843072142) (lf 1135043453995942008) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 64327403610195) (lf 8707745985290935238668) (lf 64327403610195) (lf 64327403610195)) (node (lf 1117028513516011702) (lf 891820483057057842) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 1080962877555081268)) (node (node (lf 65425170161703) (lf 141301337702426) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973286937) (lf 8781596013080202592270) (lf 5973286937) (lf 5973286937)) (lf 1056893) (lf 1080981569252753494))) (node (node (node (lf 5167620109) (lf 8043735265026314502172) (lf 5167620109) (lf 5167620109)) (node (lf 1450145) (lf 1157562559160598638) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 115454224252954) (lf 1827033) (lf 1827033)) (lf 3391869)) (node (node (lf 100615582834835) (lf 981896881435787340) (lf 100615582834835) (lf 100615582834835)) (node (lf 61028331806735) (lf 8781695088973470040072) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577380161132323209296) (lf 1044943972181000228) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 756694358199435294)) (node (node (lf 1384489) (lf 639588115115261964) (lf 1384489) (lf 1384489)) (node (lf 14832804037) (lf 7231799294908138962958) (lf 14832804037) (lf 14832804037)) (node (lf 9445854497302812360888) (lf 1108016358136594482) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 13087752264)) (node (node (lf 3825639465) (lf 108856349065249) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 945838390623027222) (lf 6376087579) (lf 6376087579)) (lf 3375385) (lf 5756068777307456864272))) (node (node (node (lf 87420906365067) (lf 8043591156435308150824) (lf 87420906365067) (lf 87420906365067)) (node (lf 1630279) (lf 8707502788712033533960) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1044943972181000218) (lf 1925283) (lf 1925283)) (lf 734173610343907344)) (node (node (lf 10268893321) (lf 1135039059975962736) (lf 10268893321) (lf 10268893321)) (node (lf 1071971074416623758) (lf 945832893064888332) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577896691) (lf 1126035154961088548) (lf 16577896691) (lf 16577896691)) (lf 1134996726899245086)) (node (node (lf 892965) (lf 88520215789582) (lf 892965) (lf 892965)) (node (lf 103367511432038939215151126) (lf 882783596853886990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298289549712696230074) (lf 9076743949046417866822) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 117658683621448)) (node (node (lf 12752224443) (lf 141301337702438) (lf 12752224443) (lf 12752224443)) (node (lf 8389369947) (lf 891795194289373206) (lf 8389369947) (lf 8389369947)) (lf 3375401) (lf 837755302798655512))) (node (node (node (lf 97316511015049) (lf 981877086199955496) (lf 97316511015049) (lf 97316511015049)) (node (lf 57730333745221) (lf 1044909887320178696) (lf 57730333745221) (lf 57730333745221)) (node (lf 16644907176) (lf 1126029657402867738) (lf 16644907176) (lf 16644907176)) (lf 1134996725959720976)) (node (node (lf 990895282853224588) (lf 138546921832520) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14027432081) (lf 1125976880844144652) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 1071965570347876390) (lf 136905641074869) (lf 136905641074869)) (lf 1116985077504344104)) (node (node (lf 442419) (lf 88520752578582) (lf 442419) (lf 442419)) (node (lf 135804116066455) (lf 1098956382188912654) (lf 135804116066455) (lf 135804116066455)) (lf 139105067180221) (lf 112161125810252)) (node (node (lf 12685058205) (lf 141304022384690) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 9076680872263355498518) (lf 14832738461) (lf 14832738461)) (lf 3547567) (lf 981886983549435928))))))
set_option maxRecDepth 524288 in
private def p23135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ba326c13d026e05ea172c07900cd0b7e172844105bd17a632685e8922f0d1c18748f18b4e238448b846b11e123262d488c89227285c50d8a13143a23bc2c688e091df285c25d8a148a2b149c28a48698b5221a4477847108da23b2477c5a90b4e244c23788ee9c6f38dc51e48698b52169c4344e37942e0d545114e3587820f1c4cf49f98896110c1e941e3845e08f40d58237147e279c51e89f90336078c4514e338b52235a718c5650a9523ae2d488ea91a7169446888d50a92234a6f3c9a313af0f1c147498393ce27e40cc898a915f245c253891290ef21dc4c188af033a275a4d4c18f02fd26161a3826690ef22bc0cd81a1130921d62a4828e90d321d443b846b10d1231e0cc817e91471694452889f0a92228a3c0ca3105862852121c22f0896110c11b81e507a6090c463816d0f01090e225844307a6090c0298de7058e1e0402d8852920712ac25488e08f0326a41e38a3e894b1e042d485a51202129424489029c5f0aac24c48eb91e2129c47648e991d612244744e03803e00e470140e781ce02a2716c30102ee023a715c2030b1112fe2d184be9c5307dc2b94e27890212da712c4770055382e12782ed054528b609182e900b627d621d8e0b0221271e1ca80b301b103e6094803b07d603e24bdc12503e600e407c48ff89c6092c04a833b063116e60e383a1087616e406c425b9c0a096a2d5c129038e0e842d5807484b723842d285a7123e23fc235825a92f336347028978912b0ac4250425b84b628b44e385a5047a08dc0c689f5031222524bcc97912de149c4bd4d8d89ce36326fbc62f0b77188c2dd47bd85ea01ca12dce050b4a096c2d3891f11c223fc2358df7138d096e2d287bd0686096a706c3ed1c1a15d4711c6470ba3188c2e8483189be119a2eec83110b603b446e45b18b6217726d7cdaf09811f1e01e803f0f8d388611b822f03c1387e0fb83ed1c3b049407c45e38c5a178a4e9c12713a5386e2d385a5066e138c2814e19844a036c2fb85c38c6a170a70bc5f7044937a66f482249c07049c7014e158b8618d42db45f18c9a17c2470c5a9046e08bc0ef88e09c2718e42e3c6230b8d35ee6bd89e093bb27740b58a169c2312042574e0f818a03aa706c1f701f137f604a8316916313bc6fe48ab916222ac500827d1409382e2e986189c1310ec2dcc5c30c6a18722d6c5ad0b71174e32685d29c0f024c05349fd890212c212ec24704b9274e06e85cd01f127362d384df0a360d1c18549318b4e24c24c8c5a70a3924c61bf851a925f037c04980ce9223244450448ad848e22b2458c8ab050222c2496ca1514420d5451a4911802e2732487c3c1061d242e1e2830e916309dc50948af93fa26444f448ad868609723c0c5a5122216a44858489115a27343c088af04ba22c2457c8ad139a22bc458c017141122be45685a7121e169448888af112213bc1a18a32915f08f411b89d28b7b16c42de418b824a062a456c5a50b5212822e6c5cd0c821702315c5ad0c5522ae497892d04ea24c22f3c5b10bcd22962d485a708f216a445685a7115e22ac23588a50b4a22c42448a28813302640054e058b52169c23c4e0380ee16ae2db85ab0b860372700c017029937fe17a84c09bfb07c42ba4dfb8c6218fe320863e9bf313b41cc83e50a5e0ca430886309bef005c50248a58b521694452849a8b9316c42e448a5890608dc11781e5114937d650e82c3147d37ce1bb82689be30fd407f4def842a04726f6c4770a8937ae0fa882e9bd318cc2fb4407880e03e26f3c22f088604726f2c2311b71188621d86210655378621d8de10b29378e21d8db31bc3192c30c4ddf84960e0a6eec12d03f6084c1224ddb862a0f3a6ecc4e108cd375e0fc81de9293251c4a4824489bb16a426e4dd587de0fc412e4315862a0c5c27483d29ba7091c12d4dc79b8e089208cc12b02313746272851a901316742d088089b9f16c431246338b5618ca203c43b0b9a190430d432787b6101c1c7830708760c9c310c61b0c23190430845af8b5e188421d4dcd878e03c26e5c43f05b9182e311860a9b9306dc28982251b66371e2f9864b8c9a192a6e2c3c319a1370e241849e93a70d0c0c645ef93a62754122418b81f2062c2e786350bdd370627284669b7f07440524dbd878603c208bc12b022d36ee24184669b73084c0ef4dad848e36b26dbc247001503ae09780ea8beb07dc2fa4db5890a119a134c24904d116662ce84130b3136ce2ce85988beb167c1f6822501f217d46d8c6410b9936be112862b0c5a17e26d6c339063118563268614923316a42d28919094e24526d5c2bb051d3676162828e9b0b08bc6c284850b4a08dc6d5822f1b0a12142d2844b088608dc1e784e91b4136162d28237045e36146ce8dab83be15726d4c3250619369e1aa830e9b4b13bc0be4d9d9b3a112c22183ce9b47024c0054da183be15626cfc09301a136766c285a509d235f42ac4d9b828604f24c8c199132136660cd817e9b2f06240be4d938496364a6cac03100d5364e19c825c9b230a441464d8f85860a3a6c5c2970519361622d816b1b0a362a6c6c5a706ea146a6c5c17f13f136260188d8780f201aa6c2c5a7031e14746c1ca3d033627e2032c4550886025c1bb826f01a20b84032800a9b03117c22e8d7f8062002a6bec237045e077a6bdc16b145535e6178846f097d) (ReplayFast.packedGroup 6 0xd1c0cb49bb86ee09b24dcc2010b150d6e0e7854086a70b1470541b381f602920d7c72f033f06cc11481ae828b057c0a282971cfe0a3415d83af1d1e13a40cf82c506a626e45b48277152200546c48af886a7051473f82bb0525067e746819f02be0d4a149c485096d05860088a8c828b3a340cf815f1d1e39b465b8caf028a025c5e78e91193d051673a8b5f02c62bbc24289bb137a0a4c1a3835b069a390c1d7828d051e0aec6c48a8902c20512748c1a102fd3a3e0af8e8d02ce36646514e8d833e057c0b38c91191e13a47468c8d052e39fc74482c516b60a340b183af15d60c640188011150a01e4014809f00913a360b38e6d19213a2604b8e889d170d1c1324e899796322c729c19d02fd067e741819e866313a4729419f8662057c0cf4e85866e374a0cfce85033e394465b419f890a394425b8169033d3a1e0a3813c9d0b059c4e08cb08663057c64b8331191a3a0e7228e7e9373095c18e8e52936b025419a83188663059c6488e4b136a26e4148826b05a609741358331065a0b3422c4e7d833629aa73ac2c51b3a099c1d783471c8539b619c8dd29cab11f423c81d90a810f2e1e483cb08b1394e04a83189ca309ac15d828b0522364a726c4e908cd390e274831a9b2b00445334d8785860a2a50ec2fd09b1276e17c84d8937f1214721455d87860c320b3c9bf02ce15740af816b196e0a5c729828c937f15740af8c8d052e26fa2aec1671cfa05ac4ed455b8aba116c2ad49db82be395473a815f1ca1270613582bb1c1526fe14683c31825065e161826682cf276c0cb816692bf176c112416782be058c0b3816912be09941338dff0576305c5a38ad904ee365403c8a7692bf057c0b1816702d237fc60c8485033e12da0b3c169068e0d544af8af1195e2d840188e7f02ce0aec6c38a8a92bf09a40cfc2bb05ae39fc5af4197943a276c242819f032e057c14983539942066c0bf8ca08697066c60a42939c9a099a0cfc15f1c0a09b4135841f059a0b5c0b4895f1cf1065e0af834704da096414883551cd9059e1aa89bf13820d4c1a581611cda051614d8293032e04f40b381450bf9065e0cf81970bf939ee0078a7a93b7276c73d815f191e39f46468e818616094c1324e7d93b6397273dc9db1cf609ac15d8e7f1cfa323273fc297051539f613582bb1cc939ee6ff801706160c746e98c2a9cf3374c12c83a307ee116273bc3af061d3996732828a93b70d541a5835906a6276c73ac34704d939ce7398a8500223232739c017001e2a5a6fcc1ab039a033250ec487143a37e2738c31d1ba528762518487060a2872737c24908cd39b614683c31831397672e8dd29cd70ebc1464e698786399e146830d05220c7412e4e658522398e72e825c9cc309d41324e5f858a0a2a72ec31d0615396e24285609cb30eb40544e578182029272accc306aa3942729c3c3184139466ff8c209c9f299c0088bce9c9b0aec25b4e4b9c1a09aa714c28f068e38a2724c3c31c8f36ac1354e45857609aa721c2471bb13906192830a93b730b44ed83c3051a0a3c078829b145b08345164e2d81be029a715c5af0ca917e62f585f89c530aec1344df99bf2304c1e18dff051e0d1c1aa82bb04d2323a706c2bb0515382e1458e03852209626fcc15f1bf137fe1e1830e9bf337e418783c3186537e61a3835504da33f26f6c4bd0c5618726e4c0df0059271e1058dc880cb092c0324407824a101a458c2f31c0516e609385b88c830494706418b83de062a18ac24b062918d62cf8df88beb04942fa462d824e271a312c3e31c15188e2cf8e288c3f168445845ff8b4e37b2297c5a10a5d14b62d0852c81ef049407b40f5824a03d22cac59d0b29165e2ce85968b2316742c845938b3a164a037c12900dd01c609480708a571684295456f8b3e15ba03bc12900ed01ce09480728983168c26040dd824e037206bc12701ad036609380d881ab049c06a40db824e036a2b8c59f0ae115d62cf85748adb167c2b645738b3e15ca25ec5a3097917b62ff85ec8c07188c30145db8c46176a307c62d0c1d182631686088bd718b42f546178c6a185a309c6350c25180631a86008c0f1904303443b8c4a10ea30ec61f0875186e30e843a8c33186c21d45fb8c3210ea112c5fb044917e62fc82249bfb091c6bf410d82460432087c123021d01d609480748223048c0884df18b4a38aa3dec1290f7937be2d18dfe9bab092c6fe4dcf848e37526bcc12d1be134f60958dee9233240c48c409182620242045c1310115023e098808e811b04c404640ff825a03fa08fc12b023d046e095811a89b716a426d44d98b52136226bc5a909ad13562d484d4862f092c18b4ca78b4635e2136c24904d909ae124826a8633092c18c431b84960c6a2c5c5a50b1515162d385448a87169c2a145418b4e150229fc5a70a7d14f62d3853c823b04ac08e45898b4a16222c3c5a50b0d16162d2858497eb04c47164259848e09622fbc14b044a17dc2f0c6350bc117f6112843b1b9e17f2556c4b9096528766cc8a1d1a7a329c69a8143027a063c0d08bf5001e2ab44978347061e0f0c6214a1d943a38fe0af8ca2943b057c50e4e3d81be38ee03c80289c730f0c1474a1d82d232a45ae8a1d061e0f0c60a45f38be6089250ec34706aa09bc650464d8336193250dc2250bfe17f2509c03100f20132137c24905ae)) (q (ReplayFast.packedGroup 6 0xb0c4e1458f8b52163c2d485050b52169411b822f03c20a2c245848d11bd21d62d48237045e116c26f84e109c60784258844b08860f34234803308aa0b6c489887509760b0c4644875888611441c08e3711a628fa14dce8b0a3509fe2d4827f0a0a21d414d845508860b6c457845510ea110c16d84690066112c50b88a5141609f449a825905220ad4250ce5f1b1225da13fc87504fe12842d4828b057612d46fa487584fe21d4455ce4b094300cc51c829104b2128243ac5ef10ea22ac51187db04d60aec13683471cfe399450548ab90ea09b41a3816b13be37fc4cb48758fb605142f78d8d0fb621d425d8a3c90eb09242748d8d053616a42d387af08ce12144f947db806636144f245ef8b52141624284b089eb00cc120823d046e08bc27a448f8a0a273c6c6848e8a0b0ddc247429b85360ebc13f8237048200cc2d2823d045e077c2ad84f59472057c2f7448f8b4a112c2218237079e36e42ad429b8536391c0198a151b2223c214dc46b11c20e7423485a90b4a166c22a84510896110c120823d046e08bc282848f05220bb412c84f502c60a5c14d8949051e0aec209843b0b7a09ac4558a010032367403b896300f21f6a282c48d0519128614b8a0e84ff128413f88e10a92151c2258443046e08bc1e981e51c6513d614b8922894316942d4827f0a8e08dc11781e511bd0ef601985a70b4a36940be8a330302137c28242958a9200cc2d488750576128425a8a3084ff11ac14a803309122494178859b09ea0a441f488eb097a18bc4788a1504b2282413f85af077a391a478c03304ea2642475c03308aa110c25188eb0f020b6c43a88f091d7151c11b822f1c8a21d40f088ea89eb00cc145860b057609ac3c0429588d6151c01985a70b4a11542258443052a12ec245890d055e374c27a83cd12360f043058a2289eb0c7422a844b006616942d3890d055e386c27a87b79476182e2d4828b0b1f0aec25a42958b4e169423587b70f6a00cc4c189d5052a28d46c684e7142a119c28d82751412374c18982591b020a4472f8972852b11ac4ea80351306169c2d2891f05e200cc22a844b0b1e163425e862f052a24341578dd31c360c7427a8a32852b182c01989250b36189427a8a331c36282413f82950b5d275601985a70b4a115422582b5129e243414c899184b228224c1c5470066169c2d2844b088628841e683c1123525be240846691d7169c47248b98b4a22ec2a488b8914b28ac13a8a16914309d413141e386220d12019c5a50066120c47581e2806722840198a0f002e2752250c903051d078e2ab83af0b5216946c884a0806700cc4fe854713f226440f148a38c7e1862032cdef1bee1ef2019c033132227a2019c547046e08bc0f088eb006627f4285858d12de229443b88a30ea601924b7c5470896110c11e822f035a228c04b837707a60c6a451c547046e08bc0f0844b08860f3471a88dc91433834117823d1d4e142c45081ad1d5238bc019824911d627742338483046e07844fe85a70b4a112c22188a311ca238c2a488d9079a37cc15d896e9147112c22185271476386c1e68a2307820c3c28688dc91433aa47538e2f0066092447589dd08ce120c11b822f03c227f42d3844b0886360c4c188a3079a228470d852714753aa6019824911d62774233848313fa28fc0b589ea9d4f00cc12488eb13ba119c24185a71d4e290c6c6851b144e0d1c6ff89b09d4f27f44c889f3947a27a60b589e8932323ac01989910b4e146c1a3818f1b1a243c0bf89f29c5f38144fe8d83145522be48185a90b4e22ba706c9031c15360e481896f8b5216944b7828a93cf077c2ad498393ce063c2d38d8313060dfc29049cf847a08bc0d648eb8b4a16a422d84990522383413580338b4e16a423c8032912b0a441454243848625f2019c9dd13fa23ac44a845508860b6c75389cf12ee16a42d282430066120c71749cf9d4e000447588951bfa27f44a88013139d3a9e4fe88eb1d4e25dc22a844305b63aa41214ea791d63a9c44a4ead85560962753c45513fa110c16d806d048e08bc0058ea91d5a116c75389f90b4e14740f14ead8b52169424d49dd8b52169422f849a927b170c06e48eb88aa27f422182db11d627f46bd845513fa110c16d891913ba0b0c13e88f11d5221d449e816d12fa36244abc95702ba2752754c5a90b4a120c24d49dd93fa277244ac5a90b4a22544b7c291094122567548ead12de11544fe844305b63aa447588ab02da22544b4496f88aa27f422182db1d5223ac455827502da25bc44acd8911293ab66c38a009d5327f475489ce9d57120c2ab4ea993fa005c50548958b52169422a844b112923ae48188ea9d4f031c08d49fd8b5227f2752c1cf0a853a8e07f81ff015125961f783d292c7258c4b284589d4307340d54dad86b20c2a6c9cd93052236b274fc21503bd36b614683af012a13a46d64e9d834204f274dc24b1c9b12147264e99858a39fa4cfc5610ab20fcc4dc499d933e26741224e9784fa11d274ac19b02f53a4e17e84dc9d230a7414b8b029cbb0d5472e4e8f81be00a2746c2f904d53a266e38596937b39a4616416780222a2a0a2c1451d1a059c0af816b191e3a244de4e8d9c9627040a2815f052e39d60b58c8c82cf057c0a281671cea32f41618e7f1c1632c273ac15f02ce27047418cb0937b0b0c14783af1c86) (q (ReplayFast.packedGroup 6 0x11dc26e48ef889a08d42a38589025604b42ee88eb08ae08fc25184d9094e235a476c0b10376257c08848eb825604b42a4815982b22162408c12502462042470c013002e0a8a469c9fb03122742464c02d011d230e0ea84ff0a89230627284830ac122fe24184e10aee157a45cc2f909b522de098812f005122be1ab830e915704ac09780cd12fd09fe06c85c31c2d086e10d821d04fe3872452c1f70ae1228e18e80ac8f6f0fbc20c87b690ef0bd425f438b838e0e8406d8e1500e90e1e1c5843f070d21d61258249083e0b74227838090db0154106811090d33a3426e47db860200aa3c0c357061517be1f985888b9b156c2b084e10b1516a60e681a88b4f228c2b845a587820c322c7cd2d04ee348a170c37f019d0ade17b82e085670adc22482b28ad3147429183a50a89145e1e0828e89eb106c20f831a89770b1c14744a59d4a145c23344a1884612da247c35704cd1166210811888ab085420e811a86b70d6c28b8dba88a314641ad444b874a150a221c3a306220e121e5c09706f2139c18b40c98842032410b811a877b136414ac589090a37642c5427f8b9a0362122c3ad0a89090e1f883f706310906261849c806700cc73c423d80660f2a11bc0331bb908be019845883d300cc12241e783ce089c0f4415981da20ba019c159006609fc45540338b4a08dc117860b006605643ed8249001608f4121893100620a540b18240848716942258443046e08bc1de423d8bde08f2120c295028a255211ec1590066115422182e11be608bc2d2844b046e163a019c0330fb608f42f7898b048200c40b6895a8067090c22885a70b4a0a5401985a909162472228c295091a00ca189c41704223782184c2110b2d00ce13f84f5015e090c1848455089600cc25082af097605642d38451088609b41358dd3094a0c4c1c284e50a3a123c0ac44a588aa110c25244bb8006001c11e44a59bfa17bc17044a1848612ec14a4309852a00cc2d485a708aa112c15a84a484b7105c10885fc848702bc121823d012a096a11ec1590492169c2d2823d045e15a4005846303521ce428e887684b7096c250827f13621e0413f8309144d1e0613f81591b1a290c287827f0f011f6e04a84a1846e112c2d28443045e163a121c2430fb60906019845508960ad414a85a5088635f42ad83cf09420904434825c894316a42d284a1118121a619c82408fb709fc4ab424384fe00c412185ef12fa09fc2f7816913d51e060bf89fe877b13a42c7424380620a540ac82430fb61e041de47db8486110c2d2844b046e08bc182858e8487115422182e104fe090a3c0c15908aa00c422182e104d208bc2d385a5046e1e04270850313ce112c22187b786220f3a3c0c03102b21e04163897912d51e0622a844305c20a5448c848d05150ef60a283bc8c17117c2318da08b37117c2ac458f879e279a2b4c29502b209242d485a7047a08bc00584630352147443b84890e69096e14a88e10912096a184ce4902b10a56019827f0fb628e213fc5a70b5211e413f42898ad20a2213fc309052a09fc2a38e2111710a562a3844b08860f4c14a828c8ad30aec48b8268852b151c7108e3311ba122c14a854a896b12342a5430982b2379c15d8269068e12d42b4858f0522097418e83390612287a2c7c4b5051915a625a80331452151c22a844b088608dc11782af140a0a5c0f283d3117d12d61e389a282b316a40ac8e051af612d415d85691bce28ba2b4cd8502b238144f04565833205ea1bbc37706350a761e3828c8483090411e8237045e159414e8949052e15960198a090532253a294c29905151486319861a897716a42d384a58b4a243424489088943122c24488c288eb0cec18b43bd947a363451142bd858a098a14dc2bb04c5056623a8e030c160ef401984550896110c16d8159056a0a6c2c7829d12950a6e14d82c30976129214dc16312a1056622a844305b6148423a83bd04fe16a42d385a50942096414887b70f02249c14582bd058214a40ac848911f50566234892704b20a4414582bd058214a42d28241047a149c2368a3d05360564436429b8b4e15946fa84e5053514a62d485a70b4a166c47088f911ee15942b485270a5238ac2c847b7806616a44778a17120623b2250c4a105221edc50b8a1302da25a23dbc2910976098c1628a1312ed12ee2d485a50975163e01985a911de285c4818900894312840af89c28943361c25044bb89760b0c24689148a43163c23a8e030a4228623c0c4bb058623b2290c28b05861eda23ac3bd04fe11542258033055e21d42d485a511490ef613f88af08aa1484019858f146609fc2d385a508860d1c1de824b116e146c51a85270ece23f447d8467052a28e423a84850f0204fc16d8868916f00cc2d38237045e139c2748a3503c2149c45b43bd8066282451985a70b4a11442258a21125a0d1419289f711e60ef447a4521806609fc2d389f7115e0d1c464892d13521482464c44b08860ce404a8314915f00cc1328a148b1f163c4578e1b1ba60c740198a21139a24b418548af8b1e00cc488458f84fe00cc2d485a508aa112c2c78e1b055e21d4452c48b091a23e243ac5a90b4a23a22c7c5a70b4a09fc43a8503063a163c28d8347139a0994508458f84fe21d42d385a50a060c742d484550886163c16d88af0976229447648af944638dc18548a582be) (ReplayFast.packedGroup 6 0x214c0868107090e114c11d8121025a042c17a88d90a8a11a46f7862b116a17741cf84170c3915ae17a8dae89ef125c47543bd821a041c45f84eb090e04ac096812f0bba23dc095812d101e084420581310f8a23bc229823b025e056447583df0ada18f4322864b0c5616542cb850b0946150c2348def105611dc1de881e892704bc09688f6876f0edc229823b0a8604c43e8812f0ffe041c261847710ce0ef6017801d127624e42c68932876f115c11f84df0a6225bc26d4385890220c2198c10d025604b444f884f01da2082086c107021a120c19884e50abe158c45f8235047626ac4c98999031a062445184f686630cc408684e9020e04b41db89410906157c1c28319063a158c45f89ab025e02940c084f6870b04c4096800100910cc611d89ad046a08fc116899d070a0ef44bf835909260cc4731899a8663041c08688bf1356114c226824d0661124e1168235047608fc4ce8385077a25fc4d6835908a6041c08688bf076e25044d5844d0556266c198c3450662232a1dec12d076e25040838131015e0ef402582ab1326005c4cd43bd800222aa1c2c453088a0e14229812d020e043445f83b7128211340978ead068a381a198c23b046a08fc116831d064a0cc44ce43b782ba264a086c10d076e124c0838453047626ac1de89ad0a82159c4d0852711b1159e24085b8877b124c28589ab046a11342c383b7135e041c24084a31242114c11d84b1098615140958121025e214c3ff88db11ba236410884170ace36cc0e38dc6876f08d422683b70b0e0ef44cc89ab047604c411a8993031a06243e543bd892626bc25183bd1356041c240892108a608ec2b585450b73130c258456b82560484097885b1006239c472840b00aa08340878567038e257a1dec12b1356114c11d84090a9221641078055021e176c32a8db30a1615041de455b89ce0dd418d4493934e05ac4ca43bd825a269c4908107090e048409788db105e200447183e10a4e0e844d0856b0986237a086c3bd025626bc0838487025e13ac1db849309be26644d688530ffe23742ad8211082e163446b82f5097a189c2e9810d016205fa2adc12d1052041c243855b03e600e424b88db07da15d471180f689270edc08383bd0e921d2c2dc84670926156a30dc49108cd16e6083874911ba235c3a584670902129c4d3456b85ea37b21dbc9af047608d411f822d076d156e098812d00a2250401e803910490ef61de89af047604c411a844d047e08b42ad8587076f0f0447f899c820f041c1db89a48ab71f4c2a487d4877b04c43e843b782be264a13fc93d0c35041e08388c3026204ac090812d046a115c226823f11de09fc364880f0f921b1c48883b711e6071c2ad842905ea215426c83bd094617740ac820f03ee3a222adc911020e23bc1db88f3074204ac096827f101e0f84090855b0876071c09887c90036172406e455b877e041a1dbc911025609fc083812d0ab615ac1db85a7881217722b5c12b04fe041c477839f10a1156e09581310f9214861798850876f041c095812d04fe203c1f081310f9223bc09085af0876191c2e483b710aa23c44238851038a23e21dbc107025604b413f880f07c223bc4618235089a0edc275858b02b2122431143b7825604c43e4812d101e08d422688a510b2162c27e884b038223ea13fc107025a08d4226812f0ab6162c13f88f711e509fe22682350ab6162c2758131025a041c07687c504fe20ac17a812b0bba167420588ef038e0e841db846b10450ede090852f076e14822adc10701da23bc461855b026204b43e288b712760c2600f882284ff04ac09685dd0b3a0c24098810701da1f1435686ab081623bc4618457047e04bc26c84dd094611a413f859702b2156c3288657146e18cc2b588f311e223d440f456b8242071c1d0852f0ad6286a184c12d0256240a083c12b025a214c481812d105204ac429874b0e92115c11f810711ae136413f88db03ee128c09787ff0b4e23640e38911118604842ee84171d110a5620b830884ff08d42268294820f04bc3ff85a711b20e840e38911025a20a409887d10256214c090890903e603ce08382f50bfa089407985bb0b8e1ef408180d882170e840e381f70b72041e085810704fd16e60fb83ed05ea0e840e385fd020a16e22d3c911025e1ffc096882902621f4409588531186114c11d8121046a113447e890d038a0704433888d11e2235c2ee82f5082e169c2c5854111b6142c45a83ed073e0c4a2d3c12f0ffe04b4414812109d613fc27e88cd11b60f9c1cd85a6922304ac096859d0bb9243648488fd025e1ffc09887d10242089448088b4921304ac429812d120708442ee48fd825a20a411a844d03de07dc44688fd11b524062e3839f11f123f627e858a91f7006c06e48f9803e0372451c12d025e228a47bc4fd09f602b247ac02f003a24ea479c12b025a215c076882c82b304ac096815891df04ac096812f0fbe03b43f448c3889a08d42a38589025604b42ee88eb11de04b4414844d046a151c2c488db07da07dc0958853082e084409787ff02621f442ce8121118622d4179839f0bf9230e0958853082e084409787ff02621f442ce8453047604840e281bb038e0704433889f11b2223447888d705ea23cc2a188c30a1614644668db311a20e3c71548f388d212fc45a862f073e16ba478c457047e)))) (q (q (ReplayFast.packedGroup 6 0x3242320c02f1c26036a311c0950c4518f604a863c8abb0c942ae463d81262f42313c09317e5188e0498bbe8c23108c08d45ff857626122fcc1870bf117d604a8d208b93050c2e4429b84ea0a6a2f8c093176917761ab8e808b93066409e45bd81262f022dcc275151d16ae65281471915169e21e844905b515d621e8447070515ae20d89648acb05dc0264551831a07fc0534521825a04c402444f783f2063225ec1d3014d096e091825a854f0a9c043804c855b0ab407e804e892707f46dc4453842607a2228c229023d110e14b8d868877220c42480b30fdd10d620e8118885f0fa42d7442d96aa0b0c5a743df87be213405887f687bf02dc05a87e687af162c6dc855887670e8c1d943d586aa0c2a1dec1891d290ee604b8367065f0cbc18b43b3874e02a21cdc1890ac9096e2ce825a86ff16744e340578736015a082c12702090c4e091831286ef07dc320435b890a370206ac4fd01a900be1d0802e86130bd425e42e387da22920abc3431ba505560ab823902a909fe24284ae848b025c1bb423f8832110a11dc4e50a4508961f68622843b07642ff421b83b609120d1c3a508a105662008df082570ebc1a3831a821b130c23d410b845608e40d4410985ea01cc6fb84bc820f0f5c21e83d481e70d7413240d5840207542c384470a8901de0fe85510b0d00de06d81a30be216fa017c1c70a59006e079810d006e03b409581310f920f8401788ef038e0e8400d810a80af037419586110b81006e095813100361f2201bc0f3021a04b409887c511de006c095812d021a041c2ee80f3005e23bc0e383a10b4200dc096812111de04c43e2812b101e102c02b882b04220424177821b09ee209202bc2f5021100de0868107006e22fc07983b9076623fc512403781e6043402b80ed11de087408680f300ae03b409681310f8a035441582f5005e23bc0e383a102b2040c06d85c50b5a00dc03b421d825a04c400d87c482b304c409687c505ea16aa06ac0f3021a015c076840b005e23bc1d085a1020e04840ac80d508761724098812d0f8a23bc0e383a10612037206ac0f3021a015c076812d005e23bc0e385a1020e04ac2ee821101aa086a0acc12d07be0f740ac849710490426084843b0b7a01d210dc131025a1f142438121085e0bbc41284971bd6056450d86490ae5042e0f9803913a5015e079812b025a203c1f081310f9200bc08688ef038e0e842d081210bba102402b885081ab08d422685470b0e23aa02bc01f05e609fa017c0f3021a041c2438453047604c40958121025a04bc01780ed07c21f243f4885700ae03542a285ff10a211a42908855073e168c6f7862f0b4e16ba06ac4eb005e043407980ed0256215c249815903ee0f8408384870aea1914315863d0c9604b42ee88eb0812015c09887c908a608ec06a821d0b2a142c2a1846908ee1484260885481ab13ac017810d01e603b40958857092605640fb83e1020e121c2ba8647025604bc3f481310f922404428405781e6043401780ed0256211c08680f3005e04bc09580ed0fd204c43e4801d0a42015c01c807680af04ac09887c9025e1fa400e81c50b6e170c1128850805f03cc0868107026204b447983bd0436042c47787c5005e015c179882280af04c409687c5103e007411f8074805f04c409687c5103e00740e2812b101e08ec229854508d2121c029810300ae209c017882b1bde18bc2e380d4805f11140988457025e130c01782e312560cc61bf826c847f04c409687c5103e00740e285b70b86208c112c39f01b9042e08680f311e608ec22983bd0a8a11a40838487021604c409688ef0f8a20ac41182f51bde0e7c00f862f0b76180c03b80150509086e079845304760ef42a0410b81e6114c11d812d105a0ef42ff40f3825a03cc41441098206042470480da820b0e840e38e1881e70434083823b026204ac090812d08ae08fc116812f0e961d2442987ff0fa207cc082810b043623642d083a106b61774108841701e6235c112846909b61204418805511da06ac198435b825e1ffc10d88d90742168408581f302621f440958853021a0484096835b11ae240c079435b8256214c086812d12060d6a1dbc4e51b750d6e10d88d90b42042c08281f302621f440838487024204b450d86490072254c028849711b60fb42ba42258b4237a4297421b821604140f981310fa204bc3ff810d020e121c229823b0242242410d89290a8a11a42b588d70bfe219c017801d126d086e0868909021604140f981310fa204bc3ff812b10a6041c2438121025a17742ce821b11ae03cc50d842d07361924466857509f6236a10dc12b025a043408387490e9622fc1db85dc821704140f981310fa204bc3ff8107090e088c0e381c111b2223408584fd11b600e4320410b825e1ffc0e388d903760cc40e288670e921d2c0838453047608d422685ff06b6235c2c3810b11b5041609787ff0e921d2c0838453046a1134275810511b6161c10d81bb038e0cc41ad88d8843704c43e881f3021a048410d8435085a25ec2e889090449086e09887d1025e1ffc45888b4820b04c43e88039025e1ffc0958853021a0fb42dc88d90742071c2fa8105043516e627581310fa2042c46b859f03e604bc3ff810d08a608ec09089090bfe219c45a81c5120208922c6c5c301b1042e1f6859f02621f4409787ff0256) (q (ReplayFast.packedGroup 6 0x207204cc123024a010400c804300ba204409487c3010200944058085103201fc04c88130242207204cc12502461a9435381290f860184005809b102a026405ec6a50d4e11a423880bc8133184c30085e1024a048c35286a7087210dc2188221029a0a141448099012a0ca4406818913e10486300863300820494091804302521f0c012880b00ba204402981cd087210dc110821f0856006425580c70a1636cc329860f0596098440b844b0a3214b440d40c781720a0c234847110360eb475240b984c2205c062819e810b04940918439086e08842378085029605340b584bf0c5e180c00b8284810b17843148ca7094e207202ec043008210e409281290246006402e80c70f86204401289091016206423780850bc218a465384c102da058c49f40858442052c0a6816902ba24fa02ec0430172017410b80c10846047a02ec0b900860104092812902461f0c35388110d4a0094043808510160174234846f08e2206405ec81b09b60eb425684a480bb04940208123008604a43e180251016204405c82bb003201740b4816b017a382c4b040bd844202f42f08e00817b25d44b6812502460aec21c8629097e20642618e7f127501760928123101610e421b82210296177c2f285e90c060a0c12f82df02460aec10f8129094601740b840b984d606b409081250246010402180b91026205c06280bc889711a4238881b0a32112a05ec123024e063c16280bd12b106b61a382690082049409180c71022204c130812192ce05a44ec40c7808602e610b80c1022d010e0208127024a048c3ee82170172045c093812500821a0c34281230fba031c05c800b02521efc01681730fbe34f4220841d084602343f287e300860a1c3f040b9824a049c020868302521efc09187dd0d0a017c49b8125024e010409487bf02461f743ef821700fe048405c81e903fa115403c81ad0f92079c2728eaa8173049409380411bca1f7a020c0b9042e01043e080c7023610f407f823103511f0605c821700821f040ff8121039207a43f4807f023a10f407f47e9908a1fa23e0c845008224a449e8845024e04a40fd87c1108a240c05c493d908a010405c8217024e04a449e823303f61f0404689418882047249ec845008224a2481c05f024e1a4a422c84501711f263e489c902ba2532422c0c1039a085c0d440418172085c02081cd0cb703040d440418172085c0938129008201e4018865b0cb2002c063811b08463622020c0b9042e049c3f480411206045c06386938d221a4c00547e9824e04a448187c08f93057c0b189428173063c3f487c9004a037c04e8123017204e409a8844817302e44c046c98d8e1b2400547c9824604a448187c89277278c0b489708fd3048c09389030fd124e60fd81de922b011c48a4937818e002a49acdfb0a5d24ce127892292130c04484493182662482496c2171199240e0fd8db886670ccc481443b839a10ea495c1cd1c1d114e0e4845291ef0cec48184e3062e214420c88f7071124a605280a907f603fa21dc3a71c1d0f7e1ef843a924f2d441e38ba49247248c492c3c3078e3522491cc5b0782313a490c91f184e0f0460d491f878e371248ecd19078e30d248dc91b1a1a0f1c617491b87820f0c61c461180ce184403549198602136a48bc40101fd24561ff80fe922706fc2f949118846018c08c45ed8bda195a486c0df019924260bb808c9207138c18c433789c60cdc18b4901890a155a47ec3ef0746106411748fb85f609aa47cc007015123de72c850691eb11fc23c817502a123ce10b81aa91e307440ea847e91df1c2c38982610e3123b60c7892e91d71054516437f881e0dfa189c59d06250dde2cf837691cf074c0c648e5849235fa471c1030db1237e161826291b715dc6e148d9898611e246bc5770935158e2b1849e8bbb08ac0ef42899046005c2f8801710460a242ee8c188173048c09380b8917f05d426c48b589be14c4281482f82fa20bc2a5484986ae065a411c3c310460c323f3c2c31c710a261828288876f15dc24c4289903e1f9c724828910b2312c1db88b51892212462342898512310a3f3c81f1c921f9a40fc017103e394c46b481f917e207c66748d7917e18f600b863c919b072c0d548bf802e22fc4638e490be1232e016802902e6054a461c017193522fe72488b7802e304a45ac009000e120c6ec48b18aee155a455c16b18f522361e7801a903f223400a801700222bcc5468c9102d605a4665881f16c5229600b8c1a911b392444648a39b52308a446c017111a0edc42c8c26911b0a2460f485987822162441c1410279216e30a836090b338a448743b78012001c1db48579bd214aa42ac19d108d0a2600b828890a7024c5f347ff81262f1a144c2890ffe304a428c4df10a116c66d981110b62195a428c5310a0d213e1a0850890930c946d6428982d621243ff829705120f046138c210012001c1ad814518492136298851a8fff212414b87fe90970b5c1354849812a1ab6356863c908f2f1c0cc8c36905f158c0c08508905b024c04a8c009057005457946ad8d5a328a16ac2d5059e08ba411c255051920867118224903f0b5c6c448018ae2388c70f47ff87860a223fbc3cf0ac11f9e0498bb88fab085408d47d3857636245a54627812a189a356c6ad02fd1f2e049809517f51f161ab8dfe8f7b17a40b846ad8332) (ReplayFast.packedGroup 6 0xfbc3d340bd806a00ec33e80bd0032009435081c101b907ce07a83d908660e5c3ca83f70ef607cc112c2250a8e079c3a741f38c8a182447040f983de0f6430f81f30c8e0e741d083990ba21a543ad81d707ee05443aa802501f219aa22ac15303ae02920f9c1c30c3e13bc49a40f581220fd400380ab07de03d40f941378122001c09b83f901550fd61fc83f4826f04dc1fa83ef0879114e11981de887b118c22f82ac826f1b9c04881370e0d0fd6048832b800e02aa121c007037b0fdc055409188c6117c195809107e2155c0de800701220fc40f38463048611543a441bd83ce0cac3a881bd07ea07ce0f386aa837b06f404883f103ce15ac3a441bd83ea06f427583d9100103d6231845f0aad0246048832b01ea1d420dcc15f052e2bba07ac09107ea06041958003009e117c24f8741091a115c355409183ce07e419580f507ea077c11582051b72151c00380a708be127c001804f04ba112421e8163094a1ac43be8729024a07cc11280390b3e19243378a1b012206e401286ee887b07e419580f507ea077c10a822b040a151c0de845f093e000c027825d09d611241ec840308a607cc70e85cb0ba2192c323843d05c61df221ec48b091a1ec43dd86df09b2105c251859688072c7c00b8af687eb118c19580f50553117c1ff83f501fa0aa4156c55703cd0aa622f849f04ba118c2af87490e82100c15484a5078e2cda0dec32b01ea117c0de81ff07fe03f40c6849f045207540ef825d0e82100c29084a5166906f60de80f5000e029c0e9818d03f20ab46e78748855b06f407a8007014e074c0c681f9055a0fc43a442ad81ea001c05381d3031a07e419582ad08071d442468740855b117c195849f0006013c07a82ad000e029c0e9818d03f2089c22387410e8a00fc59a8b1f162e2c1c29083250a822c9c1e581a915ae066439242ad81ea001c05381d3031a07e435542a9897e307a0dec0f5000e029c0e9818d03f20cac231845f075e0c64201855f0aba0aa449186ab08c603d400383af0632117c0e9818d03f20cac2af8447000610f448d8921055a08cc11387450a3203b40de86c90a82046c06180c10a45146628c83250b9f057456f455d800e03d405381d3031a07e435581d3031a07e4195875103a6117c0c681f908c60cac1d7855f01ea001c18c8233044e10f4001855d01da1b2408d80df02a21b9c09a89208abb15742b5c5490ea5157663f815f184d14863a8874f09da1d120dec007000603b4364811b01be030c06081510379146663783c1190d06f63a8874f0e8a1d1c39286e7060e06f40a18634897b057c63e432b81ea001c1008401065612f40c6432b88c603d400383f306320ff412e857907b2100427584fd0656248c00b8920897f05740af8ae286571e9c3c787750d6e07cc1cc803f1c3a173c309832b049e1d8a226cb69002e2e4a1a0c003009d03d600183fb07ee013c1f783f9089210f41ec834100360cd407a816302be2bcc5778afb0aba2b6207ac45f093e000c027818101ea1ac422684a582ba0a6465a40f588be127c001804f030207cc25284bf007e1dd40ae8cc907860f0441080f4897f060422644a58efa115e01f844c88ab057449044538d761234358444d82fa2c5a225c2151bad1116014817301cf054c0e880e6886f2a6c561819b155510ae1d480ac867f00140018db4867b024c486433395822a3c0c48aaa8653139472d42d5862e15ac18d405184960142142c42300c60bec488811d044e08a41158217011e24bc17d808f011a0a1417d82dc850b037c049828501fa0294053834103190a1606f836b044223ec014425784ea095a129c2c50a2d087e3aa875708cd006e00d821e810b006c042423d803623f211ac01b08a508be00d82d48067006c019422d803608f2110c01b045d07a600d81e882630f04146412f848e0d6a096c13b0ccd006e00d812f04a503be04a881e8037115c226801b05620abc1948285044101462748dba803704b40288947025a08d4116899b03be006c1d7828d007e03ba096c017002a2514028c131025a0142194c0030a410a160028520825f0254096812f0672029a129c445046a113411682848443094c241846704a6111422684e9079e0882165c15108f9094e222844d07a6094a142c1df11190a0e272890084a7006c11a822d03c9088611a822d03be006a10fc33d067e08ba0d8c3a91cb106b61d788fe829716142f783330b11031e01c818a817f0e9c1d58316817b05cc04840b996fa0b0c5ba409989b60e1426e408587460fe41174061842e033c08c4043808635841e38c5c80870f0c1e08c668083010c0e6804100bb085c32d4041824a0104091804302521f0c012880b00ba020403f86a510221a9c0298439086e08842158019010a206404c860d017a031c285814b0172204c030800b017e067a0a5c6a50d4e014c0e682830c0a179c0a5816b0596204c030800b017e06c4109880e817b0734234844b017a136c40b88130946048613082ca818f02643288123024a010400c804300ba204409487c3004a202c35286a7087210dc110821f0856031c40980610016026c40a812104a60a12063c0990ca201040928123008604a43e180251016204421c84370442087c2158019035a18dc296881b018e048630285e70241031e14180c704c2146440b41ad8bc604860a5816b1b66))) (q (ReplayFast.packedGroup 6 0x76c0ec802d025a078c29a817f091d04b60f181e10a6a00ec0ec81d5039e076c0da84690a7614dc1108519025a00b4235868f0e0a1c9c1cf80dd0b8a178c099814c88d7157473e8a72825b078c25281d903aa073c0ed812d0e0a00b41ce412d825a078401d853b044214dc0f181d9039e076c11c802d08d517463c384a70f15146600380cb0842033a235c007011e2a542f48a69022a032a096c1e30a6a12940ec81d5039e076c013812d073a1914382412d83b6076401381e1007614ec110853703c6118c003800308be073c1188229025a01a42108115083a09a40ef831b0ac214642ae872b0e4e1cbc23587328abb17a40d08ab0825b14d40e7812d039e14d42ae81db03b2009c0f184a503aa04ec382805914c2294c0c48a568abb04ec39544f18ba21962199c1f10ea1078e29a81db046208a40f180230ab9078e0038003046208a427841e183c2076c0ec802d089e14d4252803b03aa0ccc389826b0e16199c18082ff0e3e11f412c870f08de2ad455d824f11de0a1c38a81e30e35199e0ed81d503b200b419981cf0e0a14d4322c6650e26000c035813b00b229520f0c64503b614d4118822903c1196e264847c83c3196c01185210e7a0c0413f81e08cb7001c00186950d2600840f08659060209fa322c1db039e076429a85f702761914323865b0cce1a5425480210d3e0c0432c46678046148418084a90ec9196e34c80230eb119265ad8d9716fd191e6878149192d19160ed81d90a6a073c2fb813b000611f413583010a4201ac34c865900b202e22fbc4570d1d0cce252839d0a6a04ec0e783330e750e763228a948667129429a84630006117c11c85f70666123c322814302d618d425784c506020bf44348259009a15ac544839d1489191654f8189150917de2ce84a50a6a073c0ed81b508d2191431a84ab0e561a64103813b024e2a5454f81870bed191622f84c9095d18d65488635155d190e22782f908fa14f231bc259068918d60c48ac48c63299c535818914e114d60ec8231045214d2314cbf106aa2fca30fc00703aa06c2309c51317ee2f640c48c108c1b0bec3318605803e1baa301c6ef0dfa198c001845f009a127401e848b149d180629087270e6a11bc0998a8e8bd306740cc8aa08bcf179c53745df8bbe10dc2f3ca67028629a22efc5ab0bbe2f2c2f2c14917c5177e0a085de8bc30c4428445df828e066c66a45ab8b5605040a48ce68ba3008434a45cb8522000c22f8133007a1234026849f15ed16e65528275154d163e0a18a9704ea2a622b5ca8b0b722a22247c48f150d15760ef873c8a6b077c3734521803a008c335451994ea02f453244a5887a14d400381d903aa073c0ed8231045202a427d851908c6117c0ef855909491466003800309e3077c34944a583c21c1c25286e689df13bc5528aa704ea2aaa277c58f04fa0a0468f44a58e4a1cf40998023150e2a4c0cd8a84891f2a540a18aaa88d7098402144578dca008c393445588aa1cbc05886d288ab02cc05a86c488931abc35a82610d6510f60ec81db005910ce5ef8beb06aa2f820c5c13303150fd60ba803b074e075c11084c902a50f6620884170f49070e1c683ab075a1cb439b84f1038614aa112c22507b20b6420d841f08c6001c18d82bb02d635bc71c8c8287b3089420d8423083e118c003845f07ea034406681cd02d206ac109856107b10fd611283f505762f6400b8e0b17fd101e0688403819a0fde1098ea087eb08941fa83f702d205ac5cd82d3175d0fde4638463000e089420f841b06360aec1fb43f588c6001c112841f08360c6c15d83f5118e0fde2478d3887eb089421f803b045e231c699422587ee231c1568403022a0fd41124403855a0fee001806c87ef0ab4001845f02d601b42508d3e87eb0ab4001842100d90f665d980bd16ad0ab622f816902d60ab21dfc3c1115d0cbe2318007065d0eee0718220873b0a6410f439986ce046a1a0c03b04da09ac20f8335859a0882155c2ab04b90ab625b8bae8553118c003831708320c62121c463000e0dbc134841b063508960808463000e107418d8bc71b7a3022084c16902d604220f9c30714060c9a0f7c09f1bb506f600380030e9203b4364413785fa11e207ec0f5026e2a24545827501f904de07a8147191a0a0407ec76708da1d9207ac6fd0dfe11ac375406180c2047201dc0f50075024625587528077024419a803a81eb117c04883f907de118c156403b81220fe41f7803b01fa1d22048c091000e03d404880070156118c15440fd88c6117c2af892081eb100405540bd878e1d2201dc15f08be00ec1ff8401093e00ec1ff83fb04ba03f40ae84028077024400380ab07ea024401d83ef087a1c1a01dc3f50122118c427803b07ea024407a832b07ee0d0405e818902ba2cd207cc02502a103d6048800708be06f424c40bd82ba2c5a01dc0f507ea04dc0ba80bd01f2075c0a881530ed2009423484770cfe1ed4179839d038619fc1ec803b0a5e18c46d8897a8077168433f81ef07b2000c0c484f10f2e0fdc1f7877d00961ea401d8407066a0eec58a40f9812203de00380a4817b04dc0ba8091000e02f42348454817b04dc0ba8091000e11542cf813702ea03d4048847701f21d9c0f982250c86191432385c30c1202f4121877a817b17440f7812508920f6417685af017a03dc31283bf0f2a) (q (ReplayFast.packedGroup 6 0x1d2a27ec46108ba158420d8419096e148c2a1823909b513e6256849100820fcc3a584ef0af215f429e832909a913be12582470492248c13a8042898f091c12484ee895b1cfc02041cf82ea073a248c041001201740d84439848e0924140856b08721a2a223c24704920f8437b443980461ba2154c0ad050101de2ce8de28083010402ec20109f9010603b812d0076118c00381b10a86178c11080a90082108402e8522808304b400381b1007608842f180ab080a02a42a284eb0872374c02087150e421c2c360859d02460564233870e808300ec110812d0a86178c15484050a8a111c20f841b0082119e24b82ae8083118c29182030076117c02084dd0b1217742e6404189d604b41ee8577098e0e7c0d385370082124449887010dea1bac23386ee89231eac3ba878f0ec6119e2ce8158888f389c1bf4439800e02ac101800309b6135424b8565122d10c639087130d8210ae10685b087c304cc14043dd82ea054a1cfc4dd0b0607a21bfc45f096e135206ac2eb0b3a104c06a4281864e15ac1408277197d0c9e5448cb3028e323202bc24f07c6015a0f9ca45149a050c52341e58b3a3a220ecc397073e1fb20eac3ad03b6150a0e7c1d902a5062e2ce820f081e17f20acc2ed07c617da06ac3e3072e18743048624818f32346498275191d02b604c8647153902660a08143157d01de03b809909ca02b41198239018e1514223861b0b15031e04c80770aee0d6c26a40ad813201dc1ad84da813301dc06a809909be086c0568231040610ac2a240ad843603542c383f9080202b204cc0990c36137411985848133035403b84eb0a6613ec04c861f08ce08ac11981770922125426a81590bde128c25681cf03160f840f2888710c6209406387cc83170f8428581e503aa0a1c3e78889104e062c43241d583aa083c2cc864f1b6220a44bd87d083ab1f6441d889310e6062e01e818a839f0f840ea81e5039d0756438883903aa22420e7c7c7111e073c1438843031621fa0eac7d7018f06fc09980c6839f20f443c818b837e062a03bc0770a8614fc22384f908ce124426e84d5046612143e44077847208c40da81db03aa07640e784dd09b6124424b84a308ce13e429e8447071a0e941d4858700ee09742a384e90a9e0c9c1bf888f07ba21c443f887b10de21f4176824f03e50f7609988cf1176237446a88c5060e093c658437f824e200a193c7e10fc60f74193837f0a26234c520437f824e1fac3fc87fb02660c1c4e2432783da16741bf889f1132226c176824f064d0f76207859d0fd2165c32a84310fca217c42e83dd05da16ba218c127086210e43f787f30fea093c3ee47e58fd21fc401187e48fd3082c44047e5881e165c32885c301b602d444047e3911607b444e859d0416234445e87fd08120f7417681270bf91f86459888510c207b409987e50fc2229c3f188048fcb22a440387e3824e0dfa3f0c307199e144c44b47df804603723eec40f0b3a082c2898a0d1bc51f262c3858909f225ba24ac3fd092a162227ec1d509fa06323e1c2110b291f061d288d88f7f110422783828a4f11a429381430a7a055443547b58836107403647a989c2120c45845e189c615542f047a781be032a19ac2d306691dee1b182208eaf040c6e6475588320f4a38dc2c51141023e5fa808f0d6f0bfc24e46b3828a31aa353c89504b91a7e2278dca8d1b06ec05a80d8846b07e411a468588360bdc1104683883e00ca1bac37504d919fe55c8145156d199e194891a8cb3037c030833c8aa315440544645846608e40c646439d46029a318c3a7014d11d627184748a77103c29d44f1881e13c230fc175043a11dc04c412185d604822d8c41700b612ac2d845ed9b6617b40b84613803e06ec1cf80da85eb21dc6fb82f48b5b0024211841f0199088e2db85ad0b86187411180da8c03138c19d8dd48bef0e5c12786208bd3080c48a45e389f615122e2c0c3023515761b482da8a7714342ca453989f6150225fc4bf15b2058c60f43df84620f7a1f0c3e10a7220cc1ed88348a730f741f1883e87c30f9c1f583e11209105620a89f48a6f076c1d680ea8a6b0eb40ed854089e3144c2ca4121881a048217ac2f500e90cb619683cd9982058c578432d82be057459242b585ee088415a82b1065a126c24183cc856b0bdc15a44a589ce0dc418d43df846605421cec17d061a13cc2a541e380220054522412d83b207540e781db000e118c2528535025a078c220843f0836108c20f851906360e742fb84630a460f7c22a8687016e1a721efc3df09e2007434686a30c261a72278c6810cee184c33243df803200ec11c808f045e04ec2198bcb17b62fa40c48718873b078c25281cf025a118c20f852303b6146421181d903aa00b4278846b073a0f7c53444f18d1e1c1422a863083c707540e781e30e0a076c347812d0a6a00ec00381d9005a06c411082fb05f211f430041e3825a14d4252803b03b207540e781db0c3e088417d82f905ee190c016847d04b207840f1871f09e211bc38544f182762a6a0f1c48f0076001c1ce81990152179c1a28379019d078629084f0829b17a4247412d8a6a00ec00381cf03b607840f1812d029a10f42478537044214e41d285e9019e179a29bc1e3025a14d421e848f029a12940ea81cf03b614642f3826b03320e7454c868d11de02c421086c0829b) (ReplayFast.packedGroup 6 0x1bf43b283e10e3d022e231852308be15641098077046a374409682370aae001c0d480cd075a151c045822c8267174425584a90f6503563c186cf043a1e2a045c003009e02bc096850b1cda0cf40a880d505f601b404540d584da0b9c001804f0946117c24f806705be10c4099853d01aa07ac25587830d9e08761c8831283d71c043dd85cb0d0104ce366877f08561dba06ac4a30006019c16f827301aa05ac74840d582d62dea03bc45f1ba204b423185590aae148c109849f000e06a406683ad015e142c001807703d6035411681df04da07ec02781330a8a39b4154821d0006019c16f8273053d0aa6264850484e709cc02a80590d9d0a7e5d58acf05422e4a139c65f0d0210ac3ac421d85f61d64365842b0ed503566e8845f08c615642918213025a06a403b81eb093e001c066821d01aa21340ef82330a0a137417c829281ab04b422f84630ab2155c1d6803b0a8a09cc27b81df0a0a1324110875b0ed21c2c20d81fb0d5e00fc24684f301a909ce01d8636843b117c23185590a46084c03b81eb03be117c24f800303f6013c3b486af007e123459941eb88c6117c10f40779ba2118c291812d08be156410981a90a16151c10e807709d6213423381eb0ad61b320f5c1df09d609b412c845f093e000c11981fb02a6013c29e82730a7e0cf415486be8267001c23a4077843a09b412c845f1ba204b423185590aae148c109849f000e06a406683ad015e142c01d80030a8e151403b8345045a0cf404f80a103be013c11981eb02a20e5c23e82f9086218d40998d4f02be32da099c2771aca0a841cf40779ba2001c2318523025a117c2ac8213035203341d68545043a09642ab849f0a16000c2a38317061211f4229823702a2013c0998025099601dc3bc82f1053d132e65b8013164101de1278077041e1e62184c45305db00ec26c8441079d087612c845f1ba204b423185590aae148c109849f000e06a406683ad0a1600ec00185470af20c2429884cb03d208dc11a850503d6013c10e84c904e60e5c11682ed049e14f41a286d106261e622bcc2591ba204b422f84630ab2155c2918213000e06a406683ad08ce151426582350a0a13241168237075a00ec2b6c3450655153e16882208997132c28244679ba204b422f84630ab2148c109800703520334285884d09d609b412c845f08c615642a388db08ce15ac2a783910f4612346a282791a9515ae3bf877d052a193c31f82e312721ac22a7c53f07c60fa429e809f0f2d119e12c86df0da61b84366848d0722103c50384668613374400384630a4604b422f8559042606a406683ad0a8a13ac136850b0006151c18481e902a608dc11a81eb11b6013c1cb853d04e614fc35286df065a00fc2468275165914fe176812307b20c4c3dd848d08cd09ce1368273065914f61f483eb0d750e5e366877f0dde1c3c09183d9042206fc0f2430988c6148c22f85590426114a14fc7710d9a0e5c3bf407785da093c3c686750da21e4c3cc8391025210443e180770ca60a7c315830889fb001c05344f98b4616843d744ef850213bc0a4814119dd13be2778ab486ef165c14a840f0da5035609283770f2e1da43c4877d01aa1eea277c58f0ad510062008b7689ab107469e44c7842606aa260c05517510e5e1cb8312895b04041a38455016e1a3a248c41702b1119e2cf82ed07d2186431f856c888f01ac08e443991b60a4473587a8880b0d640d0872e88032d244118b7287fb2d040b58b3c87cf0d741f38d5c87e30fc420d83ce87f3300c1628b4287e7177426d43e782d633ea1f2c2f109810f6e19d80a8873f2c940af8af0864f139c18d42ef802e2f2a12dc24b17c2091c5ee8823176d076e01880790c21073e12584e712dd062e328861706c101de2078076826704cc0c583e507ce20da0c5c13310660fb4483413387c60fa41f58840808301740208009036204cc0f381db080a0104123824b07f2073c09983fd00ba11742a3855504b615dc26e84d5096e128411c81770946107c2a1802b0a160c9c0c584470eb9062e015846108ba0f6c1cf821f0dda19b43b6876103da06fc09482ef071e062a1cfc39707e60e7c17682f30ce10f6e1f183db0eed0fce123824907c21c0a1cfc59d0b220c4c32a8661025216ba193c70d0e2e1c4439186c3072e0bb41f1831284b70104123824b08cd076e02082470442100412583f90012017405541338082091c1fe805d049612440e783f9087213f40ed822107e616042bc84dd124605dc38e86fb005604cc19341db8082091c1fe824b09220fe421c81cf00ba076c659870902661ba20edc4fd0922073c0208247098e00ac0bb84dd0aee076c48c839f04960fe425683fd00ba117427c8217096e106c277871d0df61ddc3c886d90f5a07b40df82ed07c60e5c12d44c7808212b426389a90082091c1fe824b09220fe421c84f9156a003c65941db8082091c125849107f2017400481db015113f6020824704961244233c3f90012017410d80a887f313ec1fc834487fb0ff423344398922073c25680410492091c02e84fd0a7a10e42a2853f02ee00ac140443983b610e229fc49109ba1604110857709b6010402e84ad039e14f4125845d096e106c4908777049e1e4229ec4fd02661c5c127871089fb1bdc12786f0887300b421c44f9892213e411084ad008213f412584ef020e))))) (q (q (q (ReplayFast.packedGroup 6 0xa540f28655037e176c373886d02a20094334418b89460244253874313b61d3205bc041000e034406681cd098e027429a81d48143001c020809d016e02840c580d1019a073426381b703ab1d4c286874e836f117c231855906aa001c1d685350a7215dc18b8e3f1a69062e1aa835d08c6001c0cf8bf3035e0c5c07683a9025a11d42a040a1816e02740458041031609b405041af8a1a144439d40ed8f72144c39b40a1833e118c0038bf101da0d64256873b1a56143418b87370142075447b85348317001c066826d19c600ec22f816b02d234c45c284b705b20b441dd40b7813a010400380b70316065606880cd039a131c3a3418b833e1cbc13680ed97e2068467140b78f4a02740458041000e02dc07680e3019903b61c682110b3a048c2318007033e1cbc28787a107520eb418b878d0d3a1d7c6e980b117de2fcc127832104e2397c20a828a816f03b43d2809d01160f640208547016e08445b8816b052a19542ed8111015e06840d740b78082022c04e80ed04be00ec231800708be016c02a87830cee0b7c17d82210836155c2b0831b080e1e9401d819f0e5e143c3d0812d0a8614e42b380b71ba60aba076c0ed04cd04960e884f681db000c15d806c816f1d7c12c877304a22fbc67084051a41027604583d9008200ec0038547024a33ac655818b01a22fdc22a809d016e065434e87a50f86194431980ed04da34cc0db8103171a089411081eb0f060bdc00b82591a4d07ae001845f05760b0c0348d3f03870c0425741b78082049462440ed871a0eac1d6826d1ba61d7c3d08d331a4e09d4296409d824a01046248041011604940c5800701a22fdc39283d90a8e1cec3e186510c661cbc256846302062e3404e86a901da1ccc2aa826d0e7234cc1f68357069e0c4c69c82e7017e08b204ec03b000607ec04e80ff03be1c1411481c305ca03aa0c5c041024a067c655800f067a2ac2092c17f000e118c0928317011601040c780d1031606dc05b8dff0082001c0c780d1108d06de5ec80171ba62ffa0c1c0b70e8d04960bf808b07b2048c0208007031e082406881250f4a02dc5f5898f17b206440ad85f30ba60352092c547024a02c405b81990d3a326c05087190312346c1a1801719ed04961ec87c30caa176c1048beb01ab05a4088408b8082151c36986e1024a067c362820b09e219442e1808b0d0e0e54346408b80821b8404586d1024a03540fb86d30a8e067c362820b09e2195c289859d01421b040db8199030609b468141b7833e1b140db898d17b2061450d41838da6067c362851303320d5c64d81eb03120cec0c141f78da6151c0cf86c5041613c432a85130b3a103c00389fb17ee115434383ab04da34cc1ab834f03d6390c11683af0aaa0b9c146842f0dbd049604586d10dc21b4c207804108c6001c22f8547015e034406681cd0756083c26385590ac214e41d786dd0a1a0e4c29d86510c2e0c341af408b8dc21b4c0208463000e117c18e8317024a022c2b086d7060e07ac201819e83d71b4c00380d10d8a144c69c818b9a16066460441258dc21b4c0208463000e117c2a385590dbe049409684c701a21b14105851309e2193c328863f0b86062c27584f309ee1b020c5c4c70d8a1b7c1c7831d08c6060c28482e30d4a02743468686824b1b7c18e86d308c6001c28186dd09da1434092818307ee03420c1cd431a36067c60881990d89049600380cd0d0e067c22a8c108117001c00185550d9101de0fe81de8083022c6e88077025a118c291803b000e117c02082270af607f40d48561019a106c1d6821b04420be423e80df07bd01066e880770116010423185230076000c22f826d0306019c17d818b0a660494110418b8116000c1368dd100ee01040c1806705f6017423185230076001c2c58db91182106c0d88220808300ec28282f9008214c4261858a824b106c092418385be022a092cdb90ac1022e03b84630a46117c04584930ac1022e6e880770a16001c00185470aaa022c102806d0d920f6422f84b700ba1d4c091859d0f86192c3a1805b09562da45c58707030a060c2f940d5800e000c364408b88c6148c6e8812d035202bc03b85550a16151c3a980d50e8e1cf400380030d920e443e186510e86185c130836080ef374409684630a46142c01d800708be151c2ac8557042606a405780cd075a01dc34281eb12720354092808b0ed21e8c36f8789072209840c587c2824b1a9435a80d508921abc3e183910315035621280d4811707ac01d845f08c6155c6e880070a4604b42ac8213035203341d680770d0a142c2a383ed01160356214840f082603543af408b9ba2117c23185590aae148c1098007025a06a406683ad00ee00ec34283ed03ee04940f5859d015e142c2a3808b04221f0c32786550c7e176c1718573022213ac2a2829303be08cc2438a1d08fa10ac02a8151004a19ca045c6d30d9e022c36541eb8076117c23185571ba2001c291812d0ab2084c0d480cd075a01dc34280af0a161e9437087bb0f161044091859f03be07ec35e83ed0ed6022e1c8826105d6216c2fd407788c6148c22f85590426114c03b84a308be374409684630ab2155c2918213093e001c0d480cd075a00ec11b823501160bb4099841b044209b417d825903d614c42b6421d891612343d841eb84b2054c015821d094e1dfc0f58720843b) (ReplayFast.packedGroup 6 0x16404c822900d6038408f40998072133c02082f9060213140f7857700b2086c231851b057e03b417e8003009a15fc268845f03d208542b0806b035e0ebc6bc821d09762b4a02cc03906020be42208041000e000c0358060807311040208007031604b401c805908fa03e40b9815101020182044c1f10d31016604c804103160b8c01c82fb026604b4136844f08c6150c2a2852300b215ec10b81a9018207a4465808902e6012c12740998082062c171803905f604cc17f812d08c6117c2ac85570932135410f8081027e11f4025c0ad0132325c0a38cd2807301040c5812d089e118c001845f007211a42a185450a46085c0d480c100b207dc175855903de24e4025821d119606540aa82730d110bae020844f031604b401c846908c6150c29182170352030402e85e311f107de020844f031604b401c846908c6150c29182170352030400382f703de01742f180a883df118c001845f0ab2155c03584d480b3117c46b40398082062c096844f08c6001c22f82eb0072016424d805d0aee150429182171cae06a201cc2eb000600e4024805985ee1104020803b08ca118c003800308be01ac08e8061042a07bc2b04039808209b417182eb05ee0bc40fb84410076000c035803900b203fc113811c85e304cc19042eb83160b8c096844f08c6151c17585230a820bc41848313043a0c5c190caf902be2cca18bc21d05ce0c5c19087b30f3e19ec3b287790e6a081c35c859d081e04a41c884f107d638aa190c48b094e1dfa18bc16b160d0c4e01d846308be03fc2bd81fb0ab10c26001804c860f11d41e742f188be0eda175c00305d601ac020821712810bae020818b025a085c0d480c10052117c24e81ab0076118c140884d08fa054411983d6850300a422f849d000601340aa81c503c20a02171c45f09610a065478a4d02ca2af20e2c2fb00560a04344418b88be12c402084630a36062c15f80ed038a0b8c175813285db05ac68842eb88c6146c15f80ed038a0b8c13682f708f2096407684630a3605ac6888cf71a0609d4172c76b094e1d92171c26d1ace06bc15d82f704b211e46aa88a11ae506be001806b035d0afe10b8ea0835f2ebc0b48d1681db06bc07687a0838b0bec09981c503ae03e20e2c2ff04b211e413681c501fa020404382a11a9a358c5d48b2f058a14a20e2c47908c6146c15f418b88c6146c136804108be062c17f82fb08f2096425781c5005a04cc07e82bf8e021bfc37c80f50a1a35ca07ec0ad01fa334a0e2c441000e24b40b98155019e054c04084508317062c014847902a906be0d787a50a1e1cba0c5c02d038a062c150c2a10f5e11bc3b342a188da11c43b2418b805a07140f0847b08c6146c561818b0d3a1a8c28686a083172a6c1368abb08c6146c56182e705421e8433e835d02d2062a150cac305421a04286867685432a6c561843705ce0a84397819f015e05a41c542a184da2aec22082e7008206bc1ae82170716014c08e41c588f6118c28d87010dfe198c37c868901ea1bac286801f1585026654880991539062e0e28075071616dc3d085c30316036a140c2f704e7183430141f18d3a07c434a421d84e600e410e42738cba00f4358421d807e19ba0cac13f005611f4138821d11d206543374271960e2bdc0a08a4e81f305cc07c421f84da020c040807d02a2093a02cc44906590086001830105f201ac17e825908be09b4231856509a205d426981f70fb6093c010821f00b21d62010c02109de0a042c781f3015a2aec55e82a11b0d099e0af8abc849f1be437981f10dd508de0eb802902a9016601e8059041306e456641f78cee19cc33581f184c20cb20f6c4c9089e39520f5c4711a210706168800308be070c03541bf80b6016432f41b1825a06c20dbc301025a1f6c71283dc836311dc1ee41498d8a053409d8c9b029234420d0c00300ce0bec0364195804207ca0c5c39307221d9a0bcc43302f2340c1ab8d0a82f30d641ae8cfa81ab066c0d0862881a3179c06881410bc903462f38bcb028e2f4a050c0a1028e05245ad40b782d205b468740a196ca05045bc409d814202745b840a182d205b4674409d82d62e2a045cbb703362f1a020c041013a028404580b702fa067c397819d03362f2c231800708be06245f4847517c2034473b855681a315dc0a28be4816f022c02080070329022e050809d011601042318007016e067c0d780ed031606c428981790302034406a85550aee13ec18d87330e5a0c1c6cc81451a0d03560cf81af01da06c4289817903020344275821107b2118c22f85470aae142439c826d075207c40db84eb000e11d406a41b78baa176c31f865505c615bc2b885970d52121c24483e9094624e439a87290456287206ac31d075e144c108819f0a8e035431f830d036e0d441a68c0081ab067c17186a9013e12b406a8432836f144c108859d0246151c32785c10b2e06dc30c83ed0d52027c34781c10c5906de251803b05ce088420d872b07ce0afc08841798a2605e20d8c19f035e03b40968463000e1cec0cd819d036e1c8427b84ff062e06c20dbcbcb000e06245f48475036309b4219418b8ea6027402080b7033e144c39240d1825a001c0d88540816f027404583d90082118c003845f0a8e02bc06880cd039a131c0d58559040a08ac05b857703aa062c02e870683171d4c09181ed0316)) (q (ReplayFast.packedGroup 6 0x964010803b08c6001c05685570f6e0cac07f80a9009a0e9c1108301010e0b2c01c41f3800e07f40fc81fb03e602aa0c5c18b056201f2175c055043a2b3a158c2b1059f066c0ce8be685631b1402d872a854305b402586f300b61afa142c22105030e8c318421584d60854140828504ee05ac5b9428582d62dd2140c76509521d6210ac16b14a907de114855081eb0a8407a41ef82d62d6a0f0c00302da019c0ecc16b16fd06fe00b8ce0836f308465b8823199506be6408d53104635b20cac06905b2153a08dc2950b261b7428786c481432de40b58ba880ef000c034804b02da028403b8a530286295207ec46308be24e42ac406b80d6008206bc0d700c903de1b4822081af00ac23d800300ce05b406b86fd09521bca070c0330561035e1508076815b0084231845f0832155a02ac1bf0d9e015433940a384420214041c3a70aa101fe36380550cd101f65d68d9716d101de0508a5c80cb11f40158065054202b4669406588fa000c03386bf0cc603d4260405d8042017403280770076001c22c87b70186190a032c07d00ba01dc26a806501c20084210803b08c6001c22f807f04420bfc180808704b211643db80c30ab207bc01c407f8042017403b8421007611641b383ce80fb0a14032407780ba0084210846308be047410a856080e300ec07f406b874e0e8c47c405d804201741d383a50746001c035802d00e211e4222407180ca01ac03f802100ba0e9c016806308be12dc22783a3000e136c26c814f08721542035c06500c6117c25b802100ba10842278033074e0e941d180e1000e00e40bb84db057e02a201cc4630a3a117c25b826b08f204cc01c405d80ca018c0708021084200ec231800708be088417f8301010601f4040807703820964099806b025a0b2c189807103d2085408985590a6e01740524071804200ec231845f0af615642ab81f90bc20f3a035c46308f2147401cc15501fa1c0437286ff01ea143c01c406581c20084210803b08c6028c06183a70442019403580770a3a0e22035c0210146030c0ca40658042108401d80a3074e088417380c308c6001c001845f025a14dc00c81b70056035c02e845902361f54029806b00ee089c115856105ee0e240a987b708d214c4055858b122e121c01a8065035e19ea032c07100ca16d43b287930ef2181c31240d780421084231845f0faa1562051c46308be03dc0fb80a301ae01740f040d7805207dc15f8155023e03dc0ff80e108c6000c6e980d7045208ac0c6851d08720c4c0268e9305d61b9407a843681af374c01481f7057e055407b81ff01c20084210803b08c6000c22f844b01fe046c08e85590ac200d4057805303b208841c6839901ae0bb410f837f07e2013206bc11f0d121bac33180d705e6385403841d99ba600a40aa811f059e0bc417686eb03b20a02178c00305fa0132176c02902aa047c175c2a101110b3e0aa848f15561bac07a8e8d0b710afe47888f48503055434486e50dfe03d40e382731535093e5648acb03362b4a10fc003092e01320e2c02908f20c0c0aa81c505420a020fbc021000e02a40fb846308be087a0fbc21500b107ce010846308be1edc2ab40f78006012407b41e18896156207bc0210076118c003845f01ee112c32181e10f6e157a0f0c021084200ec00380f703ee190c1d1822100520afc070805d040226e423f818d090e08a408e82cf049e078415081f302ba2a3a167c00305f201aa0fbc0f7000e07dc07b844b08c6166a165c12d074a0b2c2a242bf8076001c0e8804102a2191427f8642855b2a140ae8a4684e706640cd864084e31cdc2388726849f00a423c81550dca1bac344866301ea1bf400f8def15362aac31781990b8e184a10fc7b70ac107de28080a6832b116401040e18192008204cc00305fe01241594077859e09aa02cc00703be07ec0fc80a4808305440aa817508f1008602080e100b2008401d8221013201dc23180070a46374406083a9032901de00388f300ed0266020846300b2117c3ea8561004200ec04c822083e31cac255873a83df017405441af80ca19a20cac5330aa101de07180ce80b30104231845f083a01642ab821500ed062e1568d16823f078433186050d11038602082311d3e0164010803b04420cbc01d804104623a7c02c846308be1fda04cc32f079d022655a8017151d0166231845f083a158201cc2ed1ae5008601d8007000600e417c82fd060201640708021046204b404c858b009a0c4c10e8dbf005209b423f824f03c207ca010c03906020384014802100b20bf412c845f00060be41368151023e01340448313049e148410e8271096e2924525844314a1047e070805908be01042318007023e156410a84f71272029208fc03b000e162c4dc80ed84060292070c03900b20c0417c8441008200ec00180e101da162c113844681db00e418082f903de0102070c45f088200ec231800701c20c1c2ab40e181c200e4010805906020bf402080030af603b402683128043133401040ed85fa0c0410e8003009a117c17c846303d2085c29184b700d6135c08f847701da06bc586816f15a5047e003847f00ba13ec05540e180b200e418082fd05f209b401d8463000608c409681cd03ae146c076847f009a093c04c858b0626087457e8b0d02862cc204cc2310452182a02cc03900060be418084410082) (q (ReplayFast.packedGroup 6 0x195414a87b90e761a8c05883a101b1035e01c802108be023a032c02100ca0e9c01c803b08be035c047822081af00e422f80ad8962028e17c84b6810b00e401d846308be15642c584c5095e0bdc24e406b88c61472032c06500720174010800708be032c035855107460214047c41f096d021601c80210076118c1a082210712196c2b44083815a07f4027407b840603f2035c12d03b9019601c80210076118c003845f00ca08a41098559096212dc02782f901450196010800700d610ec03280a880d700b46e485a880cb00841d181a3007200ec003845f125602940358345062201ec0cf8373044201f42598021034624ac03e803900ca11fc02e803b00061314180811f032a19fc02a8a5d14a629545308a5b14c609d4293407d85f60bdc17c81c480f700e414183290406077a035c021007200ec22f825901fa080c2c58497054a1a0c257406586820da41b5819e8073001c01c8059010608a40e6806500f6020c11c8039039a072c11880590076162c035805d0042000c22f807d00da00b4047407d800e107c04280a880d7020c118803b0b1601ec01c81cd0396008402c81a300ba009c03e849708f6035c20f806b0441035e001806700aa04cc03b809d16d22eb40c486e280fb020c11c8039039601ec01081a308be127423f84da80f7020c01c81cd039608c402c80210346017401d845f005a11fc0d0807b0b1606cc06b849d05f2047c02a807714a601f437140d7892e0bdc06b407b810608a401c81cd00f5020e010803900b2068c02e803b000e020c1158233021606ac1be80c506da0884076858b00c903b622f84d10366127409b802905ee055406b40838072008401d8463000e117c04181e90426013c2ac85610b16028c0c580ed04d60bdc17c849c8317113c02c80210076001c00183110aa202ac07f82a7125503b622787bf034e0e02050c4170221020e01c80590042001c11381a9018a03b401c8227004206a4062807b80b2001c032c0fd01490166231845f0c8a072411a80e1031900e6010803b000e000c01c841f03b2019402682fb04420e8c1d380590152154432281d111910166032803b004200e420f800303b2013417d8221074e38ec03d83a508c6117c04180a1057e22e402c849d133d028601c800303b2019402680070042107c01d82fb0315020e032803b004200e420f800303b2013417d8221074e001c1d181f680cb019401d80210072076420f805d010606dc110408388be0bec17c81a1043a1274190807182da05ac564406583b200ec22f806500e207c40208151036208ac11980fd093a162a038c02100ca00ec01c800703b201c417d8029035e096402e82fb0006019c22f82f9093a020c19080a102ba02de0b48c9681430c840ae808c81070bec0018067013a117c17c849d02da078404681890cca1c3c01e820880e3107c11083a3074e00a40b980b701cd01960108039083e00ec0f88065074a151411082f908f90196003803b004200e40f8808303b20174001845f08fe07e403380710406127c4ed80f500ca05b405041f9807608cc07f41f3883e15741104083883e0bec11083a3010507c601d823101fd07660108039083e00ec00382f704420e8c1d381f11d4607c401c804700ba000c03381d883e3001c0108039083e00ec17b828483b3008420f82b6836f0e8c1d384fc83670c0435b41af83fe239a0a7c16b172501f604e818900f902360f78b6880fb07645d640398006017403680210076001c01c804f011a01f402a830117ea05dc11084db07460e941d3847f016f053c2a8407d80060174036809d00060174036807d02d61922046c08d00060174036813300fa2e2a046c03900ba008402a808d016e04b41d28545043211f40b981e8816f023401d805d00aa001c22f8479016e05cc0aa8153004a07440d7858b093a17a405241af80ba008401c8055011a02dc0b9847902a607440038155004a118c22f855f035e021c49441af800e08f405440b788f203d405b408d8072118c22f808d01c308042ac408d804200e4231845f0ab215843db82030655013e010846308be10642b0403980ba008401c808d01c204cc001806d035e013c4848055043a2b2c5688d97158d06be01d8007000607ec0ef80ff0452013427b830103170ecc11040e1811a00e4001805d00da008421f80ad03fa077c11480e10a8209641b8816b02da1002070c133000611041f981f100da00ec231851d01c203fc0268bf50316037c28c418b800601b4135809d035e062c012847e831705b4001806d0172062a0d7c19b0449062e001806d0d9e1a6405883fc81c3000c036804f1212015410e824e811b00e401d808d015a04cc0fe84970b15023601c80210076001c046822107460e9c070818b03ee077a0c5c00703f206ca046c2fd026500e601c82910006017403680210076027403e805505fe0234056822101c20e8c1d3804709f90236001806d04d6027403e8055036e00ec0fe858b03be08a411584f7031606bc756808c836f397c66141af8312005c6a9418b8e26016c36040398006017403680210076117c0f980390aaa162c24e818b009e2424175418b88be00ec2c5849d00060964036809d000e03fc0268301035e0e8c1a2808506e612940c541af88c6001c18c81af1b2e06da158c823184100e6001845f03e6077c11484f70456) (ReplayFast.packedGroup 6 0x2922050c01702c102660a38472811739c43c0405f827205f2016c0df1d1e00b40b9805f02a608a408e408980420d6a043c4210b8900960eb802501d502161248dde8107128408c407788b20464211826880e30f0c1e38d3a80d7003c536406980d2053c5b9406982d205b4679405d80420924270896e80b3108c0304057841e17b202ac127044500de0dd8036809b0134045404f89020902026c0af10a9012610880a0808f137c4264041875214e201ec01703c500e629884df0a060804428402b9882066461840238a4614742ba87bf08420e941104021807a00e4231802100560e941d185030af601741d380490a0e10fc21c844f00660e34275803b000e151c01181d100820a0400c8029119605cc234847913b607a42518205008e013c02682130e8201543b587b900ae1e6202ac73d00aa1b743688057838e015a02ac59d082e0a540ac86510f2a18cc0e3852e809f012434386950d36202435184910d2d011e02382b8809b013406e85bf0b8e192c31c811b0a5e1ee2026c1bb038e1cda011c05d004200ac1d38049074a0e3401c84eb08fe00b4027836906d6067c02684f901ea015401186bf0dfe1a24372820d038e14bc058863b17a6012e0ad8a1a804700e4015843900d200841d383a500ba012c02c802305c901a61338a8e80b3067c343806b0d1d0156171804d805600841b4836b033e0e9423f83a7087e00ec01680390872113c019800309ba05dc157811f009a0ab4044846b04e21b92027c02100560e9423f803d007210e4227805d0006013c17184dd02ee019c34f404f8056113c21f82db007b00e4231802100560e941d1850708720e9c02e845f007a013c029805508fe00b45fa84b305410156010805d005600e421c83a508c60e8c283803d089e117c0e8817302a6015423c404f80420174015803908720e9423183a30a0e00f422783a708be013c23c847f00ab12dc45f404f809e00b40e888ca809f000c036815517ea03d45d3815f16c900f61d383a5000601a401482bf02aa047c02a8a5f02be294a015c45f014e12dc001805d014e01b402c8039004200ec046802b0442106402780830f5200f40388133010901c6010803908321ea400184d90aca01c201ec0390f52000c02e806d013204cc2ee8a1c8057000c02e80a700da0164046803d007210e404382fd05fe11f4135802b00ee02943794087800601c402680870602096410a844c814f016401c805d004200ec001841f044210e40d082fb05ee013403882f90a09016602e80210076117c02c808f044201ec22f84b30602015202cc16900e605b401c8439014d00f601c805d0042000c02c803d0882107c20c806d0f5222fc099809900e605a4053c15f1a250266046808582be2eaa039c16d016d00f602e803b0442068401c843900b2000c01e82fb05ee0134038816d064205740b18cd680e30234039815d00e101ce5d58165064100f601e805d007608840d08039087201641358073014e122c055805500b60bfc366407380ba00e402c803b044210e401e807300aa05b417f876f091605a4689407380ba00e402c803b044210e401e81a100e60bfc3b7848b16f605ac5d5407380b2017401d82210342023401c8439007a055c25c82e7060619cc04c82b3006a01cc2dd862f010a08dc0a980fb0456077c3a140858eb211a40af83e4807b017401d8221034200e421c8059000602b401e82f9060209641358055009a0234052876f0ce6021414f403d8342000c36d877901960bec12c804d0cf6021401e832081971e1c02d808d04d60292056c1a1056e0bf417f878704d60154055c0a50119029e05382c5058e3592053cb67014b02940af8b96814b057c1618baa810b00f40dc8acd02de2c1a02cc0210076117c02c841f044201ee17c84b080b3117c25b40498246049c3434039809201ec01c802108be0164047808480f7089c03d40598072117c2588059004200e401d80a50b161f040aa83a3000e05d407340a580420e9c1d1805908c6001c22f8559024a02a2042c03b08be02b4110406585a2070c0ca404980b201940928007014a000c02c81d701f2012401d8039000e00841408085014e02ac20c855506220fd41a2827f056a0962055c0390076118c22f855703fa36e42c585670ad1029e01d8039004201640eb808508c6117c053855703fa077c2c5822b0ace054a053c23f047a037c0f68154810b001c05380ab03a613da032c021000e0a040278059007200ec1108085046608c4154815280b3118c22f806500b2063427b80e080d703440a680b10b561a8434a819d033207aa02cc06503a600b4003805d00b2032c01c812d00d606d4251854701ae109c06c86bf0dba1b8436286870a1e082c2c986510b861f7c36540d983a6105c380873b0d4602c447885de81af019406b803b0042074c0168007007208a4322845f01b2014c25884b717ea0be4478822109ba0e8c0db80fd043e3a8a06cc5470072128c0328059036a04b40e980d901da035c01d802d000e017406582310452118c22f81df010a267c110810d071a042c380873b0d4602c4068410b84220a5408886510b861a44058845701b90366032803b03a600b402e8059007204b403581b50946151c35f86dd0dc21b14343850f0416049c1d081e51b6607d432886df0b8626e406c810d029103b62eb85db0b86)))) (q (q (ReplayFast.packedGroup 6 0x89c1178067008605ac03c835701fe2ca4355803f051501ee0cf8463042e146c09681a880b704b404e404b804200dc026803b08c6001c07b831b01ea0f4a01bc04d00a600840f38007000600dc06487530d92016c1c683a7074a1a4c3a781c70096067c05780490b1a175a025c037009a000c064806d034200ec0f94037809a00840f3803b006e1a441d3804b00b6108403e822080b700ec001806d0342107c110404b8042079c01b86910e4a01340388003033204ec02d86e70186075c07c8066806f00840f38725040e01c401d80d3024e06ec03d85190ea6167401b822100fa0f4c0cd8749081201fc1bc892102d636cc025865680ff00840b58d77078e320a01bc0af00e200840f3803b071a0dac1b6836707460e941e88dd30e9e1cf43a4850f006e023403f8c591ab20f146a3408d98ca35a41e28d5e80ff06ec13b827504e500de01b8cf704ee340a03dc02103ce1c94038803b000e000c03d80b103320674364842101ee01f411083a306ca374c4618cf680fb00840f3875300760f4c3a4891d0122129c3a182f90e9901ee038805b02fa2f2c069807103122fa407b800703020f6a02dc34702d600846078bd71786005c5fe890b1cda301a02cc0070006027c349404d80f6016c01d8007009a01fc07b807d011a0164066408d883e034416e407f80b6008401d8463000e023416a877b05b901f6026805b00f601c401081e700fa066400380030d261c940cf807f083e108c04fc74701661b2203fc03b05ba0384136407d80b603f401081e70e9205a459c83c71689013603e805b05ee096417c82fb01fa01c401081e708c6001c22f84b105be027c122855b033e01fc0268724813f03dc02d80fd02d6043203fc05b01fa00840f3874d0e9203543a0407d80f6016c17d802905f2113c220800708be046408e84b1045208ac10b82df02a20b8423e854300f901ee02d845f00fe108c08c80c304da02d403d82de80ff027c02d802103ce001c00180fd0d921d24091840b041a01fc5ac810f169225741e083b50ba605ac4938b55011a02f405a8b4f05ce0bec17c873d0bf619a43a6827b04f20bd203fc02103ce016c03f816905f603dc04680b4817b0b4c16680b4813f016c01081e708c6001c05e80fd016a1d2417b873d04b21d0405f81bd0d56027c18c89330e890356334802100fe01a414c8297078e04245c040bf80b602f405a82f908be046425880c304da0b7a05ec05b011a03dc01081e708361d240b483c3124d02d601d822105ba0e9c1364077883601da046c463000e13d203bc0210076118c00383d1017e088202dc0b50042042c08380070006079c03b86c90e8601c422f84b70122016c0468d97002e2eb419b8b92816b00840f38007000601dc08d86c8808300840f3874900e2118c00385971b661524285819b0a1e1d4448d874f00820c6203bc02103ce1d0c05a807108c6047c07d80f7017a01dc22c81170e8e085c3928023033203541fc40bd8042079c08f8749016a03ec3a9874308c6030c06082690e8e148c39280430a26049405e83c31ae104961628b5681f7118c00380fb01860c6a05ac02103ce001c001845f016a12dc3a186c90122047c3a4891d021b00840f381690219047e010803b083a0f4a05ac0b5000e0404066810b023700840f3874308be12dc048805b021b2d5405e8bb0816b00840f380070006117c05a80fb0d261d0c364810d0e92042c3a380b3096e016c1fe410d8042079c3a18007000603ec36483af0236047c39280b1017a043208fc02103ce1d0c003800301f61b2402d845f033e156c25b80bd0859046e3a1805b0042117c5c0816b096e2ec2086c071000e013459c82c50ab62ef2085c02100761d5207dc463000e10d422c831a816b117c07d8459022e085c25b80f70042079c00380030d261d1c39280b502d20ff207dc021020e079c00380030e921b2407d83c707862e940818c0a81f700840f381070e9203dc07d83c102d22d4207dc16916b103de010810703ce246c3a440f580061ed204ec3a90a660eb42a8407181ea00840f38463000e01c407d80fd01ee0b5404e80bd18790276231800706320e8c01d822f066a027207ec0210076106c1e940fb80e2118c003802101ee17fc16a40f781ea03f46d58071804201c407b810701f503de07b807101f7005c07d40f7804200ec1e982430042079c3a1807101ee005c65040f788be0b0c00b84b7195101c603880f50042079c01d8c3b0e8602f408383d30832090c3a38d1f04c21cf2038c0711cda03dc0108107001e03ea07bc0f50042079c53c80f7017903f61e083c7187d01c6010807101ef39b4083407181ee10fc07a803b000639b44e080fb002601c461f8c3d15b60f043c282c3058a31145a58079032a045421080fd177101c601081e700e103f61ab879a81f703d401081e7017a305207bce6d007600841e980f680e301c43a440f781ea00840f380f7187e0f043a440f781ea00840f380bc81eb00840f38cad1896005c6948e6d00e2041c3a4408181be0202030c061019903b61d7882e81d7008474d40e784420e941d483148103020401440e186f603da06ec02100a1036627483c91369035e152825881a30dac11040cb89d208841168373063502b616482628157005c6ca40a7802e20aa04ccaad013102960528013001a2a22052caef001e) (q (ReplayFast.packedGroup 6 0x63c0cc890f17760d1c4978e7a808f011c62d4059988a0e6c5e14047921e0d1c0234055806e009400b8c27026209542d24037806600dc6278c1700b2139c125806d00a900de01b8017183e0a5c0088a77051605a415d8b471b1212fa01bc033002e00da02bc16b18d900de60d807f00b500960198037011a015c629815f0049015e012805718a230ec009816915ba2d342e48bbb001e38f453d408d806600dc00b80248007000c6db407f8006073a03ec003137d01ee001812e80ef000c472407580060e12038c0031afd01b6001896e80cb000c4184051800637f2005c0030015009660b8025183e0a5c0288c190516361c15d829318410146001824906b6016a012c05100da30741868065004a3062032c00309061394737405180a2019460c406d864a10e4611406580ca307c73f801105760b1400a8a77168e362456c40658ace016e0b58c2080a3000c27282491b763a0c60f403780b600cc001805100ca057c01b4065982e000c0288c1f052e092c7268c2106ea361c60c405b914a313a022c15f18d500fe001824b1b820cec47f8553116900de00b8c52806700cc61b803f1382374c616831d00ca0f546174033807e00dc0198c891cda01346384033806e00fc022805b02ae013462583bd190d00b6019802c809b01346e9402d8f4e24bc210802c80b700fc02d804480cb39b401f405b82ae39b402d40638006091c4b7405b98de0ef461f4037800600dc01f805b1b2631c44e08c651ba60d4c18e8b570f02004c3ff8dfd15cd016e01f803700b627040ab8dd3063a018c1de8e5d1879018e1ea8c6280b7364c3598ead0b9d00de01b803e8087000c1238dba806f309401b8c1b1382397460c4037806e309201fc04318b230ac01f8c1680b3057c62940578ace01560b58c54809b0c742d2404982d62a02021c0490085012e0018da2809322dc00b8045869605fc60a401d803a09b2021c017184901066098017185500fe3268c3a806f000c028803680770d1c4974037828a307a00fc003048e037c6d180930686097471680a903fe007a019ce8f1b9205cc0e58152805f107419e401d803a09aa013c0271c820c2c7388c16804f0d1c1ab8bb5004e00bc4978a76805f0d5c0138bb5068e13ac234827d04c6237c15d8c210be2033c609821b0132116c28f4027976a063c609813d1d0e04fc6e48a76804b095c14388a080430a446c3401f87fe011407f401d86c608ba003c00f1505000e01081e70ea6007c285801d0946013401081e70076001c22f820f038212dc16c80fd04421d242048db30ca218cc02d802103ce007402680fd0e9200ec16c822105ae007c2858463000e000c3a7851b074e00cc1b2873d0d26248c0218275005d007e00e804d00e200840f3803b08c6001c22f80250ea612840e084b7041e0884031838d01fa19a43a48129004e1c9406488f30e8e0b540da812d039224843a781d5003e1c1a013c02103ce00943a9801d08be12dc02680fd0e9210240318669025200ec25081c104420e3410784b10b3a128c03880270336064409d8db30dce194432b81b102ea18cc50d874f0a5a14ac234818702a6074438340278042079c0128753003a117c25b804d01fa1d2420481c10942128c029803b000e015c07b850f01ce1d3a012c02103ce1d4c00380030042079c364801d09460134029803b042200940138725033e02bc02485d70bb2170c2f5806d03420b641108171006e1d1c06683ad03a900de01d801d009a0b64110838d0042079c07e8749015e1c940038003018a0e941b386930e9e24840e3888301b5009e00380030042079c3648211082e0074251804d00a601c401d845f033a144c28780490e8e1d3c2ed83a5025a1954032822108320102012c007000600840f386c90422105c00e84a3009a014c038803b1b6619542ed8049015e067c39280b10332060c3488c9b074e065401281350dcd0076026801d07f600840f380270ea600dc3a3803f03aa144c09688f30e4900fe0808027004200740f3874300e202446418d7719b6005c6cb8d551aea3a1407883c51add009e285802103ce013400e8753006e1d1c3a1840d00a602441078db30ca6183c090873c803b00dc231801d0a4600840f380370e8e007439287530a2600dc01081e708c6001c07e82d501ee01fc3a4401f8b4206240c28856803b00fc01081e7006e1d1c0268071000e000c0258063042e01ec33480c10ea61a4c2ce820f003e06ac466812d03921b9c013874f03aa1c1c00e8105030a2a4a00fc02103ce00dc3a38003000e012c03d80c10d260e540268753041e103c0318669084600fc029803b0a161cf4179801f00ea16cc02a864b0c2a16541af830507620f443a4404b807e00840f380370e8e01340298463000e000c364841100961d4c10880490bb6195402c850b1b660b540b580f680b3001c6fc819e809700840f380370e8e001c00186c9082200fc026805308c608141138229045604443a981a10ba6176c32a804b033e033403b831b0e92038c0268021007608bc07b804300fe05ac1aa8377078e31b2025c7530b3a1d1c2088123004200ec231850b0a3636cc253874d117206c402386e7031a161c3838333122500fe01081e7006e1d1c02680710076118c0038003015e012c0cc8725033e01ec02c83fb039a0aec07e82d50a3606a43a483ad0a6e) (ReplayFast.packedGroup 6 0x246125804a805b027405e802d012102fe00a8aec812302741258071014e001c16189d7012102f604e824b014e012c01e409d813a332c05382b1196d02b66c38251015902ee4118006814f39b40538ccb1cd2308205ac379064d029e04e80218672008412e409d813a05ac648409d858600de01b828e813701c457840258496009203ec8eb01e1016602c80068077063c01d405d80ba00ac66340599382392403e801d1946005c02c407d9c9201f400e809b00be32c204dc01d103e01dc053408f8576389a03ec0591c92007400b807d1921016600e80591c9232c202cce4900b200764dd801c80e7005c00a8aea803b0dd400e4003812a000a00ec0731096270400e808f1a4a33a46228073016a00ac654408f82d60074039809500ee026a00ec01d011e2f9c6cc8c0c811f00740b5809c803b007404788c71a2d023e167817e803b0074729816b1a3a30dc1e3808f051d007606c801c816b350414e801105220a645578a131631007600e807281670a6414e409f822e085c29140919976005457f407386ea39b403980b5013e024406c826d13760d1c1b1836f044209ac17d802901a602cc00340b596ba005c5c140b3816a005c0598bcc816b2fbc059c103017501ce04880eb00e6028c01580b19b322db2039c0730153005c03440a5991a004c581409f814a027a035c06b1c9d02461ba89bb012102960b48e72812302440528b3b002e270459f40a5938202440528b5d1ca62db2052c091002e017c5c140a396b6005c5b9409f813e294c00b8a58813f003c0088b5e813b0bbc5ee409b960200547288ce0801b2a8c0068b0e8123024404d8bcd002e27045f7409b82d2017c5e54091813602444e0809d02da32a204ec01702da349204dc09100be026c0b68cdc81232704048809d013634a204ec017195a026e3ab800681230924048809b09c601b40bf819d1972057c6a8409b9ca632e46cb8d568133004c5914091802e001c0818e531b9a337a047c4ab0a99023615d89d6807b00f405240859b162dea02ec02b010200ac02e807d82d22d8a02ec02b00fa0924137834700ba0224667405d8056328c03e819b0a2a0514666805d199101f6015807d196232f4042871b16c50216015807d196202840538cbd0536362203ec02b00fa02060b58cca80fb00ac651807b1b32333a032c1451991015e7348006804f092c013404980e22c4201bc3c3000d00ce72480068057017c02480570056189c01b80af012a00cc6e9809b1c76018e0098b14806f015c02480368067091c0b58d37011200ca02dc08f0109015e02b802b00b639b401580170026015c02d824b00e205ac0758b2080b7004c02d82471ba601c458a83431b2e2caa02dc01700b3017c6904033955234e40198bf2805b036427483b9010200b2025c0310095015e02f8049800e39a4003802b0026005c00783c316222a941468291142500ae0038049012a00aa024c0170056092c00580491cda01a202ac48501461412024c4e9067d011e12580888057005c0b4804717222e1c4e08b95048e365c6cc8ba1174600ac04482c3173d011e02f8169002e39a45c14045851a0a3c18682e905820f8c0ac826506921882021ccb5002a2bda020c01700262c7201bc0170be900ce0a08e9c805b025c065402b86861a9a013c031004b0254005401f858606b41474007800e007c0128027009a30e2013c007004a39b46174025800e010200fc0070066139460980171856010c0af8c32800f00b418280370066007c0128107008a00ac013802b0286001c02485c9008e243c1a38d97178a23b409e40479b2e321a003c0070057307463b8c79188206241e0817b031e00ac5e0830f068e24bc0078a7e804b00b400f802500661394021804500aa009c0a18057008e121409e818f047617fc25b405789ca010c0af88aa80ab007c01b8c1d18ee365c620401f805a00cc012803709be011402a8305020e016402d801f00c6001c024806507820242024cc4b0782004c0b4828f0fa62b6a003c14303ce055400383c110cd007e024801f00ad016e1828c2712420a340b58c2100c612d460f405998be31e41e088af02d631d40318c7302c601642de805115c10156021807d00aa016c024808d0b92007c0b58bc2811b057c6214049801e012202ccc5f18f2094c5a940279832009c6114057809a319c5e488491909015660e815f18e500b601b8025048e015460d8c69187e050c09e8199177e188c0078a7d005a012a02ace6d004901164e08024806f015c01b8033004a015402c8045009a01960af8c7e808b019404c8d97011a011204cc06502d63114046c1310522013a032c0131d5a2ba202cc055048e019445683430072125445a4057806e00cc0128055060a248460a8055184e015c1ce8c2280af0a3414888ac80ab091c27280890086016c0ab89c1008e015425e816b00b10156049835302d62d54028801315c9011e0af8c60808b05ac6404037804a00dc73680450ace015a01bce6d183500960128037008e015460b8c5b011a30ea02ac01700a9011e01b8025008e00cc26f8099182e316c6288c3b028617244878bbb068e0cc46268d9b031e147c49785251d2e29ea04cc03309be00dc0128017060a309c4908c1501230c3418e882e80ab0c1449088a2808f009401b803300aa305c62d8c3b008e023662b818902f6))) (q (ReplayFast.packedGroup 6 0x231c5e740679cda026c0244065803601aa030c01b179d014600d8cae809b00745c240499ce6001403940018002012201ac001017900360008070800b0004002400b8002002a004cc9d0012005c67c400980020034004801d1a0a0d4c0368005161e057464e400d8002002400e8d051546004467c835300da01440064009993a013401a8d0506a601b40048060806b00d4026ccf91a1a208c61c4045918e017201acc39003a39a4686400980020142001c077000301640048001000601146824009808a0004647803f008a00d421c8d970051000e022800100060a240268cec8003000c004800080c3004c58740018002000c022828900b233b43e28c2a808b0004463803580ba0114671805d00060c144e08034808b01740018305006a0026045800080070254356805f00ba3392000c09300060004004805917f10026030800380060a2431e40038002000c4c48987179e1f2c5dd83c31b2e0112001c00117de0a243134001803600040338bca800301940008003003600245db8be10fce214a034c05d17b500260048065803601ea004c0010036000c047800900fe02240328be080cf057c5f2406185120184077882c80c32fcc00e8bf080ab323c02a8c2c80b702d44de8cfa80ab005c7348cec80a7324400e8c8e8077003c54a403599ca0a246704029993200a400b801319ea2c2c155824713820ce46808d0901162fa41a9804b00d900a60af8d148047242c01d817e800b01c422e8029096e008c00280df00c100160118005006a01e4033811300a6021c71d4053800a01e403384610a46030471d4035804600a422e803500a6128419e40538012196201ac24906fa02ac16e402380aa001c014807d0492117412d8035004601b434f810300d2016c029406988c2027c125824908ba06a410984b105f20b7420d86670db1014e2308522806b001c01484a300fa00d400c819f00de014c03c806880df09241258179070e096c22e806d0206020c36a4055800e00a403e824b049208a411881df00de096c0ed806d022e040c02a83870109015612582490146106c02a81068147092c33380a680df039405180618b5a002471d887500c101a61258249070e05e433c873100de081c3de85b2805301f401480df01d201a403c824b08c20924002845d1b12019c2d384230706008c3ea83cf02f2158448d879c805300a403c8069806e005c1238068814f01b412d811711c5028e23081a5087a1472042c1790da901f603e8e3d014e0214015805d010305fc6cc8080810b008c03ec03700fa028a011c24b08c20924002807903b6019c04280228147092c083800703ce1d2c12582470145029e003824b048e041c0f3874b123e028e00b8924810b001410b806680db028c0368b771cd22d22036cb4916e200740538b81015e02140368b7e810b365c01b406d814e2e041e3824b09c639b4036808516e502be05c89d681570bec74740a7812a01f400e8b7509d203ac05b8b7c814b006c559409d84960254024c0170091026e02f805c811f2f8472e8bea80f701645ef4065809a2fb201fc15f19f900e604a833b007e00e2031c095016d017602c8024809300dc00a809a804b012400b8049006e01740188c1510460094651405d817e0126024801b02d22e0a024c0630092006c68f802b1a5227bc4f68d2102620f04009830d121e0f8c1a4805d0089012604a824b003601240ae8c9e80c7006c64f405d878204c428b82e9058218743048e31054500be04b83cb06f200bc4b2405580aa0b7200dc0631b26018c015801b1382015c65e401b811e018c015802d00f6015c667805d0036019203dc063005601ea047c06300fb00ac01b40639cda01f404780571d5a017c031408f811e055c02c807d048e015c6b58d351ab60d4c1cd815d173a30140258b26811f057c03e408183322f6203ec07d014a029c0408059009a0274490808f051d02066648bd5077e2164660407d814a029c4908157000e02bc03e80811cce0274240829d0522158c2a54081806e212c42c808080fb272c6648cd90b4a0a7428b8323063e01f200dc4c31ba6035c00d82d91c21029e05388ad0522248414640a7814a013466689211c61029666889211ccd010602080a680d702ac035407380e6029201bc0c5006e030c5b1824b016213a400e8b6100da00b2062c0370162030c5b1801d16c200b41258b67028a02245b640b1806e02c40618b63003a2d84016824b018a138c03640c5806e2d9c05880c316c639b447f8b5f075e362a058c03716de2d74062803701862d8c00e8b61005a2d6c03f80b0818b00dc5b58b671c620f1c5a340c3806e030c5af8823168d030e01b8e69168d00de0618037018a016465e40c582d200dc0198c8e813f116404f4037818600dc0b48c9080f701ec01640c38186007406240c386a60074061802d02da330a061c01d018603160b48c8e818705a40618c8d1d323252061c567003a0af40b480c6806f0b1401b40b7832e04ac6c740398a62138c2818039029502d619c82aa815b005c0098b1a814f32cc00a8af48133005c04c408d811a389a04ec02d1979025e04b80b4805b00b404a809c805b029c016809d015a02dc5b440ad996e092c038801515f100b601680a7018602b40f740c382da2d7a016c09d014e00b412580711cea01cc00a8aed118e2b5205ec0710079) (q (ReplayFast.packedGroup 5 0x140078ab2803b2c1400d80ad15e1002e01b800502cd0026000805519f5000600f800b00120074000805f171100060b48001003f057c00e40018002007c005806d00120d4c67840018002007200fc017003b00dc005c01f02be0084018805d0016151c00e8027005e2bba005c01f004e002c0108aff028a011c57e402182c6007e018801b0012007c0138042803f057400e80270012005c58f401d803600c2006c0050075002e004801d001600346b2816b19f900360af800d049a002c029400d8016007c010801d1a62092c006816d0099008600f800b0012007469781631625007e010801f0016002400e802919fa02440b18b048053007c0058009003a00b40158029079900b600e8021001600b401c803e805b007c1bc809707960fbc0bf818f1b3e04541e94021801600740108b9902d233fa010c00b001200740b68b9702be00da005c0410016012402d800b008201ac004802d004233c2016c00b00820124016800f02ca0182024c16d00d901060b5800b805a0024005815f0036344a005c06b19e60174016800b015100260048e6d003a0104657809b19d901060048040807f323c6cc8cc48053092c0258036801300240148e6d01ba00b4012802f00ca32ea017c015003e00dc1258035009600bc6cc8afc804b012401b400981ba00740128009007e33ac7368ce10496013c0368063152a09dc00a80f31602012c034404f803a00947368ce102da0b1472f8ce911420a440278ce680c7001458080b3185100fe00e802500fe33a427380628053026c73681bf01ba00246cb802909c600fa032c08d000d018654a80051601016e0058030807f0cec07688fe806339b4024400b807e00b4125800b006239b43268098807f00fc00f8097075e363a01fc03f0496002c0188b091cda0054679403f813600b201cc01d04960034056401f803e007401c8c8f0072007c000c01d049600040098ced160a016c01f4039803e00e4030801d0496000400780a5000a006c00e806480c3007c00e824b0002014a01cc01f003a092c000801b015a014a00fc061118e00e4251801f00c200a4033835300be05fc0be89b71366081c0b881930bf1019e02480668073017c016401f807239b400f806b802e00b200fc01f19e501860308017006e0044533801500d501860308e6d17b9018602f806080d7001456a4053803a0c140288052807339b401c803700ce01740df406780be00da032cced008b05a45c74041803a027201cce6d0092019c125801d0002019c035824b00ea39b43008039068e01140028e6100810116022806480d7019c00b8e6d00920074040802480cf39b40338c9f191a) (ReplayFast.packedGroup 3 0xc02f80008007017400580018006006c000800300ae3242001c0250002000c65880011056000401b80050141000e05d800700062a2402c800900ba0f0c6d388af19722f3c01180131975000e02e80370032001c1e1800f0022003400180091b4e32e4009c17f031e08ec1a38dfe801f000400383c3020e079c3a58019006a00da006c01b0079002e000800d001600cc004400b84be002c000800d80be3392005c05f002600245808c29078600346ce806c8013002400780510016005400e400f8016057400e400b8012006c007800b195d003e0048017008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23135 : (runProg 6 (evenMask 217) (s23135,get4 s23135 0) p23135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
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
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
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
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u22 := (R (R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53) u149 149)
  have u23 := (R (R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53) u149 149)
  have u86 := (R u22 Z1095 22)
  have u87 := (R u23 Z1148 23)
  have u24 := (R u32 (R u23 (R u22 Z1203 22) 23) 32)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s23135 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z5010 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1558 96),Z6536,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),Z7363,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3654⟩,⟨⟨Z386,(R Z5587 u29 29),Z386,Z386⟩,⟨Z1834,(R Z6789 u77 77),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z7483 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4046 u127 127)⟩,⟨⟨Z724,Z5792,Z724,Z724⟩,⟨(R u112 Z2076 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,(R Z7602 u83 83),Z2991,Z2991⟩,(R Z4310 u127 127)⟩,⟨⟨Z1307,(R Z6237 u82 82),Z1307,Z1307⟩,⟨Z2236,(R Z7106 u83 83),Z2236,Z2236⟩,Z3201,(R Z4620 u127 127)⟩⟩,⟨⟨⟨Z160,(R Z5127 u29 29),Z160,Z160⟩,⟨(R u32 Z1637 32),Z6636,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2434 112),(R (R Z7407 u77 77) u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3762⟩,⟨⟨(R u74 Z501 74),(R Z5660 u29 29),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1943,(R Z6816 u83 83),Z1943,Z1943⟩,⟨(R (R Z2786 u86 86) u114 114),(R (R Z7513 u82 82) u89 89),(R (R Z2786 u86 86) u114 114),(R (R Z2786 u86 86) u114 114)⟩,Z4110⟩,⟨⟨Z777,(R Z5895 u77 77),Z777,Z777⟩,⟨Z2141,Z6997,Z2141,Z2141⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z7690 u89 89),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩,(R Z4466 u127 127)⟩,⟨⟨Z1380,(R Z6326 u77 77),Z1380,Z1380⟩,⟨(R u48 Z2261 48),Z7155,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4682⟩⟩,⟨⟨⟨Z275,Z5176,Z275,Z275⟩,⟨(R u96 Z1656 96),Z6701,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R (R Z7438 u77 77) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3875⟩,⟨⟨Z544,(R Z5721 u29 29),Z544,Z544⟩,⟨(R u37 Z1988 37),Z6871,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R Z2866 u24 24),(R Z7534 u82 82),(R Z2866 u24 24),(R Z2866 u24 24)⟩,Z4202⟩,⟨⟨Z992,(R Z6042 u77 77),Z992,Z992⟩,⟨(R u74 Z2181 74),Z7064,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3101,(R Z7729 u89 89),Z3101,Z3101⟩,(R Z4518 u29 29)⟩,⟨⟨(R u32 Z1425 32),(R Z6367 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u37 Z2312 37),(R Z7301 u77 77),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3433,(R Z4740 u29 29)⟩⟩,⟨⟨⟨Z330,(R (R Z5363 u29 29) u100 100),Z330,Z330⟩,⟨Z1770,Z6745,Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z7456 u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3984⟩,⟨⟨(R u74 Z594 74),(R (R Z5749 u29 29) u127 127),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z2027 u101 101),(R Z6940 u77 77),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u113 Z2924 113),(R (R Z7578 u83 83) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4250 u127 127)⟩,⟨⟨(R u22 (R u21 Z1104 21) 22),Z6129,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨Z2214,(R Z7086 u82 82),Z2214,Z2214⟩,⟨(R Z3157 u127 127),Z7781,(R Z3157 u127 127),(R Z3157 u127 127)⟩,(R Z4568 u100 100)⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z6428 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),(R Z7325 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3510,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5055 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1578 32),Z6552,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),Z7381,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3675⟩,⟨⟨Z395,(R Z5600 u29 29),Z395,Z395⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R Z6796 u82 82),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨(R u22 Z2749 22),(R Z7488 u77 77),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z4058⟩,⟨⟨Z739,Z5811,Z739,Z739⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6967 u83 83),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2997 u114 114),(R Z7615 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩,(R Z4428 u29 29)⟩,⟨⟨Z1316,Z6255,Z1316,Z1316⟩,⟨Z2240,(R Z7123 u89 89),Z2240,Z2240⟩,Z3208,Z4642⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R Z5143 u29 29),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u96 Z1644 96),Z6656,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7412 u77 77) u83 83) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3828⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z5667 u100 100),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1967,(R Z6832 u89 89),Z1967,Z1967⟩,⟨(R u23 Z2797 23),(R (R Z7518 u82 82) u89 89),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z4142⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5943,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z2159 u10 10),Z7018,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3066,(R Z7696 u89 89),Z3066,Z3066⟩,Z4478⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z6336 u77 77),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2280 112),Z7159,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3310 96) 112),Z4702⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z5235,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6721,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2478 112),(R (R Z7442 u77 77) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3879⟩,⟨⟨Z557,(R Z5728 u29 29),Z557,Z557⟩,⟨Z1996,(R Z6888 u83 83),Z1996,Z1996⟩,⟨Z2872,(R Z7547 u82 82),Z2872,Z2872⟩,(R Z4212 u29 29)⟩,⟨⟨Z1005,Z6064,Z1005,Z1005⟩,⟨Z2191,(R (R Z7069 u77 77) u83 83),Z2191,Z2191⟩,⟨Z3108,Z7753,Z3108,Z3108⟩,(R Z4534 u29 29)⟩,⟨⟨(R u96 Z1440 96),(R Z6381 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2327,(R Z7306 u77 77),Z2327,Z2327⟩,Z3439,(R Z4773 u29 29)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z5374 u100 100),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z6766 u83 83),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨Z2628,(R Z7468 u77 77),Z2628,Z2628⟩,(R Z4006 u29 29)⟩,⟨⟨(R u74 Z606 74),(R Z5757 u100 100),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u48 Z2032 48),(R Z6945 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2936 113),(R (R Z7584 u83 83) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,(R Z4272 u29 29)⟩,⟨⟨(R u23 (R u21 Z1160 21) 23),Z6136,(R u23 (R u21 Z1160 21) 23),(R u23 (R u21 Z1160 21) 23)⟩,⟨Z2223,(R Z7091 u82 82),Z2223,Z2223⟩,⟨Z3175,Z7796,Z3175,Z3175⟩,(R Z4582 u100 100)⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6444 u83 83),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R Z7329 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3536,(R Z4926 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z5063 u100 100),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u32 Z1582 32),Z6576,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),Z7395,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3708⟩,⟨⟨Z405,(R Z5624 u127 127),Z405,Z405⟩,⟨Z1924,(R Z6802 u82 82),Z1924,Z1924⟩,⟨Z2762,(R (R Z7494 u82 82) u83 83),Z2762,Z2762⟩,(R Z4078 u29 29)⟩,⟨⟨Z749,(R Z5816 u127 127),Z749,Z749⟩,⟨Z2110,(R Z6982 u89 89),Z2110,Z2110⟩,⟨Z3009,(R Z7621 u83 83),Z3009,Z3009⟩,Z4436⟩,⟨⟨Z1362,Z6288,Z1362,Z1362⟩,⟨(R u48 Z2247 48),Z7130,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3232,Z4656⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5147 u29 29) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1648 96),Z6676,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2464 48),(R (R Z7417 u77 77) u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3859⟩,⟨⟨Z518,(R Z5707 u127 127),Z518,Z518⟩,⟨(R Z1972 u101 101),(R Z6837 u89 89),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R (R Z2835 u87 87) u115 115) u127 127),(R Z7524 u82 82),(R (R (R Z2835 u87 87) u115 115) u127 127),(R (R (R Z2835 u87 87) u115 115) u127 127)⟩,Z4154⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6008,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2167,Z7025,Z2167,Z2167⟩,⟨Z3080,(R Z7701 u89 89),Z3080,Z3080⟩,Z4492⟩,⟨⟨(R Z1411 u83 83),(R Z6348 u77 77),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2301,Z7169,Z2301,Z2301⟩,Z3339,Z4714⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u86 86),(R (R Z5258 u29 29) u100 100),(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,⟨(R u2 Z1725 2),Z6727,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2482 112),(R Z7447 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3883⟩,⟨⟨(R Z564 u67 67),(R Z5738 u29 29),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z2013,Z6898,Z2013,Z2013⟩,⟨Z2882,(R Z7551 u82 82),Z2882,Z2882⟩,Z4226⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z6088,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2199,(R Z7075 u77 77),Z2199,Z2199⟩,⟨Z3138,Z7761,Z3138,Z3138⟩,(R Z4546 u29 29)⟩,⟨⟨(R u96 Z1450 96),(R Z6393 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2344 u77 77),(R Z7313 u82 82),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3456,(R Z4854 u29 29)⟩⟩,⟨⟨⟨Z375,(R Z5389 u127 127),Z375,Z375⟩,⟨Z1819,Z6776,Z1819,Z1819⟩,⟨Z2648,(R Z7472 u77 77),Z2648,Z2648⟩,Z4016⟩,⟨⟨(R (R (R (R Z644 u5 5) u9 9) u29 29) u141 141),(R (R Z5767 u100 100) u127 127),(R (R (R (R Z644 u5 5) u9 9) u29 29) u141 141),(R (R (R (R Z644 u5 5) u9 9) u29 29) u141 141)⟩,⟨(R u48 Z2047 48),(R Z6950 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,(R Z7592 u83 83),Z2962,Z2962⟩,Z4280⟩,⟨⟨(R (R u23 Z1173 23) u24 24),Z6149,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2227,(R (R Z7096 u83 83) u89 89),Z2227,Z2227⟩,⟨Z3181,Z7832,Z3181,Z3181⟩,Z4594⟩,⟨⟨(R u32 Z1532 32),(R Z6505 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z7344 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3572,(R Z4980 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z141,Z5069,Z141,Z141⟩,⟨(R (R Z1624 u87 87) u127 127),Z6592,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u112 Z2428 112),(R (R Z7402 u77 77) u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3758⟩,⟨⟨(R u74 Z488 74),(R Z5654 u29 29),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u37 Z1931 37),(R Z6809 u83 83),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2781 u114 114),(R (R Z7498 u82 82) u83 83),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4090⟩,⟨⟨(R Z772 u77 77),(R Z5837 u127 127),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z2134,(R Z6988 u89 89),Z2134,Z2134⟩,⟨Z3035,(R Z7629 u83 83),Z3035,Z3035⟩,Z4446⟩,⟨⟨Z1374,(R (R Z6306 u77 77) u89 89),Z1374,Z1374⟩,⟨(R u48 Z2254 48),Z7141,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3236,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z5164 u127 127),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u96 Z1652 96),Z6688,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2469 48),(R (R Z7422 u77 77) u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3863⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R (R Z5715 u29 29) u100 100),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1976,Z6846,Z1976,Z1976⟩,⟨Z2840,(R Z7529 u82 82),Z2840,Z2840⟩,Z4174⟩,⟨⟨(R u22 (R u2 Z900 2) 22),Z6022,(R u22 (R u2 Z900 2) 22),(R u22 (R u2 Z900 2) 22)⟩,⟨(R u74 Z2171 74),(R Z7053 u77 77),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3088,(R Z7716 u89 89),Z3088,Z3088⟩,Z4506⟩,⟨⟨(R u32 Z1418 32),(R (R Z6352 u82 82) u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2305,(R (R Z7296 u77 77) u89 89),Z2305,Z2305⟩,Z3395,(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u23 Z310 23),(R Z5266 u29 29),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z6738,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R u112 Z2487 112),(R Z7451 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3974⟩,⟨⟨(R Z588 u10 10),(R Z5744 u29 29),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z2023,(R (R Z6932 u77 77) u82 82),Z2023,Z2023⟩,⟨Z2890,(R Z7558 u82 82),Z2890,Z2890⟩,Z4236⟩,⟨⟨(R Z1041 u82 82),Z6105,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2205,(R Z7081 u77 77),Z2205,Z2205⟩,⟨(R Z3153 u127 127),Z7768,(R Z3153 u127 127),(R Z3153 u127 127)⟩,(R Z4558 u100 100)⟩,⟨⟨(R u96 Z1457 96),(R Z6413 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2348,(R Z7318 u82 82),Z2348,Z2348⟩,Z3464,Z4878⟩⟩,⟨⟨⟨Z380,(R Z5396 u127 127),Z380,Z380⟩,⟨Z1826,(R (R Z6782 u77 77) u89 89),Z1826,Z1826⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z7478 u77 77),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,Z4028⟩,⟨⟨(R Z697 u10 10),(R Z5784 u100 100),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u112 Z2064 112),(R Z6955 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2973,(R Z7596 u83 83),Z2973,Z2973⟩,Z4290⟩,⟨⟨(R (R (R (R Z1275 u9 9) u17 17) u29 29) u153 153),Z6160,(R (R (R (R Z1275 u9 9) u17 17) u29 29) u153 153),(R (R (R (R Z1275 u9 9) u17 17) u29 29) u153 153)⟩,⟨Z2231,(R Z7101 u83 83),Z2231,Z2231⟩,Z3190,Z4606⟩,⟨⟨(R u96 Z1546 96),(R Z6520 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),Z7353,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3617,Z4995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5011 u29 29) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1561 96),Z6543,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2399,Z7368,Z2399,Z2399⟩,Z3658⟩,⟨⟨Z389,Z5592,Z389,Z389⟩,⟨Z1843,(R Z6792 u77 77),Z1843,Z1843⟩,⟨(R u113 Z2712 113),(R Z7484 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4050⟩,⟨⟨Z735,Z5794,Z735,Z735⟩,⟨(R Z2079 u100 100),(R Z6961 u83 83),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2993 u114 114),(R Z7603 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,(R Z4312 u127 127)⟩,⟨⟨Z1309,(R Z6244 u83 83),Z1309,Z1309⟩,⟨Z2237,(R Z7118 u89 89),Z2237,Z2237⟩,Z3202,Z4626⟩⟩,⟨⟨⟨Z161,(R (R Z5138 u29 29) u100 100),Z161,Z161⟩,⟨(R u32 Z1638 32),Z6640,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),(R (R Z7408 u77 77) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3763⟩,⟨⟨(R u74 Z504 74),(R Z5661 u29 29),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1950,(R Z6817 u83 83),Z1950,Z1950⟩,⟨Z2787,(R (R Z7515 u82 82) u89 89),Z2787,Z2787⟩,(R Z4118 u127 127)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5914,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2142,Z6999,Z2142,Z2142⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z7691 u89 89),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩,(R Z4468 u127 127)⟩,⟨⟨Z1385,(R Z6328 u77 77),Z1385,Z1385⟩,⟨(R u112 Z2269 112),Z7156,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3284 32) 48),Z4686⟩⟩,⟨⟨⟨Z277,(R Z5186 u127 127),Z277,Z277⟩,⟨(R u96 Z1657 96),Z6712,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R (R Z7439 u77 77) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3876⟩,⟨⟨Z545,(R Z5723 u29 29),Z545,Z545⟩,⟨(R u37 Z1989 37),Z6872,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2867,(R Z7535 u82 82),Z2867,Z2867⟩,Z4204⟩,⟨⟨Z993,(R Z6045 u82 82),Z993,Z993⟩,⟨(R u74 Z2182 74),Z7066,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3103,(R Z7730 u89 89),Z3103,Z3103⟩,(R Z4522 u29 29)⟩,⟨⟨(R u32 Z1426 32),(R Z6368 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u37 Z2313 37),(R Z7303 u77 77),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3434,Z4751⟩⟩,⟨⟨⟨Z335,(R Z5364 u29 29),Z335,Z335⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6746,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2519 113),(R Z7458 u77 77),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3986⟩,⟨⟨(R u74 Z595 74),(R Z5750 u29 29),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z2028,(R Z6941 u77 77),Z2028,Z2028⟩,⟨(R u113 Z2927 113),(R (R Z7579 u83 83) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4262⟩,⟨⟨(R u22 (R u21 Z1105 21) 22),Z6130,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨Z2217,(R Z7088 u82 82),Z2217,Z2217⟩,⟨Z3158,Z7783,Z3158,Z3158⟩,(R Z4570 u100 100)⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R Z6429 u83 83),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2359 48),(R Z7326 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3512,Z4913⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5057,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1579 32),Z6556,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),Z7382,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3677⟩,⟨⟨Z400,(R Z5602 u29 29),Z400,Z400⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R Z6797 u82 82),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R u22 Z2750 22),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z4060⟩,⟨⟨Z740,(R Z5813 u127 127),Z740,Z740⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6968 u83 83),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2999,(R Z7616 u83 83),Z2999,Z2999⟩,(R Z4430 u100 100)⟩,⟨⟨(R Z1333 u10 10),Z6280,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2241,(R Z7124 u89 89),Z2241,Z2241⟩,Z3210,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z5144 u29 29),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u96 Z1645 96),Z6660,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2460 48),(R (R Z7413 u77 77) u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3829⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z5671 u100 100) u127 127),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1969,(R Z6833 u89 89),Z1969,Z1969⟩,⟨(R u23 Z2807 23),(R (R Z7520 u82 82) u89 89),(R u23 Z2807 23),(R u23 Z2807 23)⟩,(R Z4146 u29 29)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5966,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z2162 u10 10),Z7019,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3075,(R Z7698 u89 89),Z3075,Z3075⟩,Z4482⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z6338 u77 77),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2281 112),Z7163,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3333,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z5236 u29 29),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6722,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2479 112),(R (R Z7443 u77 77) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3880⟩,⟨⟨(R Z559 u67 67),(R Z5732 u29 29),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z2002,(R Z6890 u89 89),Z2002,Z2002⟩,⟨Z2873,(R Z7548 u82 82),Z2873,Z2873⟩,(R Z4214 u100 100)⟩,⟨⟨(R Z1014 u24 24),Z6068,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2192,(R (R Z7071 u77 77) u89 89),Z2192,Z2192⟩,⟨(R (R (R (R Z3130 u29 29) u53 53) u57 57) u189 189),Z7754,(R (R (R (R Z3130 u29 29) u53 53) u57 57) u189 189),(R (R (R (R Z3130 u29 29) u53 53) u57 57) u189 189)⟩,(R Z4536 u29 29)⟩,⟨⟨(R u96 Z1444 96),(R Z6383 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2333,(R (R Z7307 u82 82) u83 83),Z2333,Z2333⟩,Z3451,(R Z4827 u29 29)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u87 87),(R Z5379 u100 100),(R (R Z349 u67 67) u87 87),(R (R Z349 u67 67) u87 87)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z6768 u89 89),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨Z2645,(R Z7469 u77 77),Z2645,Z2645⟩,(R Z4010 u100 100)⟩,⟨⟨Z616,(R Z5759 u100 100),Z616,Z616⟩,⟨(R u48 Z2035 48),(R (R Z6946 u82 82) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,(R (R Z7586 u83 83) u89 89),Z2946,Z2946⟩,(R Z4274 u100 100)⟩,⟨⟨(R u23 (R u21 Z1161 21) 23),Z6144,(R u23 (R u21 Z1161 21) 23),(R u23 (R u21 Z1161 21) 23)⟩,⟨Z2224,(R Z7092 u82 82),Z2224,Z2224⟩,⟨Z3176,Z7824,Z3176,Z3176⟩,(R (R Z4586 u100 100) u127 127)⟩,⟨⟨Z1519,(R Z6448 u83 83),Z1519,Z1519⟩,⟨(R u48 Z2363 48),(R Z7330 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3540,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5065,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1599 96),Z6580,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7398 u77 77) u82 82) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3710⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5627,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u37 Z1927 37),(R Z6804 u82 82),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2763,(R (R Z7495 u82 82) u83 83),Z2763,Z2763⟩,(R Z4080 u29 29)⟩,⟨⟨Z767,Z5832,Z767,Z767⟩,⟨Z2113,(R Z6983 u89 89),Z2113,Z2113⟩,⟨Z3018,(R Z7623 u83 83),Z3018,Z3018⟩,Z4438⟩,⟨⟨Z1363,(R (R Z6294 u77 77) u82 82),Z1363,Z1363⟩,⟨(R u48 Z2248 48),Z7133,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3233,Z4658⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z5158,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u96 Z1649 96),Z6680,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),(R (R Z7418 u77 77) u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3860⟩,⟨⟨Z519,(R (R Z5711 u29 29) u100 100),Z519,Z519⟩,⟨(R Z1973 u101 101),Z6839,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R (R Z2836 u87 87) u115 115),(R Z7525 u82 82),(R (R Z2836 u87 87) u115 115),(R (R Z2836 u87 87) u115 115)⟩,Z4158⟩,⟨⟨(R u22 Z894 22),Z6014,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z2168,Z7027,Z2168,Z2168⟩,⟨Z3081,(R Z7703 u89 89),Z3081,Z3081⟩,Z4494⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R (R Z6349 u82 82) u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2302,Z7172,Z2302,Z2302⟩,Z3392,(R Z4718 u127 127)⟩⟩,⟨⟨⟨Z300,(R Z5263 u29 29),Z300,Z300⟩,⟨(R u2 Z1727 2),(R Z6734 u82 82),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2483 112),(R Z7448 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3884⟩,⟨⟨Z565,(R Z5741 u29 29),Z565,Z565⟩,⟨Z2020,Z6899,Z2020,Z2020⟩,⟨Z2885,(R Z7553 u82 82),Z2885,Z2885⟩,Z4230⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z6090,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2201,(R Z7076 u77 77),Z2201,Z2201⟩,⟨Z3139,Z7763,Z3139,Z3139⟩,(R (R Z4550 u29 29) u127 127)⟩,⟨⟨(R u96 Z1451 96),(R Z6398 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7314 u82 82),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3460,(R Z4857 u29 29)⟩⟩,⟨⟨⟨(R Z377 u24 24),Z5392,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1820,Z6777,Z1820,Z1820⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7474 u77 77),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4018⟩,⟨⟨Z680,(R Z5771 u100 100),Z680,Z680⟩,⟨(R u48 Z2048 48),(R Z6952 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R Z7593 u83 83),Z2965,Z2965⟩,Z4282⟩,⟨⟨(R u96 Z1244 96),Z6152,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2228,(R Z7097 u83 83),Z2228,Z2228⟩,⟨Z3182,Z7838,Z3182,Z3182⟩,Z4598⟩,⟨⟨(R u32 (R u22 Z1533 22) 32),(R Z6508 u89 89),(R u32 (R u22 Z1533 22) 32),(R u32 (R u22 Z1533 22) 32)⟩,⟨(R u112 Z2377 112),(R Z7346 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3614,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z5070,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1627 32),Z6596,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2429 112),(R (R Z7404 u77 77) u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3759⟩,⟨⟨(R u74 Z489 74),(R Z5656 u29 29),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u37 Z1932 37),(R Z6812 u83 83),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R (R Z2782 u86 86) u114 114),(R (R Z7499 u82 82) u83 83),(R (R Z2782 u86 86) u114 114),(R (R Z2782 u86 86) u114 114)⟩,Z4094⟩,⟨⟨(R Z773 u77 77),Z5866,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z2135,Z6992,Z2135,Z2135⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z7630 u83 83),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩,Z4450⟩,⟨⟨Z1375,(R Z6310 u77 77),Z1375,Z1375⟩,⟨(R u48 Z2255 48),Z7143,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3264,Z4674⟩⟩,⟨⟨⟨Z262,Z5167,Z262,Z262⟩,⟨(R u96 Z1653 96),Z6692,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R (R Z7434 u77 77) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3864⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z5716 u29 29) u100 100) u127 127),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1977,Z6850,Z1977,Z1977⟩,⟨Z2841,(R Z7530 u82 82),Z2841,Z2841⟩,Z4182⟩,⟨⟨(R u23 Z941 23),Z6026,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u74 Z2172 74),(R Z7054 u82 82),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3098,(R Z7717 u89 89),Z3098,Z3098⟩,(R Z4510 u127 127)⟩,⟨⟨(R u32 Z1419 32),(R Z6361 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u37 Z2306 37),(R Z7297 u77 77),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3397,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u23 Z320 23),(R (R Z5267 u29 29) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z6739,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u113 Z2515 113),(R Z7452 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3976⟩,⟨⟨Z590,(R Z5745 u29 29),Z590,Z590⟩,⟨(R Z2024 u101 101),(R (R Z6935 u77 77) u89 89),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2891,(R Z7562 u82 82),Z2891,Z2891⟩,Z4238⟩,⟨⟨(R u22 (R u21 Z1100 21) 22),Z6108,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨Z2206,(R (R Z7082 u82 82) u83 83),Z2206,Z2206⟩,⟨(R Z3154 u127 127),Z7777,(R Z3154 u127 127),(R Z3154 u127 127)⟩,(R Z4562 u100 100)⟩,⟨⟨(R u96 Z1458 96),(R Z6415 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),(R (R Z7321 u83 83) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465,Z4899⟩⟩,⟨⟨⟨Z382,(R Z5402 u127 127),Z382,Z382⟩,⟨Z1827,(R Z6783 u77 77),Z1827,Z1827⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7479 u77 77),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z4034⟩,⟨⟨(R u74 Z714 74),(R Z5786 u100 100),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u112 Z2065 112),(R Z6956 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,(R Z7598 u83 83),Z2984,Z2984⟩,Z4296⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6164,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2232,(R Z7102 u83 83),Z2232,Z2232⟩,Z3191,Z4610⟩,⟨⟨(R u96 Z1548 96),(R Z6525 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),Z7355,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3618,Z4997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z5014 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1572,Z6548,Z1572,Z1572⟩,⟨Z2401,Z7378,Z2401,Z2401⟩,Z3660⟩,⟨⟨Z391,(R (R Z5598 u29 29) u100 100),Z391,Z391⟩,⟨Z1844,(R (R Z6793 u82 82) u83 83),Z1844,Z1844⟩,⟨(R u113 Z2718 113),(R Z7485 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4052⟩,⟨⟨Z736,Z5797,Z736,Z736⟩,⟨Z2083,(R Z6962 u83 83),Z2083,Z2083⟩,⟨(R Z2994 u114 114),(R Z7604 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4422⟩,⟨⟨Z1312,(R Z6252 u89 89),Z1312,Z1312⟩,⟨Z2238,(R Z7119 u89 89),Z2238,Z2238⟩,Z3206,Z4630⟩⟩,⟨⟨⟨Z184,(R Z5139 u29 29),Z184,Z184⟩,⟨(R u32 (R Z1642 u24 24) 32),Z6650,(R u32 (R Z1642 u24 24) 32),(R u32 (R Z1642 u24 24) 32)⟩,⟨(R u48 Z2456 48),(R (R Z7409 u77 77) u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3764⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z5662 u29 29) u127 127),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1962,(R Z6829 u89 89),Z1962,Z1962⟩,⟨Z2795,(R (R Z7516 u82 82) u89 89),Z2795,Z2795⟩,Z4122⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5934,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2144,Z7004,Z2144,Z2144⟩,⟨Z3052,(R Z7693 u89 89),Z3052,Z3052⟩,(R Z4470 u29 29)⟩,⟨⟨Z1396,(R Z6330 u77 77),Z1396,Z1396⟩,⟨(R u112 Z2274 112),Z7157,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3306 96) 112),(R Z4690 u127 127)⟩⟩,⟨⟨⟨Z282,Z5195,Z282,Z282⟩,⟨(R u96 Z1658 96),(R Z6717 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R (R Z7440 u77 77) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3877⟩,⟨⟨Z548,(R (R Z5724 u29 29) u127 127),Z548,Z548⟩,⟨(R u37 Z1990 37),Z6878,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2869,(R Z7537 u82 82),Z2869,Z2869⟩,Z4206⟩,⟨⟨Z997,(R Z6046 u82 82),Z997,Z997⟩,⟨Z2183,Z7067,Z2183,Z2183⟩,⟨Z3104,Z7736,Z3104,Z3104⟩,(R Z4526 u29 29)⟩,⟨⟨(R u32 Z1430 32),(R Z6373 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2314,(R Z7304 u77 77),Z2314,Z2314⟩,Z3436,(R Z4757 u29 29)⟩⟩,⟨⟨⟨Z341,(R Z5365 u29 29),Z341,Z341⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6764 u77 77),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2520 113),(R Z7459 u77 77),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3998⟩,⟨⟨Z599,(R (R Z5751 u29 29) u127 127),Z599,Z599⟩,⟨(R Z2029 u101 101),(R Z6942 u77 77),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u113 Z2930 113),(R (R Z7581 u83 83) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4266⟩,⟨⟨(R u22 Z1114 22),Z6132,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2218,(R Z7089 u82 82),Z2218,Z2218⟩,⟨Z3163,Z7787,Z3163,Z3163⟩,(R Z4574 u100 100)⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R Z6432 u83 83),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2360 48),(R Z7327 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3514,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5060,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u32 (R u23 Z1580 23) 32),Z6561,(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨(R u48 Z2406 48),Z7393,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3683⟩,⟨⟨Z403,(R Z5603 u29 29),Z403,Z403⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R Z6799 u82 82),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R u22 Z2754 22),(R (R Z7491 u82 82) u83 83),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z4070⟩,⟨⟨Z747,Z5814,Z747,Z747⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6969 u83 83),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3005,(R Z7617 u83 83),Z3005,Z3005⟩,(R Z4432 u100 100)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6285,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2242,(R Z7126 u89 89),Z2242,Z2242⟩,Z3222,Z4650⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z5145 u29 29),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u96 Z1646 96),Z6664,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),(R (R Z7414 u77 77) u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3830⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z5704 u127 127),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1970,(R Z6834 u89 89),Z1970,Z1970⟩,⟨Z2816,(R (R Z7521 u82 82) u89 89),Z2816,Z2816⟩,(R Z4148 u29 29)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5992,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2164,Z7022,Z2164,Z2164⟩,⟨Z3077,(R Z7699 u89 89),Z3077,Z3077⟩,Z4486⟩,⟨⟨(R Z1409 u89 89),(R Z6342 u77 77),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2287 112),Z7167,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3335,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z5241,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1712,Z6725,Z1712,Z1712⟩,⟨(R u112 Z2480 112),(R Z7444 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3881⟩,⟨⟨(R Z560 u67 67),(R Z5733 u29 29),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z2009,Z6896,Z2009,Z2009⟩,⟨Z2876,(R Z7549 u82 82),Z2876,Z2876⟩,Z4218⟩,⟨⟨(R Z1015 u24 24),Z6081,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2197,(R Z7072 u77 77),Z2197,Z2197⟩,⟨(R (R (R (R Z3131 u29 29) u53 53) u57 57) u189 189),Z7755,(R (R (R (R Z3131 u29 29) u53 53) u57 57) u189 189),(R (R (R (R Z3131 u29 29) u53 53) u57 57) u189 189)⟩,(R Z4538 u29 29)⟩,⟨⟨(R u96 Z1445 96),(R Z6384 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2342 u101 101),(R (R Z7309 u82 82) u89 89),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3452,(R Z4850 u29 29)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u87 87),(R Z5380 u100 100),(R (R Z352 u67 67) u87 87),(R (R Z352 u67 67) u87 87)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z6769,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨Z2646,(R Z7470 u77 77),Z2646,Z2646⟩,(R Z4012 u100 100)⟩,⟨⟨Z622,(R Z5764 u100 100),Z622,Z622⟩,⟨(R u48 Z2041 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R Z7588 u83 83),Z2958,Z2958⟩,(R Z4276 u100 100)⟩,⟨⟨(R u23 (R u21 Z1164 21) 23),Z6145,(R u23 (R u21 Z1164 21) 23),(R u23 (R u21 Z1164 21) 23)⟩,⟨Z2225,(R Z7093 u82 82),Z2225,Z2225⟩,⟨Z3179,Z7827,Z3179,Z3179⟩,(R (R Z4588 u100 100) u127 127)⟩,⟨⟨(R u32 (R u22 Z1530 22) 32),(R Z6493 u89 89),(R u32 (R u22 Z1530 22) 32),(R u32 (R u22 Z1530 22) 32)⟩,⟨(R u48 Z2364 48),(R Z7331 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3543,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5066,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1601 96),Z6584,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3716⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5652 u127 127),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u37 Z1929 37),(R (R Z6807 u83 83) u89 89),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2768,(R (R Z7496 u82 82) u83 83),Z2768,Z2768⟩,(R Z4082 u100 100)⟩,⟨⟨Z768,Z5833,Z768,Z768⟩,⟨Z2131,(R Z6985 u89 89),Z2131,Z2131⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7624 u83 83),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z4442⟩,⟨⟨Z1368,(R (R Z6298 u77 77) u83 83),Z1368,Z1368⟩,⟨(R u48 Z2249 48),Z7138,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3234,Z4662⟩⟩,⟨⟨⟨Z247,Z5160,Z247,Z247⟩,⟨(R u96 Z1650 96),Z6684,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),(R (R Z7419 u77 77) u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3861⟩,⟨⟨Z522,(R (R Z5712 u29 29) u100 100),Z522,Z522⟩,⟨(R Z1974 u101 101),Z6842,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R (R (R Z2838 u87 87) u115 115) u127 127),(R Z7526 u82 82),(R (R (R Z2838 u87 87) u115 115) u127 127),(R (R (R Z2838 u87 87) u115 115) u127 127)⟩,Z4166⟩,⟨⟨(R u22 (R u2 Z895 2) 22),Z6016,(R u22 (R u2 Z895 2) 22),(R u22 (R u2 Z895 2) 22)⟩,⟨(R u74 Z2169 74),Z7028,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3082,(R Z7713 u89 89),Z3082,Z3082⟩,Z4498⟩,⟨⟨Z1413,(R (R Z6350 u82 82) u83 83),Z1413,Z1413⟩,⟨(R u37 Z2303 37),(R (R Z7293 u77 77) u82 82),(R u37 Z2303 37),(R u37 Z2303 37)⟩,Z3393,Z4722⟩⟩,⟨⟨⟨(R u23 Z308 23),(R Z5264 u29 29),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u2 Z1730 2),(R Z6735 u83 83),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2484 112),(R Z7449 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3885⟩,⟨⟨(R Z586 u10 10),(R (R Z5742 u29 29) u127 127),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z2021,(R Z6918 u82 82),Z2021,Z2021⟩,⟨Z2887,(R Z7555 u82 82),Z2887,Z2887⟩,Z4232⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z6096,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2203,(R Z7078 u77 77),Z2203,Z2203⟩,⟨Z3141,Z7764,Z3141,Z3141⟩,(R Z4554 u100 100)⟩,⟨⟨(R u96 Z1452 96),(R Z6400 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7315 u82 82),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3462,(R (R Z4858 u29 29) u127 127)⟩⟩,⟨⟨⟨(R Z378 u24 24),Z5393,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1821,Z6778,Z1821,Z1821⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7475 u77 77),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4022⟩,⟨⟨(R Z694 u10 10),(R Z5772 u100 100),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u48 Z2050 48),(R Z6953 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7594 u83 83),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4286⟩,⟨⟨(R u96 Z1245 96),Z6153,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2229,(R Z7098 u83 83),Z2229,Z2229⟩,⟨Z3184,Z7849,Z3184,Z3184⟩,Z4602⟩,⟨⟨(R u32 (R u22 Z1534 22) 32),(R Z6512 u89 89),(R u32 (R u22 Z1534 22) 32),(R u32 (R u22 Z1534 22) 32)⟩,⟨(R u112 Z2378 112),(R Z7348 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3615,Z4984⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z5072 u127 127),Z158,Z158⟩,⟨(R u32 Z1628 32),Z6600,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R Z7405 u77 77) u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3760⟩,⟨⟨(R u74 Z497 74),(R Z5657 u29 29),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u37 Z1934 37),(R Z6814 u83 83),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R Z2783 u86 86) u114 114),(R (R Z7500 u82 82) u83 83),(R (R Z2783 u86 86) u114 114),(R (R Z2783 u86 86) u114 114)⟩,Z4098⟩,⟨⟨(R Z774 u77 77),Z5869,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2136,Z6995,Z2136,Z2136⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z7632 u83 83),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩,Z4452⟩,⟨⟨Z1376,(R Z6322 u77 77),Z1376,Z1376⟩,⟨(R u48 Z2259 48),Z7153,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4676⟩⟩,⟨⟨⟨(R u22 Z263 22),(R Z5171 u127 127),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u96 Z1654 96),Z6696,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R (R Z7435 u77 77) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3873⟩,⟨⟨(R (R Z537 u3 3) u139 139),(R Z5719 u29 29),(R (R Z537 u3 3) u139 139),(R (R Z537 u3 3) u139 139)⟩,⟨(R u37 Z1978 37),Z6869,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R Z2864 u24 24),(R Z7532 u82 82),(R Z2864 u24 24),(R Z2864 u24 24)⟩,(R Z4186 u127 127)⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6028,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u74 Z2177 74),(R Z7055 u83 83),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3099,(R Z7718 u89 89),Z3099,Z3099⟩,(R (R Z4514 u29 29) u100 100)⟩,⟨⟨(R u32 Z1420 32),(R Z6363 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u37 Z2309 37),(R Z7298 u77 77),(R u37 Z2309 37),(R u37 Z2309 37)⟩,Z3399,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5343,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6742,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2516 113),(R Z7454 u77 77),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3978⟩,⟨⟨(R Z591 u10 10),(R (R Z5746 u29 29) u127 127),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z2025 u101 101),(R Z6936 u77 77),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2892,(R Z7563 u82 82),Z2892,Z2892⟩,Z4242⟩,⟨⟨(R u22 (R u21 Z1101 21) 22),(R Z6111 u77 77),(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨Z2209,(R (R Z7084 u82 82) u89 89),Z2209,Z2209⟩,⟨(R Z3155 u127 127),Z7778,(R Z3155 u127 127),(R Z3155 u127 127)⟩,(R Z4564 u100 100)⟩,⟨⟨Z1463,(R Z6416 u83 83),Z1463,Z1463⟩,⟨(R u48 Z2350 48),(R Z7322 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3467,Z4904⟩⟩,⟨⟨⟨Z383,(R Z5407 u127 127),Z383,Z383⟩,⟨Z1828,(R Z6786 u77 77),Z1828,Z1828⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R Z7480 u77 77),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,Z4038⟩,⟨⟨(R u74 Z715 74),(R (R Z5787 u100 100) u127 127),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u112 Z2070 112),(R Z6957 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,(R Z7600 u83 83),Z2985,Z2985⟩,Z4298⟩,⟨⟨(R (R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57) u153 153),Z6168,(R (R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57) u153 153),(R (R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57) u153 153)⟩,⟨Z2234,(R Z7103 u83 83),Z2234,Z2234⟩,Z3192,Z4614⟩,⟨⟨(R u96 Z1549 96),(R Z6528 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2388 112),Z7358,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3619,(R Z5006 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z5016 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u23 Z1577 23) 32),Z6549,(R u32 (R u23 Z1577 23) 32),(R u32 (R u23 Z1577 23) 32)⟩,⟨(R u48 Z2402 48),Z7379,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3672⟩,⟨⟨Z392,(R Z5599 u29 29),Z392,Z392⟩,⟨(R u37 Z1873 37),(R (R Z6795 u82 82) u89 89),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2734,(R Z7487 u77 77),Z2734,Z2734⟩,Z4054⟩,⟨⟨Z737,Z5800,Z737,Z737⟩,⟨Z2084,(R Z6966 u83 83),Z2084,Z2084⟩,⟨(R Z2996 u114 114),(R Z7613 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,(R Z4426 u29 29)⟩,⟨⟨Z1314,Z6253,Z1314,Z1314⟩,⟨Z2239,(R Z7121 u89 89),Z2239,Z2239⟩,Z3207,Z4634⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z5140 u29 29),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1643 96),Z6652,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R (R Z7410 u77 77) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3826⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z5665 u100 100),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1966,(R Z6830 u89 89),Z1966,Z1966⟩,⟨(R u23 Z2796 23),(R (R Z7517 u82 82) u89 89),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z4124⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5938,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z2158 u10 10),Z7017,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3054,(R Z7695 u89 89),Z3054,Z3054⟩,(R Z4474 u100 100)⟩,⟨⟨Z1405,(R Z6334 u77 77),Z1405,Z1405⟩,⟨(R u112 Z2275 112),Z7158,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3309 96) 112),Z4698⟩⟩,⟨⟨⟨Z288,(R Z5197 u29 29),Z288,Z288⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6718 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2477 112),(R (R Z7441 u77 77) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3878⟩,⟨⟨Z550,(R Z5727 u29 29),Z550,Z550⟩,⟨(R u37 Z1993 37),(R Z6887 u82 82),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2870,(R Z7546 u82 82),Z2870,Z2870⟩,(R Z4210 u29 29)⟩,⟨⟨Z999,Z6062,Z999,Z999⟩,⟨Z2189,(R (R Z7068 u77 77) u82 82),Z2189,Z2189⟩,⟨Z3105,Z7752,Z3105,Z3105⟩,(R Z4530 u29 29)⟩,⟨⟨(R u32 Z1432 32),(R Z6380 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u37 Z2315 37),(R Z7305 u77 77),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3437,(R Z4767 u127 127)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u87 87),(R Z5368 u29 29),(R (R Z347 u67 67) u87 87),(R (R Z347 u67 67) u87 87)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6765 u82 82),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7460 u77 77),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z4002⟩,⟨⟨(R u74 Z605 74),(R (R Z5752 u29 29) u127 127),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z2030,(R Z6944 u77 77),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R (R Z7582 u83 83) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4270 u29 29)⟩,⟨⟨(R u23 (R u21 Z1159 21) 23),Z6133,(R u23 (R u21 Z1159 21) 23),(R u23 (R u21 Z1159 21) 23)⟩,⟨Z2219,(R Z7090 u82 82),Z2219,Z2219⟩,⟨Z3165,Z7792,Z3165,Z3165⟩,(R Z4578 u100 100)⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6436 u83 83),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7328 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3515,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z5062 u29 29),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u32 (R u23 Z1581 23) 32),Z6568,(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,⟨(R u48 Z2407 48),Z7394,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3684⟩,⟨⟨Z404,(R (R Z5607 u29 29) u127 127),Z404,Z404⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R Z6800 u82 82),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z7492 u82 82) u83 83),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4074⟩,⟨⟨Z748,(R Z5815 u127 127),Z748,Z748⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6970 u83 83),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3006,(R Z7619 u83 83),Z3006,Z3006⟩,Z4434⟩,⟨⟨Z1360,Z6287,Z1360,Z1360⟩,⟨(R u48 Z2243 48),Z7128,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3223,Z4654⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z5146 u29 29),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u96 Z1647 96),Z6672,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R (R Z7416 u77 77) u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3831⟩,⟨⟨Z512,(R Z5706 u127 127),Z512,Z512⟩,⟨(R Z1971 u101 101),(R Z6835 u89 89),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2834 u115 115) u127 127),(R Z7522 u82 82),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,(R Z4150 u100 100)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5996,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u74 Z2166 74),Z7023,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3078,(R Z7700 u89 89),Z3078,Z3078⟩,Z4490⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R Z6346 u77 77),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2295,Z7168,Z2295,Z2295⟩,Z3337,Z4710⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z5247 u29 29),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1723,Z6726,Z1723,Z1723⟩,⟨(R u112 Z2481 112),(R Z7446 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3882⟩,⟨⟨(R Z562 u67 67),(R (R Z5737 u29 29) u127 127),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z2010,Z6897,Z2010,Z2010⟩,⟨Z2878,(R Z7550 u82 82),Z2878,Z2878⟩,Z4222⟩,⟨⟨Z1035,Z6084,Z1035,Z1035⟩,⟨Z2198,(R Z7073 u77 77),Z2198,Z2198⟩,⟨Z3137,Z7759,Z3137,Z3137⟩,(R Z4542 u29 29)⟩,⟨⟨(R u96 Z1446 96),(R Z6388 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z7310 u82 82),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3454,(R Z4851 u29 29)⟩⟩,⟨⟨⟨(R Z374 u24 24),(R (R Z5381 u100 100) u127 127),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6773,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2647,(R Z7471 u77 77),Z2647,Z2647⟩,Z4014⟩,⟨⟨(R (R (R (R Z643 u5 5) u9 9) u29 29) u141 141),(R Z5765 u100 100),(R (R (R (R Z643 u5 5) u9 9) u29 29) u141 141),(R (R (R (R Z643 u5 5) u9 9) u29 29) u141 141)⟩,⟨(R u48 Z2045 48),(R Z6949 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,(R Z7591 u83 83),Z2959,Z2959⟩,Z4278⟩,⟨⟨(R u23 Z1167 23),Z6148,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2226,(R Z7094 u82 82),Z2226,Z2226⟩,⟨Z3180,Z7828,Z3180,Z3180⟩,Z4590⟩,⟨⟨(R u32 Z1531 32),(R Z6495 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R Z7343 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3566,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5067,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1604 96),Z6588,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R (R Z7401 u77 77) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3719⟩,⟨⟨(R u65 Z447 65),(R (R Z5653 u29 29) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u37 Z1930 37),(R Z6808 u83 83),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2774,(R (R Z7497 u82 82) u83 83),Z2774,Z2774⟩,Z4086⟩,⟨⟨(R Z771 u77 77),(R Z5836 u127 127),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z2133,(R Z6987 u89 89),Z2133,Z2133⟩,⟨Z3029,(R Z7628 u83 83),Z3029,Z3029⟩,Z4444⟩,⟨⟨Z1369,(R (R Z6300 u77 77) u83 83),Z1369,Z1369⟩,⟨(R u48 Z2253 48),Z7140,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3235,Z4666⟩⟩,⟨⟨⟨(R u22 (R u2 Z259 2) 22),Z5163,(R u22 (R u2 Z259 2) 22),(R u22 (R u2 Z259 2) 22)⟩,⟨(R u96 Z1651 96),Z6686,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2467 48),(R (R Z7421 u77 77) u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3862⟩,⟨⟨Z531,(R (R Z5714 u29 29) u100 100),Z531,Z531⟩,⟨(R Z1975 u101 101),Z6843,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R (R (R Z2839 u87 87) u115 115) u127 127),(R Z7527 u82 82),(R (R (R Z2839 u87 87) u115 115) u127 127),(R (R (R Z2839 u87 87) u115 115) u127 127)⟩,Z4170⟩,⟨⟨(R u2 Z897 2),Z6018,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z2170,Z7030,Z2170,Z2170⟩,⟨Z3087,(R Z7714 u89 89),Z3087,Z3087⟩,Z4502⟩,⟨⟨(R u32 Z1414 32),(R (R Z6351 u82 82) u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u37 Z2304 37),(R (R Z7294 u77 77) u83 83),(R u37 Z2304 37),(R u37 Z2304 37)⟩,Z3394,Z4724⟩⟩,⟨⟨⟨Z309,(R Z5265 u29 29),Z309,Z309⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6737 u89 89),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2485 112),(R Z7450 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3886⟩,⟨⟨(R Z587 u10 10),(R Z5743 u29 29),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z2022,Z6927,Z2022,Z2022⟩,⟨Z2888,(R Z7557 u82 82),Z2888,Z2888⟩,Z4234⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z6100,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z2204,(R Z7080 u77 77),Z2204,Z2204⟩,⟨(R Z3152 u127 127),Z7766,(R Z3152 u127 127),(R Z3152 u127 127)⟩,(R Z4556 u100 100)⟩,⟨⟨(R u96 Z1456 96),(R (R Z6408 u83 83) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7316 u82 82),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3463,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R Z379 u24 24),Z5394,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1822,(R (R Z6779 u77 77) u82 82),Z1822,Z1822⟩,⟨Z2672,(R Z7476 u77 77),Z2672,Z2672⟩,Z4026⟩,⟨⟨Z695,(R Z5783 u100 100),Z695,Z695⟩,⟨(R u112 Z2058 112),(R Z6954 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7595 u83 83),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z4288⟩,⟨⟨(R u96 Z1247 96),Z6156,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2230,(R Z7100 u83 83),Z2230,Z2230⟩,⟨Z3189,Z7851,Z3189,Z3189⟩,Z4604⟩,⟨⟨(R u32 Z1535 32),(R Z6516 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R Z7351 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3616,Z4985⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z5077 u29 29),Z159,Z159⟩,⟨(R u32 Z1630 32),Z6632,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2432 112),(R (R Z7406 u77 77) u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3761⟩,⟨⟨(R u74 Z498 74),(R Z5658 u29 29),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1941,(R Z6815 u83 83),Z1941,Z1941⟩,⟨(R (R Z2785 u86 86) u114 114),(R (R Z7512 u82 82) u89 89),(R (R Z2785 u86 86) u114 114),(R (R Z2785 u86 86) u114 114)⟩,Z4106⟩,⟨⟨Z775,(R Z5872 u127 127),Z775,Z775⟩,⟨Z2139,Z6996,Z2139,Z2139⟩,⟨(R Z3049 u115 115),(R Z7688 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4454⟩,⟨⟨Z1378,(R Z6324 u77 77),Z1378,Z1378⟩,⟨(R u48 Z2260 48),Z7154,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4678⟩⟩,⟨⟨⟨(R u22 Z267 22),Z5173,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u96 Z1655 96),Z6700,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R (R Z7437 u77 77) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3874⟩,⟨⟨Z541,(R Z5720 u29 29),Z541,Z541⟩,⟨Z1987,Z6870,Z1987,Z1987⟩,⟨(R Z2865 u24 24),(R Z7533 u82 82),(R Z2865 u24 24),(R Z2865 u24 24)⟩,Z4190⟩,⟨⟨Z989,Z6029,Z989,Z989⟩,⟨(R u74 Z2180 74),Z7058,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3100,(R Z7728 u89 89),Z3100,Z3100⟩,(R (R Z4516 u29 29) u100 100)⟩,⟨⟨(R u32 Z1424 32),(R Z6365 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u37 Z2310 37),(R Z7300 u77 77),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3432,Z4733⟩⟩,⟨⟨⟨Z328,Z5347,Z328,Z328⟩,⟨Z1765,Z6743,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R Z7455 u77 77),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3982⟩,⟨⟨(R u74 Z593 74),(R Z5748 u29 29),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z2026 u101 101),(R Z6939 u77 77),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u113 Z2921 113),(R Z7566 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4246⟩,⟨⟨(R u22 (R u21 Z1102 21) 22),(R Z6114 u82 82),(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨Z2212,(R Z7085 u82 82),Z2212,Z2212⟩,⟨Z3156,Z7780,Z3156,Z3156⟩,(R Z4566 u100 100)⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6424 u83 83),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7323 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3508,(R Z4910 u29 29)⟩⟩,⟨⟨⟨Z385,(R Z5411 u127 127),Z385,Z385⟩,⟨Z1832,(R Z6787 u77 77),Z1832,Z1832⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z7482 u77 77),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,Z4042⟩,⟨⟨(R Z721 u77 77),(R (R Z5788 u100 100) u127 127),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u112 Z2071 112),(R Z6958 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,(R Z7601 u83 83),Z2988,Z2988⟩,Z4302⟩,⟨⟨(R (R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57) u153 153),(R Z6234 u77 77),(R (R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57) u153 153),(R (R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57) u153 153)⟩,⟨Z2235,(R Z7104 u83 83),Z2235,Z2235⟩,Z3193,(R Z4618 u127 127)⟩,⟨⟨(R u96 Z1557 96),(R Z6532 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),Z7360,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3620,(R Z5007 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23135 ok23135)
