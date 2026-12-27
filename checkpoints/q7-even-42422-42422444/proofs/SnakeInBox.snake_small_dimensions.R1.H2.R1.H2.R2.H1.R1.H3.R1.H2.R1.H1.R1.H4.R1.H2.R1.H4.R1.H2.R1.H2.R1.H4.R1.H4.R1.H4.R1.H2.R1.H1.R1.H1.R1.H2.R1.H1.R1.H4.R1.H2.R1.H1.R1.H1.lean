import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 91268994875406) (lf 90117)) (node (lf 131404458746023) (lf 1080977167783411747) (lf 137453047332946) (lf 131404458746023)) (node (lf 12249052440094493458444) (lf 6420241643651337650206) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361844068098088) (lf 9372026971011221946454) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 10671497359) (lf 3391821) (lf 11945787414) (lf 10671497359)) (node (lf 16443154597) (lf 8855220860888101011472) (lf 115456640647250) (lf 16443154597)) (node (lf 12470404365078758056002) (lf 6715425583125804515368) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 8855513644349823500462) (lf 141302814277654) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952629915) (lf 3506553) (lf 7453376403172240179226) (lf 981886983952629915)) (node (lf 855787295844221082) (lf 6715398552731947221016) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885015) (lf 8855274919476792344620) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 16375881844) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 30239724216359) (lf 1116979577059827742) (lf 134151559610406) (lf 30239724216359)) (node (lf 1450145) (lf 7379409283991684235292) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 9371864823832450269238) (lf 6376087639) (lf 6376087639)) (node (lf 1153061708313116862) (lf 141304022384758) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 4899151877) (lf 3309863) (lf 9530425358) (lf 4899151877)) (node (lf 7583703085) (lf 1144034160575987779) (lf 7453376416366379712562) (lf 7583703085)) (node (lf 61028197556239) (lf 8043591150937750011934) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925227) (lf 725164211797442572) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 3359067) (lf 1125997771565187094) (lf 97316511015053)) (node (lf 93694038668630720082395158) (lf 6198808653873847435288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262711230546) (lf 9371765736944066543656) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445818464106941382832) (lf 11006148641) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684861581) (lf 3359103) (lf 91270471270436) (lf 12684861581)) (node (lf 8389107741) (lf 6863008534118911098904) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 9372026947921477763116) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946297033705294348346) (lf 97867340365874) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 26940786663461) (lf 783720897659125804) (lf 909818392113397798) (lf 26940786663461)) (node (lf 1468216364308684866) (lf 7895963154052764991516) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967038111) (lf 8855337977568157040698) (lf 14967038111) (lf 14967038111)) (node (lf 3260675) (lf 7748371178268217606156) (lf 3260675) (lf 3260675)))) (node (node (node (lf 15944059559947) (lf 3375413) (lf 9224317870850037137422) (lf 15944059559947)) (node (lf 32439284441139) (lf 7895891089861657165840) (lf 7748542346939895201862) (lf 32439284441139)) (node (lf 131405532717199) (lf 9371783745845017919518) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722466349) (lf 141296773808142) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650343447) (lf 3342691) (lf 6125057707475405668378) (lf 30238650343447)) (node (lf 3825639449) (lf 7526983234382605828120) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 9371864816135868874792) (lf 65426915254355) (lf 65426915254355)) (node (lf 1675405039931916340) (lf 1044926383820439590) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 122606218076303) (lf 900799095143424016) (lf 11006820388) (lf 122606218076303)) (node (lf 4228309039) (lf 7600959361861928157208) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 7896107279136445759534) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034554964132026) (lf 1044946175029739594) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828759099802173604) (lf 1080959575597277230) (lf 1098969576463302694) (lf 828759099802173604)) (node (lf 14027399367) (lf 7600896313666168111132) (lf 14027399367) (lf 14027399367)) (node (lf 2105567) (lf 9372062984415078187066) (lf 2105567) (lf 2105567)) (node (lf 3293449) (lf 115458116829196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 112161729937549) (lf 3522881) (lf 891802890870751254) (lf 112161729937549)) (node (lf 64325524299827) (lf 7895918111459421437968) (lf 1044946172144058442) (lf 64325524299827)) (node (lf 5436448785) (lf 9298140884738121613342) (lf 5436448785) (lf 5436448785)) (node (lf 13503584177088541573166) (lf 1098966829294845966) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 50029859676187) (lf 3482023) (lf 9224119719063502241818) (lf 50029859676187)) (node (lf 1531963) (lf 7600815246673852039192) (lf 1531963) (lf 1531963)) (node (lf 118761685926086) (lf 6715425585324827770924) (lf 118761685926086) (lf 118761685926086)) (node (lf 66528440148023) (lf 13557309514) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319057) (lf 963853888912646168) (lf 9224317882944665042980) (lf 1319057)) (node (lf 9371806279240076607646) (lf 9371873814539030609944) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369941) (lf 9372080992216517935150) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606779068) (lf 1126027460996972648) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 846773498580074636) (lf 981886979388497978) (lf 130855172161606) (lf 846773498580074636)) (node (lf 99739700883462732043010058) (lf 9371927859933582409756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990887) (lf 8855392031758801862734) (lf 1990887) (lf 1990887)) (node (lf 3277079) (lf 945833992576483342) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3490079) (lf 747675610717143054) (lf 548875)) (node (lf 1071961176731410598) (lf 1144027563506122787) (lf 15570223208) (lf 1071961176731410598)) (node (lf 14832738507) (lf 7527046288075924013086) (lf 14832738507) (lf 14832738507)) (node (lf 132506789404873) (lf 9372026973210245202010) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124972175) (lf 3408207) (lf 15570108438) (lf 113810124972175)) (node (lf 31339772796951) (lf 8043618164838932889616) (lf 9224444009022999085138) (lf 31339772796951)) (node (lf 1522266157846519874) (lf 7896017203845363302440) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1974385) (lf 17247944726) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069837) (lf 3219847) (lf 8560199061995336056858) (lf 51129237069837)) (node (lf 1126003273486450842) (lf 7600842268271616311320) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564368537) (lf 8043681230626878980140) (lf 14564368537) (lf 14564368537)) (node (lf 1153058409375531192) (lf 1319030) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1324087979945549858) (lf 1144001175226703902) (lf 8560090982201348735014) (lf 1324087979945549858)) (node (lf 581699) (lf 7895918118056491204636) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 9371873831031705026614) (lf 6376054863) (lf 6376054863)) (node (lf 1056889) (lf 6567680478356856487948) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4899282969) (lf 3391789) (lf 8781451897892126474254) (lf 4899282969)) (node (lf 11879702701) (lf 1144046255204073507) (lf 891810590673649714) (lf 11879702701)) (node (lf 100949364644900102929465414) (lf 8855256897381701435422) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255299691) (lf 1157515273583230988) (lf 8255299691) (lf 8255299691))) (node (node (lf 7674638256168252850316) (lf 3375457) (lf 111058593857558) (lf 7674638256168252850316)) (node (lf 855785096552530086) (lf 7379400274593406222360) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832804051) (lf 7896044225443127574568) (lf 14832804051) (lf 14832804051)) (node (lf 16443662515) (lf 1044925284308811812) (lf 16443662515) (lf 16443662515))) (node (node (lf 17044242358287) (lf 3473791) (lf 8781397866791225835556) (lf 17044242358287)) (node (lf 16980091067) (lf 7822239225953552613400) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 6863008546213539004462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140443) (lf 1157536168196784198) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 7046766631) (lf 963864884028997667) (lf 945847189132427302) (lf 7046766631)) (node (lf 127007486189767) (lf 6641602571436743295004) (lf 127007486189767) (lf 127007486189767)) (node (lf 9371950412022486253726) (lf 8043708259921224646714) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326211) (lf 9224110704167666089996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 42333143965709) (lf 3359031) (lf 1098956382323769358) (lf 42333143965709)) (node (lf 1378133375436873762) (lf 9371630615761105649680) (lf 909835984299442246) (lf 1378133375436873762)) (node (lf 8191291231262545068174) (lf 7896107270340352737310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749316948012) (lf 10805690382) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1252030385236410391) (lf 3342697) (lf 7748371185964799000602) (lf 1252030385236410391)) (node (lf 8120639513) (lf 8043492068447412797464) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 9150512894450206359592) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706483601589) (lf 1157555957258895398) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 999887088878043278) (lf 963849490866135056) (lf 801730900873592868) (lf 999887088878043278)) (node (lf 8523341871) (lf 8855337958876459368472) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 9371864819434403758126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 1126010968322555978) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1044936280432255142) (lf 819754091852234787) (lf 111062620389426) (lf 1044936280432255142)) (node (lf 15638077641) (lf 9150422815860589019164) (lf 15638077641) (lf 15638077641)) (node (lf 2105565) (lf 8855401035659521736776) (lf 2105565) (lf 2105565)) (node (lf 3244301) (lf 134149814779916) (lf 3244301) (lf 3244301)))) (node (node (node (lf 25839664226315) (lf 3227975) (lf 1071946878649925654) (lf 25839664226315)) (node (lf 11363716797751741530148) (lf 9150341744470226436112) (lf 1126010965705195594) (lf 11363716797751741530148)) (node (lf 14027448525) (lf 6641602578033813061672) (lf 14027448525) (lf 14027448525)) (node (lf 132507192090799) (lf 1125988427059118094) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50029859659787) (lf 3277173) (lf 115459056353306) (lf 50029859659787)) (node (lf 67623924949019) (lf 8855193843688383250456) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 7600869300864496861228) (lf 5973401685) (lf 5973401685)) (node (lf 1684412239320891446) (lf 14094180434) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1351717) (lf 1116976278525206552) (lf 1125990074984267812) (lf 1351717)) (node (lf 1564861) (lf 9150548914451132366872) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 7822320306140008218676) (lf 8389369885) (lf 8389369885)) (node (lf 69827243663423) (lf 141303619682412) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 103365704188044) (lf 1080973869248479267) (lf 115462277578826) (lf 103365704188044)) (node (lf 120410416455883) (lf 6641584558137745408030) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257863) (lf 9371927887421373104206) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 1125977980355657742) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 2483134469) (lf 3227941) (lf 97866064740366) (lf 2483134469)) (node (lf 1071961176664227982) (lf 1117010363385823267) (lf 966764) (lf 1071961176664227982)) (node (lf 14832738445) (lf 6862972508620426952734) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803241) (lf 9372063014101892137072) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198828687) (lf 3277139) (lf 966678) (lf 113811198828687)) (node (lf 34638307680279) (lf 7896125277042280857616) (lf 1126027458379612264) (lf 34638307680279)) (node (lf 119861130461395) (lf 7379517376979811090472) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279995991730552880) (lf 10805788698) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10478164998020239958042) (lf 3342715) (lf 945840592062660634) (lf 10478164998020239958042)) (node (lf 4094124077) (lf 8855220865286147522584) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 9371864818334892130348) (lf 1794139) (lf 1794139)) (node (lf 69827377979483) (lf 17249026170) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12282306727) (lf 900812289283219496) (lf 801732001056309286) (lf 12282306727)) (node (lf 14228750536) (lf 9297870667660967264284) (lf 14228750536) (lf 14228750536)) (node (lf 6375989279) (lf 9371909859828724056118) (lf 6375989279) (lf 6375989279)) (node (lf 2105593) (lf 6051225687487578062860) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1188989886728962064) (lf 3359023) (lf 7748542316153569624078) (lf 1188989886728962064)) (node (lf 11879686313) (lf 1144050653250650147) (lf 909824989183164466) (lf 11879686313)) (node (lf 131405666967755) (lf 7527109338470707314718) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 17248124940) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295474329) (lf 3490145) (lf 1126015363751493654) (lf 14295474329)) (node (lf 104465954168998) (lf 8043483061248158040088) (lf 104465954168998) (lf 104465954168998)) (node (lf 16443416787) (lf 7527172394363048755240) (lf 16443416787) (lf 16443416787)) (node (lf 1126034063570387122) (lf 11140382753) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 52228882915343) (lf 711647908310794256) (lf 97867541135396) (lf 52228882915343)) (node (lf 12684992669) (lf 9150404799263056248856) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 9371765740242601426990) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067032763) (lf 141300532609094) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 89464347826477860678582308) (lf 819750794189783086) (lf 1044926380934758438) (lf 89464347826477860678582308)) (node (lf 15503794375) (lf 8043564128240474112028) (lf 15503794375) (lf 15503794375)) (node (lf 761945) (lf 9371909862027747311674) (lf 761945) (lf 761945)) (node (lf 3482023) (lf 8560036924712169029644) (lf 3482023) (lf 3482023)))) (node (node (node (lf 81000833945388945089052676) (lf 3473723) (lf 801725399422943254) (lf 81000833945388945089052676)) (node (lf 102266796671155) (lf 7895909104260166680592) (lf 945866979670638666) (lf 102266796671155)) (node (lf 8781650092016033906830) (lf 8043699237328807100446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1157522970298957838) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3244399) (lf 9224110711864247484442) (lf 1253401)) (node (lf 16711622839) (lf 9371657641756916432920) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 9150548923247225389096) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 1157562554328760358) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1318945) (lf 1080943082922860560) (lf 7453376408669798318116) (lf 1318945)) (node (lf 12819325087) (lf 7600977376260437671960) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 9298086850338686091310) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792889672658288700) (lf 1157559258746617938) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 59926672416805) (lf 963870381587218467) (lf 130853829984306) (lf 59926672416805)) (node (lf 50033081294923) (lf 7600977378459460927516) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777825) (lf 9372062992111659581512) (lf 1777825) (lf 1777825)) (node (lf 3408145) (lf 9224173754562449391628) (lf 3408145) (lf 3408145)))) (node (node (node (lf 43433863553039) (lf 3424585) (lf 11140382742) (lf 43433863553039)) (node (lf 103915996995749) (lf 7600833256674315042832) (lf 9224471026222716846154) (lf 103915996995749)) (node (lf 14027432137) (lf 6715398561528040243240) (lf 14027432137) (lf 14027432137)) (node (lf 132507191861423) (lf 270358) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10404368998033204142090) (lf 3252619) (lf 134150754304026) (lf 10404368998033204142090)) (node (lf 11585104751533025091610) (lf 6420241640352802766872) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385289) (lf 8855247897879028072492) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393817) (lf 15570575464) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10773132748219717271556) (lf 819741997224189982) (lf 1125990074984349732) (lf 10773132748219717271556)) (node (lf 2105535) (lf 9372062965723380514840) (lf 2105535) (lf 2105535)) (node (lf 14832853149) (lf 9372026952319524274228) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186097745982) (lf 1157559260625666158) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 34637770711055) (lf 1135017065582231619) (lf 134153975529546) (lf 34637770711055)) (node (lf 119860593524939) (lf 7527028273677414498334) (lf 119860593524939) (lf 119860593524939)) (node (lf 15503777959) (lf 9372062995410194464846) (lf 15503777959) (lf 15503777959)) (node (lf 3277083) (lf 90169483231246) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 13288915086) (lf 3162407) (lf 127552879132686) (lf 13288915086)) (node (lf 3288719377) (lf 1144031961552699459) (lf 137454926381166) (lf 3288719377)) (node (lf 44535523106831) (lf 8043564129339985739806) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117024664621465768) (lf 137449759055994) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 3288473615) (lf 3424597) (lf 1044932977064558614) (lf 3288473615)) (node (lf 65424633258007) (lf 9372026932528314974224) (lf 9224471046013926146158) (lf 65424633258007)) (node (lf 1744981) (lf 8043600163634562908200) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 1071945232335880218) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684861595) (lf 3441021) (lf 9003083049351756234778) (lf 12684861595)) (node (lf 4094074909) (lf 6715425574329711493144) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 9150566939844758159404) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243630683) (lf 1157540564901183538) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 15503581351) (lf 1116985074618007587) (lf 7748542329347709157414) (lf 15503581351)) (node (lf 1630279) (lf 6715371533333206204444) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 9372062982216054931510) (lf 17114587355) (lf 17114587355)) (node (lf 3195139) (lf 6125057699778824273932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1812062219) (lf 3195187) (lf 8560235084195285319694) (lf 1812062219)) (node (lf 16174686377) (lf 6198790635077291409424) (lf 1125997771565662258) (lf 16174686377)) (node (lf 131405532717255) (lf 8043618172535514284062) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722712109) (lf 1071945231396356108) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14228357272) (lf 3195235) (lf 1099009158747635734) (lf 14228357272)) (node (lf 3825655849) (lf 6641539518842936737816) (lf 3825655849) (lf 3825655849)) (node (lf 16443482325) (lf 8043681228427855724584) (lf 16443482325) (lf 16443482325)) (node (lf 66528305913909) (lf 1157522971909570598) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 52231030431767) (lf 783705503086960656) (lf 127554355527716) (lf 52231030431767)) (node (lf 4228341815) (lf 7600896311467144855576) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 9371783754641110941742) (lf 122610245066907) (lf 122610245066907)) (node (lf 138004481663163) (lf 1126008769299300422) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128104984289447) (lf 927837185984978990) (lf 91267384836134) (lf 128104984289447)) (node (lf 5436416071) (lf 7896026204447548293148) (lf 5436416071) (lf 5436416071)) (node (lf 106390194915959185433296928) (lf 9371927876426256826426) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178761) (lf 9224119711366920847372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112711552868493) (lf 3408193) (lf 1125984577425457174) (lf 112711552868493)) (node (lf 1482805) (lf 6420178585559972954128) (lf 9224317903835385970762) (lf 1482805)) (node (lf 7583965263) (lf 8855401012569777553438) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574767) (lf 1157552657113350158) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118759605141657) (lf 3375473) (lf 747682207786909722) (lf 118759605141657)) (node (lf 12416524441) (lf 6715371531134182948888) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 9372062974519473537064) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135041812513849524) (lf 17248436274) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 270353) (lf 1134986279256612880) (lf 909817292601770020) (lf 270353)) (node (lf 17114325175) (lf 8043708241229526974488) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 9298122879135705120814) (lf 6241869901) (lf 6241869901)) (node (lf 139104664395965) (lf 1071984265468428392) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11068532865974057410572) (lf 1135007169977540662) (lf 111063962566726) (lf 11068532865974057410572)) (node (lf 50033081278475) (lf 8043735265026314502172) (lf 50033081278475) (lf 50033081278475)) (node (lf 876611) (lf 9371900864724097204300) (lf 876611) (lf 876611)) (node (lf 3522833) (lf 8781596011980690964492) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9961448981879765196810) (lf 3260747) (lf 1071947978161569814) (lf 9961448981879765196810)) (node (lf 16443154611) (lf 9150359758868735950864) (lf 1044950570190569554) (lf 16443154611)) (node (lf 14027399313) (lf 8855220874082240544808) (lf 14027399313) (lf 14027399313)) (node (lf 140203773452463) (lf 108862456250390) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120407194837147) (lf 3375481) (lf 7748434236359582302234) (lf 120407194837147)) (node (lf 105015911276699) (lf 7600833261072361553944) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 7896026213243641315372) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943320) (lf 2105452) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11544101029) (lf 963857187447529502) (lf 115459861659686) (lf 11544101029)) (node (lf 2105533) (lf 6420178592157042720796) (lf 2105533) (lf 2105533)) (node (lf 16980353229) (lf 7822320307239519846454) (lf 16980353229) (lf 16980353229)) (node (lf 140203773386943) (lf 141303619698804) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11142328850567662002190) (lf 1135019264605519939) (lf 14093746258) (lf 11142328850567662002190)) (node (lf 1679437) (lf 8855193846986918133790) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 9298140915524447191126) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 8781388847497343172622) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 6567788565847425204238) (lf 286725)) (node (lf 131403384938639) (lf 1080977167783411779) (lf 15570141288) (lf 131403384938639)) (node (lf 12249124504285802504204) (lf 6641602572536254922782) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1621357445551554600) (lf 9298276023513268551766) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 11745239183) (lf 3457357) (lf 13288128534) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 7896026197850478526480) (lf 1126015363751706706) (lf 9002857885867424759972)) (node (lf 12470404365078758056002) (lf 7379508369780556333096) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9372026984762365821102) (lf 17247862806) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 119859250954395) (lf 3539321) (lf 891797395863027738) (lf 119859250954395)) (node (lf 1126004373065261234) (lf 6862972505321892069400) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384921) (lf 9297996777246626889772) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410180968664) (lf 16375619700) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10846928735012546469922) (lf 1116979577060089886) (lf 11141038118) (lf 10846928735012546469922)) (node (lf 2105521) (lf 7526983236581629083676) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 7896134305132256542774) (lf 6376087631) (lf 6376087631)) (node (lf 2105473) (lf 6051171644292049518604) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751668241) (lf 3326247) (lf 137448483930126) (lf 2751668241)) (node (lf 3288670225) (lf 1117024657037197379) (lf 8560181060790966075442) (lf 3288670225)) (node (lf 52232104501263) (lf 6863008537417445982238) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449976939) (lf 693631317086257164) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 3391835) (lf 909835981346619414) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 6346382606463792283672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1531287651155091538) (lf 7379535391378320605224) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1153054011328954544) (lf 11007172644) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14832345229) (lf 3383707) (lf 6567788577942053109796) (lf 14832345229)) (node (lf 12685107381) (lf 7379517368183718068248) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 9372062976718496792620) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306040904549089338) (lf 141299190513714) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 2751782949) (lf 837764093187670060) (lf 9224281855247157641254) (lf 2751782949)) (node (lf 1468220762355195970) (lf 8043537106642709839900) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114587343) (lf 9150485882748046737466) (lf 17114587343) (lf 17114587343)) (node (lf 3285391) (lf 8781388846397831544844) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42332338626571) (lf 3391797) (lf 1071934784022609934) (lf 42332338626571)) (node (lf 11289668611578937106466) (lf 8043465042451602014224) (lf 8560199086184591867974) (lf 11289668611578937106466)) (node (lf 131406606491847) (lf 7527172388865490616350) (lf 131406606491847) (lf 131406606491847)) (node (lf 68726792233005) (lf 1157515273717448718) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836387863) (lf 3178857) (lf 90170288537626) (lf 47830836387863)) (node (lf 8120639541) (lf 7600770210677578252312) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 7822347321140702724136) (lf 48934106587159) (lf 48934106587159)) (node (lf 1675407238955171892) (lf 1157552658723962918) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 122608365592731) (lf 927820693310300176) (lf 137449960325156) (lf 122608365592731)) (node (lf 4228309023) (lf 7822320290746845429784) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 8043681231726390607918) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 1157555959674814538) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8560118009301034123428) (lf 1135002771931029550) (lf 9224471006431507546150) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 7822257242551085383708) (lf 14564270279) (lf 14564270279)) (node (lf 1826977) (lf 8855365006862502707272) (lf 1826977) (lf 1826977)) (node (lf 3326217) (lf 127552744914956) (lf 3326217) (lf 3326217)))) (node (node (node (lf 112161730035853) (lf 3547567) (lf 909817289648668694) (lf 112161730035853)) (node (lf 64324987412517) (lf 8043492064049366286352) (lf 9224416983027188301898) (lf 64324987412517)) (node (lf 7583965257) (lf 9371927861033094037534) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666798638) (lf 1157559254183215118) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50029725442059) (lf 3506545) (lf 97866870046746) (lf 50029725442059)) (node (lf 33539064487963) (lf 7822176175558769311768) (lf 33539064487963) (lf 33539064487963)) (node (lf 122060287959238) (lf 6862999537914772619308) (lf 122060287959238) (lf 122060287959238)) (node (lf 69826975031351) (lf 13557047370) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 1080947480969109528) (lf 9224416962136467374116) (lf 303139)) (node (lf 516157) (lf 7896161310237346398232) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 7379517383576880857140) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609204125884) (lf 1157562558757945448) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103365905588388) (lf 918844280247222307) (lf 134153707094086) (lf 103365905588388)) (node (lf 99740291179273090748661770) (lf 9372026939125384740892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990891) (lf 8855401038958056620110) (lf 1990891) (lf 1990891)) (node (lf 3293463) (lf 1044913185855029262) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1161964990027087876) (lf 3522847) (lf 8781397854696597929998) (lf 1161964990027087876)) (node (lf 1071953480082833550) (lf 1144027563506122819) (lf 137454523727976) (lf 1071953480082833550)) (node (lf 13758980237) (lf 7600833264370896437278) (lf 13758980237) (lf 13758980237)) (node (lf 136904835915977) (lf 9298276025712291807322) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198713999) (lf 3457359) (lf 884758) (lf 113811198713999)) (node (lf 31339772698647) (lf 7896107262643771342864) (lf 1098993765719113810) (lf 31339772698647)) (node (lf 120410953392339) (lf 8043591156435308150824) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946281) (lf 141304022384662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51131384569883) (lf 3244411) (lf 909811794372542490) (lf 51131384569883)) (node (lf 1126004372998078618) (lf 7822203197156533583896) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885001) (lf 8855337969871575646252) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 2105462) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1324087980348203042) (lf 1144001175226966046) (lf 801732000385220646) (lf 1324087980348203042)) (node (lf 614467) (lf 8043492070646436053020) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 9371900852629469298742) (lf 8523604055) (lf 8523604055)) (node (lf 1056881) (lf 747674506507763724) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1188989885655154692) (lf 3440941) (lf 801718806916775950) (lf 1188989885655154692)) (node (lf 11879702697) (lf 1144046255204073539) (lf 9224263847445717893170) (lf 11879702697)) (node (lf 100948774286038799349235726) (lf 9150404802561591132190) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960523) (lf 747686058225090572) (lf 7449960523) (lf 7449960523))) (node (node (lf 936845490254913678) (lf 3408225) (lf 1071972167417741334) (lf 936845490254913678)) (node (lf 855785096552530086) (lf 7526974227183351070744) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832804051) (lf 8043618178033072422952) (lf 14832804051) (lf 14832804051)) (node (lf 16846315731) (lf 1157559255659610148) (lf 16846315731) (lf 16846315731))) (node (node (lf 34636696870935) (lf 3506559) (lf 9002758795676143108132) (lf 34636696870935)) (node (lf 12685058221) (lf 7896026202248525037592) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 7600878309163263246382) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067229371) (lf 945864784204152902) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 7046766629) (lf 1080958476085649452) (lf 9224317884044176670758) (lf 7046766629)) (node (lf 13893181639) (lf 7600833263271384809500) (lf 13893181639) (lf 13893181639)) (node (lf 778333) (lf 8043735281518988918842) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 91268860657676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217707533) (lf 3522871) (lf 1125977980356444174) (lf 42334217707533)) (node (lf 102816619602099) (lf 5829873768000938803216) (lf 9224281872839343685702) (lf 102816619602099)) (node (lf 8781587041621250719886) (lf 8043681222930297585694) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 110016824881924623630434348) (lf 9530515470) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1252047977422454807) (lf 3178861) (lf 8781388854094412939290) (lf 1252047977422454807)) (node (lf 12416639157) (lf 8855148807692109463576) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 7896161319033439420456) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028053) (lf 1157559255793827878) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 999903581619609754) (lf 963849490866397200) (lf 8781451909986754379812) (lf 999903581619609754)) (node (lf 8523341855) (lf 9150485864056349065240) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 7896134300734210031662) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1157552661676752978) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1044936280432255140) (lf 963869282075574307) (lf 115460666966066) (lf 1044936280432255140)) (node (lf 15638143177) (lf 9297996768450533867548) (lf 15638143177) (lf 15638143177)) (node (lf 1810593) (lf 9150548940839411433544) (lf 1810593) (lf 1810593)) (node (lf 3293453) (lf 9396207628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 43431850270731) (lf 3260743) (lf 1098968476816801814) (lf 43431850270731)) (node (lf 11363716799950966136868) (lf 6641602564839673528336) (lf 9003083075740035301450) (lf 11363716799950966136868)) (node (lf 14027448521) (lf 7379472340983537303592) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735783) (lf 141297579147286) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738740763) (lf 3309941) (lf 127553684439066) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 9150341748868272947224) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401673) (lf 7822230229749414133804) (lf 5973401673) (lf 5973401673)) (node (lf 1684415537855774774) (lf 14093918290) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 29139809902597) (lf 711654507528044572) (lf 1071946879187402788) (lf 29139809902597)) (node (lf 1564857) (lf 9371909843336049639448) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 7896107282434980642868) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227999) (lf 17247944812) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 846773498580074636) (lf 1080973869248479299) (lf 127556905664586) (lf 846773498580074636)) (node (lf 129207314784459) (lf 6715371534432717832222) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257831) (lf 9150666037728258162766) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 6051225688587089690638) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1368207) (lf 3260709) (lf 108861181181966) (lf 1368207)) (node (lf 1450033) (lf 1117010363385823299) (lf 16778215532) (lf 1450033)) (node (lf 990906280989769868) (lf 7379481342685233922078) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132506789159081) (lf 9372081028500401651824) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354318991) (lf 3293523) (lf 16778215446) (lf 927837191354318991)) (node (lf 65425170161715) (lf 9371864802941729341456) (lf 9224444021117626990696) (lf 65425170161715)) (node (lf 133055269994707) (lf 7600878305864728363048) (lf 133055269994707) (lf 133055269994707)) (node (lf 111225898279994892218925104) (lf 17248239642) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 85837127663781805736280076) (lf 3375485) (lf 9224317877447106904090) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 9150368770466037219352) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978131) (lf 8043708252224643252268) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827377979451) (lf 891810593559330866) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127005875314855) (lf 963862685005709347) (lf 9224173768856100552742) (lf 127005875314855)) (node (lf 1671368) (lf 9371657643955939688476) (lf 1671368) (lf 1671368)) (node (lf 8523603999) (lf 9150666024534118629430) (lf 8523603999) (lf 8523603999)) (node (lf 2105585) (lf 6125012663782550487052) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1006739467) (lf 3457327) (lf 8560199055398266290190) (lf 1006739467)) (node (lf 11879686289) (lf 1144050653250650179) (lf 9224281861844227407922) (lf 11879686289)) (node (lf 114912858300559) (lf 7600896314765679738910) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 891801246301208588) (lf 16846250187) (lf 16846250187))) (node (node (lf 14295670937) (lf 3514795) (lf 1071984262045827094) (lf 14295670937)) (node (lf 104465887019174) (lf 6198817661073102192664) (lf 104465887019174) (lf 104465887019174)) (node (lf 16443449557) (lf 7600959370658021179432) (lf 16443449557) (lf 16443449557)) (node (lf 2007157) (lf 11141390374) (lf 2007157) (lf 2007157))) (node (node (lf 52231030431771) (lf 711647910458277904) (lf 108862657576996) (lf 52231030431771)) (node (lf 16980091053) (lf 9297978751853001097240) (lf 16980091053) (lf 16980091053)) (node (lf 121510733373595) (lf 7600896323561772761134) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578857179) (lf 1157555959406379078) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 97318121824421) (lf 900815587818102830) (lf 9224416963235979001894) (lf 97318121824421)) (node (lf 14430101703) (lf 6862999529118679597084) (lf 14430101703) (lf 14430101703)) (node (lf 1056861) (lf 8855419042361449857082) (lf 1056861) (lf 1056861)) (node (lf 3514795) (lf 747674511205515276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 945840589646282774) (lf 81000834017446539126980612)) (node (lf 133053122248883) (lf 8043483056850111528976) (lf 8781596046065551425610) (lf 133053122248883)) (node (lf 1712209) (lf 9371864810638310735902) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 891801246435426318) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5972893719) (lf 3285391) (lf 91269800181786) (lf 5972893719)) (node (lf 12416622761) (lf 6346436649659320827928) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151174) (lf 9298140890235679752232) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135043461982863572) (lf 11945787425) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 270367) (lf 1116971880478433296) (lf 891802894092255268) (lf 270367)) (node (lf 17114325179) (lf 9371864807339775852568) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 9371873826633658515502) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 115459526410322) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33538124849165) (lf 1116992771199516707) (lf 134152364916786) (lf 33538124849165)) (node (lf 58829979623499) (lf 8043699236229295472668) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105553) (lf 9372081006510169096264) (lf 2105553) (lf 2105553)) (node (lf 3440913) (lf 7453376395475658784780) (lf 3440913) (lf 3440913)))) (node (node (node (lf 25840603750411) (lf 3162443) (lf 945847186716147734) (lf 25840603750411)) (node (lf 12685058227) (lf 7895981161854204739600) (lf 1126010965705277514) (lf 12685058227)) (node (lf 16174948557) (lf 7379481348182792060968) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485263) (lf 1318934) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10404369013426366930954) (lf 3277175) (lf 10335731738) (lf 10404369013426366930954)) (node (lf 103916399648923) (lf 6641602569237720039448) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901717) (lf 9150395803058917769260) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393785) (lf 15570313320) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773132750418740527108) (lf 837756396606275614) (lf 97867675353126) (lf 10773132750418740527108)) (node (lf 1548473) (lf 9372080980121890029592) (lf 1548473) (lf 1548473)) (node (lf 14832804045) (lf 7379535399074901999670) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711701987074490430) (lf 130852689199214) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 61026049777679) (lf 1144024264971190339) (lf 13556957258) (lf 61026049777679)) (node (lf 128656686547147) (lf 7822176178857304195102) (lf 128656686547147) (lf 128656686547147)) (node (lf 1071984270166769830) (lf 9372081009808703979598) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3293467) (lf 7305649321597894688782) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1677860869) (lf 3211559) (lf 9530343438) (lf 1677860869)) (node (lf 7583703087) (lf 1080983764853276707) (lf 16375529588) (lf 7583703087)) (node (lf 52232104534087) (lf 8855220868584682405918) (lf 52232104534087) (lf 52232104534087)) (node (lf 1080992019110232232) (lf 725157614727577612) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5435957263) (lf 3539285) (lf 97863783038998) (lf 5435957263)) (node (lf 34638307581975) (lf 9298275985030361579536) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610195) (lf 8855256902879259574312) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731804368) (lf 1157559254988521498) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14832345243) (lf 3473789) (lf 1071941381629263898) (lf 14832345243)) (node (lf 8389107765) (lf 7379508360984463310872) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 9298140892434703007788) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243630651) (lf 1157552659529269298) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 15503646887) (lf 1116985074618228776) (lf 8560199068592405823526) (lf 15503646887)) (node (lf 47834058006599) (lf 6862945485923151052828) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 9372080996614564446262) (lf 14967070879) (lf 14967070879)) (node (lf 3219847) (lf 90169349013516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033287691) (lf 3277107) (lf 945833994321805326) (lf 5033287691)) (node (lf 16174686353) (lf 6346364587667236257808) (lf 9224443991430813040690) (lf 16174686353)) (node (lf 113813078204559) (lf 8855274911780210950174) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792478765) (lf 1157559254048997388) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14228553880) (lf 3228003) (lf 130849803452438) (lf 14228553880)) (node (lf 3825655833) (lf 6715326495137909162008) (lf 3825655833) (lf 3825655833)) (node (lf 1810645) (lf 9150485872852442087464) (lf 1810645) (lf 1810645)) (node (lf 68727329169461) (lf 891803996489564198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550798350) (lf 783705504496336912) (lf 11006738468) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 7896044216647034552344) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 7527172397661583638574) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134042) (lf 1157562556476244038) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 128105521160359) (lf 963865983540641827) (lf 1125991174495895590) (lf 128105521160359)) (node (lf 5973286983) (lf 9371765730346996776988) (lf 5973286983) (lf 5973286983)) (node (lf 1827037) (lf 9150666026733141884986) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 97865930522636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112711552966797) (lf 3440961) (lf 747687700647411734) (lf 112711552966797)) (node (lf 31339638579237) (lf 6862900443329807499280) (lf 1044946171472969802) (lf 31339638579237)) (node (lf 5436465169) (lf 9371909846634584522782) (lf 5436465169) (lf 5436465169)) (node (lf 62129856700463) (lf 88520216379406) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269787) (lf 3408241) (lf 8781397861293667696666) (lf 1269787)) (node (lf 16711622825) (lf 6862945483724127797272) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176198) (lf 9372080988917983051816) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1135043461982617780) (lf 13288128545) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1319071) (lf 1143993478645571600) (lf 9224281854147646013476) (lf 1319071)) (node (lf 12819226783) (lf 8855364980474223640600) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 9371909855430677545006) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975708) (lf 1157555961688080488) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 90673421238059478307602444) (lf 1144014369366392867) (lf 115462009143366) (lf 90673421238059478307602444)) (node (lf 58829174300683) (lf 8855419025868775440412) (lf 58829174300683) (lf 58829174300683)) (node (lf 876579) (lf 9372026965513663807564) (lf 876579) (lf 876579)) (node (lf 3162391) (lf 747675606019391502) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9961593097067841052682) (lf 3293515) (lf 1098969576328445974) (lf 9961593097067841052682)) (node (lf 12416622757) (lf 9297933711458680799248) (lf 9224416987425234813010) (lf 12416622757)) (node (lf 16174948497) (lf 9150368779262130241576) (lf 16174948497) (lf 16174948497)) (node (lf 140203773255855) (lf 111061479538710) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120409073885339) (lf 3408249) (lf 8781451904489196240922) (lf 120409073885339)) (node (lf 138001528610995) (lf 7895981166252251250712) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 9371765739143089799212) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 15973228654) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12080971941) (lf 963857187447791646) (lf 127554489745446) (lf 12080971941)) (node (lf 1515697) (lf 6641539521041959993372) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 8855337975369133785142) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118554334) (lf 1126034058066739316) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 91277957943850287122137102) (lf 954876376337989699) (lf 130855977467986) (lf 91277957943850287122137102)) (node (lf 59928820162635) (lf 9150341752166807830558) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 9371927891819419615318) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 9002749776382260445198) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548869) (lf 3440927) (lf 7748380186566983991310) (lf 548869)) (node (lf 131404458745999) (lf 1117005965339246659) (lf 130857453863016) (lf 131404458745999)) (node (lf 14027432139) (lf 6862963501421172195358) (lf 14027432139) (lf 14027432139)) (node (lf 1621361843598065704) (lf 9372081014206750490710) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 13892722831) (lf 3490125) (lf 13556596758) (lf 13892722831)) (node (lf 1499191) (lf 9150404794865009737744) (lf 9003083080138081812562) (lf 1499191)) (node (lf 1522263958689046594) (lf 7600869298665473605672) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9372026984762097385646) (lf 141303619682326) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 119859250970779) (lf 3187075) (lf 891797396534116378) (lf 119859250970779)) (node (lf 9224227824150620029082) (lf 7379481339386699038744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 9371783753541599313964) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410180968632) (lf 17248977012) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10846928735012546469922) (lf 1134993975837745182) (lf 137450094542886) (lf 10846928735012546469922)) (node (lf 2105505) (lf 7600770212876601507868) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 8855364996966898057270) (lf 8523604059) (lf 8523604059)) (node (lf 1056895) (lf 6124958620587021942796) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4899151889) (lf 3457321) (lf 8560090969007209201678) (lf 4899151889)) (node (lf 7583703081) (lf 1135039055815114787) (lf 891810590002561074) (lf 7583703081)) (node (lf 61028197523471) (lf 7896026205547059920926) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255283307) (lf 1157509776025010188) (lf 8255283307) (lf 8255283307))) (node (node (lf 792721505079378060) (lf 3490139) (lf 945866977925742614) (lf 792721505079378060)) (node (lf 101717107957927) (lf 6420169582758764707864) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531287651155116117) (lf 7600896320263237877800) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 16846332147) (lf 11006910500) (lf 16846332147) (lf 16846332147))) (node (node (lf 8117414157133615939724) (lf 3408255) (lf 7748380198661611896868) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 7527091320773662916632) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 9372080991117006307372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204713140467) (lf 1157562555134066738) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 57727112241189) (lf 900814488306286627) (lf 945847188461338662) (lf 57727112241189)) (node (lf 1468220762757849154) (lf 9150341751067296202780) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14966972575) (lf 8043699252721969889338) (lf 14966972575) (lf 14966972575)) (node (lf 3293443) (lf 9002749775282748817420) (lf 3293443) (lf 3293443)))) (node (node (node (lf 15944059559941) (lf 3424565) (lf 1125977980356362254) (lf 15944059559941)) (node (lf 1378131176279400482) (lf 8855121781696298680336) (lf 909835983628353606) (lf 1378131176279400482)) (node (lf 131405532684431) (lf 7600959365160463040542) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408012) (lf 747686058359308302) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 47832447000599) (lf 3211625) (lf 7305649328194964455450) (lf 47832447000599)) (node (lf 3825541145) (lf 7822131139562495524888) (lf 3825541145) (lf 3825541145)) (node (lf 48934106488855) (lf 7896134297435675148328) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 141298385125414) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122608365592719) (lf 927820693310562320) (lf 7453286336677250744356) (lf 122608365592719)) (node (lf 8523341879) (lf 7896107267041817853976) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 8855337970971087274030) (lf 138003407855771) (lf 138003407855771)) (node (lf 9372076526007534436538) (lf 1157559258209747018) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1044931881915957412) (lf 1144009971319816227) (lf 1125991174495977510) (lf 1044931881915957412)) (node (lf 15638012103) (lf 8043618171436002656284) (lf 15638012103) (lf 15638012103)) (node (lf 1810649) (lf 9150512912042392404040) (lf 1810649) (lf 1810649)) (node (lf 3178765) (lf 9396125708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 918828892453732493) (lf 3162439) (lf 945846087204503574) (lf 918828892453732493)) (node (lf 11363464596172608782372) (lf 7895963147455695224848) (lf 1071967769371443274) (lf 11363464596172608782372)) (node (lf 5436416017) (lf 9372026940224896368670) (lf 5436416017) (lf 5436416017)) (node (lf 13503584176538449985582) (lf 88520216461326) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50031738724379) (lf 3539313) (lf 108861986488346) (lf 50031738724379)) (node (lf 34638576115739) (lf 7895963151853741735960) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060220809414) (lf 7379508371979579588652) (lf 122060220809414) (lf 122060220809414)) (node (lf 1684415537923154006) (lf 17248632906) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 319523) (lf 1080947480969371672) (lf 1071946878650515492) (lf 319523)) (node (lf 1056829) (lf 8043744270026546003992) (lf 1056829) (lf 1056829)) (node (lf 8389369933) (lf 9371765743541136310324) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 130852689133676) (lf 2089087) (lf 2089087))) (node (node (lf 96768634421388) (lf 927851479636181027) (lf 13288521798) (lf 96768634421388)) (node (lf 99740291233316286277107722) (lf 6346436652957855711262) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16242262246) (lf 9150548944137946316878) (lf 16242262246) (lf 16242262246)) (node (lf 3326231) (lf 1071934784021905422) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 106501) (lf 3178789) (lf 747675611388231694) (lf 106501)) (node (lf 1071961176731410574) (lf 1117009263874179107) (lf 15972810860) (lf 1071961176731410574)) (node (lf 121509793849485) (lf 8043555122140730982430) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608430249) (lf 9372063002007264231514) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892837519) (lf 3195219) (lf 15972810774) (lf 13892837519)) (node (lf 65424767508503) (lf 9150485859658302554128) (lf 9224471030620763357266) (lf 65424767508503)) (node (lf 133605361361107) (lf 9150395800859894513704) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129722695761) (lf 738678859909857306) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10478020867438799962124) (lf 3277179) (lf 8781596019677272358938) (lf 10478020867438799962124)) (node (lf 1548349) (lf 7895990173451506008088) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 9150485875051465343020) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 16778535034) (lf 2056315) (lf 2056315))) (node (node (lf 100617059377319) (lf 783718697226534947) (lf 8781451911086266007590) (lf 100617059377319)) (node (lf 680003) (lf 8855148809891132719132) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 8855401025763917086774) (lf 6376054815) (lf 6376054815)) (node (lf 2105599) (lf 9395421196) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188989886728896516) (lf 3457325) (lf 7453376396575170412558) (lf 1188989886728896516)) (node (lf 11879702673) (lf 1135043453861691427) (lf 8560199075189475590194) (lf 11879702673)) (node (lf 100949364644900102929432590) (lf 9371765731446508404766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255266891) (lf 10805673996) (lf 8255266891) (lf 8255266891))) (node (node (lf 936845490254913676) (lf 3440993) (lf 1098993765584617494) (lf 936845490254913676)) (node (lf 104465954169010) (lf 7600761203478323494936) (lf 104465954169010) (lf 104465954169010)) (node (lf 16443416787) (lf 8855274917277769089064) (lf 16443416787) (lf 16443416787)) (node (lf 16846315699) (lf 141298250989604) (lf 16846315699) (lf 16846315699))) (node (node (lf 52228882915351) (lf 3539327) (lf 747687706016137252) (lf 52228882915351)) (node (lf 12685058205) (lf 8043600154838469885976) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 7896026214343152943150) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067163867) (lf 1157552660871446598) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7046832169) (lf 1135001672419401772) (lf 1044926380263669798) (lf 7046832169)) (node (lf 127008023060679) (lf 8043555121041219354652) (lf 127008023060679) (lf 127008023060679)) (node (lf 778321) (lf 8043744288718243676218) (lf 778321) (lf 778321)) (node (lf 3416479) (lf 6567788564747913576460) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 3359035) (lf 747682203089190934) (lf 42334217805837)) (node (lf 133602945179827) (lf 6862891436130552741904) (lf 9224317901636362715206) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 9150485867354883948574) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845393964) (lf 17248141326) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1252047979033067543) (lf 3244397) (lf 9002749782979330211866) (lf 1252047979033067543)) (node (lf 12416639145) (lf 9150296712871999160344) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 8043744278822639026216) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028021) (lf 141298385207334) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191210140627843104910) (lf 981863889644314640) (lf 801730901544681508) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 9298059816646293913624) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 8855364992568851546158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 141301337915474) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1417261) (lf 1116991671687872547) (lf 127555295051826) (lf 1417261)) (node (lf 1044953874766045382) (lf 9371783744745506291740) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1777873) (lf 9298239987019668127816) (lf 1777873) (lf 1777873)) (node (lf 3211535) (lf 137448349712396) (lf 3211535) (lf 3211535)))) (node (node (node (lf 25840603766799) (lf 3293511) (lf 90167872618518) (lf 25840603766799)) (node (lf 101716973740197) (lf 6862963493724590800912) (lf 1071967769908330570) (lf 101716973740197)) (node (lf 16174948559) (lf 7600833269868454576168) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735759) (lf 91270269943830) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738707979) (lf 3211639) (lf 10335649818) (lf 50031738707979)) (node (lf 11585104751533025091634) (lf 9297915701458217795608) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901719) (lf 7896017206044386557996) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 17248698450) (lf 2039929) (lf 2039929))) (node (node (lf 10773132750418941878306) (lf 837755297094647836) (lf 9224443983734231646244) (lf 10773132750418941878306)) (node (lf 1564849) (lf 9298140881439586730008) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 9371864822732938641460) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634747998) (lf 137449758998636) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1433647) (lf 1117002666804314147) (lf 13556875338) (lf 1433647)) (node (lf 129207314800843) (lf 6862945487022662680606) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 9298239990318203011150) (lf 16040911047) (lf 16040911047)) (node (lf 3195163) (lf 84671925010446) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1630351) (lf 3309861) (lf 111060204470286) (lf 1630351)) (node (lf 3288719405) (lf 1135024762163740707) (lf 134156391448686) (lf 3288719405)) (node (lf 1695823) (lf 7600842271570151194654) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 9372081032898448162936) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1187857) (lf 3342675) (lf 909824986230177814) (lf 1187857)) (node (lf 30239992635415) (lf 7896134284241535614992) (lf 1126030756914511980) (lf 30239992635415)) (node (lf 133055538430163) (lf 7822239234749645635624) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507192074449) (lf 891801247240732698) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998020239958028) (lf 3391869) (lf 1071941381092376602) (lf 10478164998020239958028)) (node (lf 8389107771) (lf 9297942723055982067736) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 8855364991469339918380) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732002875) (lf 1157533967831318578) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 15503532199) (lf 1080956277062172707) (lf 7453376409769309945894) (lf 15503532199)) (node (lf 1736904) (lf 6420223628153316507676) (lf 1736904) (lf 1736904)) (node (lf 14967070935) (lf 9372026953419035902006) (lf 14967070935) (lf 14967070935)) (node (lf 3162371) (lf 84671790792716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1812045835) (lf 3506479) (lf 909805197302775822) (lf 1812045835)) (node (lf 16174686381) (lf 1144052852273938499) (lf 9224317890641246437426) (lf 16174686381)) (node (lf 131405666967751) (lf 7822257243650597011486) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930667) (lf 945844441829752844) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295670941) (lf 3539297) (lf 1126027458379579414) (lf 14295670941)) (node (lf 1515577) (lf 6346391613663047041048) (lf 1515577) (lf 1515577)) (node (lf 1777877) (lf 7822320299542938452008) (lf 1777877) (lf 1777877)) (node (lf 68727597867093) (lf 11141128230) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696838159) (lf 756683904920084496) (lf 111061680865316) (lf 34636696838159)) (node (lf 16980091037) (lf 9371765728147973521432) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 8043618181331607306286) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578660539) (lf 1157559257941311558) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101716168335525) (lf 918829986596020270) (lf 1071947978162143270) (lf 101716168335525)) (node (lf 1035945575865450695) (lf 8043591149838238384156) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1056857) (lf 9150566947541339553850) (lf 1056857) (lf 1056857)) (node (lf 3547567) (lf 8781397853597086302220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293082253) (lf 3350935) (lf 1071941381091704854) (lf 95118293082253)) (node (lf 133053390684339) (lf 6198817656675055681552) (lf 9002956974950468698186) (lf 133053390684339)) (node (lf 5436465229) (lf 8043708244528061857822) (lf 5436465229) (lf 5436465229)) (node (lf 62129856929871) (lf 945844441963970574) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10330573028833030774806) (lf 3309935) (lf 6567788572444494970906) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 6420223625954293252120) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215052822) (lf 9298239969427482083368) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982863540) (lf 11946696754) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 270365) (lf 1116971880478695440) (lf 9224263839749136498724) (lf 270365)) (node (lf 12819292335) (lf 7822347312344609701912) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 8855401021365870575662) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 141301337997394) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 59926403915789) (lf 1116992771199623222) (lf 11946344498) (lf 59926403915789)) (node (lf 58829040082955) (lf 9371864809538799108124) (lf 58829040082955) (lf 58829040082955)) (node (lf 1712289) (lf 8855365009061525962828) (lf 1712289) (lf 1712289)) (node (lf 3457297) (lf 8560235083095773691916) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43433863536651) (lf 3195211) (lf 1044926379994693654) (lf 43433863536651)) (node (lf 12148170917) (lf 8043555114444149587984) (lf 8781695129655400267858) (lf 12148170917)) (node (lf 14027432081) (lf 7600842277067709333544) (lf 14027432081) (lf 14027432081)) (node (lf 140203773485231) (lf 2105366) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10404369013426501148682) (lf 3309943) (lf 137449289236506) (lf 10404369013426501148682)) (node (lf 138001394393267) (lf 7379472332187444281368) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 9297969755648862617644) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077785) (lf 17248878696) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99517413531813) (lf 927828389891694622) (lf 108862791794726) (lf 99517413531813)) (node (lf 1548465) (lf 6198817663272125448220) (lf 1548465) (lf 1548465)) (node (lf 16980353237) (lf 8043618185729653817398) (lf 16980353237) (lf 16980353237)) (node (lf 140204578824415) (lf 141303217045614) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11142112670088899641358) (lf 1080976068271767619) (lf 137452510462026) (lf 11142112670088899641358)) (node (lf 128657491853515) (lf 7895963155152276619294) (lf 128657491853515) (lf 128657491853515)) (node (lf 1908841) (lf 9372026969911710318676) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 7748371179367729233934) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 2751602693) (lf 3227943) (lf 130851414065166) (lf 2751602693)) (node (lf 3288703017) (lf 1080983764853276739) (lf 137455329034356) (lf 3288703017)) (node (lf 61028197556295) (lf 6862999530218191224862) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117020816129196200) (lf 1157503178955145228) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5435957261) (lf 3359063) (lf 1071954575231434774) (lf 5435957261)) (node (lf 65425170161687) (lf 9372080975723843518480) (lf 65425170161687) (lf 65425170161687)) (node (lf 64327672045651) (lf 9150404808059149271080) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731804336) (lf 141297579900954) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 103914386186381) (lf 3506557) (lf 9224443978236673507354) (lf 103914386186381)) (node (lf 4094009373) (lf 7600869289869380583448) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 9371927868729675431980) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243499579) (lf 141299190431794) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1035927981531660455) (lf 1134999473396146216) (lf 8781559997477323096102) (lf 1035927981531660455)) (node (lf 12027664488512367419458) (lf 7379454319987958022172) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967038159) (lf 7896107285733515526202) (lf 14967038159) (lf 14967038159)) (node (lf 3227907) (lf 6567779557548658819084) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5033385995) (lf 3309875) (lf 8781596013080202592270) (lf 5033385995)) (node (lf 8855234388183685070992) (lf 6420151563962208682000) (lf 9224471013028577312818) (lf 8855234388183685070992)) (node (lf 131406606491851) (lf 9150422816960100646942) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727060930637) (lf 88520082243596) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14228553884) (lf 3260771) (lf 1126030756914511894) (lf 14228553884)) (node (lf 8120639543) (lf 6862900447727854010392) (lf 8120639543) (lf 8120639543)) (node (lf 2007253) (lf 9298059825442386935848) (lf 2007253) (lf 2007253)) (node (lf 1675407239156768852) (lf 909818389160312865) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 86441664369572614550765582) (lf 810727102260609040) (lf 130852890460196) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 8043618169236979400728) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 7600959373956556062766) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372081034555501134010) (lf 945866983227408458) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 128104984289445) (lf 963865983540813870) (lf 1071947978699030566) (lf 128104984289445)) (node (lf 7047028807) (lf 7379535384781250838556) (lf 7047028807) (lf 7047028807)) (node (lf 1827033) (lf 9298239979323086733370) (lf 1827033) (lf 1827033)) (node (lf 3227913) (lf 108861046964236) (lf 3227913) (lf 3227913)))) (node (node (node (lf 94568470151309) (lf 3473729) (lf 11006148630) (lf 94568470151309)) (node (lf 64325255864371) (lf 7526983229984559317008) (lf 8781695125257353756746) (lf 64325255864371)) (node (lf 5436448841) (lf 8855419026968287068190) (lf 5436448841) (lf 5436448841)) (node (lf 69826438094895) (lf 1071945231530573838) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 17044376608779) (lf 3441009) (lf 9002758790178584969242) (lf 17044376608779)) (node (lf 16711622809) (lf 7379454317788934766616) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176198) (lf 6641611587432091074604) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827109511255) (lf 13288874054) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319069) (lf 711652306357305368) (lf 8781596025174830497828) (lf 1319069)) (node (lf 17114325167) (lf 9150512885654113337368) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 9150666020136072118318) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975676) (lf 127554154315880) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 97318390243469) (lf 1144014369366499382) (lf 127556637229126) (lf 97318390243469)) (node (lf 58829979607051) (lf 9150566931048665137180) (lf 58829979607051) (lf 58829979607051)) (node (lf 194620672196642) (lf 9372062994310682837068) (lf 194620672196642) (lf 194620672196642)) (node (lf 3211543) (lf 9529638926) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9961593105863934074890) (lf 3342667) (lf 91267384262678) (lf 9961593105863934074890)) (node (lf 16443187381) (lf 7600842263873569800208) (lf 1071972167417954386) (lf 16443187381)) (node (lf 1728595) (lf 9297942731852075089960) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 141300800765974) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 102265185861787) (lf 3424633) (lf 801725403986542618) (lf 102265185861787)) (node (lf 138001528610971) (lf 8043555118842196099096) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 7379535393577343860780) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445145505848) (lf 15972966510) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12081004709) (lf 1080950779503992862) (lf 11140956198) (lf 12081004709)) (node (lf 1515681) (lf 6715326497336932417564) (lf 1515681) (lf 1515681)) (node (lf 16980353181) (lf 9150485880549023481910) (lf 16980353181) (lf 16980353181)) (node (lf 1153061709118423230) (lf 1157562559563251828) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 97318524477583) (lf 963883575726948419) (lf 134154512400466) (lf 97318524477583)) (node (lf 59929625469003) (lf 9297915704756752678942) (lf 59929625469003) (lf 59929625469003)) (node (lf 66527500509225) (lf 9150666042126304673878) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 738668412133474318) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286731) (lf 3473695) (lf 8560036925811680657422) (lf 286731)) (node (lf 855780697969049742) (lf 1135020364117164099) (lf 134155988795496) (lf 855780697969049742)) (node (lf 114912724082829) (lf 7379472335485979164702) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 9150666044325327929434) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 96217938927759) (lf 3359055) (lf 14093533206) (lf 96217938927759)) (node (lf 31339772796967) (lf 9371765723749927010320) (lf 1071972167954841682) (lf 31339772796967)) (node (lf 1522266157712302146) (lf 7822230227550390878248) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9372022478413690945710) (lf 10805493782) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 3195259) (lf 7748542322750639390746) (lf 1286173)) (node (lf 1126004373065261210) (lf 7527055291976643887128) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 7896107278036934131756) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410180837560) (lf 966689) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1324083581899038754) (lf 1134993975838007326) (lf 7453286337776762372134) (lf 1324083581899038754)) (node (lf 9445588753034933305504) (lf 7822131141761518780444) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 9150512902146787754038) (lf 6376087583) (lf 6376087583)) (node (lf 1056893) (lf 78074720927756) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4899282961) (lf 3375405) (lf 801718806245687310) (lf 4899282961)) (node (lf 7583703057) (lf 1135039055815114819) (lf 9002902918560800620594) (lf 7583703057)) (node (lf 61029271330831) (lf 8043600158137004769310) (lf 61029271330831) (lf 61029271330831)) (node (lf 7315742795) (lf 738678858970333196) (lf 7315742795) (lf 7315742795))) (node (node (lf 936836693155233932) (lf 3318163) (lf 1044946171204288534) (lf 936836693155233932)) (node (lf 105015642841255) (lf 6862891440528599253016) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368595) (lf 7822257249148155150376) (lf 14564368595) (lf 14564368595)) (node (lf 16443662547) (lf 17248321572) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 3441023) (lf 8560036937906308562980) (lf 1302559)) (node (lf 12685107357) (lf 7600878297068635340824) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 7379508373079091216430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204713140459) (lf 909835987185123398) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 57727649128487) (lf 918828887084392492) (lf 8781596026274342125606) (lf 57727649128487)) (node (lf 118211393167559) (lf 9371702679952213475356) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 8855355991966666555450) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 738667312621846540) (lf 3318163) (lf 3318163)))) (node (node (node (lf 24740957921293) (lf 3506485) (lf 9224443971639603740686) (lf 24740957921293)) (node (lf 1378133375302656034) (lf 9297843639466133225488) (lf 9002920943954426413126) (lf 1378133375302656034)) (node (lf 8781650092566125297862) (lf 7822320294045380313118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314407980) (lf 9529729038) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 47832447049751) (lf 3309929) (lf 7453223280784909303834) (lf 47832447049751)) (node (lf 8120639529) (lf 7895918115857467949080) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470487) (lf 8855364989270316662824) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104664576181) (lf 1071947981584711718) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 855771900802187406) (lf 954842291477438480) (lf 8560090981101837107236) (lf 855771900802187406)) (node (lf 4228243487) (lf 8043681219631762702360) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 9150485876150976970798) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 111061479899210) (lf 2072701) (lf 2072701))) (node (node (lf 1044936279962468516) (lf 1144009971319988270) (lf 108863597101106) (lf 1044936279962468516)) (node (lf 128107668906183) (lf 8855274910680699322396) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810641) (lf 9150539933640156676168) (lf 1810641) (lf 1810641)) (node (lf 3195149) (lf 130851279847436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171471) (lf 3211591) (lf 1044925280483049494) (lf 1171471)) (node (lf 11363716799950966136882) (lf 8855193839290336739344) (lf 111058594136138) (lf 11363716799950966136882)) (node (lf 7583965201) (lf 9372080983420424912926) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735787) (lf 141296774594574) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437673615371) (lf 3178869) (lf 111061009776666) (lf 32437673615371)) (node (lf 67624193450035) (lf 8043537104443686584344) (lf 67624193450035) (lf 67624193450035)) (node (lf 1777753) (lf 7527082324569524437036) (lf 1777753) (lf 1777753)) (node (lf 1684415537923153974) (lf 14093533217) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 417827) (lf 1116976278524944408) (lf 90167873208356) (lf 417827)) (node (lf 96718788214909369626001440) (lf 8855401009271242670104) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241755165) (lf 8043618184630142189620) (lf 6241755165) (lf 6241755165)) (node (lf 69827243729007) (lf 141303216980076) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 103365905588364) (lf 981894675969933379) (lf 137452242026566) (lf 103365905588364)) (node (lf 99740291233317385788735498) (lf 6420223629252828135454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 9371909873022863589454) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 78073244598286) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 303109) (lf 3195173) (lf 9224119712466432475150) (lf 303109)) (node (lf 8781505959783715618958) (lf 1144030862041055299) (lf 16375513196) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 6715398556030482104350) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803273) (lf 9298276037806919712880) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13892968591) (lf 3227987) (lf 16375513110) (lf 13892968591)) (node (lf 34638307680295) (lf 7600977371862391160848) (lf 1126015363751788626) (lf 34638307680295)) (node (lf 1089990970954121427) (lf 9371756729744811786280) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 111225898279995991998988336) (lf 1157515274522755098) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10478164982626875817996) (lf 3309947) (lf 9002956948562189631514) (lf 10478164982626875817996)) (node (lf 4094124085) (lf 8043564126041450856472) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 7600977387255553949740) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979499) (lf 16778272890) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 11745435815) (lf 783718698635870248) (lf 9002812839971183280166) (lf 11745435815)) (node (lf 14295867593) (lf 9150296715071022415900) (lf 14295867593) (lf 14295867593)) (node (lf 8523604047) (lf 9150548930943806783542) (lf 8523604047) (lf 8523604047)) (node (lf 2105597) (lf 76973732970508) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989886728962052) (lf 3506477) (lf 9224263827654508593166) (lf 1188989886728962052)) (node (lf 16174686383) (lf 1135043453861691459) (lf 8781560004074392862770) (lf 16174686383)) (node (lf 114912858300615) (lf 7379535385880762466334) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846282987) (lf 9396297740) (lf 16846282987) (lf 16846282987))) (node (node (lf 12147990681) (lf 3473761) (lf 115456640434198) (lf 12147990681)) (node (lf 101167352135846) (lf 7895909108658213191704) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745107) (lf 9150422822457658785832) (lf 1745107) (lf 1745107)) (node (lf 16309182643) (lf 1125990074983677985) (lf 16309182643) (lf 16309182643))) (node (node (lf 34636696870927) (lf 684626310546522128) (lf 9224119724561060380708) (lf 34636696870927)) (node (lf 16980091061) (lf 8855256894083166552088) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 9150404811357684154414) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067163835) (lf 108862456561734) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 7046897705) (lf 819750793317302307) (lf 8781695105466144456742) (lf 7046897705)) (node (lf 14430052551) (lf 6862972507520915324956) (lf 14430052551) (lf 14430052551)) (node (lf 1056863) (lf 9298122885732774887482) (lf 1056863) (lf 1056863)) (node (lf 3449251) (lf 7748380185467472363532) (lf 3449251) (lf 3449251)))) (node (node (node (lf 80999653353768227677749252) (lf 3391803) (lf 10334978070) (lf 80999653353768227677749252)) (node (lf 133603213615283) (lf 7600761199080276983824) (lf 8560235117180634153034) (lf 133603213615283)) (node (lf 8781650092566125265038) (lf 9298059819944828796958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314162220) (lf 801729253887852558) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1252047979033116695) (lf 3211631) (lf 738675009203240986) (lf 1252047979033116695)) (node (lf 12416639129) (lf 9297870665461944008728) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 8855401018067335692328) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905641074869) (lf 1125991177113255974) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 999903581619609742) (lf 1080943082922598416) (lf 9224173767756588924964) (lf 999903581619609742)) (node (lf 12819325103) (lf 9371846792941266337816) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 9150512897748741242926) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 1157555960211685458) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 26941055082509) (lf 927841584031490102) (lf 11946262578) (lf 26941055082509)) (node (lf 1663051) (lf 8043681221830785957916) (lf 1663051) (lf 1663051)) (node (lf 2105561) (lf 9372026963314640552008) (lf 2105561) (lf 2105561)) (node (lf 3244303) (lf 801717707405148172) (lf 3244303) (lf 3244303)))) (node (node (node (lf 43432789811215) (lf 3342663) (lf 1125990074983677974) (lf 43432789811215)) (node (lf 12416622771) (lf 7379472327789397770256) (lf 1098989367672602698) (lf 12416622771)) (node (lf 14027448465) (lf 6641611585233067819048) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735727) (lf 141298384551958) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404224882845128286218) (lf 3228023) (lf 130852219371546) (lf 10404224882845128286218)) (node (lf 94905178124558541550665754) (lf 9371702677753190219800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 8043591158634331406380) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393833) (lf 15570108449) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10773096719422698307588) (lf 783713199668355102) (lf 9224471005331995918372) (lf 10773096719422698307588)) (node (lf 1564833) (lf 9372026936926361485336) (lf 1564833) (lf 1564833)) (node (lf 16980353243) (lf 8855364995867386429492) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634616894) (lf 141304022384748) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26941189316623) (lf 1117002666804314179) (lf 130855440597066) (lf 26941189316623)) (node (lf 1053962173398221003) (lf 7379454321087469649950) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040911015) (lf 9372026966613175435342) (lf 16040911015) (lf 16040911015)) (node (lf 3244315) (lf 6125057700878335901710) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1630375) (lf 3326245) (lf 115458251046926) (lf 1630375)) (node (lf 3288719401) (lf 1144031961552699427) (lf 15972876398) (lf 3288719401)) (node (lf 44535523139655) (lf 7895990176750040891422) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465800) (lf 2105377) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1140973581) (lf 3391829) (lf 945853783786012694) (lf 1140973581)) (node (lf 65424633258023) (lf 9150548910053085855760) (lf 137447141720172) (lf 65424633258023)) (node (lf 133055538446547) (lf 7896026211044618059816) (lf 133055538446547) (lf 133055538446547)) (node (lf 132507192074417) (lf 891797397272313882) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10537361549) (lf 3416479) (lf 1125984577426128922) (lf 10537361549)) (node (lf 4094074925) (lf 9371729699350954491928) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905995) (lf 8855419034664868462636) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727731871803) (lf 909824992068845618) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12282355879) (lf 1080956277062393896) (lf 8781541983078813581350) (lf 12282355879)) (node (lf 1736908) (lf 6641584557038233780252) (lf 1736908) (lf 1736908)) (node (lf 14967070927) (lf 9298276005921082507318) (lf 14967070927) (lf 14967070927)) (node (lf 3187075) (lf 6567734521552385032204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033271307) (lf 3162419) (lf 9224281842053018107918) (lf 5033271307)) (node (lf 11879653521) (lf 5756068777307456864272) (lf 9224416969833048768562) (lf 11879653521)) (node (lf 122609439695047) (lf 7896044219945569435678) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129722712141) (lf 141296640294924) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12080873624) (lf 3162467) (lf 137447141638166) (lf 12080873624)) (node (lf 3825655861) (lf 6420178589958019465240) (lf 3825655861) (lf 3825655861)) (node (lf 16443449557) (lf 7896107275837910876200) (lf 16443449557) (lf 16443449557)) (node (lf 68727597867061) (lf 17248337958) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882882575) (lf 756683906732064784) (lf 115459727441956) (lf 52228882882575)) (node (lf 1564735) (lf 7379535382582227583000) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 9297996778346138517550) (lf 138003676356819) (lf 138003676356819)) (node (lf 138005018534075) (lf 108862456643654) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 128104447402149) (lf 927837185984806947) (lf 1098969576329019430) (lf 128104447402149)) (node (lf 1646665) (lf 6863008536317934354460) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 9298140900131284402234) (lf 729121) (lf 729121)) (node (lf 3383707) (lf 747674511876603916) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112710479126669) (lf 3375425) (lf 84670314397718) (lf 112710479126669)) (node (lf 133053390700723) (lf 6346391609265000529936) (lf 945866980341727306) (lf 133053390700723)) (node (lf 5436465225) (lf 8043735266125826129950) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 1044923633766301710) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14564139161) (lf 3342703) (lf 8560036932408750424090) (lf 14564139161)) (node (lf 16711622837) (lf 6641584554839210524696) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 9372026945722454507560) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117027414004367540) (lf 11946434610) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 270361) (lf 1134986279256350736) (lf 7748542328248197529636) (lf 270361)) (node (lf 12819292319) (lf 7896134288639582126104) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 9150548926545760272430) (lf 6241869909) (lf 6241869909)) (node (lf 139105067049149) (lf 141302814310504) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11068316686594672459788) (lf 1135007169977434147) (lf 137450899849266) (lf 11068316686594672459788)) (node (lf 58829979639883) (lf 8043708243428550230044) (lf 58829979639883) (lf 58829979639883)) (node (lf 9445732885817342951584) (lf 9298086866831360507980) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490065) (lf 945832894810177548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43433863667727) (lf 3244363) (lf 91266713174038) (lf 43433863667727)) (node (lf 134702322573477) (lf 8855211853688846254096) (lf 9003056058540317540434) (lf 134702322573477)) (node (lf 16174948553) (lf 7895990182247599030312) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452495) (lf 141299189956630) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 102815008792731) (lf 3342711) (lf 7305712378589747757082) (lf 102815008792731)) (node (lf 138001394393243) (lf 7527046284777389129752) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 9371756731943835041836) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 1319020) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 98967590600869) (lf 954849988058832926) (lf 111061815083046) (lf 98967590600869)) (node (lf 1548449) (lf 6346391615862070296604) (lf 1548449) (lf 1548449)) (node (lf 14832803997) (lf 9371783759039157452854) (lf 14832803997) (lf 14832803997)) (node (lf 140204578824383) (lf 1126030759531855982) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11142328850567662002214) (lf 1117004865827602467) (lf 127557442535506) (lf 11142328850567662002214)) (node (lf 128657491869899) (lf 8043537107742221467678) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642313) (lf 8855419057754612645974) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 738668411462385678) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 4899086341) (lf 3260711) (lf 134149948997646) (lf 4899086341)) (node (lf 3288702993) (lf 1117012562409111587) (lf 16778215542) (lf 3288702993)) (node (lf 43435743043599) (lf 7379508364282998194206) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621220008) (lf 88520081457164) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82209907429036952849072140) (lf 3424599) (lf 97864454127638) (lf 82209907429036952849072140)) (node (lf 65424633159703) (lf 5829873772398985314328) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531274456747122770) (lf 9297978760649094119464) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1153054011731607728) (lf 747687708901818404) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 121506572230797) (lf 3539325) (lf 9224470999834437779482) (lf 121506572230797)) (node (lf 8389107757) (lf 7896017195049270280216) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 9150666019036560490540) (lf 50033349713947) (lf 50033349713947)) (node (lf 13946306041455445885018) (lf 1157559256599134258) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1384489) (lf 1144006672784883747) (lf 9002920926362240368678) (lf 1384489)) (node (lf 12027664488512367419458) (lf 7600815248872875294748) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587351) (lf 8043681238323460374586) (lf 17114587351) (lf 17114587351)) (node (lf 3252619) (lf 7305649320498383061004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 3326259) (lf 945833994992893966) (lf 1155085)) (node (lf 1466419) (lf 7526956208386795044880) (lf 1125997771565744178) (lf 1466419)) (node (lf 122609439694991) (lf 9297996769550045495326) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727060930605) (lf 141296640376844) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 116560313417880) (lf 3309923) (lf 137447141720086) (lf 116560313417880)) (node (lf 3825639465) (lf 7379409281792660979736) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 9371846801737359360040) (lf 1761367) (lf 1761367)) (node (lf 1675407239156768820) (lf 909818394999078950) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 105014032031887) (lf 819734300642795536) (lf 134151425392676) (lf 105014032031887)) (node (lf 8523341883) (lf 7527172385566955733016) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 7822320302841473335342) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372081034555501002938) (lf 1157540566511796298) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 128105521160357) (lf 1080959575597105187) (lf 9224443984833743274022) (lf 128105521160357)) (node (lf 12101532535098593321030) (lf 7527109337371195686940) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1827025) (lf 9372026955618059157562) (lf 1827025) (lf 1827025)) (node (lf 3260681) (lf 111060070252556) (lf 3260681) (lf 3260681)))) (node (node (node (lf 112160656195725) (lf 3506497) (lf 801730896981164054) (lf 112160656195725)) (node (lf 33538661834789) (lf 7600770206279531741200) (lf 9003056054142271029322) (lf 33538661834789)) (node (lf 7583965261) (lf 9150566932148176764958) (lf 7583965261) (lf 7583965261)) (node (lf 13503584177088541573198) (lf 1157555955648282638) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 32437673631771) (lf 3457393) (lf 747682208457998362) (lf 32437673631771)) (node (lf 9150418326558640242840) (lf 7527028270378879615000) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122060287959250) (lf 7600842279266732589100) (lf 122060287959250) (lf 122060287959250)) (node (lf 69827109511223) (lf 17248600134) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319065) (lf 783709902542848024) (lf 945846089620799524) (lf 1319065)) (node (lf 17114325151) (lf 9298086838244058185752) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 9372062977818008420398) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 141302814392424) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103915460010125) (lf 963872580610506787) (lf 13288439878) (lf 103915460010125)) (node (lf 99740291233317385855918146) (lf 9298140883638609985564) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925351) (lf 9372081008709192351820) (lf 1925351) (lf 1925351)) (node (lf 3227927) (lf 801718802353143822) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9961593105864873598986) (lf 3375437) (lf 1125991174495322134) (lf 9961593105864873598986)) (node (lf 12685058213) (lf 7895990169053459496976) (lf 1098993765584830546) (lf 12685058213)) (node (lf 50033618231379) (lf 9371729708147047514152) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372026984762366017710) (lf 127554154201110) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 119857371906203) (lf 3449251) (lf 9224173762259030786074) (lf 119857371906203)) (node (lf 138001260109979) (lf 6641611576436974796824) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384969) (lf 8043618180232095678508) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955257345633878072) (lf 17248927854) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1368103) (lf 1080950779504255006) (lf 130853024677926) (lf 1368103)) (node (lf 2105529) (lf 6862900449926877265948) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 9371846809433940754486) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 137449758998646) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 131403519221927) (lf 981897974504865859) (lf 14093828178) (lf 131403519221927)) (node (lf 59928551710733) (lf 9371702681051725103134) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361844068098120) (lf 9298239994716249522262) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522845) (lf 9224110705267177717774) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p37863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb407a87ed26861fba243c625090e134c9a04487800a121c38f933f911e4cf6478890a9113000443288670f2e1e6c46587ed01ea4cf4176410b82524cec083801b003a00040c182951dae4cfc189832102164d2407a91cf003a006c0c182950006061c04a8ed70036026c0ac80011032207440f87970f3e1e8c46587cf0fc201fc0658589268a0f5c262c6250c461314214888711121edc3d688a9114616e42618524898b132c2628525269b16e4450892311514d169a2805ea6970f141da5349803a000c9a3d2c30fd94d161fc864ca67f007400d812903060a6c14a81070132056400680032672215c42c87b70f5a21343fb81150aba159c99f8186a6871e6c3cf87dd111e4ca406553418c9a032c46589050fb54cfe04a80050002206c3cd87ed10ea03d41769331239218b41f2533d8c4a193299dc107012a073402e533985160a6c1b353379246221a3d3c8930d861e9c475533584a2095c356827522e14cce48288caa663102c02f532f8f2e232c326532d850205f2995d303030d22e645c85dca653121c26953278fc21e8c40f8186a643210c42287ad0f5e21643fc8367263f16cc08a41838006060c064881f1e2b234c3f04caf8a423c62656c7930f2232bc65185f7195906060bf87930f1a0e0c1b881810c5e3c5433e867f011e081a436c8a710d91e763ce800a8f57208c24487ab11293c567858f15030218bc3c7878d0d5a1cec2f3931f264217242e0854b1dea17b40bf87910b9e17041bf837125aa3c143778e750562138c14f84d11b1d4c9625f9323895e124a990d31f071206042f385ed1e2a18bc3c7878d0d5a1cec28881650b9e17042a084db26424c8c78584c9091222343cd881b10ce061c1d18ef51bfb1e4c3c88dfca6471e4c3c681ed0d06105478c8f0aa6430604317878f0f1a3c54356873b0a823bb298fc1810bda3b7a98ec00b0f4b1e9c3d2531b8f56208a98cc823074a4c563d5886ea6171e6c1c4886707494bee1c69310a5d324243e64f1586e2060431787930f1e1e341bc8f15261521de1c4841f10ed4ace0b292e903153c561b881810c5e1e3c3c683791e2a4aca970c86d114e208278ac4151e2a05fc1b8837f0556060428892e10a8210e41f48edf07124bec7aa93190f36219c98a5319911a121c98bc499072d4bee1c4862f02ca1e4c3c7878d052e4bec3cd883904920b8439e85e10cfe07b40c588210f4e21b498ac3a126270edc1c952fb871205943c987911036219c0c483a50742067c26483b71b26187c7a552e186e20604317878f0f1a17242e0837925c2152a6c9c7930f2217ec2fe8d929e330e349894dfd8bf617f46fe4f15830218bc3c7878d06f20dc478a8f1925c31aac97d4f159e46060498a92e108fa17242e085111e2a152a98ac62f0f261e3c3c6837906e24c2e985867c9e2b0e3420a84391e2a4c4e2649311874a1224987c867261b242444652e1830218bc3c7878d06f20dc4959c3010e8121de31392c6848b23c443b41818f1e1e341bc8371030209143a0873b0d5a0c023cac795001522f60b292e0902f1eac40b4245917a09140c085e50d5a3b6245ed2b3117a3bb297ec40b072d22f697e85c90b824acc45e854a9d5b0e3424348bd9dfe0e3428881650b920e141bc929f0bba22f445f87a30f4e22443d28487091212647498395072e102c0928e31076202f401a800b1dbe09d400884c91d594bf60c0878f0f1a178497e52b580164ad40b9530b8bc24bea32ac6550bb94bd60b292f4a613132497c5307914e224a982c04b1c6d4bfe97f85dca603177424392ff917a4bae4698890848b4acc97f86a51dda3c14980817f047e0dc41bf82ab1dfe0e340b28511048a1e8c45e929f0bb909161c687910f1e20ec448824525d6121a981c5dd1036242445c5301852e3c2a97fc23f03021e3c3c692fd86f20dc497dc3010e794be61c6848904924bde44988a710794bd60f9818aa567150495952f3921220e2978c1a503114bbe0b2829725a717749698248a5db10743458dd4a5d71ae435d8d96a5d3206c3cd883904914b9e9538838a5cb091441c879b10360622971c2951d114b8614b8248a5bf22f42ee480d920a203296ed2db25a6177296dc263048d1f1648287c4a5b312bc05e52d78716189c96252d58f221e3c25886d2a5a722f4968c8d310754b3e1f2800b10ee4b36478879ca5673bfc28892b2a5971b8c6af52c18dc237c2959d29f256622ec3cf88771d263b941c592c0a5674acc1c58ee4a5674a7c95952c98f221e3c13b86d4a58f4aec1f3487b914e21ea962d2bb07c94b0e3cd881b030d4aee955887683031e3c3c685e30c66060439f8ee50c424aec45d879f10ee0e2c2888eff1d264b0601e83e70842107472680151dbd4afe9568874a5774afc77252b1871617720c0c6331dca4ac495d8180a57f0e2c31092b283030e2c2ef817f06e20e0c104862102ca3c147858eff1df2177445c879b1036060495f8f0a83031e4c3c8819f0c323bd434586ef1b2606046ae52bf82ca062495ec29f1ce94aee2f1837906e20c043c8878f257309e436a52b780164ad640689050f294ace0b285dca56305fc1bf837105614abe45c92ad9212219a955c79f255322ec2ee52a79212206a952c38907163ca2951c1651d6d4a8677a81a51d4d4a7e3118ef8a53b05940c5529b82ce0912241c38d0905) (ReplayFast.packedGroup 6 0x4a40cc81df25860394189864b03ba073404c8159001a1fc4140817526ae0cdc1b888cb10e60bb2465c5790ec521ce9aa8cd30f2e4d3c144932f17d51e5e576890719790bb6189800d000a00048e782ed0c4e21341f287b710e61fd43cb8115119615a43265357a6aa051c1c38ab30b9e1f329aac15b02be2aca99cced91daa0e1a997c59b02911f867598eb7070d192e3f0864aa6530d5c99747e1812a041c998464b820e025402f810b22ee04a400f801b002e0014325932901961f843d1886b07454ca625f84cb264647a2669ccd319320a249a752c3a5864ca41b5837d04f6051c05b82d917d94b0e18092c306d61fc40ba932f97de241c55953298fe205d456d890719454c3613d81b502f51fc605b84870179131e6098907156d06660cc81070252006c0078005098e1ab435787f122e2458426680cb091246ae98687dc8fe309d405b80bd02f60b6424344c78332042c08381290036019c007800500024ce48d587f100e24d1426347f181b6006c00e8095001e001400087f1050a03243ee879b0fda21d407a82e104aa4d54165832b22423a8c75382a7028e4ca41c347f181b6007404a800f000a000412b825305c24b0c07a87f10f4621e4997935580ca0fe41f293458c4e44ea997c323001e4ca48a18ea31d4e0bec1378386a65308a41188be6a3570664094801b00024ca414280c90fba1e6c3f680f505c2093613a82548333042c083800f049a147c0cc86ad0d5e45848d58275264f05ec05b80bd036a121e28487cc8333093428f819900e2144408581070252121a7a4c275016d121e0079327012a017c1fc801f003600140009329050a03243ee87e10f361e8c43a886b07c6188431383a1268a17942f891de849b06640f6810b020e025400793390d5a017c126840b22b509363568f490bc2121c126932e9e93102c8d144878816468c7a4819d04ea06d405b848701794ce60838095001e017c99c840b22694d1e2f7819ca673041c04a805f02164ca413a840b02f6064416680b7017a3afc243490782be143406c47cd82be03620ccc10b020e04a400e809500be0fe428880db00ce003c20587cd0bc2241c28f9345033606640ca825717ce4b0e0ad8351028d241e2f09177226a066c99447cd8a22003c96185e30c424ce428f9345002e1f34210841f120e479a3e6c005000201fc1f187cd121221d29a2d34922f14ce62f19177226a09d4129932f832205ea961d2c30a3e179435686af24014b0e8fa890f8d5a1792327c7490c9d2276122888e8c9f000407a87210fe6229c487410b8216007400d81290c9e00347e544c787ce4d0c43a82e10f36095c3ee82850191131616c80d8890f142406c418391e21f3a085c01d003604a4327809902b20254033810b030607cc0f88071098a4b0c263800d000a0004316934307ce0c4c43a88790f361e8c3ee890d019603241458487269e1edc38f89210f0a162c3b944c7847e006c0838159012a0014000889d07c20fe402f44c3898e130c2dc489d801a000443a88790f361e8c3ee87f111394b0e288851f0a464b0a994c27504a54c9e9a49136a63f12bc8ed52c3803a006c327817f243e241c40d8018920f1ab42f2862f269247ea44ec0f501920c4c17684871113248c426464f80060a7c44444d38c620fda262c10700be102c8f944278c5e17920c1c1070252006c00e809b02b202540018001084e157426983650306061c40e881f0f3e1e8c3e787e100fe032c2c183d7098a241a0c1c01d003604a40c1829f24220074001864f11961e5c994464f89a60c84094864e903717b490b464f801e00340ac8099003a006c0c1931f020e02549a2464b88164762269c4270aba003c00681590132007400d812903064c7c14d828b020e026c04a800300024d3c24381150f6e1fdc3fd889d0f5a1ec442c888326721e2c2698187103220743cb879f11961f3c03f881b07ae193c48344d3803a04a4001800125861e2c2da85af003a006c0948183053e026c04a800d0006206c99787971196192c48384d3264e032a269c41f0a3e134a997c003265320640c3481b87a21002213c1590132007400d81290306042c04a80030002206c21392c380fe1f3c3cf881d030d206e14d823f020e00340018001030e206c3cd87ed01ea0c4c24387b7109a0bb4312862d120f4cbc02f4427803a04a40018001084e0c4c9a34427803a04a4085800300024d1c00681590132007400d8183090e1edc490889d109a0a2c14d934f053e08fc002800305da4b0c2138425030e206c40f879b0f46223448387e10e3e032c3c2836710b21eb43fb81150b62158c99452c383060a6c14f800326a61c7c9618906a6a71e142c78772a68f4d1c07a53518f0a1dca243c7f510ae121a9a7c7870ad20d9c08a88592683245c3fb533b8f161a441b388df11c2217298fc31d03ae20a441687ad0f6221643fd8487a63e4ce2085c1290036007404c80032676042c0f981f100e2121c14a8888a65f102c8f64487820e007c00d801d02b2121c1908095239e4d0431380050002017c1fc83e3265e21ca9a4c4af09294d0e002800101ea1fc43d1887907cd4d0602f840b2391121e8e78ed70006121c444c0c90fc21e8c40f8188890f003414f933910ae21643db87ad109a227449087f7022a16ac2d8855d0ac6159c2b48773000a000444483a1090e)) (q (ReplayFast.packedGroup 6 0x1e6c03887dd1586032c23583ab27021b8c1e681b7095e454c265915e9f4b0c7c44248738252006c007800d02b2026c04c801d003e036c0858c07028e2a7c7d2832d02ba2afc5598067016a2b147138ab510560e1c11c822b1596131c0388ac310e620bc560857b27220492417c55f0c8220ba9c8c46b07564e040dc83cd081616f4224538187560062439c01b003e00745598a9f065a003c00680b51c4e2ad406d8311063e2b3c2be887304f21d8a415c78f0f221e4c5678acd1596158418f86b509e618fc25281db113223fc4154e279c4e016c1cb4fa58252006c007800d02b2026c04c801d003e036c0858c07028e2ae455f8ab3153e4e04186837506620cd40908ab5159e2214560838f158a05f435d81cb1f4a185436d48858aca190c417c1db080620bc4598884a703056404c801b0252042c007800d0136007400f80db180e051c55c9381153e057455f8ab3070e08c411c822b156a2b2c26383170f1601c4561938f270a04942aa85770af615f45628ac1159e1aec32181db0eaa20b4470891aa70b05740919384a71f1e2c18b800d001e00042bf85970b4616745648ad1158e0d2432c938d01921f743cd87ed01de1c740eb8771270e209a9c6c2b70dc64e2e1b393512713215c9c3c92312414e1623585d72707141405d5381801e00043c1878d0f1e1e445688acf159a0c6c35b82c304d6210c3d6885906ce0cfc1a280ef01921fb49bfc9090fb94df63c1878d0f1e1e445688acf159a0d249bdc31b05864dde35b8e28828f003c00681590136026400e801b003e036c094810b180e019c0ad814702920d5c1ad835f0b7a16fc2d085a526ba4d849bc937715aa01c45705379960a01c45a0537786da006c0079321039618548a093678dbe1b8c5b4515ba2c2147c8ad44cf861e0adc1208367099e09929b0cb1700e22d829aecb0100e22c9a990cc4f1f33072400b83cc989f06dc1e2801898872bfc0388b1c955b2a940388aac980f019c0af87cd09ce16f42e285cf0a121434287850302922fbc6248c47189a2e043c480af183e1ae4161819905da157c2b08c43189e0cd41c38125066e016c60383171c5309ac1b384cf9086245c42c42ed8f12129444b87ad115623ec2dc84cf0df506661188c07062e09ac42287af1056075a085c12901b6006c00e809902b2019c006800f03321c3408582b506d60dcc9ab82ed15660b4c1668ab915764c8418392c285db0dcc1b582d926c20c1c5f6410b8332042c094801f0036007404d815905da4dc45598f991c513e7628587089c532afc3868107001a4d74006800f26ce38a4139832304fe2af41748f9ca6cb03d444787ef91e21fba7ccc12926e23e629aec0b906e20db41b484bb097a4d743af8321159d3e6600d82ed003e2afc04a81070172041c5fec38f00bd066609480db00360074033800d001e06647cc836b26ae041c9b2837f06f60dcc08382d505b20b745fd8be9017a079c0bb84bb097a3e9435b876317f94d7625d838f097a2b042b381150ff61ec444184030ec62b3c31e9359959611dc7d4c6130d453e66007800d02b2026c04c801d0036007c085819905da4d741b88369020e04a49ac8abf26ee02dc7cc8107016e02e47d484bd05053ea655a8281063a12ec1c78ac10ace04543fd87b1105a076c3218763159d3e6613a8fa905f63e629bbc01b05da04a400e800f001a056404d801f0332042c9ae93591566041c9bb81751f523e6405c82fb097a4daa9bbc01b05da04a4007800d02b2026c00e801f0332042c9ae935926cf041c05b42fb85f60a9c3568256a6b3041c3e684e70a1214342878503017a2fbc6248c47189a158c3c49367180e0c749ac536786da0da49b3535d82524d729bac6150e154d76083935d156602dc714827f1f3538a67188fab1c5a0e1c0d98f9a9c4f08c419581751c52389c1c3537384620cac9b3c17503c14d7608387cd26ba139c284850d0a1e140c6038c49188e313418e85630f124d6608a87f70ff21eb43d788ab1132130c24f532186324c82997c15f0f9a173c1c346c9822a09ac3fc88ff10890bb606d806702b64cbc0a34199833204a406d801b003a02640ac8067001a003c17682b506d60dcc9ab830125860c4c9b08ab305a60b3455c932115750bb61768199020e04a400f801b003a0254033936726e21b24997c0db265e03949ac53718f9a14249b7c50d07294d9e08380db26ae4d9c364cab3157e02e405b86c926d64db61c78064a6d705d49b4c32b05054d9e083935d00b90bb60cc81070252036c00d801d01320564033800d001e0bb41b5837326ae0c04961936126cb2acc9b1c2d3016d4d8618982b505aa0b641678be917d64c861208339264209929afc5eb0bc90bb617681070252007c00d801d012a017406d806726be0da41b681e2a6bf4d5c9ae80b715660cac11881e2a6bb057c3e685cf0a12143405e8bef26b70cac118838685db041c04a82ed00b94d661b7806702920d6c2de859b0b4a1f34587807116b14d5e0ad8146a65f0dbc033814906a20d6c2de85a50f9a4ca659c8071160521ce1808873028e2af44838c2ea5872fb416c8abc99a71ff41b387b310bd21ce0ad815f15790bb60ee81df020e04a406d801f0036007403388730fe20bb40ba932926ad21ce13d80b70c970b640bd42ed812a041c02f83f900ce007400d801f01b6) (q (ReplayFast.packedGroup 6 0xcb49ae8ba726ce2db408b8fcf1f4e0a540d98fb696db095c99a86a90d5a1c74389875f16d92be60ac8af915ae2bbc5708adb0f0a01c44398ad515b231c60cb82b095f32be43c28b71174e2d3a57cc15915f208ac621932910e64d745f8c19105612be608c838683af019c0ad814f0b4e16842cd85c10b7615fc3b980ef0036007404d8159001a2e640eb8aa115de2b9c57287850aba042c0878ae30fea1fdc3db87ad114222ac2dc84c309da149c575870d0e3a1c443678adb15da0c8c3af41d7801e003404c801b01de1dcc5cc81d700ce4d5c0ad814f0b36040a0ebc06702b6053c2d285c102b20c8c1c3823104562ab457c831d021a1fec3d8882d03ad2be6578807115f12e9e30a870896e31e143c48b7097431ed445a4b998ee602da5cbc6cb0ebd1fb63c287dd96462c6c4398b368ee7056c093801d0132026c0ac8067001e4dc415a836b06f60b5416c82cf05ba4d5c0a7857f0b7a16fc2cd85a10b4a169c3f6877301ee02c43ee8b9710e6326464b810b19292e5e6548cab0216329a3eecc8b190e042c6444773803a1fb4077801f003602640ac800d02060b843b98c83173a0c643ee810c8fdb1e143c48cd88ee70b84077801b003a026404d815900ce003400787ed0ee61f740868ba717422e5c5cc8345271a2e96328820c8fbb003c00187f70ff21eb43d78859108a0d9c5d282650522032412492f30fb92e96647834519011dce1b18bf1174e2e845cc8ba50dbe13b4103820d002e19441e687730bea249c37e8c6f8f5e23f25f8c31919163234644855d09da2e56087882f8b721fdc48b88aa8fdb05643f6882f063204343fb87f90f5a1ebc42c884506ce09941488ca1069231c2417cb9f00e22e523f6cc6f00e232123cdcdc71ad235e43c484ce8217155c08544a399a604320a3c5550ae215dc5648ac5021716049cf40ef82b2026c04c801d003604a4085814700ce036c1b5935709462acc16d8acd0002003c1698ab9059a2aec3c4887301de1fb43cd87dd019613b49618a9f06fe0dcc15a882f06ca1acc35c86b7158a2b3c2bb875f0e56094c18048738672133a417c1590136026400e801b003e04a4085814700ce036c1b5935709462acc16d8acd05a62ae455f8a9f06e60ad40008317061e2ad407789190fda2b043cd87dd019613b40dd8ac50d72157c17641bb86f60dac0338505104e2adc0388ac308d60eac9c081bb0799209e0c7820689470dcc15a80db001e000416a82d9059e0b745ba8beb17d22fec0588bf30d7213cc1b28317061e2f9407789190fda2fc43cd855f0fba0bb406543658f1209ac42187ad10b223ec1b3829d0df5051e251887306e20db41b481290036003c00681590136026400e801f01b6042c6038147153e057455f8ab3016a2b149c28ab506ca2b04417831f104e2b3c2be8124905f20bc9ac4827812a0d94007800d0036007c0ac809b0132007406d81290216301c0a38a9f10e60da4251938500c10d96094801b001e00340ac809b0132007400f80db0216301c0a38a9f156621cc1b484a3270a2ad405a8ac5066e2afc033847106ca4e4456183ab270205fc0c8818f098e4e3c170836103ae168c413844f0f6e194441881f6a71f0da454f80db02ba15ec0928001157a03bc1a987ed15a21e6c3c287dd271e032a9c8c36d066e2afc0ac8071098e0d541ae818f15762b440e485f50c2618545658acd0cae0af499d4365801e00340ac809b0132007400d801f01b604a40858c07028e2a7c251887306d205742bd8125270a2ad405a8ac5157e019c000836506222af40778353069e1fb456884c70f3601c43ee8ac301960eac9c7c58b271e165c5648557273d4e3e238840b08914e1605a80db26870e5c48cc15d0af6016c09244a3801e00340ac809b0132007400d801f01b604a40858c07028e2afc4398ab9272a131c0388ac308d60dc41b68369153e057455984a3156a0c5c7d48acb271e4e1409285770af62b144178ac0894721cc1b481290036003c00681590136026400e801f01b6042c6038147153e05749c88ac5273204942aa85710af615f45648ac1159e4d0c3c386bb272e1c5c3a8891912361ebc3d888991106128c28f8400a73304a400d8147001e00340ac809b0132007400f80db0216301c9c88ac5157e21cc9ca84c700e22b0c2358371153e0574000812300b62b042af9343272e0b849cc8ad106c21e1414280c90fba1e6c3f680f10b0a4e7c56384ff0b3a175a9cfc4e908fe16e424f939d91564e6e48b8896a73311ac1b8833706b2168c55d85d7099e142c3c48acca72f0cdc0008abd01de0d341a987ed15762b443cd82b70f0a1f741b380cb10be13a42c588b18f6622c42dc5395869e4e5455e53438abe21cc19b8147001e00340ac809b0132007400d801f01b604a40858c0700020d941878abd01de0d341a9834f0fda2aec56884c70f3601c43ee80cb09d2162c37185b9115222ac3db87ad124222049a8876f080218a42919342a72321cc1b881290036003c00681590136026400e801f01b6042c6038147153e057455f8ab300ce15dc282939105c24e542638071158611ac9c085d70322168c1b05395866e0d541ae8abb15a24e4e3c284cea723003c00681590136026400e801b003e036c094810b180e051c55f850510e62acc0338001157a03bc1a68353069e1fb455d8ad1098e) (ReplayFast.packedGroup 6 0x3408782b5012a0a3456e8bef173a0b5416e813519062e5465d428d856a0b4c16c82db16362afc5548c451695025608782b501f203bc00d801d01320564006800f051a02545598aa100da04d40378ad515c22e7c251831915ae0b2c56c80c715ca323627f8c8b8b3a0e9c2714b9f88d60dfc1bd87850f121e2c5778aeb15d219ec148c60f0d4102561bf837d056a056404a806705aa0b3c16e8291026a01bc5cf8c8b182603fa645cc8b02f63e42645c05f071e02f2643c37306d60c041838c4f8d5a094a5cfcc8519922e545cf429196ea2fa45fd8beb06321e2408687f70ff21eb43d78859108a0d9c1488264988b04d45cac3190f12128a56dc07100de2ada146c10f05b24d8a087c0f901de007c00d801d01360564006828d021e2b745f78b9d0f9a04dc27385090a1e32d465d85630f122e52087c28d01f203bc00d801d02b20254033800d001e241c559806d026a04dc0378ad5021e2b82306c34f070d043e4838aa10c1a2b6c0874bfd8452079a56dc0b90a0a2acc1d580ff2702065c2cb8ad9095e031c26e8ae4821f38847128f911c4605ec0bc8c1304fe09d41148ae7070e3e5c2ae835d069e0d540878aef15b62b643fa871d05321edc490876e8c1b241c5fe80b8851b03e400f801b00ce4dc4146860d157e01b4582822b01fa2e5e1a788268c1b2e5c3f8828d26e203e400f801b0c19310e2cb85d68c1b02e41b6806701fa03fc1a7860d16932d245614c1388d6165c5a38aed0bae0fa42828396972f1fc4146937101f2007c00d809501722ff45cb80fd045600341918e2d1c620e1a351c79308ee1a8a580c22b1602063c0e04b9796922b0c07e80b900ce11ac28280ff0ad6165c30683810706175a306c597064611ac28283ab08920f341f6860d097a4c842f2824f05052db62cb846b06e20dbc2b683e90bae113422483c7040207225a7c7930d452d26038806f098d2d1e2b5856d072d2cfe23883ab0b2e2cde1f484488fdb0d741a783550fd92b0e561806d16112bd642c8366851b4dc407c80ef003e006c04c8159001a003c146833706d20dc457a8abf00da2c141ae834f06aa32343f64af5a6e203bc0068af51f292c06627818f03912bd605c809517f921fe34586628ee7031c593428da6e203e4077801f003602640ac8067001a003c43f8abf155201b409a813700de2c145a080b7051a2bd40ba8e8f0ee50a36115831d021a1fd43fb87b70f5a248442c8207041a0634328867b16462d3c3c29351051a0d9a43fd37101f203bc00d800d001e21fc05b4aed88d6321c2eb487f812a02e443f8e211c4a3e4413f8275070e3e5c11581b31f260aa414a88d9957601b4580487f91b221fc74748d98ee64db243fc17526d91dce0ba8e8d26b50a2624884930d56153a0ebc3e90825050e0a1807100de304a0a1cc4500da34f207cc0ef0036007404c809b02b2019c006800f02b61dcc07c82b506d64d5c0a7857f0b3616842d285a7028603dc0eb8aef15ce2b9456d8785067e1c7414482d105962bac56b86dd061e21363b784c3a7120d9a144caef0f0a2b940858ae315b221cc05a8ad683af0dec1b5806705a60b3416d8b71104e0564621935d10e64ca20a1c06702b60dac0a785a70b42166c2dd857f06fe0dcc0ac936315422bbc5738ae50f0a1574085810f15c61fd43fb87b70f5a228445585b9098613b42938aeb0e1a1c445cb8aec81f31dcc00f801b003a019c0eb835706b603e456e8ad500e22b842d2846b0756113c9a3801881f30a240eb835f06b60d5c1a8837106da0da419b877302b6007c00d809901360564033800d001e050c2d2814901f221345a78b37160a2c8c3f68b470f0a1c742c2811b10fe175c27388d916961b7c15e8b6d0ede24843db885711f20d9c37d83110d664dac57a48d98a0e14045a1810b168921fe2c2878508da11a45a48b3f0cb215643b889210f6e21fc46c84030d2219042fa8af502ea072a426c46b075611242278631270206547d4867e8287075c1af835b06ae0dc41b6877301de007c00d8067001e4d749bc9361109a16f42df85a102862e9c9b38b99a642433a426c01b0ee6075c1ad800f02b202641a8932906ae4d741af93610f0a21cc621801f26f20a241b8815b00ce00340a4884d09fe142c9b381171f9521364268471155b02d41cb484d8236175a144c1d706be0d6c1ab835106e20cdc3b9815b01de007c00d801d013205640068aad15ba2a845778adb15b22b543c2831300e2043457087f50fee169423587b70f5a213442c8367057a0a2457582ef0a161c7438985d715ce15bc5764aad83ae0d7c1ab835106e20da419b877302b603bc00f801b01320564033800d1732323455685a519160522556c35f06b60d5c1a8837106da0cdc5564c8d95522d3c59b8b230f0a0c4c08687f50fee1edc3d6884d10b20d9c15e828916960bbc386871d0e262d1c5a686cd0ade1d7a645cc8b0a0a02e2645c46b0bae040c2b580b8955b05649ae937926c24ca45568785062604343fb87ad10b20d9c15e8c8b0c2a072c285828126e9322e5ae807116251fb63f68b4e990f0f0c2244af98892113c318867e83af1dcc0ad801f0036007404c809b02b2019c006800f26ae053c2dd85bd0b82166c2d085a50b4e075c07b8af9190e2bbc5738ae50f0a042c05a8ae2990f0cb41c3822b26f22fc4115932926c2)))) (q (q (ReplayFast.packedGroup 6 0x183427385bd0b8a13fc2858ae515d6042c16186b915ce0bb42af8adf07d22bb2306cae308d6131c2678ae702162b920edcadd0a0a076a148c78905222baa267c46b02ba167426785d6852311ac3c2878b15de2ba433d822f0521076e56b8add08d605742bb85d70b4616745778ae50f0a031c56c83550c1a0e1c114822f02ee2b4c57483170ee62bac16186dd09da076a3b9c773022e12f4257870b1f420f142658f9e8ee712bc25e90c90e16132c1e290c48c1b2b741868331066a2b4c3cb8885071e2b7a0a3c15d02b2019c3e68907015e02c427385bd0b9a173c287850317de320c65a8cbb196e01b403786b90f120b0c063810b18e632cc1768c91197215842af8355197a32c419a83e9070e11340ff82b0821f02540ae80f9003e006c00e809901360564033800d001e043c0a38abf00da04d409b806f160a2d04115860d065a1dcc1c3835516461f760638b4507661e7e0c780188ee71e0c3c78791169a2d2c05a892116851836115815d16361fb430683870f061e3c3c88b4d26f62d2a306c7ed04560c9c19a8b4d0f0e2b043ee4147801e003404d8099003a006c00f80f9012a043c0778067028e18343b984ff160201b40338b49161a031c3cf88d88ee701bc09b813502b2019c56787730f061e3c3c880b5109a322c5ae8b5f16aa24862798b06909b08ac55487910f1a21345958b6b26ce2fc2426c7910f1a174c0638b3516621b745ce8b9890532ca40638b628ee708ac196815d070e0d741a78355174e2dc43b98c8b16c22ce45938b5d0dbe0af405a8b5509e620a45ac85710b2a175c238847716a22d6c2af85b9115222ac45687b70f5a1ebc490888111fa4d4442684028ee70cb40ae822b070e0d741a78355174e2dc43b9846b098e02d45858b2b16d22dac59d8b6316ca13cc9b388289617031c594810b16592b3e09b806d02b22d246458b0d016a2c2c2748acf0f061e3c3c88b1516262c1e35a856115ff16e49ce84a4959f11ac2638b0f02161e1c3c48b1516261b349ba460d80ce2c0430648298f0a155c38e85b910521dba415c5b926a220a69c388a88c1b05640338b490c1a173c27f850b0a0a2b1c5668ac50f12042c564815d182518362358c8b158e18345668789016a2b140858ac9098e0dc44158e2715691e7e1d5819100311836235879126ea1b3c26386cd158a2b2456787870215131e0ae8b16828f003c006809b0132007400d801f01f2025408780ef02b2019c0a38135026e01bc41484c709ce173c27f850b0a0a2bfc3b98aa9045605743cf8b2b16d22d8c15b87890d7221cc1b28b3b061a18323cfc22b02ba031c5988b290f120b0c58886b902160e1c1768b2d0abe2db4592477396ae2aa43b944c784562c1c263846b0f3e322c554815d16662cac5b4878910e62cec193834f070e1e345b586df17e12cce0638b3116222ccc3c68b350dba2fc674e8b9d822e38fa599c15d070e0d741a78b3516421b743ef8b2d162f15c46214b1185861e24186833506ce2ccc42c86b70f5a2c0e421826a898f08ac0ae8aa9164e0adc58884c716ba1e244398b39064e0e1c3c78b0316bd2c461ae834f16c24e4c59c4b07963a322c57fcb1f018e2c64554c355173920a6036815900ce2d2457f882909ce13fc2858505161a2c4c585878905861ae408582ed161e157c59f8b06905311ac0368137026a05643cf8b130f120b0c6458b0d018e236455488290f1e2c54581c31b26ed20a60ae88290bad2aa62b88577161e042c585482989da0b0c3c485970b462c3c58b86dd0fbe2c0c5ca823104722bc4588831703b70d9c42b885910b61edc3d687af124220a447e935103b6213634586fc8fbf0b0c3c4884c8f3f1e445d34147801e003404d8099003a006c00f80f9012a043c077815900ce2ae40a381ed04564e545ce8abb0f3e131c566479f812a057407c801b0132056400780010f120b0c4398aa9157a01fc19387cf070e1e7c3c787df159e032c18d86b709da0d925cec22b158306341034aa985861e240ae8873157a0c9c1c3878d0f1e1e4c5688acf15960d1436f831b0cae130c9a944c782ba1e4430a838703960a36198817c828f05640338b49098e4e0c0a3419992322b020a3c15d15724df40cc8acd0f1211ac3cd8ac7051a2aa40a385d695530b0c3c4857f0b2e168c5648ad10dba0d245548b95157a2136187871d10992e560ae8327069a0e1a554c34905861e241188239156a2b2c18b865927151e6e235815d0b3a175c2bb84cf8af60e5a146cab902ba4df40cc8acd0f120b0c2358ac709da0a3456286b905da042c2aa8c4315910a365668abb158e1b841a0878908d62ae40ae85770bae15fc2d18ad1051a08c411c8ab515960c5c32c938c851b2e6408b93211f4d06662859375028712f405d410f82b21f3448380af0162139c2de85c50b9a143c281810f00da04d40a1822b0f36133c0cc828d056e0b0c6be44cf86aa2fc2146c199051a133c3c48dcb018e35f23cdc327069e4cba267c4cf0f360c3c6be86b91c510a366b980c71b3906666b180c71ad5050e0ac81431a7e35046938d470d720b0c3c482ed0216157c6a18d3b07d2046408b841282330a242a5410f8f9a140c28780b1015e241c0838c49188e301c60f8c4d0d72046416187890332042c9978c4b066e03ec617830f1c51025607c80ef003e006c00e809902b2) (ReplayFast.packedGroup 6 0xe141c180ac8fbb1e443c68ddd0f1e377c3c98ddb0fba35b4426888102ea20bc6888bd50c7e3da405a86b51bb122061c1837910e3079c0bc484d8f1a1f741408d6c905f1e343ee8d6d0f1e377c3c98ddb0ba60e141c181751a2202b430f8a928fdb1e4c3c885eb036e18623eec7ed0f221e346ee878f1bbe1e4c1bf837104b21adc3ee8f6906ca1b5478e85e10c323dac0db88291d891f763c6878f1bbe1e4c6ed838306f21f72414c2ab052e04c23f6c37907061e343c98ddb0f1e377c7ab87dd8c7e079c68847d3916e17723dcc0b517a91e6e3d888de8ee70e0c1bc81e28c3f041c0e6863f008e019471b445f90e223fc46e4221870604e61bf81c8826304e401f878d02622cd422f8d7f0ba60e141c180250f7104e63c687931b2a117c6bf84630f2236642fb878f1b36187c67d863f0f06088434988df0f6222bc42e88dd0f5e1fa446d87ad0fee1f747b486b71aca04c459a82c902ae1f4c27b80b501aa04e45dd461f8f1a1e4c6ca87911b32117c6bf85f70f1e366c1c183790f361adc6b287731b0218f47ab81e30f261e440ba861e8f371e343ee87931b2a1e3c6cd8f690c7a36043b9c78d02622cd422f8d7f004a1dcc54341318fa61e343c98d950f22366422f8d7f0bee13dc3c78d9b0f060e0c1bc87ed0f3602cc0588d6517760c6c16186ff026223ec0f587ad02d22c0a3cdc7d30f1a1e446cc878f0f36366a3f6c7dd0fa61e343c98d950f2236643c78d9b19f618fc7b4879b8d6e1fb2098c03f0f1a1e4c6ca87911b32117c6bf85f709ee1e3c6cd87830f3604c431e8a8700b236023f6c0b31ac91f7625e87d3872a117e3e983970f1a1e4c6ca87d31b02117c3c78d9b0c7a15943c88d990f06174c2e787dd079a17d43f68a87044e1a4c46d87ad1102100c0248bbb016a12f46b286b71ed11fb63c687931b2a1e3c6cd87d31b0218f42e98385070602ac04180851a623624306865b1ecd1f763c687931b2a1e3c6cd87d31b0218f42e0838507060dfc1bc8371002a0ebc0a7932f1d06364461680c316691f4e1c7878d0f2636543c88d990fba32842fc82c70f1e366c3c18d8b0d6a13cc2b0882882631e3c3c68d9b064215a43c98d9508ce089c0ac87911b321e0c1c286ff11f623f43d687af0fee1f4c4568113013e16e406d813100ce007c61647dd8f1a1e3c6cd87dd0f2236643c1838f1b161ad427985610fda17d4414c6ff11f61eb444b84a48fdb174c2e7838306fe3e623efc017039104e63c7878d1b361e0c2e0838506e215a419085b902260d9c09c80db029630b23eec78d0f2236642e7837f05921f3459a47b9815a2a1a3cfc31b0ea91e6e19085690dfe1d5447d8797922e24523b9c5d3070a0e0c02c80ac89431ad427985610dfe12849cd88fa8d0b1a9c96a46838ad20452306c6850bbe1a0a0ddc6ab0375133e35682ff04ad131e1c5803b07c50d9635492c885db122415ac00b1122234c3d0429185fe03f20edc9050f7106ee3c7878d0e7615140c041999046051e98a83a2826f0e0c1b88017002a081a087c78d0b46175a085c6110e1503ee2ae8581013103e61188175038103be1b386fd013731bc42d4099905e045204ac5c10f1a2be200fc3710b82053200ec01f0036007404c809b02b2019c006800f01f2025407782b506fe043c07d8ab315ba01b40378ad515c22e7c09b8ae30c1a139c27f850b15ca2bac063810b15b22b9c1658ad70d720bb42af8b3f15bd04de235837f02ba15dc28285d70b3a1dca07dc10f02b2019c16680fb037604d409b806f028e2c8c3ee8b40828f0b6c16682d3056a051c0cc81db191a20a45958b1f16d213cc35c8365062e2bec1bd837306d6081c0da81e283b70b6c16682d306f62c745938b5d0f1221cc5cb8b38833312fc0638829164e2c6459884f30d720bb43c4855f16162cfc592414785b60b34169837f02ba15dc28281db033211ac64585d716562c7c5b485a30f122dac43986df028e2cea0ccc19916ad076e282857705b60b34169837f02ba031c5938b19166211ac26385d7165a168c59a86dd0fbe2c840a3c147022e3e9c1d581b5003106ee03382db059a0b4c1bd815915722aec566878910e62e5c9614199875e1e7a0a3c2cd05a6321a07dc2cd021e2b6c46c8ac301f601b40638b05191a2c3207dc10f15b62b0c16688d905b60b4c1bf8373056a056455f8ab9159a1e2443992c303762b1427986b906ca0c5c55a814709fe2b1c08582ed1592157c07d8198828f11ac3cd84c7158e042c564410f86f60dcc15a815905aa0b6416782dd028e04dc03781db1906324465d878910e6328c0588cb509e61ae41b28317021e31aa0edc2dd059e0b6416a837f056a143405881db08d6131c14884cf191233446658ccd0f1213cc35c855715fd0a460638c991902325464e855709e61ae417641db86f60dcc15a8cc9190a324c661878909e61ae44398365194a0c5c0878c6c828f0b7416782d905aa0dec1b982b517d22fac5fd878910e602c49618bf309e61ae41b2831717ca043e643811703cd03be04a80f901de007c00d801d0132026c0ac8067001a003c087814715662b740368135026e01bc56a8ae103b60a443c1878f0f221e5c57580b512422b8a148c291016a183427f877395ca031c56c81972701076e56b81db0f061e3c3c8879726f62baa0edcad715ba057414881db15c6)) (q (ReplayFast.packedGroup 6 0x2a64215cacd16dd051e3c7878d0f26384c2b4815504ce28ac51487911c221e0c2e98385070602a470e8e431532004422d800b0b7210ac3d484ed09ee051a3cfc78d0f260dc42e0812f070a052c63282670f1e384c3c88e1107060de43cf81eb1a4223f43f38d710d6e3aac0ea8e3a91fb0c842b487830b921704359868511f91f9e3c687930b9e0dfc1bc8283049604c406087b98f9a2dba3cfc12f0f1e1e343c98e13064215a43c88e110f060dfc1bc879f0eaa35c435982830496212c09880c116dd04be3c6879304ce0e0c1bc812f0f72078469047b98f1e1e343c98e130ad205543f387ad0fee210c13385d3070a0e0c0238844825f1f9c3d687f70f1e1e343c98e130ad2055413387911c22174c1c28383015a2a645618df5158a1adc6b88843008e34840ba812f01661ee2097c2670f1a1e4c2e98383070a02b454c878f1c2615a40aa87e70f5a1fdc4218049025e2b0c1c78df4958b1e4c3c687e70f5a2b0c6fa89150fee1e3c70983210ad21e0c5628750959b008c66b4ac58e1a1e343c9878f1c260c842b481550b92170408880db097a12bc2a68f510a423822561c78d0f26225c3c78e130ad21e4470886b509e61292560c321157f15a455cc15502291f9e3c6879302aa1e4470887e70fa22dbc27d82c901a92a4e25e86da904b23844124a878f1e1e343c98e130ad215845f180b51be91fa647f87e890b7216c1b3409b81360d9a490c7930f1a174c04a860c8fd7179c30b44a187060dc4413431f8f261e343c885c1070a0e0c1bf8371002a005c0a781c918ca17a454986171c020eac0618def00de3902133c78d0f261e3c709837904ce0c8418d831f17c635c46908117016a4d0a133c78d0f261f443c78e1304ce15a42b0856517c637d4161805715320aa63c6879316de0e3c0128dce84cf1e343c887931c221f445b782c909f61e0c490801500262ae42fa82670dfe1acc5548a8684cf1e343c887931c221f445b782c909f6055c01f878f1c261e0c2e785c1070a0dfc1b888fb12021eb43d987f70fd6210c06a8be3022e052c63280c30182380409884dd055211f411f84a104ce2aee6fa80b51ae12ae62e985cf07060dfc0e483cd0f712aa63c9878d0b9e17041bf837109c60ac470080c5026124863c687930fa22dbc2e785c1070a0dc40a78c6512422aa40618e011526138a554c78d0f221e4c70887d116de0b2427d8157007e1e3c70987830b92170473e80d5150e1f9c35987ad0fee2454421875117c61c3408b854f1cd6148c704492188162482549c7930f1a174c1c28383075e02ac6e78025153124863c687930b820dc41c2814f18ca1f445b7879107060dfc3418a870186380454983f107e624842ef8017075e1ee430b81c89527174c2e083b31242113c31883f4950f1e343c887931c221f445b782c909f6055c01f878f1c263a1406a86b50d6e1f9c6fa8d710f5a02d43fb884317c524863c687930b820dc41c2814f18ca1e3c70987911c22173c26e848b0a8637d435a8e9b1cc604a4742484b8f1e1e343c98e130f22384435a86b71bea02cc6b842a392060a8c3da884a9093248c42448fd8a9a1c343a848ed9e6a3a143c9878d0b9e17047a884dd0996380246fc8b30fd523763c9878d0bde080c33f48d980260822421c32102291e7e35b879e873b3c7c765837f06e23a14154839c905f1e4c3c6882f0bee210a417c7930f1a20bc6e748b78ba60e141c1808501511f563f488ff11591ec63d887d49003248c4004891921223b2442c2e925a522063d0800a90b30a64098484d82ca4b923eccf311e9a13247b546c98f261e3c3c686c90fb2384a30fc7910f1e187a422c0ad1531210e2fe8cd6905f17e465f40af8f221e3c05880af0db51f763c8878f0f1a38543708e048fb3190469246c98f261e3436447d187060dfc1bc8371265d1ee63c9878d16de335c0148dce8f5f3c8c9718ecc8d9318f43218d208d0712f41cb42678d6e0c6c13386ff1086245c47d461f8d524ae21cec295026109ae3da87d8825f0e0c097878d0f1e377c3c98ddb06f207ac13542c3825e1dcc3c6878f1bbe1e4c6ed826b9a2218fc77c4135873a4abc2ee412f825e0a0409a412f8f221e346ee87931bb604bc66085f91dea1e343c88ddd0f1e377c78286b51bb204d430f87931bb604bc6608225058e00fc1c1837f06e21fb430c85e70412352477c874d04ea02d41558bd5026205541a0934e826b05ec097c61f0f1a1e446ee878f1bbe04bc35b86b51ada37640ba80b500c504be30f803f02d21e443c68ddd0f1e377c0978a93026a2f540318569064205d46b682c302aa1b2209ac61f0f1a1e3c6ef87931bb601543dc412f8f1a1e3c6ef87931bb604bc0ba8d110c7e0a047b4412f8f261e346ed8467044e056430f803f02d21e446ee878f1bbe1e0c6b6831b058604d45a9826b108621143d687af0fa221643fc809f06ce04bc3418bd4825f019c3c8878f0f1a0e1408b80b1003e1b6c629812f1d3504d63c8878d1bba13ec161878f1bbe0c6c3c98ddb08ce089c0ac861f007e05a43c185c1070a0dc413588430f5a1f443f38859013e03541b38067026a053c629461f87060de40f3861f0f1a1e4c6ed878f1bbe1ee6688863f265a3da230fc78d0f2237743c98ddb0fba17e4660882f15261e3c6ef86b70d6a35b46ec81751a22187c3dc482f8ba6) (q (ReplayFast.packedGroup 6 0x1e4c3c88ae31b2635ec2fc8d7c95cf1ebc14b829f1ced2b8e3c98791193632742fb8c9095c317b42f3891495bf4c0c0c44adb9c9a3c445678eff15b617ac77a8f0b0ece011456ec68b1df12b6e00a8ad690533c2c1c1837106fe0de43f0882926712b5e785838306e20dfc1bc87e11dfe3b942e985cf0b823b7c223841d1cea138c158829f09a2360a567c5ef0bda179c77a82211dbe3c2c1c1837106fe0de43f087930f22173c2e08e7509c60ac414f84d11b1a325c2fc8d8e959b331c66485f719652b163c8878d105e3362561c7670cc91fde3c8878d0fed21667ad8e811e361d9c42c4abb9bce19646f147f78fee2aec36f86dd1a592aee3c687910fee04c43708d5a919f24244674aa98bee334254ecf790d0a3d5254ccdf90e2637ea543c5e106fe0dc45434a9391821772543c2b104ad2a067078cd50bfa373248ac5d30b9e0f32489cec51ed60a5c78e47178e3a1c5c04a48fd8cae2a040378c1a908b174c2e08845089923b667f87131a35235632e865b008922ee45d92b0916f059499548979d263b943c685c90b823c442a785230ece37a2443c5dd255e0e82425c2c30f261e3c6ea86571a1e18fc6eb48458bbe174c2e088270bda112241dc6ef1e091f3e094807f00164b343e748278f261e341c183710c1a19f42f782068d8b1b142f242258f1608942fd8692901708cc05446638c56198c1f1887b11a91ff62cc87808fef34bc9658d568fcf11ec11d80aa8fbb0cd43b047d788d22cda3eac4710ada175a348c78b0d211f460af814e8f731b442ba875e8f6f1e3c16b86cd0e0d1ed619087528f6716ec2df84128f5b13fc2ce846b0bad100e22e84028f43055418980e502211cc61bb85cb070a1cc43b0411582b201242b3811484cf1a9c258849483330b2427d85b90faa035206cc199031102561bf809500260dc4158878d0f1e0e141bf85cf01b22dcc3d086c91b36099c3d1c5cf0b82138a3d0c7a1012a1e3c3c683850ba6173c1c1837f00260f340e480d91ba6336c0148b728f43005404a46c98f261e442f4839d878a185a04ac78f0f1a02546e983850ba6173c1c1837f01562a7406c802516e502563c985d30b9e0e741d586c9079a179c04a87930f22174c2e7838306e20f344138618894301c472f439d8f1e1e346f9839d0c3e2a743c983850b9e17041bf837101b2053c5b98c6700de397c011860d0942336a3cfc8b30fad0e763c7878d008a173c2e0838306e2194432d8d61041e1f440cb801716e60e746cd46c98ba617041d5844e8c3f0e142e98383015510ae1138467013d0e762718266863f1e4c3c885d30b82113422485e70756185a133c78f0f1a1f741338e04855322cc3fe4267818a3a2206ec0dd17c22f340758b9281bb037462080e11b71090e7498f1105d23b62097c7b51015037607280df18c502be2f6867c813b3b0c7af82971e35011606e8267008a027471d40458f1e1e44549878d0f2601145f180af025e1e343c98b6f0ba60e0c1c28267015a2a6418f8acc825f1e4c3c6804517c602d46fa8a870f2238440578b6f059213ec06e87830ba6173c2528395112e0f343d685f511f61bfa04ec78d0f26174c1c1838504ce02b454c80dd012e398c3c687930ba60e0c1c28267015a2a6406e87d116de008c66b809d06fe004c154839d038209d405d409d8f1a1e4c2e98383070a099c0568a990b9e0dfc04e8cd700461ee206ec78d0f2601145f1878f1c261e4470886b50d6e2aea04ec78d0f26174c1c1838504ce02b454c809d0d061e3c70987911c224dcc6b886b71c76025c7318683072e12bc00a88ec813b0b0c13387930f1a34843649304808b099c3c7878d0f26384c3c88e110ba60e141c1837f06f20dc4056932f15322dbc02282c30092008c66b86831c761adc6b893730d9238da022c5d304ce01142e48412808b1e343c9838306e20de41bf812f265e2dbc2e9838504ce02b454c804501ba38242a185cf0b82008c66b831f09ba027470080c318c903762888045020e03fc097809d8b820dc41c2879f029d01161e782670f261e342e0838506e2052c63280451c1203842c38e2501ba2dbc3c687910f26384427d878f1c260c842b4815504ce1e0c2e98385070604443fb87ad115616e404e884481bb1e343c983710b820e140a58c650b0e03843c78e13064215a40aa83791096044474d87f50f6e2284294870d0e2e36fc30f8304808b1e3c3c687931c260c842b48155008a03745b7884b02223a6c3fe87b3123a23f206ec0450f1a1e4c1b885c1025e0e140a58c650f1e384c3c88e110b9e030c0608e01026203740a38df481bb1e443c7837f06e2126435a8e9b0db609e415640458f1a1e4c1b885c1070a052c63280df1b7e037402241478916137a06ec37906e218cc18340458f1a1e4c1b885c1025e0e140a58c650252099c1c1837f06f2011406e82c307e622dc54c80491c3a004c99781c1085503761e787930f1a0fa40a38dee808b04bc2e7837f0f3e1f343c9878d145628a409780dd0ba60e0c1c2826701522a640948e1d008a002c3d087a31076037c0838b6f016e030412c8275048639423cfc7930f1a0e0c1bf837906e20054009932f15522dba0a3c78d0f260dc42e0812f070a052c63280df1b7e0374096812904ce174c1c1837f06f21e7c48989150f6e1eb444388ab028e004c056932f0382) (ReplayFast.packedGroup 6 0x30940378a82813b007c0ca801f07060dfc04e85e9039102765678845013a2b3c2e085d300ce113c0c585df076202745678aef0b82174c033844f0f1e0dc41c1820f1aa21e346a9837903760c1c69987730e26337c2408f6e8ee717841bc837103760c1c12a801f02ea1dca0ddc18b0bbe06ea09cc3830272007a1c2c7910f1a0e149608130870b1b743718d86803f007c2f58ef5003e2c0c2f885c10ba6027403385ef089e209c566401f813a019c1c1837f06e2081c00f8385075208842f685e910b22bbc1558ada8753062c2f085df0f1e1e341bc83710e7a1cec2a28300844302741108aef0b82174c033844f07060dc4103818b0bbe1e3c3c6837f06f20c0c1d48ae1158a354c6a88d330e263e041558a6887530de41b88303013a088457785c10ba6019c2278383040e090c4228d32870b007c1c285e91de90e160c5809d00ce177c2e985c1070a113c1d483b195c20274033838306e2081c5778ac51e1617042e9809d00ce113c1bf8371056229a21d4c09d070a2bbc2e085d300ce113c1c18371040e17843c7878d06f20ea4486830704ae0a144228d531aa234cc1d887131f01211604e88279dbe109477f43b18f1e1e346a98d511a662c5c3898ed116163cea1d4c18b0bbe0ea40ddc1bb1d6d0ea604e8385158a17042e98067089e3bfc44b8f0a870b007c110c5e71de9007e2fa838306e2027403382070bbe007c4138aef0be60ec4449401f87060dc404e8067040e211400f85ed07522bbc449401f921a007c0c585430bc24d2200fc5f507060dc404e8067040e0e142e98379003e0c1c48a8f110156224c3c88a8715f217dc2fd822095f32a1c41787910f1e2be458c4b1d9e661a2c7984b038be217ac48a4af995f217e43898cbc950b30ac0378a8495db1bbc3744a8d989a01bc5464acd8f262b3457685fd0bf2370a576c7930f2237ac2fd8dc48cab19545544ae18a860fda534cd2b0f221e346a986df1a9d24360c585e10bbe23ce3c7878d0a821cea460c389074a208e374886b0fef234c47947a391a6243232ac6e315c508865fd806d14d1062e32a818b0be217a411046559e16062c2f485f1013a019c1b883830bda083c3d18aef15c22bb432a87910f1a3b0c76687f7163a2c0a3fbc7930f2231d46a785f91a9919565768ae1013a062c2f885ed15de4a8c3d184bf00ce0dc41c1820f0f1a1fdc14292f5104621544608b17163a01144e38654963b1e4c3c886dd0cae357258bc7910f1a354c36e8d4e960701146af85f918fd2bb604e818b0be217b4577806706e20e0c10785e907522c0a570c18b0bda3bfa3d1c18b0be20e0c2f4837f039202740c585f10bda2bbc03383710706083c2f487a3075a2c0a3d1c09d00ce17c41b883830bda083c2f485e10bbe1e3c3c6837f1ab62bb47618f5b1ebe1d9c3fb8f6315c20aaa0c5cafb013a062c2f785c100ce173c26d838306e208340ca85c10ba6027403385ef089e1e8c2f58b170b9e0f3455447a38bde17ac3c987910f1a378c6f38de50f463dd47ad86df0bf2360c0c98cc4962f3cb42128f5a95bb2b746f34b039dea224e3c88892959b1e4c3c88acc95f72c747854af98f222c0c6564ac5958a2c5c799418b83163c2a570c73d05fe0602449caf915f631ec2fb8c728317173c2e084db013a019c1c18371040e4a8c5708aef163a062a240c7930f1e353431f8d5083171fdc14285c10ba60274033844f0bc2177c3c987910f1e1e346a589bd1aaa356c6ac8d570cae3b247998f4f0316107c4108f43114e0fdc44985110902126435a86d31ee12bbe75b81f31dfd2b862e785c109b6179c570822115de2c7677684c91dbd2bbe77a8aa98f222aa45774b1b8e920252562c421084a3ca2554c791158a37f45544b19989a351c0368a8c962f107c7a1424982ce092258ac83910cf242443383a187120e82577cac51b9617e465b485986e20dfc15585e90bda0eb43d78aef15c62162589c62325bd2c46468886896170e2498c929c95331e3c3c68a990e2e36c43888dae91a323c44684a998f1e1e3454c8dac92174aac4854b0782ce4b4a57cc7930f222be2577ced11ec62bbc5714b0583161e9600587a510412c0e2fc8da295df3c9414a8e8a910b059c4424ae78c521d9c47888d10cc92b5e2ee800b0f4a22fa55dcdf11a9e19646f547a38f261e3455d8d4a813b1e8c7268013002a1e342f085df0f1e1cf41c1837106fe0de43f0818105fe1cec2a392a3013a2b5a56ecd830dbe3792562c79315892b6e3fb8f5e813b17b42f3878d0bc2177c3c7873b0a221cf4170837f06f20dc415583010a8a2454110809d15c61ebe5738e6f0f5e0a6475c409d9e363cb47af809d26123d2a3d1cadb159e393400a87a2950f20bc3c9879115021c4c6568dbb0bfa3682540c7930f221e3c54047a39dfe3c447858767008a1e8c2f58add1de91e8e77f8f111e161d9c76f83890f1a0e0c1bf837906e208243f088290f462c141428a871dda13245814a8786f20dc45778307150d2c1695e8130960701146ad86eb0cb623d443683a4958b333c6fe8dc8905f1e443c68045105e2b142fd8dd096031c8c99f848895db1e4c3c88aec95f717e42fd8d4695f3357463c85fd1a892bbe2f08543092d216642c8f5e95db355c63b85f91aa92bae1c483a50e37002c43389090f311c5638a871b01292ba697f848895c7))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0473f838699931d443cb8af4998713342424cc18c2a1b5a65fc297031132f614f8188997707340be825907f2190c65cc39709321b0a65ac54518852d260e68b4899670a641244cb1865608a41c34cad8e8a1cf42b78c84830b0a5c0c24ca9852e4a6a653c6ef0d7d2cb62398b4e84e31ab41388b2c994b08d434f4ca384b205ea60dc2970312067c60d4ca18fee207a60dcc1b02f532769a68526993307340bc4ba1899a2e8264ac4c90745130e261877099231444756472f8e5e1b62647c3b707293236968888099171aac24a849309ae14da644d2b702dd321e3a2873b06521d8a642c32f0ec5320e168870691ff1aac24942b3883e23fa157c2b306d60aba47fc8ff07413206256839498ff06a40c44c7b878a0e4a63bc4ab092931d6256839698e71aac2578493092a0e4426b83c10a6d31b614f82971fbd31ae28884bf1885319e257839498cb0b6c3834c63872a314e27f84e28a6f14b429b85d6989b1d0c3b18c4986d21e02623d3330fa53116256849298871aac24b4c4181420172612c41f183f21b41d24c1b84b24a6a08ec11d020522ee1f182451175301e239869e97f70bfc44b4bf388da1a7a5f8c89d1d592fa62f5836d06f607fc0dc8be3855a06725f0c86d07452f5631788e0979b1a2c301411f81fe057408f85d695df147c5774bbb8e0e18625d3c29916c12e8614f80ce8e830b24430473f8e82178c39f4af983462be25cfc41d07492e7620e839e9733003c98e4b97853e4a725c9d37f019d2dce4048366914f1fdc45348aba57e0f9a429c80910a5222e44588aa96e30fe498b4b6f872a0e4c27e85730bad2db630d861705b62da6280870696cb14442444b63909e2bd25b0c26325352d7e1db8b5d89320e525adc1a3116d2d6637485fd03112d56562877096a70cbc4654b51877a0e8a5a6c85f26821e825a5c29925352d0e0e68b431693067c0bc4b4387f219041c983b70c051b0637786c0920b24142ee4b41883e0f8c95f83a4967f0e4c1cb83b7167712641d18b39a61e121259bd31d166720f494d4b2d85ea0952593c2f7164d2ca623a80aa964f0bf41c34b258a1e02ea591c7750cf92c8647d87970ea12c7e208839696330d5c0a74b17812e014a585c4c9099a4182581c239169d2c060d58af9801e05ba0b6c19f02d92bbe1f3889d11992b7604b800d0f3a1f240294adb802205ba567c8910dd12b16458892a958721dc24d85b89247045c031491784ea242635682ff04a92416983848491ff0f8c47ec3b711e30fe41c948e98f32239e95683a291c31a942f248d387fe0f8a466c51f0911231620f83a49167045c05e48a78dd612243b285110e891eae1c687aa914b0e34580409982aa0262251c155094503ee0aa80fa8cc70e2c331455f8cba23f20ccc1570331100e2af84028f6b1e1c3da484382aa210a085c7910215218e3c893748dff1e2437f46fd8f121bf237cc7890df1044e0aa811282230554088410d82aa04323b7c7850edd1dc63c287708edb1e143b646fb8f121bea3a7c7870e9d05be0b1816e873f0e241cf43a387120e8a0b9c16302e505c60b1817082db058c0b6409f82b2027a349c78b0d2503560ab80d48ea31e1c3a847558f0e1d523a9c7870ea50f8e1c583e287cb0e2c1f243e187160f821efc38b07bd0f9e1c583e68d1f1e2c34747ff90c61ffa42ac8b311492026459880880172154005483f90aa20fa3f2c8550fc91f0e42a87c28fe7229c3f947e3914e1f8a3e5c8a70f951f0645387c091172384445488391c2220a419c8e1106520b6470882c913f23fc44f489991fe2262451c9171145213e48b884e9143248c45048c391a623a245fc8f111991f2647887c8916b242446247bb92121eea457c90511cd22b648288c28bbb22fc2ee45b9916a16e2455c8af0b7122a645685b890bf22ac2dc485d915216e21b3c85f06cd1ea642e836680171ea400547998f32002a543c793003e1e3433e4485871a1212244c38d091104ee0a9813a94d3059c96d424782ce091a0c4c165031106160b28184830f05940c343a587120e9209ec1530279112e314844a844b118c11247d18b421f423ebc5970fad1ff63c687fc8f731e3c3dc49218f223e723eec78f0fb9202e0b0880a8857056421547a18aba1e8248cc01f124103e616980f891971e3c465491585a64daa056c1610159029e0b080a6814b058405240ab82c202aa054c161015104960ae8124829f056c0a7414b82b6052a350c7930d411a7e3c9869e8d3b1e4c34e469b8f261a6a3b1c78f0ec51c2e3c8870a8f031e343c047098f221c22383c7910e0d1c163c887048e071e44381414982b605220a6c15b02991dfe3c6877e8efb1e343be477b8f1a1dea3b0c78f0ec11d7e3c7875e8ebb1e3c3ae475b8f1e1d6a3f3c1610fcd2436198891890c30d9c2dc8ba110c1225e08b810290af215c1b3487786ce218c430485982ca4bc2228c62d0c4a47b2225c62324250ec61c484c90761084622885bf0895082e105836d04211f3e01c87ce908b00ec43b48318c522b0a32ac3890ca9209e49188308ee74ab4407465582ca0362240c16725f10ec628e9310870b0e143c8878d15b90ea63b38044844318943148f6683774ab441c41958d76380a09cc4d10749027632a882e803f0e0c1bf801f013a17a42f881c8813b007c0ca809d075208842fa81388317) (ReplayFast.packedGroup 6 0x1e444898a84826f0dfc1b8817f056217040a7879107060de472c8ccb1ebe0e1414f813103161b74542409d87060dfc0bf81c90ba600540558371056202741d98ef5026e070c4178ae31e1617041b8814f0f220a7c36f8a8d1c8102761c1837f02fe072400a85c106e2053c77a837f06e205fc1588137155202745718e89018e06a45f74a9d852a4a6a54cc3b70741299e377868b144528966db80df17bd01f6974807c94371d2477c49138dba3c2a478c03d07cd0f7e95d83de91bb058c7534893a5be221e968929a90cf266469f484b808a18f404a483b8d1626aa3ecc16526064bd23d7c76711491e0e2668ae88ed31d2478247558a860fd237bc11701fd1bd67888d4516363c12342c40b07e517260f1805c8943174c1fc86270b8211343c9803b09421a2c50d44a187f2189c00f87930f223bd436486171dbe0edc32344458c4e22ea1fdc5d30b920e0c1bc81e7082638c41ff884b1dfd080e3a68860830b04dc2fa92a51dca3be40c283fb1dbe128410183f90889080e31382031c9a191e20f8867098d080e3c6801f0f2619f4317860d03da189c2fa820325460e0c1bf837906e23c443f08749255222dc45f819f2542326432644a19dbe3b9477c8627254a04dc2fa8415088a0fe41f18007110d11162e985cf07fb0f341c943fb8ba6170422381851dca3be49528137088a3b7c77f83fd07f6189c3c987910f1e1e0c1c183790d1610740228a011bd637b437b86f50c861adc3a68d151ade4aa445c81e302ea23449568cc710fe2e7410b83490b16385c43044458f26111476f92ed1dfd111676f87930f221e3c77f868b083a37ac6f68dc30d6a0e3c6f04185830a3c120e5c6af2645061609b8edf0f221e3c3428eed030a1b4c57d8b3a830b173c2e485c106f20dc435286a909b62bec788854906062a620c0c4bd072904d636e8134826f007c3c9878d0ba617040c08137254a23c40e584450c5e19fc33e81ed0892237477287910b9e17041bf83711aaa1aac0c284db0fb20aac4898d8e830b189c95185cf0b820e0c1bf837906e21aac45c84db254e2bec99c8f0b0fc237f40c24445826e0e0c1b881810ba617042238eff1ab220ea0e5c1cb026e0ef479441cb826e174c2e088f10d5a007c2f2862f088e06040e58445077a3cca222c7910f26224c6f541cb826e23c4356801f0bca18bc1de8b1c826f072c788801f088a1e4c3c6862f026e19fa222ceff0302174c2e08b431aad070e2fa8647159906060e18a9d144a17dc3aa85fd03963c44288878f0f1a1cfc2fa837906e211140c083011d9a0d943778d7a888b1e4c1bf837105fe0aac3d786471935070e54e85f507060dfc0e18a250bfa17dc1db87930f1a174c2228769159a005409b80ab0c1a31e42508a66888b072c54e8f11144a174c2e08445168700542264445803e1e4c3c6838306e2111431782070cfd2a7600b8a2495033be475381d51c6128961de8ede9437280445d48f183963c423efc8f9270e1dba3b4c5f50c8e04dc3b447559df21f7c1db88f10ea91f7e3138ee48eab3b941c583b70eaa4b7c975839509323ab42578eec8eab001c1f2839510f212649758ead1dda1a143aa41cb876e1c3468c80451df218940e587110e921f7c1ca8a251e0a35a43c98a1b25be4bac24c8685150212fc2418eec950301143c98df70dba3ab454e4a258e1a17242e085490d0a3c123efc7930f2217242e08e0718ce1522323c38306fe1f7a0e5c78f0f26346477c83b715022894513862511721f4c45a93330c8a191c2fa838306fe2d0c0e54d199b023be42fb863f0e92348c3888f050e1a1e442e485c107060de41b88d6506060d940f18d631a31359638685c90b8235946b1c6850a91348e38687910f1a17242e0838306f20dc469181e31e0a0d9434283030a92358a6abcd571075360677285f70e1a0edc3c8878f0b9217041ca8d810a92382c28e8eec9b0312643c78791145a18b41c586850fa622bc35e8f04988f311c3264d7f882a18326bec17503c535ee76581811ef935e60d281869a87350c1234d73830e232698d88c89ae3004c1064d6d87164b126b5c28504b2094a651c19f194535a61c6838b1e7e1a147a24d658f221e3c70587131b69358e3c8878d1c1a1c5c6e04d6187423b7a6a2cd451dfd2ce659c83a49abf007c3c9878d07060dc41048207088219f2372c6ef0dc923ce35588f29abb007c3c9878d087219f26adc86d0741356646c820c9aaf0e0c1b88015002e083a6aac01f0bc9354e3d187229aa307cc0c34d4f80724c726a6c79710bd2aee0b385dc907720ec3c987910f1a2aea6a5c51d091135260b292a898530fa42a44b2f965e030c6144d47852a2c1a58bc033162d2b760198adc9a8b3c443b38f0a8ca7194c2ee48299e163bd43b387ed1051350e97b8eac9a83203c95381889a7f22e469ec8b50c0934ee3d2818890eb203456d43e387c6219e433887491ab1e6c4944893883a3b7a41dc8d50f261e443c68d5d0cae357a3b4c89311aa2b323aac83b1e151a4e1138467064215a40aa891d11c61d4c3aa868f0d261bdc3b483669a6719ec3c04d2f85a21c22693c125065a02ea692c6ad0499348619881e69a3708bc34f4d11802e082a67dc68b188e192266dc6ab0a8a125266cc71b0741335e377860099ab4c1c2444cd189920e92667c1bb253533362de83cc9997)) (q (ReplayFast.packedGroup 6 0xc9258dc3570b42053a192c231064a04da57dc1b70bd61872574c1b702f12aa61d38448952b058c75181671daa2a360ae815f1e912a0626592fa94ff0c0c07e418b82c22a540ad8a6100ee29fc54080c103160df41b78c70950f05740af80b8950305840ad815f16ae29040378ac694371abc2494131871204c2479c86d118d23b62ed85d9001a1e6246ec4770d3523262d0814890c7033c1d288298fca21ba3f6c4fd0fab16740b647c780a600b43dd87c68f5b1ab412a47938c5a148c1f3479187164b1a3c7d2a7255a0e8c37081888f1b059414a8d3a8ed31404384414789fa051a39ec62f0bce23822dbc5b10b6a16dc389833f19911c5e16d8862856f0ce415b8af48e2b167c1ac877c8deb0ccc3b046c7847602b2304c1a90c0a23240c445d78cd21a7a2e9cb4f0d3e1d84304862f0b9f23843b14121824202da2e0c50f0e1514de363832f0bca18bc3b044ab8a820fd21fec5c50b76005c27143878ada15cc24a438380c6017c11980aa82471714091837f89560de605e80b906e30b543e6401f803e32c21b2c01f18e50c2e00f8b6e823f007c08f4309803e322a161c01f0a6d093e00f8b268487007c3ea4221803e1eb20cac01f1825061600f8b9482db007c2eb4137803e0e1a04ec30906d20c2a04ac4c9073d01163718664803f007c04e80450c6623cc3c7878d07060dfc1bc83711dda0e34785933902da144439f82e1012a3b7c5468eff253e4bbc09b4095813a0114319816d0a22007c1bc83710f1e1e3439f83f7082a0b8404a86a51e0a0dfc1c1933911e63bb478585cf0b820e6426484db030a21ac1d241858f221e3c96892eb048e121435c819482db3be4022809d0c6623cc776801f15d20e340b68afb1dbe122497592df0c463bfc0c2841525f505b6022809d0c6623cc776801f15d23c2c1c68a8d1dfe4a7c2ee93070912133473a4095803e027402286330f1e1e341bc83710e761cf42a38300803f02740228633003e243a022cf0b013a05b41b285e3150e357476f83891e22011438b8415012a3bb457d9310812b0d942f1809d02da357476f8a8707123be478880450e2a1c5c20a87910f1e1a9c3578f0515d2090c3a488b90a8602549568e0b0dba0e92022c2c3049e3be41bc8371008a0c0c2e085cf06ca178c04e816d1aba136c11f8f110f261e3c1108afb0e9237fa022cf111df2093c022809d06ca178c3c9816d150e1e3c1c183791b7a1c446d983e91b4e190c68083fd03c50b0e77c824f06ca3c443c9878f06f20dc435386af06061da46de424f9df2093c46e82c306ca178c04e816d1aba0e2476f42c39e2218943c9801f0f220b0c30b83b711724ab404e816d06ca178c54384151aba3582161c24f013a05b41b285e3150e10546ae8f111df2189477a8ea71dbe058c1c488b90fa64ab440683a1076e17ec1c9840b15022b6c718424f9df2093c0e6809d06ca178c3c9878d003e05b433f8d5f031e05e2127c2c306ca178c04e878f07060de41b885d307fa14441fa840b03ce093c68145d385863c4438883fd813a0d942f187930f1a007c0b6867f1abe1fb46ae85d30b9e0ff404e816d06ca178c54384411aba3c443c7838306f20dc43eb840b03ce093c47642c3813a0d943c6838306f20dc404a82c30c7e102c0f38d05049f05f4127830284430d941c1837f06f20dc499c86a91e0905b677f836514361aa457486f5071a3c441108a930bba205c9838ef91436351404a80450f221e3c345863f1552126436d825906ca1aa4788801f0f261e444148ef51d4e05b430c4aa99a8a011404a863f0d160de41b8836514361aa418186f51e221e341c1882903c63ab468285111551286e7828f111a8a286c04a4ae987060dfc1bc837102ce4ce237aceed1df20d9435386f495c707cc9594adf944a3182566c0e117952ace019931c86cb0d9477c4aaf9a6e34e43888d3495531e3438b87131a390e163618ead260e23aa1b2c365155235521b2cf1106ca0e143a48711008a0b0c345801f0f261e443c78f051dea2abc36943858ca22b321b2c09d003e0e142f286510f1a0e0c1bc86f51a8a0d9402280950586078c31f8ab2959b351404a43858ca23c4404e801f0f1a0e0c1bc8d451e16011404a82c3070a18fc41485e503c62ace1f58d1c955f0e3c30b4aa9813a18c477f4a8d813a18c46ae4a858c062d243244a65833e05ea48cc6af092d1ce639c80fc922722e445a8bcc90cf2e240608aae90974e1c3b8482f97a6314406f8da48d93151407f461f96ee30340728c048943044c1fdc42b0f621fea1d9c19f0c090b0e42582c28753059456f43858d160ea218fc1a9030d06163178a86813b3b9400f87930f220e0c1bf837906e202741c281851dbe3be43f08ef5002618643f6831f0c3e39340c781e3083e24641fd8eff094201821c2c09d07060dfc1bc8371026f005c3f0409d813a1b243c9801f0f22027430b83b70c32067c772838b1dbe39d4785813182ca134414f80d8813b02740c28ef4813b05fc77285d30b9e17041c1837f06e200543e6814f0156072404e83b707560ebc15881370262390473381a9053e070e5f58c9701862b62098c13103522fd4662806f14c904c61bf837102fe0ac42e787cd07161e4409881c31d063a2431381a90dc2219a0e1c0c7018a06a455941318f261e440988d85192617e46c341318262) (q (ReplayFast.packedGroup 6 0x17442e184db00823cdc73c8ebb099a1eac0c3404186de0df4158816117a6122444692ad26fe4a9c0c38e2b1cda01041d18a83004a03325e9c4c909963a1a1c2c7490709297e0198e48808305840ad815d02be01024b7ce330066394a03ac4cb052a1202039c16102b601cc03a806914bd219e1db819f0c390106433804112dd2ee697083a096af2a0c0208bb893d327a45ab8ee8979b05840ae805c96af150c7488035167738b4556c16102ba4cc2542cee100763922514c16102ba017a4f4c9e902c2057402f8a0093d327a4504cee1007a3a424f4c9e9140338b401b8ee093d305740ad80fd02c2017439889e887bf001c004862d07bd27a60e683f902b605741bb838106de3ba477081e31dee1b2431383031e1a27a43578f01095a09dc36c49e9800e00244f2c749188d1fa606a87e910b5278e1908750937f1aa412949b7991a09224d7c499017d26960368e1a932b09d40bd498d8a4212224b7ca61018229020f4cebf053e39ea0f2c1e506ea07a24a7c41f15d5139611384670d21138627285bd09c1250627f84da927f01b41a3813c926b0b34115818d039124be2d3814e8f73148475646a388160e4a0eec1dd03be04da015c9bf002e00aa34ec32f0f71019621d83f2805726fc009802a80b318c422083f2809f1404381402b97a6013c01581672022471c4df8a9500b205e40be81b3036e47341de869d00ca4724318840b18261a12032c5db0c8e0fe455680648d3b059c3f380ab08f211d44f489e3134a19048e7405982ce40444df8bd303ba1a8c34e80590156473423c846f077a279420f91c90f7b18c41f946a397a607740ef8167137e17bc3de933904024204351819d033e06dc0ba91cd077a24d40ed896f10ca24fc4a083a3120e0314497493582ce4204001802d129e00ba351c167137e420454a828503220d5c351807723aa24d420a84d1136e252401483fd044225024bec1db005925be3e081db118e219430183a10d1210544b7835f0c19253e0b389bf17a617bc10086a3036e47341de80d1137e064405d894f07420e8c03880c5135d253e24c816710d64bac25791cb1287132c24246a3937e059c0ce828506ae42044b791d509a226dc431802300da2632027c02b02ce3eec5e989bf00f6404404b91c7132a1a8c4a181cd076e17bc0bd8beb04b21ef40f3823503fe253c8e789070502474c02788650742105420f86810c624722027c00700061f144578053009e18f408386c312c7126405c47bd937e4c345e946a382ce471c8088fbb17a626fc0158a9500f626541db80970bde001c00185db033e06cc0da81b7005a47343de87c103b6091446388650c060e841598689082a4724318868104021a8a4a1c17917a501ee05281b3046605e2015c1672022471c8e88425005601ec4a180a708f211bc4f24943937e2f4c0b383b7077a47340db85eb0fce186a03dc9bf17a6059c34e91cd077a2f4c4df869d02ce40448e8842507422194456933300f51a760db85eb02f21f9c0ee861b059711e4055407b82ce473c5e991d10bb647343458bcd150a067c1fc817903ba015434e89e908f20e0a015cbd30056059c80891c723a210944df800700f607b416583a110d2063c0c1908100fe04a409390e302f20774106834f11bb045c07e42cb937e2f4c0b383b7077a47340db85eb0c360e4c2398d1a80f700ac0b39011238e01ec8e683bd02ce471c808802b00f6474421282cb13ca059c8e691d1239e23744b142cb82ce4044015821102ce471c8e884250bb60e8403d91cd17a6473c3458865115a4ccc54a8bef05962a142ef83f918250b2e0b391cd17a647444df91cf0d162f340cf817b02f2067416581dd26721a741ab897c80f72f4c0b391d1084a26fc0db85eb02f605e45f5819d05960774142908126720d5c03b91d517e6134430c86ed118100ae0b39011238e4744212800700063eec4ca83b70742219443481db0306025c015894300f611ac227859d1292030c84049b789a22d5a4cac9bf17a6059c04b8941077a47340db839502f602cc49846a38d4604da4b1c68b140124e604b8b3b129e258c4ca4931812e24bc4a08029126901de03b897512de24c203bc9b7127201dc4a149b780da25bc4db49c5836e0b5c0bd49bf82ce05948b9465d938a28244df865d1401282632c8657136d27165048a290cb6271263cc50b0a0e0e524ebca150dc2275a639c73f0e8a1a943b1422f8cfa1a1c1178b4e98e316540b684ff09fa0e52628c2210b3a0e5427e816c98270e5c1fa83930a0a165c2b5846b02d92d262ca8b4892df01c4037896e92af35343a847c782fa0b4c0bc46a386ea2f4c0b3816522e6304c80891cf18a2073419981df1f76029404b895718e22fac4a080070006067c0db87c70d4618f44a74c7182ce2f4c0b29173002e471c1de91cd036e2faa628cbd304fe05f45e94c1382ce05940099172980b11dc3504bef82ce05948b98bd30006004c00b9011238e2fac0cf81b7239a0ef41d0886503b600b4017809701a23eec090c27f02412fae0bc832b02f520b6416885097a7058c0b39130973b168c6994a3193a628443718a30972b1bbc479860496df15046214b57874a20a40664b4989fe090a5a1c3e7113b2274244499f933e17e4518497d92fa26fc036894e92c7008c4b14b3b926a17e44a94b2788120f0c0b64b1d859a) (ReplayFast.packedGroup 6 0x158c2524b8b8e9e0c4c06f813502b605741bb83810e1e31843da87510d6e18fc6108d7d0c3d294e2ea83810c262d3a4d7c15b0f161e2462e8aaf18bd20be0ad874f01be0584531813d06ee17542e58381004a312c417878b0f0e31742e98c60905f1d3c0ad80df027a0584531802518960964189815102ba0d9c1548115105e26bc1c78c56935f05740af89ae8e9f05741bb85cb02be1d3c5ef876314a62b7e36686cb017d294e2e5837702ba1d3c5ef87610ec6056c5c5833d02c2294c09e85d507022f7416484fb15be2d3c5ed8bd90e4e2e74188830f175a2ed45d8802317452ec61bb83811af92e760ae816114a6089c164878902b62e2c2e1815106de215c41387811a0a01b40378bb1173a2f5a682c65102ba07e467d8bb09a070e9c1e64cfb8cf223825ecc15d070217543a78bdf027a2f7416484fb15be2d3c5ed85cb06ee1d843b186a50e8a18bc5e7cefb1de21a2c77b4adf82ba2f743c485cb06ee1d843b186a50d66056c5c5833d02c2294c0a885d5070217d439e86ff0d3e240c5ed822710ee0c441878bad176a23943a285df1afa1862472c5c306de331a3a7c15b02ba2e2c19e816114a604f42ea8747062a33ec5ee82c909f6341439f874f0bea239410f8219044e2eb45d88bdb0cde3292472c7470e7e0b243c3815d02c2294c0ad8b8b0b8605441b7887710ae239441387810ca22b7c99d8bdb0cda19bc5eb8bb100de07e23a7c747059213ec682873f0f0e05740b08a530b8605442ea838106de2d3c5ed822708ce21dc1b388df0e9e4cec32887808e9f247c0ae83810baa2d3c5ed813502b617dc5e78d030e9e1d4c35a856517b20e3c4174d0382ba0e042ea8b4f17b617dc5e7816114a6119c27d82c90f0e056c5c581510c7a20bc68185b91a2b04b406a4d0382ba15846814d058f0e05740b08a5302b62e2c09a85c302a217541c0836f1eda1df406e85931a0a17d45a78bdb044e1a2c2614d0582b605745c585930f0e058452981511a0a2f6c113846710ee2184481874b0dfd34160ad815d1716164c3c3816114a605442ea83810d3e19443b88927125624b463788770dfe08643a58bb1116219c422d8bd69a070e3c5ec4cfb827a17441be870902ba0584529802500462f3c30a8ba2987b030473941358b860dbc386877d02692f260b0815b14b6089c61d4acd82b6057461e80e117912af60ad815d15992a9e0ad815d02be2a9c0708abc95bf19440b0815d14a6139422d8bdb0cda2f5a387c0df0ad2318209ec15b02ba057c56480df156104d62e583770e1a1d840b0815b02ba17541c0815f01ba2b7c67d8a89167a04f409a8227044636cc6558b4f0c2600946cf413582ba2f142e583770e1a1d846db85690642056c61c85930696057c59e816115121e140a885d50702340c1b38877125a240c9a88d051b662d3c2fa81351b6a183c6cf846509f2218209ac15d178a172c1bb870d0ec236dc2b4870f02b630e42c9815f167a058454489e10f0a2a540a886dd09f636b445886ff08ca116c3a48d9f026a36a41d38f2e9a0b054443b88e502be2cf40b08a890ba20df423384e510c217d427d87091b69340e0ad8c390b26057c59e816115121e142e8837d02a20b141648cab1b6a2abc6d984670e1217d430a86911b3e238c27c88b0955f17541c08611169d04f62e583770e1a1d840ad815d01ba2b7c67d8bc51b6e0c8461c85930696058454487850baa0e04328869f1b6619641138aaf02be2cf40b08a8902b630e40a8838106de08241068067027a35d40c68d01804632aa5b9c7b10f5104f606082bb16e604f256fc15b02ba1c743898ade99f7056c0ae8711159b2b3461f406588161a141fa8065032a0e4a665c2f304a933262b88124998f1df439e8780998b16840a54cb789d616242dc4cb1846602b225cc039001512ce25984b902d9326e0b2800a95df00f45774c93931a14849b24c8d87ea11a41fb4c8b8ada104a643c4af072d31c643e83e698b7169c3be4c598ada0e542388c7095c32b842a185e3092d311e2f186d305ae1b62621c40b07e12fbe3198c8687db0fb41f48c12963b0d340be8b1d02f52f4e1e183948fdb11a435583870d56310c3f6849496cf129c1ca4aad8c461f4a43fd2a911a221fa4f4c38d2601214e19e82f110a604ea020c5110b96170c4f4847d0082152c2a48aad02ba056c1488b6696d717a41e2861a96cf3b540ae8e7302b603f41708013002a3acc03a8edc968b06dc30d4aad80822a12545d30b111928a60ea8ada808328a4020841513d214445e992fa80e713340394a299dba01041f483ed00ca28a44b7404196ce17444f48aad002a0e04020837d002607242ea83cd0ba211f42e184dd1ce63b7426583bd02c2057c5458b45004632da5b3c0411de12d5e1708246955b05840ae933112dd297e3118cfa91b305840ad838106de23640494a4182b6057c6c68c5901822d9a3d7c15b02be364462d80c116d501ce31487ae808305840ad804103da01cc0498e4892df297c716404193d211f42e885c309be01043d5c5e92695010628889e9155a010400985d10b8627a423e84df0a2225bc5e992fb14be387c70d806b031501063d58bd308fa17442e184db0082122444692ad02c2057c1d18027005229023d5c36f06fa0ac423e85d10b86136c0b0815d1c663cdc73c8ebb099a0a7c5ab404188fa)))) (q (q (ReplayFast.packedGroup 6 0x58452d8aa7026a0ddc2e581fb0d661d8c55e87b50c7a18fc618861f055630d4012838f185d07ae0ad815d16fe0c840f5803f157d07ae1bb838103d605d41c7861a8557056c0b08a5b02ba2dfc1bb83810d76210c60e803f03d605d4101c02317d907ee0ad815d16fe0ddc2e589e3187e1d8c36584a5186904f606a815d06ee172c0af813d0ec607ec56f8acc83f7057406a80e104062f1c2c3815b03f603743c285cb06ee04f43b186b30ec231cc55382c909f6177c1a182ab179d0d0e376816102ba29345e3846702a217d430b86ff120222c42ac8557177e0e3c5e1413d855605840ae80d501c229341018bc708ce089c0ad81fb01ba1e1409e8587154e04d40a88abd0e7e156c7b68f770d163d841a18acd059213ec43088b10e9a240437f434382c20574526802500462ef430a8b9a855705840ae80d501c229341018bc708ce089c0ad81fb01ba1e1409e8587154e04d42e8837d02a20ddc2e586510ee224a4495879b0d2217d418c8761157a156c45884fb159a0aac385431986ee172c3178c7285571acc4928797125605440ae855b0ea222c418d84f517661b3c5e1420382b605740fd80dd0f0a04f40b080d501c229342c38aa7026a17541c0869f169e19442fa81090ee22af439f8927125624b42ad8f6d18de080c5668aaf00462e6a101c16102ba29340a882c909f61bfc458874d08b621dc5e082190ce22eba0fdc13d02c2057406a80e1149a161c09a85d106fa056c0a885d5070207ec5e3869f169e20bc335866d0cce04245d78bc101260c6455e821900da116c72d8e690f0e1cf473287071cc22b3437886f3040507ee09e80d50ba2170c1be836f05560c740fd89af159907ee328816102ba03845268baf00da119c113878b12da03a42c38aa7152a054427d83431162217441a88e3100207ec348893f0bf203040c4801b0f490d0e0ae816102b60ddc2e5855b0aae14545e58bc30ec21d8c39383190cee024c2568e54863b170c1b78780855703542e1836f0f0205840ae80e1149a161c55386510cea19e433d8bc100de0c641558ac515990aae27d82aa863305741bb85cb0ab6155c5e58bc306271b143b142ab82c205745268467044e1e2c2e881510baa22c442e88e3266e1a4421685f50bee0e641e68bbc827b05840ae80d501c22934553815b06960d1c1a180dd175e2edc01182ab173503560ad815d027a30e406a8db306260d2c1a380dd105e34d2189c15d027a2f140ad8c390baa0e0406a8db30d3e2d3c0848a25064215a4328815f167a0c4c6da84fb059216c40b08a89026a054418c80dd0b261dc4495892d116221dc22d82191b5219c469a43198baa0e0434f81611512056c61c8151105e19b469a8da90432164422d886082672c8437f410986ee172c3b0873d0ec503560af813d167a0c4c6da84fb059216c40ae8bc502c22a240ad8c3902a20ddc2e583810b9e28943b1810901aa0c6418e8d6719fe008c6be8caa8213057c59e81611512056c61c815d06960d1c1a180dd1a6a35d44728023126a32aa06ac13308ce089c430836702121e7c46f842b02520352099c2270265173e11384fb05920c842e78133826604b43f445cf864215a4233822709f60b24430812b03310c4e2d8813d02be2cf40ae81611512056c61c81350ba20df42eb8313058a0aec1608cab1aea359c557889b1b66037423385930e0e057c59e815d178a056c61c81510d661b3c3668dab144a158c27a89568b6304f40ad8c39026a05741bb85d50b960e043c587850f0e38646d980dd144a1c9c34f866b0b9d0c4e09e815f167a05845448d01027a1c3c2eb831302c22a2409a8aaf0b62119c6d9470f82b630e40ae834b0686037444d8d748baf057409e8bc502b630e41bb85cb06320c846b387b7144916c60af8b3d02ba2f140b08a8902b630e42e8815106ce2bd446f8797004a367c38b85b11b56158c27a8d1510c116c635986cb144a15a43a8431382c22a24111822719562abc6d9413d826a05840ad8151027a1d3c06f831314c6175c2da85b109ea13e427d8c571896317c3878b8b173a21dc111822717ee294c62e4b9d8ba2056c16282c117ee30843678716971717441be815b123e1c1c35986cb17152b162e885c306fa0dbc4d7c7091237331c383470f82b6057419c833f184e226c06e45d782b61d3c06f816114c604f42eb802317ed175e0ad874f01be04f409a89af0bae0aec16482c1184e317c6108aaf0e1e31723dbc6cd0ec51c3e0ad815d01be226c06e816114c6119c18985d106fa05443db870919061c3c630873f0bea1acc7bf8751123624743cd88b10ed6139244dc5d10b860df41b78709198e320a2ebc74f01be056c0ae85d706760ce419f8c19184e0374155c18d11362b1433a85c306fa0dbc3be82ab0d5a1d0a562c38106de082244dc5c306ee172c1b787610ec61c9c67d8780905f17541c0866f0d3d175e3a780df135e05840ad8a63026a05440ae83770baa172c1c0882f0432089c60c8c5d0bae1a7c52986510ce219bc6258c5501ba31cc232858f0ec21dc43878ac4905f1d3c06f89af02c2056c5318313027a04d42e8815110ee247c0128c4b105e308444d8c5f0e2e1acc366870f17171d44630489b8e9e037c0ad882f184204f40b08a6302a226bc18980251896294c62e88771136247c1bb85cb17161d8c35986d118ae) (q (ReplayFast.packedGroup 6 0x13ec07740dd91c60aa43d040d990be03569a08110813f17441be816102b605440ae83770b96057c09a80d5013e03ac0728a9f149604245c6878b044e119c09980d90ca2038c06e8319067e1d843b88b91124a24a49c3855b062a1e5c3cd885d0ea21a4427d86b30bea1c2c5c740e381aa027c07580e501b204cc0ae815b02122e34076813501c607ec2e1836f0efa18bc0ae816102b6292c233878b02be2a7c4b58a9502a20ddc2e5801b263a23843b18b910ab60c542ee885f0c6a1e5c3a940e382ba05840ad8a4b02be2a7c4b58a950ba20df42f385ed0bde19e433b870916f2024c5c28b8f00e239947298e571c8a17dc2fc878f00361e6206cc5c306de1e0407186b3027a177c099815d01aa027c075816102b603945258109171a119c113878b02be2a7c4b58135152a05441bb85cb01ba31cc19f87611eda3ddc5c8868b0ab60c543a88f61123a247c2f585e9116221dc7678f3909de13e416282bb01b1038e099815d01aa027c075816102b603945258109171a119c113878b02be2a7c2e8837d06ee172c3b180e3172203742ad8315067e07ac27d8707171d04f6099815d01aa027c075816102b603945258109171a119c113878b02be2a7c09a83770b9604f43b18b910ab60c5407180dd0e7e0cfc7b6863d170607ac27a84f9170e0e3c5c041eb82b6057c0ae8a9f0ba2054443082bb05922df46418b8e81c7057406a809f01d6056c07281eb16f6172c1bb876317220c542ad813302c2292c0848b8d08ce1e2c0af8a9f026a05441c081fb10be1e5c3a9863f0c3e078c0ba80e283d7170c1b7878103d507ee0ae815b02be2a7c27d8ac5171d07ae06a809f01d6056c0af815d01ca2a7c16085cb06ee1d8c5c883150ab604cc0b08a4b02122e3423382270f1625ac0768135152a054406e873f067e3db47bb8f7b06ce218431a863d0cae1aec42a84ef120a22ec292413d8266057406a809f01d605840ad80e5149604245c68467044e1e2c0af8a9f026a0544359813d1722156c18a8751123a22c427a84fb170e2e3c3678ac516f6037416085b6827b1acc099815d01aa027c075816102b603945258109171a119c3c5815f153e054409e86cd0da22e3c5c382c909f6155c4548c6f0dfe17d45e7413d8b960ddc3b0813302ba035404f80eb02c2056c0728a4b02122e34113878b02be2a7c09a81510baa0e041b78b7b061e0b0409e80dd18e60cfc319836710ee1e7c49687710cb22de41068067085600fc20981e71706012c30f413d82ba172c1bb876102be1c9c36280be826703540ae815b0b860dbc2c280dd0f02057406a809f01ca03ac0ad8583170a161406e83770b9619dc0998315061e2e445bd85370ec504ce04f80d501d603940ad815d0b0a03742c18b850cf62de419d865102be2a7c2c08b89158a2e3c1648161149604245c68467044e17440a885d5267617d42fb8d031701042606a809f01d603940ad815d02c2292c0af8a9f021200945c0410982b605740b08a4b02be2a7c52980e380462dd204fc0d5026a05840ad815102ba0ddc2ea85cb07022a9c09e8b7f14b60d1c0fd8acd0592027c2d6846708b6119461d8c33185e1a7c10186710ba6194406e8c11157a0d2410c83210985027e06a8aa702b604f40b08a5b013e0094617802314a62fb204fc0d5154e07ec56684fb02a2056c0ae813d16fe15741a3809f01ba161445888e3123a24ac071816114b625cc09a8a9506ee172c61d801b263a04cc084865106321dc43b6876106c61bbc3a88abc8267194c272410982b6058409e8a5b01aa2a9c0ae8b7f03f62b3427d83470aba054404f80dd0b0a006c61d88b101c625cc09a8a9506ee172c084876118e6188456b410982b6057406e8abd0e7e1a4c3458f76813f170c1b78781068e035455381fb159a13ec0ad815d027a2dfc2ae815103d616e413588b112020b240b08a5b0baa0e041558c3302662d3c41785f50212304437f8abd043201c435a8025013e30d41a18c2e8267056c09e82ab186619441a380d5154e07ec56684fb02ba2dfc2ae815103d6217499b88b111c6038c0b08a5b12e62a542e885d518762f24099868f004a30bc00d83cd073210a43138ad6855719441a380d5154e07ec56684fb02b6057409e8b7f0aba05440f588b111c6058452d85d106fa17541c0820318762f240998691004a17e46178f9917d907ae06a81fb159a056c09e85c306de160428d8583186e30cc1018c3b03d60c74339867706260aac3be431382b60e9c21c8c2f0bee3d02155c5d10b860ddc2e584db0d561d0c189849483d704f40ad80d50b0630cc10185c306de1e04099c5f5027a056c61d80d5154e07ec56684fb059205745bf855d02c2296c09a86510bce04242728abd11c6236c19082a90f2e04cc3da86b50d6e18f431f8c35183a30c40f5861e840717541c0866d0d3d07ee1a3815b027a03540ae82ab040607ec2c28ac501b90d1e0ad813d02ba0ddc2ea85cb07021e2c3c287871876037461f8b4f11ca1d8a101c15b027a035455385d106fa13e4617870902b6058452d861504050d0e0ad816114b605745bf8049071e30c2155c15b02c2296c2ea838108ce119461d8c2f0c1e2d3a0fdc0d502b6057409e8b7f0aba058452d8aa702a217541c088b110be24749a0939b03f630ec5a7860f004a30ba0fdc0d502b6057409e8b7f0aba) (ReplayFast.packedGroup 6 0x484a5f8cbf10c5a18ac94a4bf1a4d218a4932489b8a3e2fc444d49b782ce26da625c2e92425279687a862d21cd1c3e01d89e4860b0dbc2e58377060a1c3a37dcd4102dd026e04d86fa98230a646084bdf8c5e2f7a622c295053246a261dc2e9196524a601c81291876220210bd2190d4a4852096c78516a904ae2668ba1172e0a7c4c686eb025604a409681890ee2085c494883303f130ee78a80ce98734b7c3fb81fa986f15cc2bb8382986b18cc1fb4c338b8e16fc238854d07e130c601d9000985f1ab42134c27881a05b429983f0984318cc4874a6594ca062260cc1672606306260ec3530f01306614a86c31946062236cc6d90da60b5c3b449578c66255a594c1651651304e31791ee9823415c14a90de97ef0ba48a14bed8c662f7e35585e4960b0a54582424982c606941244b37852a2cda5eec1f300fd26de14a89b6979f2f3c8854bdb8c562a4a5ecc03d23912f5e01e91f0973300f48f647a58c4e2e62124c7a51aa103d607a8248979f00f48764bcb8c5610843c84bc98c5648325e3c62b0bb92f162a383f492d720840c446638842198a4abc9570a7614c44b5495787ee255c1fa4bc382524d947564bc1899a1a3a5dfccd302292ef614a92f4976f188c8bf488ba6362bd2214c88b08512ed617491e69767075456e489b807a226a5d8c03d083e2c5c6384baf834a3222455c41f115623125d6c4cb07122b5c2ee886d260e298c1ec848897471e2c3c48600973b16f40a74b21964209225cdc4cb11992e6631191ee8f0f1e1c3c486be8f9f0e2420f87ce95df107c577471b87121c6c51247cb8f9620525c9c86d14492e060948b809047208c1b34b9180663faa15ac16707120ad25c7ca25261e250a485c1670a420ba4312890b10212e363119204971708d45a74b898e9e4b9c57a40f581ea1fcc41e4b87907a091a5c2c4d10532218a5c0c4d1019d2dfe34581a91ae6180a5bec62315ad2dee2a383f696cb0a545a0c1a3167b35040b84b2980722b5a442c62511092c9e1c48d4e8f4f132414b81890f4e208257ac1a515e92c865c98838962f0e2425c4b1596ca0fd257ac29503112b7e12c8170959b21bc44a8796958b0a5c32a48bf899622fc5124abfa39e188c8e844818902188c314916889034594312916c81cf2234240937f01ce033a45fd30f0911191645f8644957b0ba43128674922320fc488483789960e2441b46398c72180a363c51f007a1b1a557c4cb0a3e4bea553c62715dd2a7631191f89517477c544c62323c1298e26583a494b72d3c34047b589961ed2529c4cb1516250a526c685081610543da83f4856b0ad44a148358a3e20d444a8482944b132c1d1479f901e2054956879e93cb00f47f649e3822e02e24d7c189005203324b5c40d02da10bc1f94957886e10324a7c05d1652018a49fc32b03c50cb6141832d017124d616b870a925f0b5448fc5030f99247608380f291bf0cb419588df06ea0cb419580ab00b9244e1f985970a990e1628e8384920b4054313901a90231d24390464d82e6193445f881091db1dcc1d048e9a5ee1212472c86f0745238e58a824691bf018c23a805c881b101c206431391be0c4c5bd80e518410c4e075831291bf2ecc6b380e11839236e315901c8fab0fdc64687d4919f166c0a4422d845a02aa443c171110e204a44ec56f0eb5113e2ce844e9137147c1f2487f90fe224e3118629208921fe823862520852186264868e90ab4074311901a908715ac2b983f4906f20d444a88cc906b00f4005482f853e06246508aec8fd3098c65447dd81a202ea3dbc431080e0fca3dac51125f51e9e436879fa60e1e5e1d28793882a2d941fb478f853e068c0c444ab8a8212ac3f683f68edb141c249475f901a20dc5344753a6fe03323a8c51f007a4b3a3a7c26315391d0601e88e88e6b173c54943d58c5a408a1e9c3d307aa1b1a395c72b0c5a189481a472ba06e189c82247178a3a18b44f4440d881a05b2387c54d013d1bfe17485211a851bd63e689070de3140c1da46d1a046189480d46cf912a1ee2366c51107f20fd2363c2b51d590ace01d82b28407055c10146c382ce224a349c62310fd1a3e1c6890481c7055c07142ed82ce0bb233cc03b129d19d60b192dc8ce7188c489467188ae32da335c16709710ade18782b68cc30f04593465398260fca31ac1631625183e0b18b988baf00ec5a041998f1206622e9c6a71889173e1c48c9a8b83003458b431d806623b209cc3890271042e16d810a838f13ec18e41c5838e0dec0e245b787962d9a0a3c595028d16c601e8792895718cc255424d8d5e0932262c15f09890c861a983208b5b0d5c662435f86be316a2c8c35f125d15a628587168ab70b742e045538a02320a2a8c47b0d8d14de2bc86f48a4b1abc12b451b8d5e0952277c57d0fb910b63c7860487bf154c2dd855086cf13441d143638d521b5a1a5c4f70bee1bf2085c50702150d26194872b0ebd0d1e10d86908687177c202839308d60fca190c7350b321dfa18ec2c90df906360c6820886334b9c0c4431381be2ed2162c2630f4e121215dc8af0d850aae2648b3e8553179c2f2426b8882134a101c4fb0e8107ee3b386ea83d71aa413c8254813f056c0ae8101013e3a420a8c02519f904f63ff811081ab03544014135919e1982099c89d07c904261ef8d6c81df18944f240e38592))) (q (ReplayFast.packedGroup 6 0xfb430687150efa166448c43ed80562a540ca8a16842300ac54a89390ffa197450b83ed042124e69028fc712724072498c9311b85285e48c8daf09fa167427149319b4a1db4377901912623f0a4e8ca1113a21b7c50b474d805609d43a64dc3a04224c47e54da59f9224c480f485ba04243cc09490908edb259c4a9802313311d363a581b302ed1d2e6d2802b109e146c6d68185131202da27ac6af09e9066e2ad8dad00561abc27a819a8d830d3c0ce44f58e121da43b6419b8ab6058c8a0819b09ea058c82e8dad00562a540b180131fe209cc09b82a71b62149227ac1630ab644ec0cd8259228244e47528ea1131200ac109801720ba44cc1de8dc309a20e8c0d7886510d622bc3fb8279227e1bbc65386c10dca2bb44b3874d0e9613d41a2885b1132127a4cfd1430252133c861419b82c6066c4bac01722651cee2ba873a8337058c82e9141227213444cf819b00561abc0b185e500263fc4212841f227a18c489a419b805625d40cd884e933f00ac427828502c62304377913f095a0d8a0fdc4d10056058c21283a510c621ac09487f7218607ec484914292eb058c2f7913d228217c4899913900562a5482e84d11b9e066c00985251fe20ef421283a310d223446d887fd133e1d9c8a184ab099e08448619357025225d24cfc5db133e197a6d8c02b02c60d4c17c83511b62430a3fec7810ffa167c48c4dcf82c641748a085f12266067c6e1c4d10056058c1de83a310ca22b430286ef04f244fa6d6c02b054a36b24c4c02b13120a9416a884e9313121c01589891b86286a4c4c02b109e1abc49780b30925156e0158163226e09d40b2917902c644dc6e781b723ee06d42ad8b1d131247f26e7c16302f644da4c4d1ff0e0a1bbc4e6455b82c644dc12c817b04b2058c89b8dcf23fa05948bc855b1b3647dc01591ff02fa06d438286ef141a12d40d98a95210e1f3405b8dd3066204dc153825113a60d441a980c11311374e8fb91fd23fe1c1437789669ba30c940be4dcf84b2058c89b8b1d80561aa454a8b1c8ab709640b1913700562a542ad86a91639156e0b2917902c644dc12c8d9b093202ec05e91fd0afa156c35c86bb145915f62be83350ec5235611b80ac914713f42ba816c8f5b0bd43d643d187a2156442f88a30a511a4632b869111aa1dc26e6c47f0a4d202e02a880a9b3f015c6cf4dcb88ea015c2bd8412851b0a3409b496b956625aa6e4c2311a41371e119823702ed37161258daf016a040a6e1c2cf123d37060d483bd026136fe1c6931c96b3224495392ad09920a5c5ac8c94958b13245624dbd8bd217926ddc3c90c3536e62b5859902d936de0ff81b9033936d66da90d1219214748634db5a2b6148c290915692c3058c4b08db39616132c8a94db1825226264b889810dbe26226d7c6af092936464218d909b5b09bc42749db94621b7437089da929325e44dd806d1291285650a8a170e26277a6d5cffb20d604a48664da984e600aa6d3c6bb0d6a27326d2c2750055368e5a3854c9b431a1c30685e7169d095e07e835704ad0afe18782be909f1abc12942eb909e0baa6cfc57b02490afe15f885692c325844e880c112f109de3548277163b094c58e82549b3b4a6c41c92ad06cd366e0db817a9b33142c3814b238bda110c5914d9580be11bc04283829b2717842ef83f5092a125c2b98d9189fa1f5266cc3bd19b136362b584fd0b2a05b26c1cd830729362e59286d69b1312c42a4471f8a3a18b438f4d8786060d4407f4d859692102411083f69b070e5c5a484949b0307cc8e84d7d850205ea6bdc08d020935d608b894e9ae700cc7cd4bcb80762f2a5d9c1631765242e1c6890a986711ac6194bdb87162f6a455c03b11552f1e1c58bc6979f0e2498e42ed871a0bb25e4cbc923d92e665cc8bce895718cc2554c5998b20e5a609c63318252f263138bc88f6f18c43db46f18a1a1bc26b7c033203d0f1e1e382429ad30b541414d678a2204126b2c0cd0fba4a6a6b1c117016d2abe20f8aae909b05f44268178960b059c5824d618072404a590c1a50df5299600a900081db11dc65240e98026407a073c4cb052a299407380ed01d22c82532c2950996059c44082ed14ca26da3eec2590fb9357e2f58d5d8c66238259bc167166d356612c80bc9aaf10f42694d558a22134a5e1c2e90a4200e45e14d4f90d621bc9688c1ba636306a474c4c911d11cce1fb87330cf935362658d4d07b60f745404d4d82ce2bac1eb82ec978b18cc5e24b7b8c662dea532cf1501d6033a073c4cb01ce1222474c8e9090a223444a92a7107e29946544d4591120bc26a0c6e9076e34fe376861c94cb09641208a6491d3132447488bc9a7718c48e84d3982f605f40da81dc9a6f00dc7de40c982a6055c0644d3388e634ca69ac61d1a6708e434f4d2389921212408c6251021347631291de9a3718c434f4d19a3ce18b48ec4d15a3ce18a48f04d0590423542417c4cd105d340e3b3871e91e3147c4784d01846e02aa67fd1ab090933f635485e499f705948384cd38c564742488c62d21251c8e4888722909b09640cf884c998f18ac8fd4c398c5230e2662c29725e932de0198f8c99374c1c6a54c898a96027a639d1bb0c5246d2638d1570c5a4582630c03d007240c262fd1e90c5a480262ec8932085315e62b921c98b747d431491ee98af18b48f84c5588a2) (q (ReplayFast.packedGroup 6 0x20da2ebc0030e8103be00180ee87a7000c1e9459180062b5a2bec0030cf115a600189e88acb000c556455b80061a4a292c0030f2113e60018b12888b000c22244f5800619ca243c0030d1d113e0018d6c87db000c52f4363800622ea1acc0030f310d260018794866f000c3ce43318006220218dc00315250bd600192de85bf000c3e942c180064aa2151c0030bb90a8600188b8851b000c98e400b8006002a136c00315d509a6001884484cb000c96b424d884a0e92125c1ab03523a7a108c00315b906e604f80ff151a0c020cbc3770702078a0c8c5c302b605742e5854b0a921cdc07e411f8ba2170c0ad83770baa0dbc04f811f0601059e180809e82cb058c58f8bd302d9058e25a84bb02d90426001862d021103de15186fc81a7035c05d407785b6015e11881c8805731e42b483c5126a05ea003c1b504da05ea001c02b0006001c13a8b1d00ae1c0c38381bf02f5001e001802b00ee11f40b181652242001c069836b06e60a9416e8c4f04a20c1c05b80f7002e4174270896081a7058c0b2912112ea000c003816322823a9475086ed005601dc23e81670732132406986b30d52094c142905d09c21ba446089cb11ea21b43f19307144a033c0668489090a13e422b85870582155c458884704d1034e003870700af141c592400780560b5c13c8c790e0d000e001800702ca058c890802b04ea2c748c091830dde45ec0bd81bf00ae0ac40b28163224200ac13a817b037e06f40be9183163a01dc23e834d06b233ec3f88d25099a15f48c28a1509c20f141c9805b1a41015e0b28163224201dc0158a950bb6313c128918505c2066c1a982f90322434c25f8521131a229444786df267a272435b8720800f00ac03b8a95000e015c13a930d02f6065c0698c4f04a2487c170819b002e0be48f290f32122004c265885b1925065e0158275261a01dc23e8a9502f605f40698251064a0d4c00b84e10323276c4e840d3836600ac13a930d01a61fc202bc0030056058c0cb819100ae06e20c8c1630056000c0cb8191037344fc0d8c4bd06c506460b1905d0056065c0c88251189e094c0b1914100ee1334359847d0026005c7f884e11b6227444e5877d0d6e16ec1a489d68323058c0cb91410dde44e403b847d20ba133400b8191226613844e586b9171e0edc30e41978f1200ac54a816304de09cc13c913f00ae0844153824b026e450437786f302c644e40dc905d00ee450426682131d4211f40b28017032e13844dd89df13260cec0d888250c321ea411a831113510846015826f02c6417403b847d22821334009801709c227442c88961016607f6483839480af058c2f591390dde4502001c00300ad06161de860511e60e8a02bc02b139a09d40b18165030a4482001c2590006015c05e80b703fa0b3c24341fd82ca058c890825900ee00ac54a8c4f04a246140bd817d23060b64192835305f228c486981470a42287a02bc00304b24c9c0c240038006015c0c2c163228201dc23e801709c22c2c508405784b2000c9868b1d0afa28b402b80b1141a369c90d8185036605ea0c2c07708fa00ac54a80d304a20c9c09b8353002e138451840578056096458e857d145a0c6c001816302ce259c16082651082212402b818503fa0a940da82de83fb00ac54a80d304a2274c19380c1026e0d444c040d380560a9c06941858366371c3b640d3952a0a3202bc02b152a059c0b2817b02fa4c340d98331026e0cdc15382a113a5000e12c816302ce05948908b1d230215f45168da7063628340588967058209944238cfb02ca46040b191210afa28b46d38a0d0aee3ac475a8a950006034c0c2917500ae27b4282817b07820f141c7819f02da45ec4fb86050afe159446388b10f8211840164057876e00944a9839302fa11d402b8cb0830b01dc5c783b7005200941c9899912a611d402b88d480ef05940b18077224200ac2ad8185049907ee41483a2833737440bd418582ca01dc0158163224209d40b2816300ee4484015855b109e0d3415882cd1329047613a884e80ef00ac2ad8a9502c626246d6819b00ee06dc0dc905d023a04dc153884f0a4a0be41a8801321863fc4094895d12e203144bc827922822da46d8411d80ee06e40158dad131209cc28d884f030a02da03bc0170422058c0158a950bd60fb46d68077026e450482e9133023a44f40fe80131fe236a40ce828503f504760b18211226600ac54a85eb07da36b403b813720ba004c7f882f502c645048a18ff1005644ec89984d1023a44d43188cfd227e1d24227889d0a86430c9ab81291309113e318802b152a24646c88dae823b00ac0b185db0bae22ac1ff85110a463e6c86182f302390bd601586af02c6176c3d682f50c5e0cbc3a1914120ba14442a084d1115644d20fec02b0bd60fb46b880778422058c03b81ed03fe07f489e8ff1089e3444899905d228210940158163000e04e4434818311a201fc418899e889f065c03bc2110bd6058c0ce905d2282004c00b82851fe244cc26884f50d2e1a6411d913d084a218c0938077089e252227ac4d10c3618641db86ed1045084601585eb07da36b454a827702f22fac0bd8137003e08d40ce861b042218621f6c2a70d821492108c50b1905066e2ad819b00561d2c0d9874d045208d4119836d152a36b40ee84f51312004c00b8277126208442f78c2f033a) (ReplayFast.packedGroup 6 0x138c0ad8f371c7a21840c5809714c1111e739815d02c2070c99883050c6617442e180c109c6275c7298e65071213440058b6f159a39520e1c1c30413006c5e641c390c20c140e1849901821f4c4eb8e7304123cdc7958e951e4e133432e4305941a3a42104ce73031603043e989d706624bac2428ee8838717442e180c109c627a40638edd141239cc06087d313ae062c1ac92ad02cf323c1d140c78d56123a060c0c106ee0dbc0b385c30b96277c06385d10b860df41c081c30a82137c18284470be217a40e48208888f031c0e185c30ba2150426f8305088e157e1e2839307d20ed2223c5c30ba2150426f801502ba0584998836f06fa030415683770baa0e043508a11041a079c00b81c90abe111c32343058baa0e042f68439076a0f145a787330bc9070e0608304818f03044f486330609030654685c30ba2218426f837d07020dbc4c986ad002e0ac40e082090c5e0aa4060824b1ce6056c0af81c281830e041be81c11ce6092c06080c7018a4d52060ce7302b6057c57280c117e908261be836f0562170c1c087810412272c5b58a110c8e239c50a8659088d191e2e8837d0e120dbc2e187811ce6191c3d78d2d1b1e325c32c85f91eb1191e2e8837d0e120dbc2e1878102b6191c6078c2d1856196436e8f728c8f17441be87091ce6057c061895d0c8e2b642fc8f5c942339cc0ad815f14222cbc52049cb8baa0e0434f44479ce6056c0af8447139528567398a151d8d239e739815b02be1ebc06380c515a1157e1b785c30f020df415885d109be39cc473855f0cb2399472a84cd0f5d239e71c8e9911ce397250ac29f1ee52846739815b02be290406380c51595111e739815b02be111a3d2c7a51791283601a8e2c813f0ddc1b78861013d27de45c8a6293db275c146879d07123caa182c8610609239e1c0836f041239cc0b0815b02ba04a44738a5916f2011c60049e98b86172c4efc8610a95275e0ae816113ae276e998801b00b9275e0068e2c93a7218426e49d192c63ba24e6c6230545272e60b80c11619272631282a2809b013451d49bb82c205740af89a91546012c51b499f899609b24c2c99f130926a60ae815f155605840af8af7008e28fa4cfc16102b605744cf8b83008e29724cfc16102b60574026804b1495266626588aa93270ddc1b7809f860e027a4c4c4cd115526160b0815b02ba30245bb804914ad26060b0815d151e343c0238bd092f305740af8aa300922bda04fc09f0b86056c0ae85cb01fa15324b8c817063525ae00886c092cf056c0ae80fc92c7150c4344961897e15f24aecb310186363a4a9c263110d252695382a091a700dc31388d29273189c5f84935884224c631588f092534a9c1ac48f38bce30ba125c8f304963b02479c1a303523aa2473c55f1df5239628888ab871a22aa45dca5114e6013454848b9a55a0a82241c825090522ae412848887ff0e241ff48a5851a2cca440c6670efd21a60ad815d01fd218e473883890c305740af84af0171216e00781a310931f3c0b8473994d2003c39c484792c63ab2422c62b083a0f8a420c3c5072920de006828c904b002c44a4739851a20f2182c5c306090ffe00588e4832f0ffc132419182c20574538804d149d01d60c885c302b605742e5854901fd006e03a80130e72006a0c5c4cb09a23d4a00dc075002e0dbc1be82ad0ba2170c2ea87d30892138c76e8e73150a006c78b8e4f1e42107c268818b003a09b200dca85032e01d4784816102be0a64268882516562a0c00d8358906b06dc414c5eb0339209695688910dd21bb441283a3076e0ef457d8e56904b23141d183b7077a2bec7a0464796622cac36e8b348c131bbc30441e995da06e63fb82f4823f030c13640759d66047c76e819702b605740dc81e901fa39cc03a8a8d106907a60dc81e90b86172c0c8854b0c5e1aac2f285e71ce63bc46e08f088373065c0ad815d06ee0dbc0dc407585c214442268ee900ea3b52223c0c5018e2ada180c3a1001621ba0f4c5c30baa047c22388d9070205840ae837703ce017c1fc838106de08242e185d5088e0df40b0837702be3b8477d87e11dba3924315882503e6191c584802514f9047e39c811f03220c0435581e90bda109a0f4c1e91df506462e183770b960dbc414411f832e2a340f48efb106a17b42e1815b02ba172c07f85490322047a180c5c306ee172c1b7830083d307a400a8e48906b056c0ae837706de1b2453f4829860e153c04f4739951a065a08fc5e50b86056c0ae83770b960e040f3811f0e72152a0f4c5d50ca232940f4444d8b86172c2a582ff0a9107a61b785c30ca21e042af85d500ce11341c0820906fa056c0af82b103d22c2460a8c3d1a55157e1be837707020dbc41441e986fa0dbc158816102b610842af8f4703d234c2414c1f30fc1209620e84211ca51ff61c6838b1e790c061808c888fa70e241c58f268f9f0a3440a4003800625aa3d6c00315651e760018dbe8f33000c66c4795800621823c8c00318711cd600187348e2f000c38b478380062f023b6c00317b51d4600187828e9b000c494474b80062f2a3a0c00316f91cde0018bc68e37000c5d846f380062eba363c003175912e600184b88d83000c95a46b780061f3a34cc003164d1a4e0018b168d1f000c38d467980062f3a339c0030ea1197600188348bbb000c36345db8006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca43be410d86660cbc19a8ba90aba33bc2aa810d02b5202609d806700de02ac535410d86660ca41978ce3067a0cd45d480df061a0dd42ca859919da33dc36e886126a624944959341101204ec033806f14d602a401f810c90c30ccc19783750ca2195c34f8cf0908f1b2c383414d81be03946018cef0b3605323fec45d10be4d04089803f009202a453547ed85ba143c3e647e186a2053a3ecc50f05ba1c1a3eac36f0ad6122c23983f30a911da6280859f0ed11f4e89991df03aa3ef23e5d1dd23be1a2c8f041d788d2075a3b4c91b0ed11ebe191834f026d1cce28e844e8d774b4497587a3048e3ab435d87208e63129c0ad46a18bbe2db2330c46b079919761f9865382ba0fd2323c6310816078230fc389117232522eac4a726dd174601a8b908b97354c17a45c3a35e06ac8944435886a056a2e0c38b0b21157e26c815a89bf14c41fa44dda39e098c907446787a2430a22ac6510ee10f467ca81d521d906662c1845507a1054616b828281f702ac07d80890116300207dcc0b010e337a068c4e70b9a06640688d1709be1e2c05580ad007e02642c68589181a022468940d189ce17340ab858101a203ec2dc803f0ffe02b43d0815114d90346068878b1a3e141c05f41998f121bb425f84e70b7a17340cc803f013203ec2c68589181a137c6898089015506660ab80ad09ba119c26f855d0b02157c3c4885f26820664061811101b6052c30f455f9a1a009453c44df9a12009453a446789be342c2338a6e89bf00942318a7689bb341c0128a72881b12bc20644b38a8a133c6e28908895703fc1938302891f18a43ec41358d1604d415044838d4e12b420644518726103c0ca444d89fa136a224c51d0a49111e2288c550c4e47d2206c40d092509de97083a48037006c13b440d8036360a0b1c01b02c50f1e00d88a282cb006c0b2439f803636421c0c01b0fa90df600d8d9286ef006c6dc436f803636321b2c01b1b09066e00d819a864b006c1e34321803634e2185c01b184d0c2600d8956860b006c25542c380361032127c01b0965019600d806483bb006c0ee424b80362d22121c01b18b1088600d87ec841f006c192420d80363142104c01b0cc1078600d8652803f006c00f41c380360d920cac01b0615064600d83088317006c161416d8036093a0b0c01b0485057e00d822082bb006c0ca410f8036043a0adc01b02d904de00d8136823f00ec00540c18036027c1f983f7071e36341da40758036027c03a87aa813f10141f940759b1a0fda036c51f089d006e0ae816113b6006a020c7cb0b81006e2e5801b0baa104c04f89631dd2010403a40478712070a00dc06d1c92006c4308e3502b638cc020ce73099601044eb88e50609006e0ad806d013e17442e183770702006c4b1830509ba14440f38046809b002c437839e808f011c02089d71ce62614026806f023e062a00dc5d10b86175400d8449130a030403789d3009b39cc4c2804d018605840ae88ba82b70e6403ac0470a220c12026c16102be26a402689ba80db027c0ad815d01fe01b402089d71ce61444023807510c2113477484cb05da3b520c5c9a9009625e2060c15d130206440258049175501d64b3809e80db39cc04f83050a22011c02c88d9082a258c0c580470082275c1364047808e01060208304808f275c03a80470cba002c03a8047112a05740af8861108e3caa023ce73008e030c00b806d002e05841be815b02ba0e0400d8447039205e402e824b14aa2dd40608be480db12fc00a820d002a057473980c3097e027c0ad838106de083c036820901fd01b61c0837d039205740b09331013e056c1bb80ff01fa0c8443885d507021a841be81c902c2056c0ae83770496078452a8be717fe2dd45fc84df17c9011e00a806d0036111c00b801b07020dbc1038046888f05840ae85d50b960f1402e84130725011e0af816106fa05741c081c900ba05e41258aa114722b4c56a9355008e2692036c015097e027c0ad815d041a01b407e420d8baa0e041b785ed087218c41da8017078a081c52d406d82ba058400a815f02b60e041b7820d088e120c54f8a3700da2a92241c32107020dbc106815d02c24cc40ad83770baa057c39881e70d3e123c2418acb156a2adc56884df808e196471c448f8baa0e0434f816102be291451d8a49147a291c32c863f1ec9120e1bb815d02c24cc41c081e706de08340af8b3b008e2bc4036c06d1c91111e0ae81612662056c1bb838102be290c5648ab1161e079c036844715f908262f4855e8183011c71640759dba01d40ae8161266200544b789d71156274404f407580ea027c0ad815d0182082450082910d9200544eb8f2b05da3c4a060c8610ffa2a140ae815f018202e2223c0471c3501d64308074860b21a404f40c189323ba44eb8482813f027c0608e908387002c56640c19e1217442e180c109c6070c2238b6f1ce605740b09331060a275c1be815b06ee0e041b7848f031627b41368821082a024c0f68013172e1f82247c0c11db9111e0ae816103864cc418285d10b8603042718447091e137c323865d871a218479546478ba2170c06084e3038605740b09331060a111c24784df1ce6275c25c889510c23cac266848509322a1a26fce730252275c26883ff02b60584530815f004a2b1a247ce73088e04a40ae816103864cc42e885c30182) (ReplayFast.packedGroup 6 0x354678846302020cd45d4830d06ea026467985f70111037e05f8cec8133139c280850f19da2bcc2c58099007e009426a409181f60ccc19780b719ca035467884630152040419a8ba902aa0ca4671830d06d2043c6798c4919ee0cfc089815b09ce1c04280875b19da1c342c588b10b7224ac3ff87710222195c32c80df01220532089c0a902020ccc19780b719ca0cd45d4832919c60c341ba85790aea15bc6738ceb19de13c4089410f81f617d4199832f01520da4044878119ed0226199832f016e339427b80a902020cd45d4832919c60c341ba808902b615e42b78ce7022633ba044c333065e0ca4671833f016e339427b80d519e2118c0548101066a2ea40aa830d06ea0da42e2810d19da140c579810f0b1e164c6748c030112338436f80e3038e089c10d88fb14d633749a0808b029a0442087c2030132089c01f84d4821b162c36e88b1125624043b786f90e1a1acc3ad40fb865e0ccc05b80a90202035407d856f02b6139c3288ce519e2118c19a8ba902aa0ca4671836910c233dc19f87eb0e0214043ad8ced0e1a162c5aa40fb821a17d4199832f19de03ec06ec65106660cbc05b8ce501aa33c423180a902020cd45d4832919c60c341ba815b0af215d46738ceb09e2044c67b867b19ba03741a340fb86660ca41978335021a105432885f5016e0354054810106ea139c6718ba919de3394678846302aa1e843fd93410f36217c27283470b0e03ec53540d186660cbc05b8ce501aa33c423180a9066a2ea4194830d06ea0da41e380d0821b0ccc19780b719ca035467884630152040419a8ba90652338c186837506d233a40868cef01b215d41e3815b01a333b428480d115e504362b7815b0ade179c430867d0c5e185c380875a81b333ac278846302aa036206ac0a902020ccc19780b719ca0cd45d481550652338c1b4810d19e613dc06a8cf7027a19b4674845710c233bc06cc583169903561ba8333065e0364673869f0ca22d3c2fa80a902c2056c1948ce3067e02dc672810d19e613dc1b9836901aa33b42c586dd26a2249c63786fd0df20af43598ce10eb623cc15640d586660cbc1948ce3067e0cd45d48373061a0da42818af3021e1b7c670812f1806037c2c980d50276009403387e714d504be58d80130561043e19f81c711f223ec9c3934126a61e8455c8ce919de00fc0eb40d9815205840ad8333065e0cd408780d881132c6c044802514d50366199832f016e339422e80a90652338c19f810d19e613dc08083351752055418685b910ba1ffc9c3813d0ca24d4436e86df19da33841e380d91806044406d85ac822711740aa80e50e3a06642c287fd19d216e403387ff025e14a40898c0300920224535416186660ca41978ce3067e02dc672810d19e613dc0548101066a2ea40aa83750af215bc673869f19de1174328871d0b0a2d5209ec3750d3d043e2c58ced078e02fe28180be821b0dd45a780a906660cbc05b8ce50c2231a408687590e02056a086c333065e1f640148af282030cbc19983690f161e143c48cf119ee33cc08086070efa1c9439385e482030dd45a740a9865e0ccc1948ce3066a2ea40b085bd0afe16ec05b8ce502aa0c341ba810d14d604f4601833d015224b423281010b72115c2318ce919e2043c2cb8cf719de1a7c38e845482030cbc199832919c60cd45d481610b7a16ec67283750f161e143c48cf119ee33cc08785990b3e2d3c674810119da181c1cd83b51d2d11962de8333065e0dcc27884f719d60c4e4238cf281530c341ba87ff025e044c294803f00ce02a209ec16102aa169c2d285a119ee33a46768785027a19c2086c32f06660ca467183351752058405b8ce5061a04442328ce3175205842de857f0b7605543fa87ff06264e1c450810d180601bc674810f0b3a33dc676878509d616e2086c57f0b36169c2d28cef19ee33a419f810c86271fd44508801270e1ffc6718ba902c215fc0aa831319da14a4601859b0b4e16946778cf719d21e1419f871d0ede116c29384c10b71053606d814c8297044406d80df0296300a048cc0319ba0244674416181be0394601859b19dd02de0b080b6862715fc67185a10b2a300c1898529867a04ea05bc32f066a02da0b0c373120d03560618333065e0ca467183351752037c18680d481870ccc1978161018633a419a8ba906ea15542b1855d19d633bc2cb815b0a1214145798ce5004a29ac04280aa82c30ccc194832f19c60cf419a8ba901be0da42df85cd0a52159c2ae8ce719de058423a847308d233945358cf119d217dc037813b100e1e6c27286510cae33dc394877e8a530ccc194832f19c60cd45d480df061a035422985c719c60cf406f878902aa04ec294934110be13dc2768ce519da057c23c8ce900de29aa294c80319c5036667180df0f1205541868ceb09e60362061c33306520cbc671833d066a2ea406f8375018620143fa88011011043638e8771084214a2061c32f0666030c67683351752158c08684fd19d5201619783330652338c19a8ba91007037c186811081870ccc194832f19c60cf419a8ba901be1e240aa830d06ea13b4404880310024d04061811310ba00fc22d84d5815a29aa061c375065e0ccc19a8ba90652338c06f833d1012201444f84ed06d2158c2ae8ceb19de04342de85090a0a2bcc67280c30736135436e8cf710c3)) (q (ReplayFast.packedGroup 6 0x129c0ad84d9086e0ed20c9c2d10325066635486d7030202ec16e89068327182c490408b811608b20b0c6ef1a7a0a820aac62d0a46113a038c071030d053611b80a482970a5c63f413d85b2072209dc3bd11da2c02097c393072a11a40b14115865a02ea089c0ff0fc2040a057c681013202ba088c2970c11043e1ba837b0505043620e8d5b0e6d028e051805e8217107c2224101895e336a07dc4b119b5039669380b881c724bc05c407180e200b206fc1171b290376621840b082a4c4c1d040d58fae0e5a068c919073e36ba05fc335017902de31984de815313fc1d3866081330d743be409189520e5a026c3890099022611c86131809021e1e5839480930ccc1978087009229ac0448ceb08ea11ec678878b08de0da418683730652338c19a8ba90122158c2df84530b8e055404c85b911521ffc44c81110f42127c06d8cef08fa152c2a6872d07e50266199832f010e0124535846f19d216fc06840498112021c1978333066a2ea41948ce306e60c341b480990b5e02a4672847108d611dc6738ce919e2012408a858f0b12160c11387fb19ee33b467787b10e521da4215871519e6019c67082bd029a0ce425140a986d20c341b98335065e0ccc1948ce3010e022404c8ba9012233ac2b18453016e053408887f90ff6226444180bf19e2035467484690152339c0248403093e100431b851701b300ec29240d5810e16fc197833301a30da42c7858319ee218467740bf861a0cd4199832f1752022467585630652021c1b48ce3016e053408887f911320dcc04c809108da33a42c7858319ee33bc25287290d66227205bc369061a0dcc19a832f06660ca46718087011202642d785bf08a6171c5d4815500ce02a4674858f0b12160c67b8ced19de1ca43b487150efe33cc6708651057a0ce405b8cf108e619bc673805919ba01242a7821901b6128a05bc2270bee4cea054c46908da339c678804907f6045204ccba9012233ac2b185bf08a6055404c8cf10f1616e43ff814a813311dc2398390812333ac2e684f109e613a46728cf319da11c4235847908ee1da46738ce914d633c467b8657022a1fec3cd84e50bea1c22044c087066a0ccc1978ba902aa0ca4671830d011233c423b847b08e633945358ce7012216d427b84eb19e633b4365855302163384634833904460ae45df4091866a0ccc1978ba9010e0224678847319ce159c2368ce908f629ac23b8ce50b7e114c0aa830d06d204543ff80910b7219c42c7858319da33dc677872911021f52048c333065e021c0448cf108f629ac23b8ce50f1233cc365810b004e31a2044c333065e0224677832919c60cd45d487a106660cbc0448cef010e02442348ce90b0611c46728335175215743c585cd08a605541b9934110be13dc189409186660ca41978ce3066a2ea40448cef01ca1574043830d06d2339c04885810b06161c6768ce9180611bc2358a6b19ca012425080670fa20094579409186660cbc1948ce3066a2ea40448cef0f16021c2e6845306e60244679855d02aa1e849a080b710bd0246199832f19ce024467b832919c60cd45d4808919de15743c580870b9a114c0aa837306d21b2c3b4870b19da1e849a0885f09d60f24672409186660cbc0448cef010e17341b9831306660ca41978ce3066a2ea43c5808706e60c341b485850e3a0cfc07287a1017e1fd43b788890dbe0bbc670823f05590226043833506660cbc5d4832919c6022467980990e1a1ca467b833f0152339c2b38091028e33b2061c46b072502fe2b3845302aa249449593411162045427b8a6b08f23392054c45308ea11c42348a6b19ca33a411385f70b1e1a4204cc0870b8e1d6c04385bf0b8e3624199832f011233cc043809908e233942fb847514d6089c2348ce90b7e114c19a8ba902aa0ca46718373061a0da41f5877d0d8a33dc19f865726760af41638ce118d2064c158409986660cbc0448cf3010e17342df85c7066a2ea41b9836919ce159c04c848b0a921df467b80a9016f13ec3e68af281530f3c245833506660cbc5d48ce70ace1e2c04385cd0b7e114c0aa84db073210bc674858f0cae10a204cc333065e33cc04385bf06d233b4048877d19ed0246276878b010e114c2e3833506660cbc5d481550652338c19f86dd0b16043441585f70cae33942358ce881130dcc04385cd108d021e1978333066a2ea41b980890ac633ac0438cf30a0e211a043c33306520cbc671809119ee0cfc19a8ba901121574677856319d60dbc676856719ce16cc2d58555061a0dd41b480c30dba300c2cd815b0a0a1424579808719e22cb404c85f50e1a1f7c0e340878592339467686dd19c60cfc2fb834b01c623e4113821b270e29ac66e9351010e2e9204cc24f11390246199832f066a2ea4044855d19de0da42cc886081130cd4199832f17520ca4671837306d202dc67280a9020203546788091011233dc04c815b0eae15d43ac856f0efe1c2c6778cf30bee037406c8ce881330ccc197809919d6139c0448cf7016e339406a8cf108c602a40808335175205541b480d110ba228405f8ced0efa0cd4199832f17520ca4671870d0e5233bc0728dcc817f0cd419780be81a30ccc1978099011233dc19a80df06660cbc2c0858d19de300c394835e81330ccc197808919ee02a41b4886101a10226054811302b60ccc19780b719ca) (q (ReplayFast.packedGroup 6 0xa7c65e8ca10dd5030621c863107e6102c06045318352180a060c5ed08721bc437a8b7b018230d429880e48deb0b5437a47fd9f0e170c7f846f1887217b4378837301821bd405d47bd88721ef2060c5ed087218c406046f1887217b431880c10de11fee8e6831f22e51bc621c8b7b0c6202ec05e86f106120494664857b07dd1fe61e287f5072908d65fe81e7046a1a023fac631087201d20d9c1b3036a04da189c4c9118905de1898176826b1d9c09a47eb8c5a0c6a3f0c5350a561cc450d47df8dbe1dce3b98b50830b1bbc26481848fb7096436f4185835606123ebc38b00760a323eac03b083e0c020ccc27903311f46264849f260e26323e7c27319950ec620f83b0857b132456640f7857a03da3d8c62d0c564a4a3d7c7cf15f11e8620783908f3707547e347998072183a3c0c4151aa91d7e3af870a8eff3fd43458fa1014e003404b89510e8106e637781b90dcd1dee2128138878f04a41e34771908614143b7c43f02b506ee17081ba8ed31ae4374475d97ee430a024c0490eb9016620580588eb310f40ad475788160e4209ac6230269047e08f876c8e4f00d43934755871a476a3a8c40b17890c6614b83188e6b189c4784733899a0a64067472d8dbe183c40a431986322d82394c38b0c4e0c6a393c1d512d507f6059827b03f9015611980551a41185e30e8d330c2d1c960d48d508e4734d430b40e381c602f238ac52b02b51c2e13186de8cc700ec0f986628e1300543f3442d877a06a445a842c8e07003c5a047018a0a0dda37cc59d15511b7e0d586d7801e05c219ec36d06790c061c483008d970e243cc44b7896e362a2d7cc110b5d13de0b484f68acf0e242b341578712055a0aac03d02a9042e01d810a86270b3418946c58c5a1cca073c38901cd1ace1c488368d4318a46814199897a0662348c3891399034e13d80d284af0be412b45278bd62d12177c52705dd19f62a181d68cf70f3c49c46738c5e2c8a0d8c279036119c62f58db685df15b4177466f873e3b9a336c1fb1db50f4e1c583d28cc30e2439a4659871619ca2eec38b0bb9175e1c585d68c6f11e46804611826e07740de817884470e34111445fa55a117c1d1460b8a02056a231c479014d117e953937f135d008601080cc877f075457c422588c617ec112845f077d181e2ce859f0d0d170e0ea901a888311045bd45b988e206022dac10f0fe116ce8578297212d16be826829720ad16b687284c921d116ae6a288568b2700ec8e4458d871a1e7455d45898b3e30722c3c56d0b2a056a2c1c247210115de1c687508acf109431488b90749158e5f0849e8abb14e40ad455b8b2a138c2e2854e81c7038c24945558e4632ca2a9c6330a820fba287c473194911ae1cb839308d6058a036c3f9007a01b21aac3bd1ab6127a115c5bf0c62143a0c6c22b06aa0632283c53d188510ae08b805c861f150c3aa83f10bc610dc2178495092e044c27e857702b50a6e2f483c50c2e141c420428b861e20c210fc00f03520ef42658a250caa219414d828b03b62034456802d160205c4301821f08560c5c5b9454b886e10bc0b1812f04120e5a294c3890b2102fe0c083910af2321405f88ca8a4f16f42e28c288a2f162c3c2882a8a1f10f4117450b86ce21b424f44c38f0a130a27bc1a30b8513ce13182df115e1afa23dc785067e212c15f423b88f608ec5a785e70d3d13c601b844e89db10140ad44e59b322d9c38142198c661a1435192fd08d6086226fcd2504ea083c62744db834a2cf20e0c61d0472070226ac38d05bd13060f9855a894b109452944a3871a27da250c4af0921127e1c482a2813f10bc04f407785024cb46be80770dad122e1bd8b690bbe1a8411c861c88ef1364237c4a902b5119613a820f04a50d363a4834c88bb0e5c1ca84710825115e2f086d688ab0dac1b9826f0605055e4e68425183d032e28885688193171c61b40319ce2032c0fd8edb073e3b9c2578a1b1da60e547838299019200c2065c1fb1db60e7c77380cb0fb6076c0188c66819739c425f815702a6032a229c47303291126357840c888b1aac20643fb8b421f820fdc39f1dce12bc738815702a60e541db83fb03f6032a1fdc4d11e0d0e7e0ab8e7107f6054c1cf8edb01964dfc4468f1510d610d65128427876e2d744a14403880a058a200c62d08910fee1cf8edb099639c21cfc15702a639c41cf80310f7e3c5406584cd1e0d0e7e7388f07099a0e7c1ca43eb888610d21cfc49902ae054c1cf43c7899a33fc5d0439f99fe032a018c15702b20edc1e280311dde06a400b8eb0873715cc0ad408b88de022a1bec279137d03263df8f1501910dd626488c1074a2ce435c8cce86cb1f9447b435d922a06721abc8df05050c869868320869b04a461f434b8b2a153a1a3c34d06ae03f219ec7af06b603f2190c32104fe04da19ac2991b390cce37784d10532208a196c6ab0653179c2134313856206cc09b430f96220e92186d0870d6e47a2159c86d10f60aca177c59708d2056a16ec77b0b32167c24842d18a161c1a164c38d06b10b1e2ce8194845b3c549688d64841f0d340be817b059a083a113c30f10a5088e4128484843318cc127838f0a760fd2101c62505ea1e8c40841bb827206ec65941d7895e4d242f183f5072a0e3c24a84910bc60d920e3c54306fa071c1c783af0921071e2028409072a) (ReplayFast.packedGroup 6 0x1d822fdc32b03cd163e07082090eaa2b8420484050816128425780af0baa03921f4c58f0cae02a2104c20901c20fa425087548bb304a449944518ece114450c86e113b916762b984908b0f0e3493e92851fb2192481e440398f21c8a104c4370412100c1ca44fd838a029c2ce838d014e071427e903b234a161c7eb459d871a469c7ec903d0b0f025c0d4893689fb00241c6877f0d1606ac4cb4403886e100a228ca3314261b8c4ea43af871a4a0c944927b251e299c946436f8252261a163c7110eae2872121c6d9144d038600283890816101401280bf078a03840e681790fa503862028025049613fc27685a1048619f41c78daf017e0f14280809d071243948e38bb5134627844b9890d01c225b2121c405004a02fc1e28754819b2ed487240bf804a13fc1e683af004b0e5427e8025019a102c05f8477100102fe1c5838d071202fc92040cd872a12bc3aa83950ae6104c01280990d3613f423b838d000a47dc2c48181009d00961ca857309fa056c2cf82c706de0fe40028501097e090c23b80170bd22dac30e86890e121bb401287f500ea1a7c0c0848a804b0e2c1c685d924b249448cc9257214a0a7c06686e9004a114447787110c89090e1ca80c3871a0e2498f4005800a090c2ce80c30812057c09740c38bf6090c2ce80c308de0e44048815e88df13f423740c3848611a406142438bf600142c384fd0486125435ac5e307ed161e2fd86b50b0d1b6651a8657140d161e00286d9080a161c1fb47578e22195c4ff4025929a00944f3445188a227ca37cc5e108191b6600285fb07e61ad62f1840c861f195c187463d8c7a26aa1d3c6b509b2135c276842f074e11dc1c846b589b2135c27684e309b2135c27680af07e1196e04f80af07dd180e1d786a28bf70e342809201000a1d541c69087013247ec0cf84bf23fe1d9c30180c08aeb0f04202839289c70f041c944a9812e40f222ed2810ece4a0a21dc2af075b1d244ec430f8cb6271a0cac43b061d00160ca800509ae13f427f80870ae900160ca800509520e54002819508ba12a41d683a70d6a0654048800488bb0014214c5bb09c500162148005032a0e2c1c683890bf60054851845d0db20e5412183971b5e103c91085f9079a1ffc0db8299232a21340ba80ba8db306542fd84290db202ec169844902291b66121826688bb17ec22e442985b2247a054c38b071210a2002c195095e065400284d909ae0e541e280a907820eb40ad83970d6b15ec37a46498e9217f22b7c6a70db215bc133414da4c6496c3a4925e800b17ec1c58389000a3f4c81692450a02492c0ca814d012e19244ac87490906491a324c1950a02120c3ad8579072d17f604b89588bf712bc0ca45f98246056a16dc40f072500160ca800505b617e426b84d9095e048c3d0815a8bf300141d782db832a14041c583892496491492492430aea13fc1e685c7081e31d402792470eb60b6a2bac195017f0e241c5924324924914280924b095e060405f804f248e0b6e3a486ef145d00160ca819f07160e2416d92490246319c1c4838b0b6e40b428084bf076e0f2437c815b0b2a168485184af07160e24922924b000a36bc910829904ce08b43ad92470f7e1d240168a0700de261a16dc19509b20b6a228c02512b50b6e1e28450832b067c280838b071a0e2425f92592482065492992570ece005c8528603233106561c5838d071249042ba83c5002a40c4928819f0bb212fc92b82db0d121a543f38017214a46641c98195053e32f41fc87b3104220643f19333019e192409481cd0856441a16dc38d07160e249208575078a17a41ce82db03022da22bac38b071a0e2492083af071a0e2c92b924f24a2140492c818124aa013c3a486ef145e1d6c2ba8579072114061c6838b0a0211148f445f78c5e1aac2f685e48b13162451189ef0bf6266a2c4c589132217dc4cb45898bfa17e44f5455187820e52280c8030aa218cc04c88090a021aac26c854117de162462645019012200c319809f1046200c4048015105618cc04f80990aa2140439184ff09fa140c3ab869b071a029c35a883713d6259401289508d6b0e3493b90391faa025c35a4837904a20dc34586ef24fd20de94286ef24e920ae4018633101214041c68099013e1c8c34d8a231056056c2ce859f0b422dec5028a331306195c81e90ab02524432415c8030c66027c404850109fe140c4f7896900ca029c0128954904b4a04943868b24f11c8e2f483c50e45140604f85011047056c2ca83808d6b251c35c86b5127a32144ac4809881202da403c91d017920161c491d890070e341c491db060a0e241c591d88aa311141c4838d23b620042a88d5c89db10242764551875a0602296c6ab0a5a31da056c0ad11aa15441bd8bba90030e2c1c691e88eab0e243aa43658122056a066c0cd06ca1ba23ffd25709b249223fcc48716be187a2e0c6270b811ef634884251ab51ebe00787ae8deb02f437a80b88e2b126411646f183aa3f02269d2010e9247f221cd1f9064b189490040c1802e45e2057c5350e29026637884390c620fcc06084390bda18c405783b508e2134c29a8325013102be06084390bda18c426c84d709a6161c23980ae8de310e426987bd018210e42f686310de214f404f87f9013308bc04c877d0d020db459646f18f7a15b406085ed0a9a16643fc822a8c07)))) (q (q (ReplayFast.packedGroup 6 0xbd20acc3f9076e21120a9c4690735031e17582b6818b0a5c14a90a8817f165430540b19a3a479a053c4ab0209027e00288b681371e24131825f0135022613b818880cb3fb420f90e6809b13448ff404b85d23fb2015c3bd17720c7a013d1cf189643b2011c03b083e0132004d083002a3f72002c0c71002031c1c4838d23b6005400484e3000a029c0558237002e05642ef865d0d450016011800909c6026401580270096005c10589b107260e5c1e1802b071a026404489c1000a26f44dc80c7001213141f8895f0e02031418790aa8097026401580170392082c49d898f009600242718099018e31ec34d81e506dd012e01580090132082c271838325fa02c40c640278012138c21b83ab02a5008e00b8009004e0e4c01185df00ca118c02581c8804f026410580c700560e3401185df0bd2019404f81c5014e263c49d80bf012e3ebc0d48fd4804702641058225005624ec025898f004e008c4d9895f059e241a0e4c099005600241cb817b041602cc4c7893b031b008c4af404b86ca02640158009031a0b344da893b08c231ec0e481c5042608c40b4839702fa268434e804b1f4a270a112c00902b218dc1c9415981320024105815908c60e4a0acc6030fce002463d838d0132031c015898f138205644dc83f125fa0ed428283c105960ddc119830f02f213dc8ae41598fce00ac4e08603137a0d940048389085e0eac6ca89b3101613bc275815904490dbe0bc836e86cb002431983f306ca00241d5839086df07941c691fb23f244dc8fb86f110750d96319800907e610dc2178162849718c41f784310eb105660048159049618fc32189f4849700244fc8641144d090e17482468057031c015419588661dba0acc009135a18f44d3402b8eaa0024643801700560e3400a814c82a7058c1c840bfa00a06a481c406f817e01ba0a6d17903e6405a061c543032a0fc2015c0090056030c1cb40e18bc2178c340402b8056031e2578009072d02fe25383c3072101be037809f0cb610dc1b2406f874e178c2498393078202a424b404f853e1822015c801071a02648fd400982a600240ac8c6708e20f1405f81cb08e20e3c1e1855d092100960e584910a7215445e9815a801301bc015838b0712013c8169101004a319c1c78a1b2442128422285112496492417490a3001204a414c80f4804b00ac0278501018e00942e385bf08ea153c13380e0818f00ac1c4804f071614049259245220201bc816847109fe092c13392470e92031c20885791fa6029c2fe40c787120e2c280924b248a491c3a4815b0eb616844c381292145013e063804f08e20f1405f404f80de00ac06388c9000a14041c580250b8e11cc5b58c81009e1d6c2c490332212429c0a6836e818f00ac0638119894212bc2b685970231031e63387ab002e0edc238838f0786031c50d802b0ba6072c2498491051217842f18599055e13941c5875b045e1a6c1c3926f24da49cc933874904850e1e1c58387048611440a69233234604449384387a4ba48bc935811123390b1e234818b8ae61cc2037c06f02a700ac400406f895e0e540158389002a0e2c0a98471058e0f2c063924b214601bc91092450942004c2419195248e227414a843a818f062c06342c780560e241c5801502a60b1c2e99246858f0054015838b0712490c1db806f24420e2c1c48013232a044492442098bc2115c32286d2839715b42ce4159871600ac402415382a601bc015838b071200549104153802a01bc280802b07160e341c492452496054c0128c530026120c2dd9195055e491c3ad87ff052e0eb20a9c5b90056171c238847501c101be00a81cb02a601bc015847102b21abc1c385b901c30e241c585012496001492292470eb61d24104406f8d5e0e1c070806e82a7054c00a88030b7e1abc1c3802b0a9e4d22104c95913e2009c4ce415988ea054e0e580e1804a12bc1258dae80df246450d85390e6100ae10480e1071a102c202858f01321eac34d802b071e0ed42ef801507ee029c05484b509da0ddc2cd853b0a7a054c163806f1456056436c406f871a209434f806f14161d9c22e868b24f501be32b806f13150b1e4a289510cae256a0a9c38d1fb240f488690ab09521762054c4a7015d00ae2c780e10c9200ac29a849080570384104840b0b1e192400a87ab0132005c202802b0afe1a6c1c691f7014e082c0a983af058e166c2d380a8875f0e3480b42c7871a056434591f882b3280c4bf806f12a1054e1c691fa815328845078a19141628ac4ad855709d2116c3c5830f02b202a2015c2090b1e19240a9859b07ee10142c780e104120e54205838d01321eac34d80170c92054c2cd801523ee13f405384090c660cbc2f182c70056311c49042c78eca0fa436983af058e161a0a9c58f002a0384104858f0c921d942d4853b0b7a10141c680990f561a6c00b8409081647dc05384fd02a60fa4197c5370ec20cbc0be4153871a054c36c43e9871a090c4ac84a91fb1054e22c815313f60fa44a3415388b21584274815287d30564037897712fe158427483e888b3252c4fe806f12f5054e0a98a03128a056422c41538dc22544499815307d11b860ac806f08b225fa36cd03d20821d9c81f4459871a20941f489fd0dc61b744e78d2f14090fa63c2845907d11a7e81d868b207119265e984ec819b03348e34645865e) (ReplayFast.packedGroup 6 0x1e7441091dd034a32fc8f246538d46102c32986848da71a8c97e868506861dc233bc0390491154e01c8276849715042f086330aa6092c33b873a81a3150431980d0874b0e9418291db002a405c2f8c6d303463412255c00f034610ee3748d50874b0e9404c830523f50e9618291da843706941de87df1ad619520c3d11b0bde437a086c1cd07f20fb2032c065021a12ac27490e7030e1ce410d90e321d2115c1508b5921e5086e086873921ce01940c390c3034a086c1d29105052e0c3c3139102874b439c032810d0e72430c2f6911b052e1b8421d421ba1f617b487b410d8436439c39c810d21c9086e03285f121a6430c87381870e721db498d821a830f061c03290e7074a18ac25543a580ca061c1d284aba1a617bc87743a588c60e9403286510be6439c27482a1255a439487490f306261cc21d2c1870ead0ade3158700830f12ac274846300ca439c86190eb02fe17cc22b81a505424ab495388b511220adc87990e521d243c4264818719ae1b941d281ed0d121d946bf44ab80ca17b487386e1218612ac03247738bc2177c97588a68eaf01942f890d28e73118c87542b785424a9c15b88588df3068c65f45ad89921d4a231d0f321ce01942f385e909d2118c37090ef0b5a1d4a274c6f900c912ae2f084fc88c701942f490e4885f00dc7ca41338076107c09943e3899613a2099c4bd03020e5c1db83f907c5019687980650956439c217877308c6430c87a904f0a3a13346a58895107e1ce425e839707f21d5c0994799853215fa3b9c0650956439c87490e3209e0a64861846309061dcc8784791876e319a298c4c9115512ae0328531095643cc873847d08c616b487284e921e91e3666a849e895714c403284ab21d11e2e2688789984a127a255c4af09551dfe007856080cb1dfc29890e7085e413c22b90e50946004c032477f888a43a23b9c26305d51dbe3b98b008ed300442b04761807617023a5c51d0e951d66146883c8eaf004c387475584da31ac1f347538e122e7a3a6c03b0ac11d0625f8b508e73413c8718ba721e11cc60098fec8e5f1a9c6de472d959e0a82379c6f3093d14c600b842e89f70a6432d421ba1c62bd482741eb916a0a8204dc4bd04f21cbc0f5402f834a003c1de86df005e14c430284fb0436026a393c70b102e0c6a388d2ad16a11c2695682a0875f0a141d7410d877a04321f3c3e7048a0cda381c28d170d1c0620e84a28daf068c36b43d787ae09b2379c03b0cf11ba614688208dc7096447146e18c5643ba002c0050fd51b6600287ae826b001409a46d3800a1e62361c005109106e600281b88983001426046c1800a2d6a34fc0050e4d1a7600289488d030014396411f800a047a0f4c00503d113ce00284f28ceb001455e466b800a2732101c0050405058600281608b9700142e5448f800a123a32dc0051149195e00289c88c9300144b54645800a1ce2001c0050005190e00287ac8c830014582463f800a353231ec005166d18de0028d468c6b00143c8460f800a26da305c0051831092600282488c1300143a64603800a2ca22fec0051765176600287408b8f001437944b9800a12e22d4c0051109167600286c08b33001433540ef800a03ba2b2c0050ac91646002878c8b1f001431a44f9800a13e227ac00509e916260028d4887db00141f64587800a183a1acc00506b10d260028348866f001419b4331800a0cc218dc00506350bd600282f485bf001416f42c1800a0b02151c00505450a8600282a0851b0014146400b800a002a108c005042115fe0028b068adf00149774561800a16422aec5850985156e25f84e38a221282217d0d3085e43ca22cc4cb1a9510be21790c308b2439c2ad862d09c5156e87f829713ca0fa2282c3b70301116e170825088b31164861842f21ce116c00281a3001e141431687eb07d2205c0b88259000a0a1431682f525d6147412882e10b961b8c6a5453787f20e5a282c00f0346447c1b2905888b7430c21790e70d52118c27e4459885e430c00290e70a0a14dc22d9113221e43e4316845888b7116c873454f833e34fa22dc0050346003c63384af076e116c3f587c3102e00bc3ee817088b7003c0d190ff08b6447a29bd0e70906444c87c862d07dd141622490e8873b06a4187429b96d60e7414d8c64869712b42e982670ade0d2a217d0f32186439c29b842f0d5a141229bc8e10d4a1884271850588ae13f2271c00505424a9c2714501800a216a27ec0050636205c0d1800f07d235ac0b844f7899213a664d849e89c7068c65f90e2895736bc2ad8a1a8953001433a44638c5a43d2230cae71039117612c84da88b70a5c4a9442fa1c643b48788297085e063222cc263052e1b0a22bc62721d9114614f830e88770694187442fa5a22d821f7c1a3052e0c3a1f4c1a3061d0ebe12c8702875b0ef430f43a989921fe21cdcb930d210e3600280ef0e920fe465c438b84c6083a1c3cd4f070d0e2626483bd172a2d421c3c8e906ef2d7c64a436f800a25c41df4365899a0a7c65e8b3d1042207c98387f70ed2330a165c6ed05950c7e1b987f0861f00141d44029801e098c14c84d1174e0cd4443883900521d4a175c0050d850b2e95692a70746219c0c442b7850a0df20e4c275039109de002892925e908960db899484270f14633420f801e2d920e4c84f041e146a0c6c0050c4e)) (q (ReplayFast.packedGroup 6 0xac047854716f62f1411083f9202e3f048fc81d500820efa047c0d100560c14874402b80561d441e190c300560f0c319840b0d0a105404780d7016e12d41d2415d82ba1a8a06bc7ad0055023e18490e480a343dc04c90fa8057035c047802b00a22dec2208415227a44ec31184a320b9035e0158f9b0056023c0288ff1006613845bd841504da13248a0408f80561e9c015805116f62f1420a84692266026421b84c1080613b2028c3c3218600ae0158051075e2dec20a8441011e3f147e38f8d0c46128a047c3af00a22f140158b7b087e13b40f28433082a04ec2a3844102fe00440b18087011e023404281c503461a6c082823d05c205b406b80bb04b205c44078813255a4b445318582875f00ac00a805108823ef48f0843b23bd05ae175816b061d014602883c30c6643b47ca904f077e132c3cf4249852e0dd209dc54716f60bfc6bd406992120ebc26740518786439400a802b80a204ec1248b7b082a11bc7dd8f871f8a003c23385411f8606941de802b074201a44be88648a833f2c264829706ea055c7e4873d1f8d119e5bd841504da13247e5424987863e5409dc0510492119c5bd84150a8200cc3fe901b0b4604ec80c45a38c66408414b879706ea1a4480f873d203915065bd8415002209b42648011051a1502233c05107863fb40198011001618cc56684c921e50926028824908de119c019901088df151c5bd86330b45119e5bd84150a8e0044319826d0996168c8404249802201441e1863321c63fb43568033001621bc8278a63084a43bc23382a90b8e43aa028c3c304921ce400780511f7a02647c68fc508de3f1a028cbc507f22dec2a38745013210dc089810700a2407421d901a8e8b1f4c10890128e73003c7ca8fed00661ffa124c63304922dec5e2854707f2168c7dd8739202109263a2809907863e540088fed0066438c31986ad1b7a09223a2c3c321c90926877824921d5168e35682ff0f92168c3a247c9899e0bfc58c810480a300cc19b87c9012e01423ffd0e5013243bc2ec90ec878711f41e144c18fba44e47f884c122751fe67f980991ff11fd67cf80991f451f768998099227911fe01a80391f050f0e068913701a20f0c23f87b58c66102c34283f5082a1ed482e47c3893e1e5e983886d09921e5a270c00d1f3511fe1e180d10c663e6c01a847e878713841e147a7802a44ca270c01509c10f0e3d680d1226e0f0c3b8863301a23e6c23fd141057a00342e743c388fe13840688ff101a23e6c89c800d013244f40d483c289c30344899447f81a218cc03a913288df068c3d340b78c6602dc1f983f70a760b0a05bc43f032a0b0c05b446b893211fc40343a5810a0e4403083b7039a0e84432880d15f103460688287881618cc34283f50a7611aa068c28708de0a1c1d280d109c23eea3d3c2950c460c3a2cfc6231f8d13863198fcb03461e9a068c28701a2019c1d281fb1c5e13847e1821f1f191386356863305523f2c7e38fc50c460ea2143c3a50b3e0a1c27047a1852e196a270c39902fe11140f291f9239647fc84382af09c21bc414b84d119f10a1e182803500220a1c8fb91f90de2171a143c3050d5a18cc15491fb0fba2a741b7402f850e00ba2f9c1d50b39167e1d28633002200d42e782bd0f3a150640a83bf2421092e436930706ed03462cf80d10ee23e1c80c8011034a0a3440a8a2920350346068859f074a1e84125846f860a3f02125c011073205fc3e185410d562fb424a85f308de129c12547a1874a167c06887710f423eec7e1800f06b22d647e540d18b3e034435687711f0e40643fc87f5202d1fe6008873a81a31ab406887f90fea3f023fcc59f01a23f0c3b8800f0e7503462cf83a50f42034222ec28508b91fd62a0934881a30044321881501a247dc8fc81a514511e863b8801106b21eec2e7863303460af49048097077a00b21bbc3771a451b6636c86c28b3f167c3d0877120223e1c008828d20421fae41086f88f43167c3b887eb1f763f2c0d185870f411fae2cf80110c86205441087eb077e473a3f5c1a3077e32fc90847398bfa473a237c6ab080a15cc237459f8e72167c356840d202d167e39c87710d5a18cc15484ab01a247ea237c54104ce2dbc2cf846e8fbb10348fc459f8b3e2fba39cc771001e068c39c4501904206241428c4f04b214023e1cfc1239647fc80b91f7052e069400147bfa39647fc3f491fc8e63472c8ff8cc523f51b6612c87308877188c1b743c3807210ea1d2c6d9074a0c26184840b078612d41c847ad8c66194a03ac8410a9601d21d2c6d9074a00543b880990c6635743d6890f0f7e1ba480847bf8956140413191d08f5b407c2559214874b1b6400a800f074a1b6404c85e90ee21efc0d1879d0d86208412c8189050a1eb4810814b189e40423d6c099189e1eb23dfd019095648123d7c0110bb11eb60d286770f3a485c8e887a1904232fa3b8c03500723e1a3abc62306351c0640685648dd3098c28046e18eae1b848e346d98db218cc37488e10e02478c32991c723ca477c131829705d6016454447018dd2308236cc7d30db11ba638086e900223ef2374c6e90e021f4c3d046d98ee21b623d0c77123c2179c2e391dc8dd31c043748771806a3ef23abcd6123ba1cee0d287398f3a1b0c410825903121cc61428c4e8e0318cc369c6d30ca51ba62ec91de8dc3) (q (ReplayFast.packedGroup 6 0x6941de8ac5212108560fc800900d20224219908883f30024034802b07b9002600782bf02d60694034804500ce00ac0fc801500122e242c8820f23c600f412c84bd116601920fcc39f057e05ac034804500ce07e401b80151f7907e60d286c3051a096c12f88151042231c39b816f1af2062410a828f03f2209c1f04069801e0d940448045005601a4033839f1dae47348e481a5002a471c1598037043d0ace14688210565064e32c8b710bb901a60158069078600f423d4069873e0d94044804500ce00ac8f58ee3032601a40328035043e09b2110c02b044200f41ec4365867642041b2800f08b914de264878c895702248e6445d80560f6401e873a87b30194484845d099d0d960449088867700ac842416b8112011400a91dc816f0a540b54089816e040404442cb8c561d4a044c045016e036c033802b06ca005411f83d9011247a484381a3052a0624410881f10da4b4419d874f083a47f428283a081130f740d1800f05960a5426580890b210b2e00784ab0a6e0b2c848453787b64242255c70d09564242219c63f0d8d0f7684281a3052a132c22f865510720edc0c081b087b3420c8ec81a3052a062498d85c686cb02dc1ec800f008a02dc00a802b00d247248e3908103460f7439e91d506ca474a1eeccd30d8d0f6603491ca87a714fc0a080fe875f00548e340b7801e111405b433b875e47ea11ec0351f7d02de0158065016e47a401e823c81cf005402240b7801e02dc015806501ce0cec28f803d07a614c436c43d3808a00f400580150b8d0cee015806501ce1cf401e802b0bba002c24c887d0a3e00f43d2853707c9039e05b802b00ca0afc0739084857f00ac022826d802a476205bc00f0056019402282bf016e147c01e90811312475205bc2bf0a3e00f400a826d0b9e14c443e83d30bb602dc84642bfa39242140cc91f103460d948f9426d8d5a23cc13691e083e300cc7e94045801e01120d0c1ed013d01160f88433005601148108905052e1c342b7831b061e0bac98d81a104be4a7419d82f10062392c15f40898312022441083d919a90b2e26482970ade0a8417a872d05c21dcc16543db87ba0f6c78c44ab852e0a343d08821107a097c65f929d117a06842b0833b05e218ac0fc883310a107c62d184330056011403284ab03e21b8437c87088dc304048f441f18956168c219802b008a01940f886e10076107c36592088dc300ac02280650866168c25591f303e3132437c81f10c861b82384c57d097e32d48ff41f1852e1c34410883d11ea32fc94e8ca9117a1bac0d081f104be1e141788031057d1be601d87d7104220f437c45a38956168c219804500761f5c410883d0df21c2401d9209034a047c36192171036098c5ea921a8e1300ec00585c68df31c3414b87a1197e22f494e825f034206940f882f100623bcc15fc889057d12ae2d1843300761f5c41086f90956485c39e86d98dd2486a2e3c72923bd168e219802b008a01942e3803300563efc2d1825904c61b62370c29723d63efc0d284db0632096436cd1f10d3712f445945c78b8e47ca337c8e123e1171e14687ea83b30c440ec882d05e10fee08b8545196a1b241fd88968b47083c84245839dc62d8a2a9c1271acd15063138fc48867003c219450191ba130629f8b188867130480884c1086600ec2e091ce898300ac022847b80d20192234c7090625119e3d2874c88771a7497a443380560114032806923910f865d1885687a7107449843c7807a0f0e00781a3051a14020e1c41d0c561d520c8c4af0386103c0c8437d90da2d42022c4450089064e0c991c88567475465e9080836342143a791f0832708848f5409b8d5a06c404d837d0302064c47040b78c5e179c487909e808b003c05b8045202d035e15982a2808b011401580b718c20d6495380d702db47dc8e5816d23fd035e630833125a2035c1d7c62f0bce23843df40d786b24a9c3984045805602dc6308045044247da022c0d7005602dc8f48c610b9e235c356857d083e47fc1948cc723f607cc0228552816f035c01580b7202a00f428f853120410e9620f83918faa147c1d783b707c20fe41e98499072102de01580d70d2621f443780b7083e0c4c39a9210816f0e94386866f239247cc34c88f5107a208401c84c90a62146405b43af8a3e1c6a1d2c03904420e948f5857d099642221d2c0390cc21ab431082a90f490886146822081af00ac06b8c61005647a411ec5c123f10886410822081af00ac06b90150056241401e856081af035c11e8039001621f401583af126a0e942e08039240648340d285ed0d862f5426e43a580721e7441086ad04420e9490143af80721e7441091eb034a19dc8f782210d8617b48e4826317aa47c211ec0390dc1035e01580d7047a00ac4208499210a0f1c8f940d78072002c43e91d9126a00e43ce883d23c2179c5ea88f301ad08860d28220874b189c27e4349834a47aa184ccad04a909b631584fc847b177424c884084431b640c4416d834a32fa06bd1c723c61fa48f240d18c56158205bc297198a32fc45e8ca90dd6068423d402b860a00aa020c3cb0d4500ae020802b226d023e4be83488083023c5e2840b011e2dec2a38bc5044200ac0208fc1002247e40ea9087052a068c37d4041808200ac0478b7b178a151c09d822123950106182802b01a201043a890e88083) (ReplayFast.packedGroup 6 0x12bc9a488ff01c6039426b8cc906e61f32067c191000902de14b8025861e328c1754005800a3f740128005016e0f5410980cf07c240aa067c3d50c1502de00b80cf016e084c0028001201e40348019009053216a40dc40b7800a033c00b800d1f09009600280cf079e0074643802507f213a400781551ffd0076007800d1f0500160029081000a0074488848321220c6c98d8cc5078e423200ec01d000a084c24180b7002e41f205bc01709ca048c3ad82af20fe41dc83a907b0e921bbc6cb8c87004a0cec2d7401d800a02dc0678017003a321c197822d07f2213414b85af02aa42fa027c297109900760068f8a800b03d406783cf000a48fc0068fd1095e009400b8841072a0d2c8c99237076e013c91e400581ea007410991d5000a4c6c0d3401d81ea033c1cf81230426120c3ad84e507f6100c00b83cf2316463c00e8749031a1bbc4618a9b0d7e12bc6438dcb1ab1100e00b919087f7005c8c4439f819e005c0068fac81eb03d405b83cf088e182a159c29504cb2134116c4af190e0cbc48692d903fa02e207ac0f5002e46120b5c00d1f7103d6067816b0426005c31683cf01ea46e401290df069604a417485230c9e470207ac001053203d40dcc62d079e009486b90d90696321c86e857f03720fe438e826482d7005c067800d1f55049e0068f92816f033c05b800f20b902de067812702d602dc007914b229e453421081f308c22e5a05bc0b7073e08b48b6825b8d3a2ef2116c001052a03d411690c2804b12bc64388b313c624bc012422d895e321c01284bf045a0bd205bc67b016d05ae0b5825b002e448a0b5c12704b60e7c0b58017225d05ae0b5825f802e44b20b5c299002e120c894912b0ece06e41099126824f033c241816b04be049c007914f229a0acc8a34127890605ac328800f07f63abc8b8916f22c6085409343fb890605ac14a862d07bb0e7489c425f84b6005c890425b801e033a07ac12905d2148c07a40cf84b6033c7ee417784ea05dc12940cf819e07241ee825f04b6236c2b0833f07f61c3a1eec5f704bf096c1ea825b019e0f7412f43e1a04a0a7c1ce43dd8c164042184c591194618f212dc25b0611015e0bd805702f9096e2fb825a87b30f0c05e43c785424a9c0b5814b21110f0e0bd8dc902f9069e14f8c7f2399060e13d817a819f097c0d380091fe2033c0d3825f00124172067c25f079e069c1e384b309d204a401d833703060f641e180ce87b300ec2108bdc878f097c1e181a700120f1c8368009226200ec14b83d8878f097c1e181a7001200ec1e3829f07b309dc89e43c7a29a0f648b543c38bee069a1c5c00922610ace002829f263631fa0d3c25b1fe2096c1e781a70d5e1cac27e825e84b70f3c223874c834f069c12d901085370a7c13b425b8536069e0d3825f05660e2c2f685e904b63ff47fc8fff073e1d9c14b86a70b120a8431a933d112212fc37386ed05d6096436a8747092e1444350425b84be0f0c80c888b04b50e2e15981a707163fc21e1cfe51fd23f9c2e98297097e18d21c5c25f0d4e0f0c1c583ef1fcd0e2e12f829507d10ace12f838b0bea00ec15989110ac10e2e1c583c687b307cc32043c7834e1a9c3a683c38c4217921cfc62b0c5a45b21c5c5e90bda1ec43a6425b8eda0c6c3169046842b18b48a141a7842a3f74488874c8317069c10f825b03161eaa1b2c6270c5a4a5a159c03b0ac21f5c313862d10420d9457a9290831711b40c5421584be0acc14a829f23a905ae10f884102d61a5410a42b3879e111c3a682b3202105ae10f869502d50dfe815904907163ff21b2c5c122d10cfe01b803b1f0d0cf686c85d921b50cee1fc8154865f12bc643811b17a615442af802486130f3c23342bf85321822159c2eb203e098c7f8429b8e9a09b631691d684bf005c12f42618e0e185a12fcc310b8245f212ed1c11876470a08dc5c50235096e2e6840284430dac19e421f8bd20a6a10dc405072d0856253847683d315e419741c7807a10ba048c409012106c60e380c2827704ec237400982d200220d3c5e909060a6c26c83c508a631ea0c5c5e905361c8c5f9837b0e0d05ae3d58c7b0886062c420411b82360dfa093c29705d615fc0f481b9061e098412e833f0b16069c26140fb8d5a0c22073c02b2269033e004913c8113002489b404584fa241a004c00f0012022401591eb019e040402240cf8012039c044802b00ca00f406787a12411033e02280cf0056019401e80e70012022413192070ba612fc28283fe819f00240b54045843e0026004804506750026022800901ce00ac080848300ca423c01e86e8801301140049086808b06940738045005616445c48af51042207c96880cf01f606c409380648363151413381b0824f21b400a8bd723b21d042e940fb842a033e0738af510421f8c14a84db04b206942c88b89001200ac01e803700ca086c65a84bf019e049c364811701f63f2210dd1fd0d363f02073c00f04421aac10d80e70056096c1de91c9095e04042498065097e175a12dc21b0955088612f821b81ce0884356825b264a086a12dc221005612cc0328089078e47aa110c00f0012022401591e9044247da073c0e704b6471a12fc0092395096e007802b008a05ac110826c843f002404491f6842b002401591e883f3147c034c56916e2113a004c00f00d200240fc82150866))))) (q (q (q (ReplayFast.packedGroup 6 0xec01b8ff11f3600f400984e922420a541ee85b7095e0dc6459837113c510be01e84e882b312bc1cb81590729109e459835793c60b541ab407d801a025c03e8358880744dc15bc0df226a0adc82e43fb806e3e6a1ecc3a922b1037e06f913c878f065461a432f801a0992185c4990f7102be63385b7079202bc0eb40df861644ec06f8181076e1ef40098ff081bf44ec06f830b227e0f1c00991372276188c19743c78cfa0c14861914300260ba47f882030ab6159a1cdc4250066267a06fc0df22610c2e89d80df22624484185802b228619f48619141052e16a2185d13d226e44ec27c92eb20ba109c1cd40df878e112406f830b002617ac610913d2186450489b8ff122861094657430b889244848a09137005612041d440df82760f62020c40b00821a8c1e080df07920fec18543d9890211248a083a9226d0f1e1e78399053e0f1c0098481060a44f41ec913687ff0edc35143fb887e141a145c42503e60a2a1e3c449078d0f862128cd087b344ec8a08ff10992055a1e3c013065e44da1e0c40b022e4cc41c183a788f20e4a197d13d20ba0cbc7f8429f853e44d21bfc1a907110a7e890837f053d0e7e44a8376870300d4298437f80560cf68a1862522750a7e14f833d22a219443ee435f897a4bf219ec29f226a0cf41a5d05d06930a8c98384cb09461e042444071877a06a4006807107410cf689c9121226e06a41de8483227e05848a0432f884a128a18cc42500720c0214fd121053e44e216dc3f305a30fe4077429fa27a0a7c89942c7895e4bf2161c035056700342b0429f83520ef427a913a85372d44436865684cb0ef41ff425d800a44dc00291f9000a0f3c12e91790012317c1328277000a421c107825904c61a6c8fe427786de3f02132c005226e0f3c032825d000a00f48bc8009001e480419882e925a222f48ff425f8026405a12ec17f000a030212dc03b006e3e22111c299099a0cc438a8222845b0a041ec40038006328c32d42138c4e473a0d8c83f1835064631391f8831b31142d99072800b0054002418ba3e6049e01b8fca816b0edc05a40c38352027a05ac31b26360a7c65e854f0e5901be10a91348097423c844872720b90076328862b18b5001600281c900390016002806f016a3fb2002c06f202201bc0028099203a01bc061818b05d218a40258fe70ade3f6a025c2e901b60644025900c818701bc0bf845c80df001404c801d03620e9c00b8b6f018601bc86d911d21f6415488a86250c1501be0618005002e06c4109806f21fa43540c6905080df030c002806f002e06c42d7840b013205547ca8127001a09da093c1270679084e0618005074e005c5b781b1003a43fc82c82b321c1030e00283a700de102c5b780170132030c90c91d100720ba48bf908d0c1e00347e340c3800a0e9c5b781b1013a026400b820b055e062c0619173078e4202061c2e904262b8c14a80c28427460c83882e902520a643b38c2306be35da0c5c005074e005c5b791d7230a424c159801c8227003432140c3a0e242448469093052e07cc1748d28816b00142a180c3016a2b842488437058d02d600280c30a86007426b84d90586044c2bd83810bc6125405a83c282ab00cc7ca413588961582080c0331f5500160aa8449000901460068308800b00148f98005239200740028299002e09948bb401d8732014408081b101320e9c037825f07f2102c2048017055e2dbc00e818b038a120c3ad8135045a084c636837f1fcd08b63fc8feb1fee11fc2ec421383460c3c37d8c9f0c76317209ad00d1fde09748054101873e01461cc810100a204d40d8809900de097c015840b0902084c836916b04b64532109c02b0426417c83782db20d1084e0158481053e10ec865916d22961fd400682d0826b0d2c028c101042606c404c818b00a2003c201405184be02640d8800909060144116909d2136428484c81f3026908b614b800f045a123c846422d80120fea028c099073208b4007829b031a0cbc028429b80120f0491d422d8132003c116818d05a2068c18c9118845b0a7c04c8009085e0a6c1164213820200141a4821324621abc004927324ce189427e421384260014930848321522e24937434984260404002908500120a7c2238349061d040608083e104bf15d41d387e112310406080825f020211840d88099074e005c5b784812252448c89790c120b61d9c17484e30aa911861a58101820211840d8809900de102c00b90df23723edc8de80390f5d1186080800523e504061f081b101320e9c03783f908162dbc00b810108c2062e241818a88c3120c12e4101a1b646fc8c68fb520f20044080425d88c24b4412e91891f5a462c0ea83ec84bb097483f904d20ee19d483d44618b1e31cc17a425d974e097486e445d802e4002229c28507b90a6e01c829a885f445c88e86230875100e90b92090cee43ca1fdd0b5217a19dc82c43e1800a005c8bb43d583e618a404f43c7831a47521e0c5f121fd0e7e00290148697001489a432f80720a34410878e85b70a5c247410180720ba408042d180720ba4307422d80720d64953833125a22bd43a7929325321cbc3108602809718a4025863683734b4417a41a785a218620c8c6290f31063614f848e82ab001484241018eb232ca07ac4b9063500162248004819f0f0416d4005800a033c355852d0202) (ReplayFast.packedGroup 6 0x407c13186d120461d241e081e51f0e1ff432480490c9a33d4021810f014a29ea03fc07f23f2088c013808b00fe47f413184d3078207947e086f1012e012453d8cf5021e029203fc223004e01fc13180af026a0f047e241358066018432d86c324060a140cf85eb033a07b4845807d0736266420a8d55241902be03f80270782088c131808f011605fc7e68749015e3f1c7c684cb0fbe0b147e18499072e021c27680f78a7a355a057c7490c4a098c21287bd02ae153c25184a905d613cc27584c905ce03da047c0330be501fe1118027241e01fc1e08fc880ff00cc2fe858707f21a4490a863100fd022e3198bc50816022c80f90170ffa098c0b98817057a4082045cbc508160fe45bd84150116098c0478fc50066018403e865b0d86480c0f68285033e20a2047cbc507f2102c04585fd1f9600a47c6408b9f9217f49074027801e009a03fc65d0725009e01390e3004e4044013807f0446023c8e591c9083e00e434986cb011621f48e691d10b1617ac5ef91d68117022c111408f80721a4c437889506ee21f41d2923080ff009c03f91cb0072088c34c8223011e474426b91d70cae473a047c4250d9647342f58bed092a158203fc03904461e7403f8d3b04461a4c15e91d480ff1a448e74061877a023a013c00f004e3fb4013822300c24054387833125d601fc80f80af0906405a057d01517363f7203fcfdd00524082030c0270446018403f86a70a763e1c3b8827d20361acc348901c80ff01840138223202e01fc811901b0c4a1f44810407f8a12086480e901b0ee21762030c02700fe407c131806120460ba43af80af203101fe80b901f04c601fc81182e90dfe191424c92fd0ee101fe13180618c66406c34f86531f0d009e03f848300fe088c013806081d7317c24f406180ca1a6441e859910fa00e403080eb0b160afa075d1e923ea0ba4121825908d50186284806080ff088c0138065026a166443e830d00fe00e413186c3033e1a6441e8b61050a090c40a91f50e16482c2f5819d03da1adc849407f8072098c361819f0d3220f45b0828514d20d649748319083e070c0fb85ef033a07b435b807f211603ac13441f78d3220f45b0803904c61b0c15c859d043a29a417182e5073219b40bf8efd10ae209c0fb86b721190c6635588150e1647ac9af91ed0d22304a186c03923e2107c2c586cb243a481c355832909b6485209ac223004e04d403242bf8722480209ac0610bde1a6441e8039026a098c5b086c3050a067c0ce81ed061a0e4484282bf23e504d601c91f1072247f2030c0390f4a1582013c0610906009c11190f1209e00a4879402780c2088c241830500720cc478a8699107a04d418c82630c8a090c2ce80270a62075431886531f990c668478461243504d601c813484fb17bc31885e481171e4418c40798d9a2662030c22300c243a4876904f0996055c877863100f2098c8788181097a197497e83f90a3101e6329815507a21672030c22300c2060425e92fd072e1024072890706e609f409280bc80c300e41988f1500c2421c23091fe80c300e41ac92e90d3220f42cc85a30a2a098c5b082430b3a1b0c14281cd033e14c42f78631033a0af40f680611f96025c0ea80790252422a030c40b01160182298d20d24321eb43cd4515873219b42cc889510de3c0c28a921a8117022c342451987a208447ca4515807214c46688c951a46145428c841907762bfa2d1c86f0d320f8434892108b3f177c36945919abe48222c7c3bd035613d21c8c41f0d2621f41c8458b883e16c2111c22312e90d4607f83510925088e00b8223238d16264f18d69116515fe31886528447005c1119012808b12f40c088b3008a278a2bdc9250e424d04560455f8906478a2adc6a70962038a1abc11709060d5a1afcd190e9a4762111c223002e0d7c8ec8d190aab003c3a6454f8e021b7a0f8c28d0fae07c229dc4ad25f90d7e2a7835f0a7511be0f18d7488d700e419b87ef0a4211bc23588aa8a9f005c29d854f21ca154e08b85511aea0c7e0f1893f063d15461bd85b48a9f088c00b8bb5007219148f145458a1a0f3229dc223002e479c68e853b1f79023e0d58033011d14ee01987688a5b19d487445098bde2f52272c8b30a12358a047c097011d088e1118017238d0afe26682be844725d400b84e5088a476c1118fbc8a0f477c3b091d88447404c84182230f5a4762111c00f0076088a272c0170022111480991db0066420c111c22323c9138e002913289b71074315800f0ea9136620e883089af17bc5ef447b8b6e17e2225c44b08f5130e3b286eb11220a82260c41d11a50f1e29d83c68973167c7e244b3a1de188c87644ab807a07e2034c51d00d10c9e19387f0847b00f411e425da39609748f444a784da472224ac62923ad124e1818323063d123e26582f509464bac3c9447f89a235041b3447b88f648320d3c1a70c3511ee312921888f313b41f94477877a22fa237c4b90d9d0d5e257835725b111b63c887bc880713440ab41bb8376100a233c47f0ba23e42230c299170111760449124821314740848b710ad110ee2e285bd0a9101f6019807c886f00cc35944039502154c5c243dd806a0cba06fc0df22790ade2658aee8523133c5fd84c10521037e15b913701be112489842d1839a0b420acc42b0102237206fc0df0806417489a862b02b2)) (q (ReplayFast.packedGroup 6 0x2c520fbc01723b6005c8f08023002e084c0fb91e68427005c8ed8023002e345484181e525fa12643c191e483ef1d2c8ec41e58ac200cc7de40238046005c2834023803a008c07ac5ef185d008e011801d0276005c07a90e483af2e3490140238046005c8ef4023802e2a2200ec01d226200740118ff083a7450c2c59134837711a48a0419189a2218c659408ba68a44d2011c02301160074111806f0153035c89a40238046088c00e80df073218c40c8840b0f6e1a141fa80a901a90646011867d0046088c00e80df0c620e64257809101ca12bc0eb80d50baa14d423c408b8046088c00e84d701bd008e00e9137003a022c0dd81910046088c0e9905d083e01bc00084cb056e2d0c0328511022e07661a8889683a7007489a41bb81160644111801d01be102c31887b70d0a0fd41c1843d0ae20f042a6408b8116007489b408b803a4174111801d01be14240c8802303b244d420f80010996022c0e98627154e2d0c0328511022e225c2a882f708dd022e5c2829903760dd46d540238322079401181f7044600748ab8c710de5008e0f28191044600740fb91350076107c045906f0076132c0118b5f056907de111801d0afe037a0fac62506a907960c8801d044607940fa9157083e00ec1ac92ad22be04e483241f58446007406f862f0ca507960c881d9044600740f291590ec2074a0f2c4c90afa44d20ecc223003a1ed20e7c631091212142888499039e0fd20c8c191003a13820e9c01d22cd073e04383f7087a13b20c8c223003a064489b81c381a245020c8c01d1ae505ce151886d23de47cc1f091e881d706448f440d1801600a2057c213239101e63b88fec80d72a748fd40618de247e2013c77102a90076007801d004e4042023c4cb008d014e8eb8625239d00a6437839e804f014c013801d044609b4379402780a600a4013822312c232d2029c027003a00a433e91c8805300748e58029003a088c20f803b133e4202014c01d239e00748e58029003a472400e8027044618c4840805307823eea029c03300f217f2014c01d2396014c111801d23ae4744014856680a7007401382232396473c8e48b7b178a10541fc840b23aa3eec6688033012e075443287c500a500a626491d4803b007424182230052018480b84331fb9018600e848300520074111806100d6405c81086d1075101ae284901c80c300a4111806111260a8c4369307202e0ddc8104061804e00a400e8223203640543118060805300742418223003a009c06d8029079e1f5c03580eb00760d64956831306ca1582035c3990cda00ec19b8245083e1c340358eeb0d9647dc2f580af07ce131c2ac80d10a1247ea068c03b06b24ab45cf87d50b020eec1dc8c9c815f1884470406b807603441ac92ad0626142490b4029844600a403591e9015e04d61d491f2815f00a4035844680ff00cc7df406b844601ac057863100fe00cc09a86531f8104d631887c30066194c7e5407f80fe088a057c06b00fe00cc05791fb1f821094151886d02e502be0358033054621b40578135242e10940b9ca990d4504d61ff861e815f3f1c1f08fca811f48241f0920480ff1584035c06b00661884329807d9f9a18947e2406b8872002c31082bd005b487c31292108053088c00e8027005201f48f48561054621b43e0802d23d601ac39e91ee80d710942519084805b06ac1de802d00d60e8203ec01d0446009c030cb7b082a357c31982a310da0e841de91f70f2e1642014c0290c421a943d285ef0bc9010e11b842a805300a40198bc50d4a09f4021862308163f1a021c40b1f8900a65bd84150a0a0c0200ec01d0086009c111901f202a098c06d8399120a0b7c25482eb101a0ce4142817302e2073410e8311057200a403087270ac2407480c807f067d018613182eb05be20340b882b9095205cc188821d06720a8495682c111a20e640bf841d0cda392c81188770f521c9c481883305960e840fa84eb0cca136437e871309e500a638682f10cda392c5b1401d84460074013802900c2098c01d80db07321bcc3eb859d0d86196c316883d0cda087415c857d14d212fc1888339196a01f2030c223003a00a4021803b00c21f5c62b849e80c3070c26b9214803b009c0148043015e007403082630d02167432d81cd050a47bc8f5867123da023c6ba8fbe803b088c0138043005202bc00e806180663efc1ab8026803b0e6433c856100c20072057c04323e100a6014901700523f740148223008610cc80a40618e1a098c06d8815107a05cc0b88a6916c2087419c831105720bc433685828053018401f80af04c6009c06d802900761f5c2ce86c30cb61d3441e821d0c5a189c534833903b100a605780430446421401491f280c302bc1118043004e04d413180db0732018401d87d70b3a1b0c32d883d043a0ae45348339062219b43a6862d00fb3c3c2d5406184c60e643368fbf23d23b8c8fa803300c21674361865b0c8a47ac0e781d3033e0ae414282e70bd606740f6908500fa266415a84230832144c56141358e1a098c06d8399026a00ec3eb859d0d86196c41e88eb043a0ae45348311067219b417888890f0e215a09ac2631f7e023c8f640af8446010c8fe91f1241e189c234921a814b00ec20f808b8a3a18b41f3407f8ce235d2021c0270cfa010a024d01b0e92408a021c07f2036088c013808b00fe) (q (ReplayFast.packedGroup 6 0xc1a10dc17f1b021fea0f7c099211906160c291ca8187474c28e80310076189c03380231dae4734061839d03de0b7c3628203115e32ec439838c837f475c3059092831b019c011817f00ce050c0c68155042606fc90091fd032e03bc8fd86b1046d06fe0aa818d02fe050c10980a9044606fc90d91e309920e1c14591d3043648520dfc15502fe019c0a1818d0426088c0cb80ef0d6208dc0df91d0846f18c415440ef8c4a09d44ca817d033e073418780ef050a0fe412983930bc61972111c0a9243e479c264838702ae475c90c821b84ea191c10ac3c30fe1084e22391f323ea47648f491f109920e1c2b191c9076e09d41c981d385a205f20a1c1550152210463d8143096a101404c87070e4506360bf83cf0286189c0c680d723b506360bf83cf028606340e941e9861e080c142845a83a7189c90f920108d2479a0a1c1550152210463d821f097611cc209814304ea05f402d87f0837f195c0cb890b23c243bc8f7843700823f1a089c1131f79065e27c83d51186067c0bd817904b207341c6418d8076189403441858c16421a0c1d1d70896111c3238fcd00660034184817282ab12f40c08d7d0d060a0430a81e90db5054605485e9078a210463d8143096a02641304143815217a41e2884118f6060425a84bb0f9a0abc358821f0e0e36f4239861d0c2e19a4209816504720fac3338121076a04dc0a385a106c21bdc04e4139806e065a099c0050abd04ae002825c823308fc0c640fb8232321a06ac00501a901e607d807880f701ec00e40fb80720552073c281028502a60df818280db004c00e40239fe2061401180a92266039c0368181076e0f1489e913903e62dfc89d406d81ce01b42f68bd480db026489a809901ce03ec09590c300de01b4341412b808a138207dc09900de074c2b040e78152039c89940f185fe133c2808bfa81cf03c407d80e682534a9c0a540fba68a03ec09c4107908212ec63d821f0d2a104a07dc0f1005604a4032851f020e00ec07d85248253045c1488552820f03c40158129020e019432882a306360bd43f1930726361fdc8a0812b20b9041e07881070aa504a663d8411108212d4207815b09320fe41e285e90252185c3f6813311360192099c53f1ac6225c5fd832302a104a663d8411108212d4207815b09320fe42f4801d0c5e0fac3ba86730f561a1c34b889b0b2a081c03282fd112d041e22984ce81e3450c09980f10076100407dc421227903c6099821501f617b4109803b0802105428e82a30fe61c5c24c86f5020e045c86180f102524172109c215027300ec09c4133a26a03ec04c8481026606ee17a92eb0277102c1c992fd075612646488c42826702642408d73027103ee89980a9815244dc00e9121027603ec9a2813281f7039c07d413b827602a400e845d003a448400e813b0056084c10c808b0375086606f8399053e23cc8a242138276039c20f913f049245020e9c03b226906160549136827702a489b80fba2820cf41d440b5880a1024043c163010e056a054c4e301520c1405a40bf8d4e12b413385e50436024410480bf0ba502d605a801d015244848a0867d067a1d742b740b581be02a431883cf000a007414f82a90bce0cb4357914d224603ec05a905e8153022c05440fba29e18948a440b589a202d42854023a24200760118449003903d624f84d106f9029631683e28047008c7f88023226e02940119140814b005c0528023003a061407d813b01ea01bc23491348277029400b81850046007407d833d0c62008c3e1913281f704ec26782ff0c5e14240458b0b01f5061600b80a50bde008c00e8c2f03a6084c0c241d3814a17bc00e8c2f002e008c6d9821300ca36d4244888f048a074c8994213814a005c011857f08ce44cc27080d0830b418483783b120c504e6270856081f70a1426180fa81eb008c89940a58046037c4ba4047800a404a011c01d0892008a013c0052105008e0078027202e009c8438023004e011c00e80f5014a10e48ff878b23d10296011801d004e011c07a8631042610e490091ff23fa47e424f850b10da0edc09c86a3082a018416d4047804e405c0118027210e47ec8ff840323f1009e0118027008e00740528905202a40840c288f309ee408a052c023004e011c00e821901ea0ea48f980a5243d086610c801c843b0d948f942198c4217bc4878446808f007410986310bde011c2bf890f0ffa1b44810901f2046406c26480ef11fa158a023c0470afe18c424782190f8607da10cc0d12121011e00e86310bde243c023817284271aa413e4173a126189484540478c62132c0238033149a01f208fc4cb0546121c4368499191e2892013c023004e05cc8109217023e47ca0b9c1730f4a40742d6901482e71e94264878902e5009e01180272042079490892170f7a15841db86a303ef00cc7e541e5a422188c90b4027804e079400e85eb184221fc1d4802283cb008c42a818585461e544368499011e323c1b3408f875a3f8a013c023003a009c2f58c2108960ea2013c02708960a8c43683ad011d009e00e8633030a04ec369802701a106166ae81e5099206140ab908a83cb04ec31981e50966123a0f2c6330d260af20c2d0b9030a42ca011c00f0046005c8094023802e008c8ed414f8b36053a011c01703ee008c1af863123ce420c68e91e5099a0bd40f292eb0816) (ReplayFast.packedGroup 6 0x4ac31284d5023e20341df8f8c82573f34849836f077e132c310879e8197191c97e844b09320a8495680cb01b9012e02a800f0002479c8ed862509aa195c40693070096010497e830b21c9031e21691fe801f003c223800100aa031c8e583e9052a421a063c44705424ab40638181076e04ac08f8c95212104ae8e383ef23c9031e22382df101a030c08f83a92121030e8f191c7014b098c36b406583462b12025c7d315f1003e0cc8055088e0004052831b2636003c84381a3197a47fa007c00f026a4762007c2df101a012c08f908f001e424a025c2df101a479c8f1800f8a3a068c0078adf03d1000602a81390002012c04c844b002a019418d931b037605b2025c0010132005402a804b00cb068c22582df013e20340328a2915b6170c90983d5241901967e381f31f0d012e000813900aa06640bf80150132082c225857508160e0c0e281a309de06ec8fc84d323f6053463e40018272015422380c30002068c16f8143101a22b402584bd03021a0c2dc83b7082618142bc86ed0fb61b6a025c04b002228a426e817080973eec3938fc88003030c09c844700aa0b7c000880d24061b7c3bf84dd008a2e62000c055034604ac0bf81c505be0c6c406931b009601141ef809d0efe00040b8818900ca0a54120908521261474655406597b20192025c2f50f460c6c98d82df101a068c09580310efe00040b8816f0312027c18b81d1068205540638af50095031e8e491d723a63b5c5ec851d018e20420aad20704c647320a1d20306de3f0a061c0550272111c06191f705424a9c0d291ff197a421a061c01500aa111c06191ed0aaa406a061c447002a01540d1819905420b7c17a830f254e20343d1828502aa00040b8825904a2030c0a182e100761474408901e82ab1dfc02a4143a12632f490f4139878a060409c85750a9601d43d5821f0916346a09ccc7b07f2210424c83c5030200540bf84470272050c2a984630256226c8e4901523ea2f0c8424143908212ec1e2818118f6104c239821e8273210425d84b5078a060463d85e9002a04e41b5837b06e609bc10381e3043e11cc3f38c07010e104c21583eb060e1eac12a85e30c0d04e62f483c5043e1c1c0e04069a106478c8ee91db105e479202bc06900ae477c8e791f902630e1c90840b5816a0e4c1cb83c902c502968ef91f9023e422a02bc17f014a015c0548130814b01a48ef921323f247b4052908a8253178c2f082050ef219fa089c00d01a101a60bf806902260264225908b0c16473a089c14300ad042611e81c721cd03be1598fba8187421422891f280ff09d40944069822605fc02b844700fe005403491ed0076406a03fd0b70c1648e2038c33f00fe4052001c00d000501a68fc806923d9015689d804982fe01c40618055009203bc09c817f00ae0054084862502aa061431282a105ea182c95692eb21060ddc84841558c4a06143129081023e471a084d1e723ae0554192810882ab055422581be82ab09ac288815502e611dc9054155870e047c85f413982fe03bc02b86d1030503be0bf8055009203bc09c8325015204c40c24139802a04e405481310cae21b49838155086a42041c3909082ab18940548131002a0ebc0a8c60b210504e6054813123ae479c0df844b02e60a5426581cf08be2232098c2750fe20f0c20581e10bc604a6232825481df405c0bf80ef003201540a840ef8da205fc02a8049028608c4077901e80ab055409e4037806e1aca024c447009201540cb818480ab01240c6844700aa04a408f860b238d04a684182a1211242045ac909080ab065c024c447031a012402a8184821348d430590b080ab02a42238275132a05f43f8819f0786016c08b8393076e01548ed8109214a04c492b4109825204c49458109222104a685690530213148c0f44055a49a42c4098928e8093063402a8109088e012409481390362084c84783e323c5084e305890b209d06c684083e3238d04a60948139a10a182c8e441298a3a04a40d881390c163e320d8c1391f7504a605481170fe2096413f81fd0c22278c09f849911ba0b841018d4323a504260c6812900ab02a40bf8275132a05f43f8819f00aa0f0c02d81dd07260e5c1db83c9093200640b18145021209d422382130a3a07a48478b8f23c5042622382a1013e4ab40f68093082a0e848f34049888e0b0417a831b267a4bac80a8e47203e404480980490a3a06c4084841d0e3e15a42448025082e0d1424e849b0a2d08c681783a920950636223817f0226015c00a8183a022182c7ee4129888e06fa089c17f0285030e08980c3226e0cf4899834b01bd044e89a80c3228601bc89b82f525d644cc22c905c81870054011407180ce008c0c68129032e030c08980710d460f0497e8c33096a0f32089c625030501c6150831b05464ab43dd92a7046e044c21680711f95088e8e591d523a60dfc8e340c382fe019c011818d0185065e0bf8056825305fc0338023031a015c094844b027a0a8418d92a70436088c0d8921b032e485a094c067004606340bf80990187111c02b813d01860a848f991eb0252472209ed32d1afa039c118813c818700ec0bf80670046063402b82a106364a9c1118237018601a40a591fe8187030c8e54237a41206c48e64223a43e475c0a5920a80af09d40be817b00ae08c416682d906d60dcc0f382511ac6)))) (q (q (ReplayFast.packedGroup 6 0xa84953821b2021012e12d80ee804b0004017817f00ae013c63d88410932137c0128003015e1ecc0a987ab097e121c8e5402f8006000426f802b238d009625a8bd2800700bc00a8001005e00942a58b7b01320a1c03c804b052e018425c800310a9012e0008025050e00bc2a58b7b00f2012c04c92171f9640849048061063a4a9c392405188861dd41174025800200bc0258051019e05940678065052e009442687a5171619ca032d1f32422189c305909080a301c4000804b02fe015c028829700ca01dc7e08003202d01de0a581a910420a340068f8d105e3f22037c5411f7d018605b806080cb40640018fc280c30acc7e5404b805e05fc0008057009e012c3198074809f0f142f480a9108212d4383861d037a1f3463d821f08e6058c25d81210c2e1d8c308862f07d61dd43d58da1028e0d3c39f404b805e05fc0008057043e1a2463d81070a1e013c63d83f9109a0a540628fe70cc642ea017c061009605fc0008057005600bc31981e1081210140328163072a0edc8f291e302224772030c001005e0a1c01591e5052e404c7de80330005012e0bf8001005e02d42dd8065003100be015802f0063477c31391d8805f0544015c001001200bc018817f005608641c5809b011200249a2800901be18bc35682a9023e419c836837f20d500be00084df0062472c0bf800100ae137c018802f0732018431981e10812019405a804a80cb16f41e340618002137c01880af023e0a8c125909e806300040188089005e0184018800100560024045839900de430c032809e80df045c1e980a502c62c7c4f18395010e1512018c06100020a1c030802f000202b40bf803100ee0e1c018806f095643ca056c11707a60294053c16300a5029620780a280c300040048061226e0184000802b001244d41fd84e103850186000802f00c2029405340519f96014484840a58a8e18cc5e28b7b191a102420a843f011a06540978163020a0edc06982e105fa0292053c17f006201dc01883870316163408f800d1f1d0296371819a80c3000400480610056430c084802b001244dc045809f83f20f6203bc119004901be30590a880c301bc8748fc100c2421a037c38721e63f2c8488061806a014202cc6270751015e3528057097a01da02bc4bd030235f41408cc08097088c8e640318062189c09880ea806347a41c391f2805f0e640bf8018800300042578031009600bc029c9e303fa22ca017c04b0002014c2578b1f190e102c1ca847100ae00bc27f804880af00c40008c87095e012c029805503fa02e44868179033e09fc13d81c9013a05fc157840b088e10341ca847108f61844309814502520b740d0836080ab321c0be890d25b1012e0008031095e0e541db8c8708e20fe40e480050096015c1e6805509fe02ec25082590a22016400291dd238e4794088813280b3016403082a1089e13c4956812706ce3e32030c4a7043a0cd44884059a3d647cc6e0908480af00040188c87095e0e5423880530b6e10342f08483015a015c03781cb000a10a202bc4af072a321c23881c90236021c0a08539014e0414248834f041a024a025c4af012219f402c4031800211240008483095e001403080570096048c1b9858900620124643840f00d30e5427f83cc809312bc0028c67190e0a242078ccc80630004241805300c212bc02b804b06e616242748123088e001463385b7072e0edc1bc83f91b3e00c402484bf00d2019601e9134809300040298061095e120c02b804b06e616242238123072e16dc1bc8d9f0062012489a403198ce0f242db815b0062057c2d0809303da1b02018c061094203ec2cd809303da0a8402492a700ca00c202bc00100c2015c2578005190e1ecc631405798ce321c238805680df12bc02cc0e500b2241a034c06f054201a495683a322aa148c8a84069889e44d2032c0c52539018625780910cfa012c163805986e6039409282d50179015e6438c8b09410156002854518cd014e000817f000a0062025c483095e04542ea87cc809312bc1cb83f918ce0f240e584a1010e144429c842f089d010600880350cc100c684a878f246100be00a83cc800300040b4804900ad003e225862108161a141fa805902b90006000800f23be47e402a92110346422c65e931b0051003e020806100aa003c000804b00ca00bc312805300fa482c00881d516420a540b9402f80620c6c98d82df115a20340ed81a30286027c1878a2906823eec65f802e80cb0154000800f00c20104025806501ba10e2032c40b0d06015403291f723961c9c8fe406580aa0374025d1e723b6477431284d5034a20345148fbd08161a0c061404180c20154007804b0082019421c827680cb01a40c083b7014a18940298065243d029616f861f101a0efc7e5406980d21894029921d04c6083c0b9406985be20341b78fbb014a3f22020c6470816010497e86a308961a0c24c83b705424ab41d0841507e214442b49201239614b48fe4061819601540638069087247dc7e0806105be069443a4069818e0154000800f019604ac03440c780aa00040658069026a10e48fb80c7054104d600780550002032c03480dd82fe068c97e86a3003212641db8059171e423427a908880d347740d2819900d1032e02a800f0096032c21c827705424ab4205804101ba13f46d185970bc60fca065c0cb0257) (q (ReplayFast.packedGroup 6 0x18612c805480af047400e404d888a408a01ac0030a5100b60278050801f000c2b0400b986245da004c2d50c95000e00180090132003c0058029800245d2005c00f0052003c0058009000600043238fab065a00348bc918301a2040401a80d32001003e00580030012004c00e85e7016900260058003089600b418286210006112c00b8a8b00d601b40db935f0d5a2afc0f282bd02f6002441f82591695002e005800f1516005c007802d80022edc8be400f8006002c00780010c42194404c91750bde004c07788e1050e01ec8f191dd000245d400e91e50dde404c1438fbd012e0c148ed930d016e1c1454b84cd00ad003e001844b013202c2005c00b00c2003c014c001230a18948be400f82e600a421c8003001e19f403e8011005a13441974029877a000c009800f00fa003436880330d1e05ca008c01300f1002e001830500060004008917b23ee004c80c828724123f0c005802880230044026908709924242026c4cb009900461de86210022238404480872396421c8fe833323fd021e0018011011202bc0778b51255a0004043907100263f7418e82871f19021e1de862100062384043832f050e3f247dd83331f95021e00183bd117e14441358b8f0aae194431080030a220fd45a8886b0fee219445683bd11c21c340fd828709da021c27380bd0dde2bb414e80fb0dca17fc8e785850d1a04b205ec1f7204102be5a8886b0fee3c541de870d00061884004806b157e22fc28880af186a0fd420a840b09721794019803503ca0a641ba86eb066a064439982170ed6089a057c0c50005004604480010bc200440eb800900d62afc1de84cb144a219445680bd015d03161978287097102f61de8a2510d64b4445f8511171e12641cc80030c4232341fa83950a8a039c05d8b5304b22d5c3a140898006000404483050022075c004806b077a132c5128865115a137c057c3bd01be01b40d5876f0c7245f2044cc21000501be0d9899480b305a4036400380b2000c009890480b300040628031800245da001c03100b203dc7df8067003a01bc05787a50bde111c31091f3000606dc8f5908501f619ba001d1f3015e1e942f784470c42238484291f1053203ec00180bd17d203ac1ba8321082a08043bb80891b4103ee1de833280df111c356800704e20bec07d806e81ef0164033801d088e189c7e280f7015e1ab4003827105f603ee0ee817681ef189c3d284470a12135c90780eb242200c4313841f06ea0a648454059888e1e9403380f701f6115c08380af0c4e003426b80eb242201640184107922e007207bc0f701f700cc00687a5088e135c07591f301a200c207bc033001a1e94223862709ae47e41c88031802e00c2077c775045503660098070816b191c31881b715d22fac11a843d01690256036912080b30f6c26483d705d9004600085ef0bda45d404a80ef002201642f784c904d614442f38489111a1c448bd40d38882434a02cc5ef230500462f7918301a6025402c80ef0b3e17bc06c810100210366264859f0bce17bc8038f8503aa1dba069c5ef22f902562f785ed22ea17bc8bb85ef01de02548dc86270bde041a04ac5ef012a0316313917c812b0ea4077405980b217bc89040119f560044068405980b202542f79176812b036407b8343012a058c1ca40958bde03642f380fb01ee0d0c2ef81e1081213b463c80c501de191c06983b70216144413583f7082a04442648095021221ac95687f70542044c8d691b723761c6437241138c8e18940b5900f00660b22088d1b1237207d48e2410b8bde460c07d80ef01a60edc45f85ef0a6e41dc312918482133ec47dc829b1f65036632380fb01a603bc2f385ef0ca203640c390d721b24384264829a81b3042406c91c5236605ac7dc84c9006a099206cc0d90c4a0b0c7db4109a37246b47d984c907b903ee38680d300b203bc2f685e70bde178432880fb2342466c75e84c916a2219443588af25a24bac3fb8d23091212641ca839708e2151403f9187027a02ec8cf82590712329c57686e5048e06bc0d683150526157207dc0fb0bde191c7d540fb81a603bc2f780fb200209ac22091830a22434c006838081f700cc089918280b303bc2f785ed0bce034c07d80592372189c083c11f20f901661de83cf09920aac64a83f910d64bac4668d4b1a4612641ca8471079a1714209810700b246ec86c80ad2011041e085917c81f746c402c91ac81df17bc000917881bb0ecc0bd40d98c4a1f42069c5ed0bde45d201dc03b22ed033e48983f48197102c63d40c7822e156a04fc51d013d031612782088187409481483ed204d02f6223832d0f4902de4a0844d072902a61588250813f1484873409b968e1522045d1f123ea47b43a4862505760b7a044c6951b75021e6b78fc880ef00148e3407589620a046be86a7096e131405d4065883e0362005c0330015018690186252415015e0f7908280a3045c6c38896809f09fc0ef817c80973f7401c904e805f32dc7ee402b83ba05e2012c3b70f79002e006800a80134234311908a800747ac31392028003000422280010012000c0118015000600ac00080092265000e01280030002137c025802f002a026455f804e8097000401286330006137c0158075238d00960128015005d0096012800109be00bc00180af2392012c0678165009e18bc2f68050809f) (ReplayFast.packedGroup 6 0x10e07e9176805b271430c402ba55a0132005c0430056358c005836b0f99002e015811700a2018c005849311b900ae021800b005a020c49180450ada056c2cd88dd08aa1f340058063008a00b40418043124615b40ad859b11ba00ac22a8323050612f44f1404389ca010c022c00b00c60212021c06b005a002c491840b0875002e021800b0a7e00b4041802b00c6058c0ac804505ee1622021c02d0106002c29f802b00c6058c0228426801700b4041842b0056018c08b80ff00a2002c00a80ab008a043a005c11701fe014444b82fd05ee00b40008043009e00ac0369001005a248c205800b00a20fe4041842b00c6058c25e838f0b4e16940878283040e0b4c16b8053165a08ec30e405380fa45da028c02d0106248c21588b31ac613942b9815b028202ac1bd87cc809f278c16a80728087045c07f802d010210aa016c02b00c6045c02280888057018c08b801d0056225c07f813f015a124a015c02b003a0004035811700a216f429f802d265a05f412c801322ee46041bc8499023900b6028859b11ba14fc2de802b003a00040358063022e077c181836b002645dc1bc87f109320964140811d230100ae00e8117005a14f40158407014500ae015802d803a018c08b80ff005a02345bd402b803a004c0318001022e14442a3853302b6139412c82812302010c015805e80870074009800109ca0a048c0854700c601ac12c851105de010c015c08111ba0b840154043822e017400e827b03ba04fc11080928057034405a933d107e091c050401d809e007402885bd0a7e225c17e80091ac609ec0ee8137008600aa028c117014e103c1d3805e803b0f040298063009e01ac08c830306da35d40e6811700a2026c2df838307f20d3c1a3836b05c214440008499097a029400e88350fe2096405480c30b26037404540a9816e091a052d177230230c4062917922e6461407988788143462c408919280d7018c08b806b060a150c0ec40898aa20c7a042c89706460142035c4af00d5020e21584751245007600e85ef00c6045c0ef808306d60d1c100835d0fe101ae45989e305aa045c035842b124601cc23a80ff0a7214bc2ea815a80d722cc4f182d508fa018c08b80850026031c3f680f900020774071890706f204fc11085e10bc618742e688dd17160d4c33f806b22f9021645989e305aa045c042801d02ea07740718347044217840ce408599b6018c459832b00a21444002800122ee40048be826922e9020e181808880c70454031836906e609cc17980a880e7045c2158081129e1f341b68b9c80c701cc08a80af022e00048bb840b00c501ce0578117079e028448480a501b6046417985c900e6144407f808108dd01ce08b80af014a0f3c06d80b30142242408c82f30b92358c17c813705b20b8435487d90bc222cc000811503c6248c6ba838f0106021430e8b2d01c245e48c2918322fe01cc83840b3814a02846b181170f9e095c059825281b702940508d63022e1abc42787cf04ae02ce1678136814b02841bd81170fe101f6306807c81430284059936f014901f603e80da814b028405983708143028425789e28143278c0508273015e15cc08d89228143278c1e780f104e609bc08b84b5014a056c1e98141023203fc17c8597026e02846208229012503c64f1849901e1018e031811b8236078a078c001022a09e48c0825901e204768bc917d070a461208dc11700be08cc4914119822e225c46e859b0a9217142b58378822b02bc03640c79166278c16a80c70b124da408d406ba2f204547d58117023201ac25792d9084e1624087893f02370c8c0ac4119890645e208ad17f22f200148ba869122f200148ba917f10f6130433e91768227025c838411189064602058cfab02021aca032c00d002a02c2004c0090f99000e00180648217000c0fc4109800612aa06bc00301ad041e001850a8207000c1a440fd8006064a07dc00308d103de001835481eb000c0b040f380061aea077c003113503ae001857681bb000c22740db80060d8a069c00305e9034600182c0818b000c1f240bf8006197a05ec499072a0edc12c86b901b902de00181b8816b000c18d40b1a00200cc00740af822e09d40bd8d6302fa0b640ee82f9068e0942044c103029e03f203ec07d232a10848cb407d884a107c8ce407b802e404c03e801d00f602bc6cd8088815f005c809807d012f132c00182a3090e21b424c8166811f17343838afa811340e481f8087800603d203ec003002e404c00e8fe11fce09d40bd81b7011d01ee13a801c80f300340074071800607ac66b404d80060a82023c00305bd010600182a2807b011c020803d009a01ae2578052809b000c15180710d663e1a01ec03d1fd9010601e867d1fd900f62229023000601ec0208079007a18c403a82f525a2407c17482430406096428881d307e900f60018041007a01ec222806b206d010601e9015004601ec03c84450c62010405f901e8083111403e403d88924044026852305d200f403a8203203d00f6001804d05d2148c01e80790ca200740119001008215bc16085a90a4a172c3f7933d051e106c9a8857b01e501e603c8483203d01e62228079004601ec03ec675204501ee22490108083000c02040798006111403c9047089240a4035c0db05ea4b440354079888a408c22490110eae20fc06d806b8486))) (q (ReplayFast.packedGroup 6 0x242c1439092800b000c26f807f000a178c028400f8016004404b8041005e1acc7c6400d80260052005c00b002e0004532400b8032005c000801b0076003c006800b1f55006e04c917d22fe19ac983813b0055006600b800121a600e400c8fab0082042c983813b006100660008039001a010c04c917d0bb245fa003c007000245ec01980972111001e00d801f0052019c0118001005a00440328fab003245dc003801d21a500b6000917d005a00d406b8030806b000432386a3004b00948bf402d800200ae7d5810100f1008601480010129007e0009001002b005400880010225006e00f80130036008402990108043006c00b8011005a4744840802102064722010c4cb0afa2abc00690e300163eea00dc06d036e005c0088013047e00ac010908d1fba2fa407d801b210900ae8488017012e004200fc02b003d00ce00b8010805701b40db801702f2004c00881cd005600841558fdd07f203ec108908508163e32015c06d036e00ac4ca9080805701b40db80130ca217ac02c806d002e004480884a501f612648e483970816020200fc0170026004400f9091099600b4808802b049900b6112806c803f005c00880130ca2007c7ee8425005a01ac1c9402d80da06dc0bc81cd07f2143c10885271f1a0f2c1c7805b06f1007e03681b702f607f412c8017002205e42658b3f0a1e149c01683b7071e22fc512851110d64b4494d8247050a0b8441a801f06b6041448680b88033032c00c402982d201b40008003005200440899178805300a40328faa8053000c8bc804110f64c1c014917f009600548008935009d00a600a9001013200ec2c3401180020044026402781ce1a0c0c0850d081e0f32008c01123b200a400191db0212009a014cfbd002200048ba80410026404c00681f0802300cc7de800d000245d401480130022003a019c027005300a400080b5006600d401e9175238e004c0068599202500f60228275042900d67de803381a64bac14392fd09321ee48f340298006476a013c00b21c9006e0bc817b0c8e17ea008d013006643940058fbc801312f4116400798f621041fc849901dd0016003806d09be004c00b8053000a042406b90e4800f000c036801b000e47f413a91ff1b3605ec0be87f123ee067c486931301e9001600191e923ea027c8f980eb2109000e22480030002009a001c06d00060014574800b00e50016001805700da017c0144003805217bc5ef801300ae01b403a80110006001401a922b2452489c91292230dde1d2402388af0d7e1af412c8499092202ec2818008806b015c036801100aa015c030400380ae01b4288805d0026004401a803f000600f201fc057007d017629a80290c62004c036827d091a0174986806306da03540708b2d07e5018e014863100ae17bc3be82ad0d0e19fc0ce8431160501760c7802903fe0804036817917d60c845fe405780da015c15282a704ea146c193806e80af004c02b402988920004014801122e601f40364059836e006c02e81788053001402c87cb23c247740148483000a478c8ef91e50dde159403888ad033e17fc1db806d02f204341c9405580aa00d2030c0d70079016602c80df0002018403180692042004c8c1406980c2016406f8063000201a48be8013203501a6030805901be018c000806922fe004c80e4069808e22b4241868b00d20ef42ff86ef01d101a63458047115a000408886ef077a17fa031c063242e109407b4063808221b4031920d0ef6422a031c0d7008e22bc456848300c648548f786ef060a48643a48ca7017a1af2031c0d111a2011c45684250f7a055c34580bf076e1b741c9860107f2067c64c83ec80b3018402c8063000245fa031c0010b1e45f2030c0610002004c8bd4061a40a406423692028093035c8bb403f802201da01ac0050022018a013c06122e5008614c806d0bd606dc0bd8259253620e4956889100690046030806d0022004c0108ae9003a01ca010c06100da00440098c87058e103c0918005003a12bc0348048802300fc013801100f602d43f28fcb09a20a640108106810301140bc817b17d617ec5fe836d17c501ee0068010806b0a6423f4011806a0184008867d01b1017e0db8ae902f62fa42fd4035806a00fe002803f1f7a020c0408061004e08fc0028013060a02140058075019a02743ad805f000a477c80991e721ca0d348f1405f80be0524467807a810b14ac1fe80c90921020e040803f00c200147de91d90026020c22291e68107001400e8c870676439203ec48300f90206036806080fb0174574403f80fa0014899802700c2020401f91d91a6e4c3425791e5072a241c05d800d04b213ea040c00500fa0154899407d80b2018203dc5a50d6901860308005005101860138001095e0e548c183b7020d012e00590d2804f009c025908480ab19f404884af00aa0b1c0fe80e4809701ec1829093000241c4036867d0096413c1748061001a0b1c7c6406180c21c0a03dc01300f5009e013800120e2035c0098fdc80f700048384073990e12bc2db890d06f101ae1db802b0741018e84a922d2462021c910405f9192233c24b405d80ba06dc2f581a701da023c652405d805a27140768afa807b00f4813402d836a17ac0164053889201ea011c0670045014697e840b1086033a027c13b22ed01360369174808b0dec1b981e70f8d) (q (ReplayFast.packedGroup 2 0x1a8c32383b70f7a47ea003c003000a00040604005800e002c0088001001a001480080490016004400280012002010405880010d46191c012917c800b008400580110bea0024002800f01ae010401b8f86801f007406b81091fd900260138008800b00840058011001e007404b80052102422c827908f210a) (ReplayFast.packedGroup 1 0x600140048fc10082001c0088003000a00048bc843704bd00260018005000245e4009901723f2001c00880d723d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37863 : (runProg 6 (evenMask 217) (s37863,get4 s37863 0) p37863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h74 h75 h85 h98 h114 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R (R Z7095 u21 21) u85 85),(R u1 Z4 1)⟩,⟨Z1192,Z4633,(R (R Z7672 u21 21) u85 85),Z1192⟩,⟨(R Z1946 u34 34),Z5208,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z5859,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u67 Z331 67),Z3672,(R (R (R Z7332 u21 21) u75 75) u85 85),(R u67 Z331 67)⟩,⟨(R u74 Z1353 74),Z4822,(R (R Z7825 u118 118) u123 123),(R u74 Z1353 74)⟩,⟨(R Z2104 u57 57),Z5340,(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z2836,(R Z6272 u75 75),Z2836,Z2836⟩⟩,⟨⟨(R Z668 u69 69),Z3863,Z7453,(R Z668 u69 69)⟩,⟨(R Z1513 u85 85),Z4967,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2274 112),Z5460,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3092,(R (R Z6482 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z941,Z4241,(R (R Z7575 u21 21) u85 85),Z941⟩,⟨(R u96 Z1655 96),Z5063,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),Z5679,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3262 u123 123),(R Z6712 u123 123),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3505,(R (R (R Z7116 u21 21) u85 85) u123 123),(R u4 Z156 4)⟩,⟨(R u32 Z1216 32),Z4707,Z7697,(R u32 Z1216 32)⟩,⟨Z1993,Z5242,Z1993,Z1993⟩,⟨Z2681,Z6042,Z2681,Z2681⟩⟩,⟨⟨Z382,Z3733,(R Z7352 u75 75),Z382⟩,⟨Z1381,Z4905,Z1381,Z1381⟩,⟨(R Z2159 u10 10),Z5362,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2891,(R (R Z6353 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z714 74),Z3880,(R (R Z7489 u21 21) u85 85),(R u74 Z714 74)⟩,⟨(R u32 Z1535 32),Z4991,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z5505,Z2314,Z2314⟩,⟨(R Z3130 u57 57),(R Z6526 u123 123),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z990,Z4315,(R Z7610 u123 123),Z990⟩,⟨(R (R Z1788 u3 3) u51 51),Z5082,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2434 112),Z5713,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3323,Z6952,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z249,Z3563,Z7157,Z249⟩,⟨Z1255,Z4745,Z7769,Z1255⟩,⟨Z2019,Z5267,Z2019,Z2019⟩,⟨Z2750,(R Z6108 u75 75),Z2750,Z2750⟩⟩,⟨⟨Z518,Z3774,Z7398,Z518⟩,⟨(R u32 Z1425 32),Z4928,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2192,Z5389,Z2192,Z2192⟩,⟨(R (R Z2970 u50 50) u57 57),Z6426,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z765,Z4009,(R (R (R Z7510 u21 21) u85 85) u123 123),Z765⟩,⟨(R u32 Z1577 32),Z5013,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,Z5545,Z2338,Z2338⟩,⟨Z3155,Z6606,Z3155,Z3155⟩⟩,⟨⟨(R Z1036 u68 68),Z4407,(R Z7630 u123 123),(R Z1036 u68 68)⟩,⟨(R u98 Z1845 98),Z5140,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2475 112),Z5751,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3357,(R (R Z6975 u21 21) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3619,(R Z7311 u75 75),(R (R Z296 u66 66) u69 69)⟩,⟨Z1314,Z4778,(R Z7806 u123 123),Z1314⟩,⟨(R u48 Z2045 48),Z5305,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2809 u51 51),Z6158,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z622,Z3830,Z7422,Z622⟩,⟨Z1466,Z4944,Z1466,Z1466⟩,⟨(R (R Z2239 u75 75) u123 123),Z5431,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨Z3009,(R (R Z6462 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4097,Z7551,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1624,Z5035,Z1624,Z1624⟩,⟨(R u48 Z2360 48),Z5586,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3208 u118 118),Z6670,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z1142 u85 85),Z4535,(R (R Z7656 u21 21) u85 85),(R Z1142 u85 85)⟩,⟨Z1893,Z5186,Z1893,Z1893⟩,⟨(R u113 Z2512 113),Z5819,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3427,(R Z7061 u75 75),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3465,(R Z7102 u118 118),(R u1 Z14 1)⟩,⟨(R Z1196 u85 85),Z4645,(R (R (R Z7676 u21 21) u85 85) u123 123),(R Z1196 u85 85)⟩,⟨(R u98 Z1955 98),Z5213,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2660,Z5865,Z2660,Z2660⟩⟩,⟨⟨Z335,Z3682,(R (R (R Z7337 u21 21) u75 75) u85 85),Z335⟩,⟨Z1363,Z4854,Z7829,Z1363⟩,⟨(R (R Z2109 u9 9) u57 57),Z5346,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2840,(R (R Z6288 u75 75) u123 123),Z2840,Z2840⟩⟩,⟨⟨Z680,Z3868,Z7462,Z680⟩,⟨(R Z1517 u85 85),Z4971,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2281 112),Z5468,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3103 u123 123),(R (R (R Z6486 u21 21) u85 85) u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4249,Z7582,(R (R Z960 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5067,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2406 48),Z5686,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6890,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3528,Z7124,(R u4 Z161 4)⟩,⟨(R u96 Z1229 96),Z4717,(R Z7703 u123 123),(R u96 Z1229 96)⟩,⟨Z1998,Z5254,Z1998,Z1998⟩,⟨(R u49 Z2692 49),Z6048,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z403,Z3758,(R (R Z7375 u75 75) u123 123),Z403⟩,⟨(R Z1407 u75 75),Z4911,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u98 Z2167 98),Z5367,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u113 Z2928 113),Z6378,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z735,Z3884,Z7497,Z735⟩,⟨(R u96 Z1549 96),Z4995,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z5521,Z2319,Z2319⟩,⟨Z3134,Z6572,Z3134,Z3134⟩⟩,⟨⟨(R u4 Z999 4),Z4345,(R Z7616 u123 123),(R u4 Z999 4)⟩,⟨Z1797,Z5089,Z1797,Z1797⟩,⟨Z2453,Z5727,Z2453,Z2453⟩,⟨Z3327,Z6958,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z262,Z3572,(R Z7170 u123 123),Z262⟩,⟨(R (R Z1280 u9 9) u57 57),Z4750,(R Z7774 u123 123),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2025,Z5271,Z2025,Z2025⟩,⟨(R Z2757 u50 50),(R (R Z6122 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3800,Z7404,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z4932,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z5394,Z2203,Z2203⟩,⟨Z2982,Z6436,Z2982,Z2982⟩⟩,⟨⟨(R Z772 u75 75),Z4025,(R Z7517 u118 118),(R Z772 u75 75)⟩,⟨(R u32 Z1581 32),Z5017,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,Z5558,Z2342,Z2342⟩,⟨Z3163,Z6626,Z3163,Z3163⟩⟩,⟨⟨(R Z1040 u68 68),Z4421,(R (R Z7635 u21 21) u85 85),(R Z1040 u68 68)⟩,⟨(R u98 Z1856 98),Z5145,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u112 Z2479 112),Z5775,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3375,(R (R Z6979 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z303,Z3645,(R Z7316 u75 75),Z303⟩,⟨(R Z1331 u10 10),Z4796,(R Z7811 u118 118),(R Z1331 u10 10)⟩,⟨(R u112 Z2058 112),Z5314,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2817,Z6166,Z2817,Z2817⟩⟩,⟨⟨Z633,Z3847,(R (R Z7427 u21 21) u85 85),Z633⟩,⟨Z1485,Z4948,Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z5435,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6466 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z4111,(R Z7560 u118 118),Z883⟩,⟨(R u96 Z1643 96),Z5044,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2364 48),Z5610,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3226,(R Z6680 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4573,(R (R Z7660 u21 21) u85 85),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1899,Z5195,Z1899,Z1899⟩,⟨(R u113 Z2604 113),Z5831,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3434,(R Z7067 u75 75),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3491,(R (R Z7107 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R Z1200 u85 85),Z4681,(R (R (R (R Z7680 u21 21) u85 85) u118 118) u123 123),(R Z1200 u85 85)⟩,⟨(R u98 Z1968 98),Z5224,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2672,Z5870,Z2672,Z2672⟩⟩,⟨⟨Z346,Z3703,(R (R (R (R Z7341 u21 21) u75 75) u85 85) u123 123),Z346⟩,⟨Z1372,Z4870,(R Z7836 u118 118),Z1372⟩,⟨(R (R Z2131 u73 73) u97 97),Z5353,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2865,(R (R Z6302 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨(R Z694 u10 10),Z3872,(R Z7472 u123 123),(R Z694 u10 10)⟩,⟨(R u32 Z1521 32),Z4975,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z5480,Z2295,Z2295⟩,⟨Z3108,(R (R Z6492 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u67 Z970 67),Z4275,(R Z7586 u123 123),(R u67 Z970 67)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5071,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2410 48),Z5697,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6932,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3536,Z7145,(R u4 (R Z166 u3 3) 4)⟩,⟨(R u96 Z1238 96),Z4725,(R Z7710 u123 123),(R u96 Z1238 96)⟩,⟨Z2006,Z5259,Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R (R Z6056 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3762,(R Z7382 u75 75),(R u74 Z498 74)⟩,⟨(R (R Z1411 u75 75) u123 123),Z4916,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u74 Z2172 74),Z5373,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z2942 u123 123),(R (R Z6401 u21 21) u85 85),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z739,Z3981,(R (R Z7501 u21 21) u85 85),Z739⟩,⟨(R u96 Z1559 96),Z4999,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,Z5531,Z2329,Z2329⟩,⟨Z3141,(R Z6584 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z1011,Z4375,(R Z7621 u123 123),Z1011⟩,⟨(R u67 Z1801 67),Z5110,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u48 Z2461 48),Z5742,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3335,Z6965,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z269,Z3594,(R Z7296 u75 75),Z269⟩,⟨(R (R Z1301 u73 73) u81 81),Z4762,(R Z7798 u118 118),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2029,Z5280,Z2029,Z2029⟩,⟨Z2787,Z6128,Z2787,Z2787⟩⟩,⟨⟨Z565,Z3821,Z7410,Z565⟩,⟨(R u96 Z1446 96),Z4936,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,Z5405,Z2209,Z2209⟩,⟨Z2991,Z6448,Z2991,Z2991⟩⟩,⟨⟨Z777,Z4035,Z7531,Z777⟩,⟨(R u96 Z1601 96),Z5021,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z5564,Z2346,Z2346⟩,⟨Z3181,Z6644,Z3181,Z3181⟩⟩,⟨⟨Z1108,Z4489,(R (R Z7639 u21 21) u85 85),Z1108⟩,⟨Z1873,Z5157,Z1873,Z1873⟩,⟨(R u112 Z2483 112),Z5787,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3393,Z6991,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z310,Z3654,(R (R (R Z7320 u21 21) u75 75) u85 85),Z310⟩,⟨Z1338,Z4805,Z7816,Z1338⟩,⟨(R u112 Z2067 112),Z5328,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2823,(R (R (R Z6245 u21 21) u75 75) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R Z640 u9 9),Z3854,(R (R Z7431 u21 21) u85 85),(R Z640 u9 9)⟩,⟨(R Z1490 u21 21),Z4952,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2253 48),Z5439,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3055,(R (R Z6470 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨(R Z907 u50 50),Z4205,(R Z7566 u123 123),(R Z907 u50 50)⟩,⟨(R u96 Z1647 96),Z5055,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2378 112),Z5649,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3235,Z6692,Z3235,Z3235⟩⟩,⟨⟨Z1165,Z4583,(R (R Z7664 u21 21) u85 85),Z1165⟩,⟨(R (R Z1919 u69 69) u97 97),Z5199,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2617 113),Z5836,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3446,(R (R Z7083 u21 21) u85 85),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u75 75),Z3498,(R (R Z7112 u21 21) u85 85),(R (R (R u67 Z139 67) u68 68) u75 75)⟩,⟨(R u32 Z1209 32),Z4691,(R (R Z7684 u21 21) u85 85),(R u32 Z1209 32)⟩,⟨Z1984,Z5230,Z1984,Z1984⟩,⟨(R Z2676 u114 114),Z5951,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R u4 Z359 4),Z3710,(R Z7347 u75 75),(R u4 Z359 4)⟩,⟨Z1376,Z4900,Z7850,Z1376⟩,⟨Z2136,Z5358,Z2136,Z2136⟩,⟨Z2885,Z6334,Z2885,Z2885⟩⟩,⟨⟨(R u74 Z703 74),Z3876,Z7483,(R u74 Z703 74)⟩,⟨(R u32 Z1531 32),Z4979,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,Z5500,Z2308,Z2308⟩,⟨Z3119,Z6508,Z3119,Z3119⟩⟩,⟨⟨(R u67 Z981 67),Z4301,Z7605,(R u67 Z981 67)⟩,⟨Z1765,Z5076,Z1765,Z1765⟩,⟨(R u112 Z2430 112),Z5706,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3319,Z6946,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3555,Z7152,(R u1 Z205 1)⟩,⟨(R u96 Z1245 96),Z4735,(R Z7726 u118 118),(R u96 Z1245 96)⟩,⟨Z2015,Z5263,Z2015,Z2015⟩,⟨Z2738,Z6086,Z2738,Z2738⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3767,(R Z7392 u75 75),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1418 32),Z4924,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u98 Z2179 98),Z5377,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2962,Z6408,Z2962,Z2962⟩⟩,⟨⟨Z743,Z3993,(R (R Z7506 u21 21) u85 85),Z743⟩,⟨(R u32 Z1573 32),Z5004,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,Z5541,Z2334,Z2334⟩,⟨Z3151,Z6598,Z3151,Z3151⟩⟩,⟨⟨Z1022,Z4391,(R (R Z7625 u118 118) u123 123),Z1022⟩,⟨(R u4 Z1825 4),Z5132,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u48 Z2471 48),Z5746,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3351,Z6970,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z289,Z3615,(R Z7306 u75 75),Z289⟩,⟨Z1307,Z4770,Z7802,Z1307⟩,⟨(R u48 Z2038 48),Z5299,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2796,Z6148,Z2796,Z2796⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z3826,(R Z7418 u118 118),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1456 96),Z4940,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,Z5416,Z2226,Z2226⟩,⟨(R Z2997 u114 114),(R (R Z6452 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4043,(R Z7544 u123 123),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),Z5031,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z5575,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3203,Z6658,Z3203,Z3203⟩⟩,⟨⟨(R Z1119 u21 21),Z4507,(R (R Z7652 u21 21) u85 85),(R Z1119 u21 21)⟩,⟨Z1886,Z5173,Z1886,Z1886⟩,⟨(R u49 Z2500 49),Z5801,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3399,Z7018,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3666,(R Z7328 u75 75),(R Z321 u3 3)⟩,⟨(R u74 Z1343 74),Z4810,(R Z7821 u123 123),(R u74 Z1343 74)⟩,⟨(R u112 Z2074 112),Z5336,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2831,(R Z6258 u75 75),Z2831,Z2831⟩⟩,⟨⟨Z648,Z3858,Z7437,Z648⟩,⟨Z1504,Z4958,Z1504,Z1504⟩,⟨(R u48 Z2260 48),Z5448,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3073,(R (R (R Z6476 u21 21) u85 85) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4229,(R (R Z7571 u21 21) u85 85),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z5059,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2388 112),Z5665,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3257,(R Z6704 u123 123),Z3257,Z3257⟩⟩,⟨⟨(R Z1172 u21 21),Z4615,(R (R (R Z7668 u21 21) u85 85) u118 118),(R Z1172 u21 21)⟩,⟨Z1924,Z5204,Z1924,Z1924⟩,⟨Z2646,Z5855,Z2646,Z2646⟩,⟨Z3454,Z7091,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,Z7096,(R u1 Z6 1)⟩,⟨Z1193,Z4635,(R (R (R Z7673 u21 21) u85 85) u118 118),Z1193⟩,⟨(R Z1950 u34 34),Z5209,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2651 u50 50) u51 51),Z5860,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u67 Z332 67),Z3675,(R (R (R Z7334 u21 21) u75 75) u85 85),(R u67 Z332 67)⟩,⟨Z1355,Z4843,(R Z7826 u118 118),Z1355⟩,⟨(R Z2105 u9 9),Z5342,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2837,(R (R Z6276 u75 75) u118 118),Z2837,Z2837⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3864,(R Z7456 u118 118),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1514 u85 85),Z4968,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2275 112),Z5462,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3099 u123 123),(R (R Z6483 u21 21) u85 85),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨(R Z957 u3 3),Z4243,(R (R (R Z7576 u21 21) u85 85) u123 123),(R Z957 u3 3)⟩,⟨(R u96 Z1656 96),Z5064,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),Z5681,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3264,Z6887,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3506,(R (R Z7117 u21 21) u85 85),(R u4 Z158 4)⟩,⟨(R u32 Z1218 32),Z4711,Z7699,(R u32 Z1218 32)⟩,⟨Z1995,Z5247,Z1995,Z1995⟩,⟨(R u49 Z2682 49),Z6043,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,Z3735,(R Z7362 u75 75),Z383⟩,⟨Z1385,Z4906,Z1385,Z1385⟩,⟨(R (R Z2161 u10 10) u34 34),Z5363,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨(R Z2892 u118 118),(R (R Z6354 u21 21) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 Z715 74),Z3881,Z7490,(R u74 Z715 74)⟩,⟨(R u96 Z1546 96),Z4992,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z5507,Z2315,Z2315⟩,⟨(R Z3131 u57 57),(R Z6528 u123 123),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u4 Z992 4),Z4327,Z7611,(R u4 Z992 4)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5083,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2435 112),Z5714,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3324,Z6955,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z251,Z3564,(R Z7163 u118 118),Z251⟩,⟨(R Z1275 u9 9),Z4746,Z7770,(R Z1275 u9 9)⟩,⟨Z2020,Z5268,Z2020,Z2020⟩,⟨Z2754,Z6116,Z2754,Z2754⟩⟩,⟨⟨Z519,Z3793,(R (R Z7399 u21 21) u85 85),Z519⟩,⟨(R u32 Z1426 32),Z4929,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2193,Z5390,Z2193,Z2193⟩,⟨(R (R Z2971 u50 50) u57 57),Z6428,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z766,Z4017,(R (R Z7511 u21 21) u85 85),Z766⟩,⟨(R u32 Z1578 32),Z5014,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,Z5546,Z2339,Z2339⟩,⟨Z3156,Z6616,Z3156,Z3156⟩⟩,⟨⟨Z1037,Z4415,Z7631,Z1037⟩,⟨(R u98 Z1846 98),Z5141,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2476 112),Z5764,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3359,(R (R Z6976 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3620,(R Z7312 u75 75),(R (R Z298 u66 66) u69 69)⟩,⟨Z1316,Z4779,Z7807,Z1316⟩,⟨(R u48 Z2047 48),Z5306,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2810 u51 51),Z6160,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z627,Z3831,(R (R Z7423 u21 21) u85 85),Z627⟩,⟨Z1472,Z4945,Z1472,Z1472⟩,⟨(R (R Z2240 u75 75) u123 123),Z5432,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3018,(R (R Z6463 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4105,Z7556,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1627 32),Z5036,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),Z5588,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3210 u118 118),Z6672,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4553,(R (R Z7657 u21 21) u85 85),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1894,Z5189,Z1894,Z1894⟩,⟨(R u113 Z2515 113),Z5824,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3428,(R Z7062 u75 75),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3467,Z7103,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R Z1197 u85 85),Z4647,(R (R Z7677 u21 21) u85 85),(R Z1197 u85 85)⟩,⟨(R u98 Z1957 98),Z5214,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2662,Z5866,Z2662,Z2662⟩⟩,⟨⟨Z336,Z3684,(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),Z336⟩,⟨Z1368,Z4862,(R Z7830 u123 123),Z1368⟩,⟨Z2110,Z5347,Z2110,Z2110⟩,⟨Z2841,(R Z6292 u75 75),Z2841,Z2841⟩⟩,⟨⟨Z681,Z3869,(R Z7463 u118 118),Z681⟩,⟨(R Z1518 u85 85),Z4972,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2285 112),Z5469,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3104,(R (R (R Z6488 u21 21) u85 85) u123 123),Z3104,Z3104⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4251,(R Z7583 u118 118),(R (R Z962 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5068,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2407 48),Z5692,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6919 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3530,(R Z7126 u123 123),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u96 Z1232 96),Z4719,Z7704,(R u96 Z1232 96)⟩,⟨Z1999,Z5255,Z1999,Z1999⟩,⟨(R u49 Z2693 49),Z6050,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z404 u68 68),Z3759,(R Z7379 u75 75),(R Z404 u68 68)⟩,⟨(R Z1408 u123 123),Z4912,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u74 Z2169 74),Z5368,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2936 113),Z6392,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z736,Z3885,Z7498,Z736⟩,⟨(R u96 Z1556 96),Z4996,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z5524,Z2326,Z2326⟩,⟨Z3138,Z6574,Z3138,Z3138⟩⟩,⟨⟨(R u4 Z1005 4),Z4355,Z7617,(R u4 Z1005 4)⟩,⟨(R u67 Z1798 67),Z5094,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2456 48),Z5733,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3328,(R (R Z6959 u21 21) u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z263,Z3579,(R Z7172 u123 123),Z263⟩,⟨Z1281,Z4751,Z7775,Z1281⟩,⟨Z2026,Z5272,Z2026,Z2026⟩,⟨Z2758,(R (R Z6123 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3810,Z7407,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z4933,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2204,Z5397,Z2204,Z2204⟩,⟨Z2984,Z6440,Z2984,Z2984⟩⟩,⟨⟨(R Z773 u75 75),Z4027,Z7518,(R Z773 u75 75)⟩,⟨(R u32 Z1582 32),Z5018,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z5560,Z2343,Z2343⟩,⟨Z3175,Z6632,Z3175,Z3175⟩⟩,⟨⟨(R Z1041 u68 68),Z4445,(R (R Z7636 u21 21) u85 85),(R Z1041 u68 68)⟩,⟨(R u98 Z1858 98),Z5146,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u112 Z2480 112),Z5776,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3378,(R (R (R Z6980 u21 21) u85 85) u123 123),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z304,Z3647,(R Z7317 u75 75),Z304⟩,⟨(R Z1333 u10 10),Z4800,Z7812,(R Z1333 u10 10)⟩,⟨(R u112 Z2061 112),Z5317,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2818,(R Z6236 u75 75),Z2818,Z2818⟩⟩,⟨⟨Z634,Z3848,(R (R Z7428 u21 21) u85 85),Z634⟩,⟨(R Z1487 u21 21),Z4949,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2247 48),Z5436,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6467 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z897,Z4123,(R Z7562 u123 123),Z897⟩,⟨(R u96 Z1644 96),Z5046,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2375 112),Z5611,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3228,(R (R Z6684 u118 118) u123 123),Z3228,Z3228⟩⟩,⟨⟨(R Z1147 u118 118),Z4575,(R (R Z7661 u21 21) u85 85),(R Z1147 u118 118)⟩,⟨Z1905,Z5196,Z1905,Z1905⟩,⟨(R u113 Z2605 113),Z5832,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,Z7068,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3493,(R (R Z7109 u21 21) u85 85),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1201,Z4683,(R (R (R Z7681 u21 21) u85 85) u118 118),Z1201⟩,⟨(R Z1974 u118 118),Z5225,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2673,Z5871,Z2673,Z2673⟩⟩,⟨⟨(R Z350 u69 69),Z3704,(R (R (R Z7342 u21 21) u75 75) u85 85),(R Z350 u69 69)⟩,⟨Z1373,Z4875,Z7839,Z1373⟩,⟨(R (R Z2133 u73 73) u97 97),Z5355,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2866,(R (R Z6304 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z695,Z3873,Z7473,Z695⟩,⟨(R u32 Z1522 32),Z4976,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2301,Z5483,Z2301,Z2301⟩,⟨Z3109,Z6498,Z3109,Z3109⟩⟩,⟨⟨Z971,Z4289,Z7587,Z971⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5072,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2411 48),Z5702,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6933,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3540,Z7146,(R u1 Z195 1)⟩,⟨(R u96 Z1241 96),Z4727,Z7711,(R u96 Z1241 96)⟩,⟨Z2007,Z5260,Z2007,Z2007⟩,⟨(R u113 Z2724 113),Z6066,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3763,(R Z7384 u75 75),(R u74 Z501 74)⟩,⟨(R (R Z1412 u75 75) u123 123),Z4921,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨(R u98 Z2176 98),Z5374,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2946,(R (R Z6402 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z740,Z3983,(R (R Z7503 u21 21) u85 85),Z740⟩,⟨(R u96 Z1560 96),Z5000,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2330,Z5534,Z2330,Z2330⟩,⟨Z3143,Z6588,Z3143,Z3143⟩⟩,⟨⟨Z1016,Z4383,Z7622,Z1016⟩,⟨(R u67 Z1809 67),Z5116,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2463 48),Z5743,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3337,(R Z6966 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z270,Z3595,(R Z7300 u75 75),Z270⟩,⟨(R (R Z1304 u73 73) u81 81),Z4763,Z7799,(R (R Z1304 u73 73) u81 81)⟩,⟨Z2030,Z5284,Z2030,Z2030⟩,⟨Z2789,Z6134,Z2789,Z2789⟩⟩,⟨⟨(R u4 Z574 4),Z3823,(R (R Z7411 u21 21) u85 85),(R u4 Z574 4)⟩,⟨(R u96 Z1450 96),Z4937,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2210,Z5410,Z2210,Z2210⟩,⟨(R Z2993 u114 114),(R (R Z6449 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4037,(R Z7537 u123 123),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),Z5028,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2347,Z5565,Z2347,Z2347⟩,⟨Z3182,(R Z6646 u123 123),Z3182,Z3182⟩⟩,⟨⟨Z1112,Z4501,(R (R Z7640 u21 21) u85 85),Z1112⟩,⟨Z1879,Z5160,Z1879,Z1879⟩,⟨(R u112 Z2484 112),Z5788,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3394,Z7001,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z314,Z3661,(R Z7325 u75 75),Z314⟩,⟨(R u74 Z1339 74),Z4807,(R Z7817 u123 123),(R u74 Z1339 74)⟩,⟨(R u112 Z2070 112),Z5330,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2827,(R (R (R Z6246 u21 21) u75 75) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R Z643 u9 9),Z3855,(R (R (R Z7432 u21 21) u85 85) u123 123),(R Z643 u9 9)⟩,⟨Z1498,Z4953,Z1498,Z1498⟩,⟨(R u48 Z2254 48),Z5440,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3056,(R (R Z6471 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨(R Z908 u50 50),Z4211,(R (R Z7567 u21 21) u85 85),(R Z908 u50 50)⟩,⟨(R u96 Z1648 96),Z5056,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2385 112),Z5653,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3236,(R Z6694 u123 123),Z3236,Z3236⟩⟩,⟨⟨Z1167,Z4587,(R (R (R Z7665 u21 21) u85 85) u123 123),Z1167⟩,⟨(R (R Z1920 u69 69) u97 97),Z5201,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2626 u123 123),Z5837,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3447,Z7086,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3500,(R (R (R Z7113 u21 21) u85 85) u118 118),(R u4 Z152 4)⟩,⟨(R u32 Z1210 32),Z4693,(R (R (R Z7685 u21 21) u85 85) u123 123),(R u32 Z1210 32)⟩,⟨Z1988,Z5231,Z1988,Z1988⟩,⟨(R Z2677 u114 114),Z6030,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R u4 Z360 4),Z3715,(R (R Z7348 u75 75) u118 118),(R u4 Z360 4)⟩,⟨Z1377,Z4901,Z1377,Z1377⟩,⟨Z2139,Z5359,Z2139,Z2139⟩,⟨(R Z2887 u118 118),Z6340,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u74 Z704 74),Z3877,(R Z7484 u123 123),(R u74 Z704 74)⟩,⟨(R u32 Z1532 32),Z4981,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,Z5501,Z2310,Z2310⟩,⟨Z3120,Z6512,Z3120,Z3120⟩⟩,⟨⟨(R u67 Z982 67),Z4303,Z7606,(R u67 Z982 67)⟩,⟨Z1770,Z5077,Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z5707,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3320,(R (R Z6947 u21 21) u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3559,(R Z7153 u118 118),(R u1 Z207 1)⟩,⟨(R u96 Z1247 96),Z4736,Z7729,(R u96 Z1247 96)⟩,⟨Z2016,Z5264,Z2016,Z2016⟩,⟨Z2743,Z6092,Z2743,Z2743⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3769,(R (R Z7393 u75 75) u123 123),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1419 32),Z4925,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5379,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z2965,Z6414,Z2965,Z2965⟩⟩,⟨⟨Z748,Z3995,(R (R (R Z7507 u21 21) u85 85) u118 118),Z748⟩,⟨(R u32 Z1574 32),Z5006,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,Z5542,Z2335,Z2335⟩,⟨Z3152,Z6600,Z3152,Z3152⟩⟩,⟨⟨Z1024,Z4397,(R Z7626 u118 118),Z1024⟩,⟨(R u4 Z1827 4),Z5137,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u112 Z2472 112),Z5747,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3352,(R (R Z6971 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z293,Z3616,(R Z7307 u75 75),Z293⟩,⟨Z1309,Z4773,(R Z7803 u118 118),Z1309⟩,⟨(R u48 Z2039 48),Z5302,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2797,(R Z6150 u118 118),Z2797,Z2797⟩⟩,⟨⟨Z618,Z3827,Z7419,Z618⟩,⟨(R u96 Z1457 96),Z4941,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2236 u123 123),Z5417,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z2998 u114 114),(R (R Z6457 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4047,Z7545,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),Z5032,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z5576,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3205 u118 118),Z6660,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1121,Z4509,(R (R Z7653 u21 21) u85 85),Z1121⟩,⟨Z1887,Z5183,Z1887,Z1887⟩,⟨(R u49 Z2501 49),Z5813,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3422,(R Z7055 u75 75),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3668,(R Z7329 u75 75),(R Z322 u3 3)⟩,⟨(R u74 Z1347 74),Z4811,Z7822,(R u74 Z1347 74)⟩,⟨(R u112 Z2076 112),Z5337,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2833,(R Z6262 u75 75),Z2833,Z2833⟩⟩,⟨⟨Z654,Z3859,Z7440,Z654⟩,⟨Z1505,Z4960,Z1505,Z1505⟩,⟨(R u48 Z2261 48),Z5453,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3075,(R (R Z6478 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4231,(R (R Z7572 u21 21) u85 85),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z5060,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),Z5668,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3258 u123 123),Z6706,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z1173,Z4623,(R (R Z7669 u21 21) u85 85),Z1173⟩,⟨Z1927,Z5205,Z1927,Z1927⟩,⟨Z2647,Z5856,Z2647,Z2647⟩,⟨Z3455,Z7092,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3463,Z7100,(R u1 Z7 1)⟩,⟨Z1194,Z4639,(R (R Z7674 u21 21) u85 85),Z1194⟩,⟨(R u98 Z1951 98),Z5211,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z5862,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u67 Z333 67),Z3677,(R (R (R Z7335 u21 21) u75 75) u85 85),(R u67 Z333 67)⟩,⟨Z1360,Z4846,Z7827,Z1360⟩,⟨(R (R Z2107 u9 9) u57 57),Z5344,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2838,(R Z6284 u75 75),Z2838,Z2838⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3866,(R Z7459 u123 123),(R (R Z670 u69 69) u73 73)⟩,⟨Z1515,Z4969,Z1515,Z1515⟩,⟨(R u112 Z2279 112),Z5463,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3100 u123 123),(R (R Z6484 u21 21) u85 85),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R Z958 u51 51),Z4245,(R (R Z7577 u21 21) u85 85),(R Z958 u51 51)⟩,⟨(R u96 Z1657 96),Z5065,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),Z5683,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6888,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3512,Z7122,(R u4 Z159 4)⟩,⟨(R u32 Z1219 32),Z4713,(R Z7700 u118 118),(R u32 Z1219 32)⟩,⟨Z1996,Z5252,Z1996,Z1996⟩,⟨(R u49 Z2686 49),Z6044,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z400 u68 68),Z3739,(R Z7370 u75 75),(R Z400 u68 68)⟩,⟨Z1388,Z4907,Z1388,Z1388⟩,⟨(R (R Z2162 u10 10) u34 34),Z5365,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R u113 Z2924 113),(R (R Z6355 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z721,Z3882,Z7494,Z721⟩,⟨(R u96 Z1547 96),Z4993,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2316,Z5508,Z2316,Z2316⟩,⟨Z3132,Z6532,Z3132,Z3132⟩⟩,⟨⟨Z993,Z4329,(R Z7613 u118 118),Z993⟩,⟨(R (R Z1791 u3 3) u51 51),Z5085,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2436 112),Z5720,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3325,Z6956,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z258,Z3566,(R Z7166 u118 118),Z258⟩,⟨(R (R Z1278 u9 9) u57 57),Z4747,(R Z7771 u118 118),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2022,Z5269,Z2022,Z2022⟩,⟨(R Z2755 u50 50),Z6118,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z522,Z3794,Z7402,Z522⟩,⟨(R u32 Z1430 32),Z4930,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2198,Z5391,Z2198,Z2198⟩,⟨Z2978,(R Z6432 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z770,Z4019,Z7514,Z770⟩,⟨(R u32 Z1579 32),Z5015,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,Z5547,Z2340,Z2340⟩,⟨Z3157,Z6620,Z3157,Z3157⟩⟩,⟨⟨(R Z1038 u68 68),Z4417,(R Z7632 u123 123),(R Z1038 u68 68)⟩,⟨(R u98 Z1847 98),Z5143,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u112 Z2477 112),Z5765,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3372,(R (R (R Z6977 u21 21) u85 85) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3642,(R Z7313 u75 75),(R Z299 u66 66)⟩,⟨(R Z1328 u10 10),Z4793,(R Z7808 u118 118),(R Z1328 u10 10)⟩,⟨(R u48 Z2048 48),Z5309,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2813 u51 51),(R Z6162 u123 123),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z628,Z3832,(R (R Z7425 u21 21) u85 85),Z628⟩,⟨Z1478,Z4946,Z1478,Z1478⟩,⟨(R (R Z2241 u75 75) u123 123),Z5433,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6464 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4107,(R Z7557 u118 118),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1635 32),Z5042,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2362 48),Z5597,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3211,(R Z6674 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4557,(R (R (R Z7658 u21 21) u85 85) u123 123),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1896,Z5193,Z1896,Z1896⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5825,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3430,(R Z7064 u75 75),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,(R Z7105 u123 123),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1198 u85 85),Z4661,(R (R (R Z7678 u21 21) u85 85) u118 118),(R Z1198 u85 85)⟩,⟨Z1959,Z5217,Z1959,Z1959⟩,⟨Z2664,Z5867,Z2664,Z2664⟩⟩,⟨⟨(R u67 Z344 67),Z3699,(R (R (R Z7339 u21 21) u75 75) u85 85),(R u67 Z344 67)⟩,⟨Z1370,Z4865,Z7831,Z1370⟩,⟨Z2115,Z5349,Z2115,Z2115⟩,⟨Z2852,Z6294,Z2852,Z2852⟩⟩,⟨⟨(R Z692 u10 10),Z3870,Z7470,(R Z692 u10 10)⟩,⟨Z1519,Z4973,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z5470,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3105,(R (R Z6490 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z967,Z4257,Z7584,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5069,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2408 48),Z5694,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3531,Z7137,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u96 Z1235 96),Z4721,Z7706,(R u96 Z1235 96)⟩,⟨Z2002,Z5257,Z2002,Z2002⟩,⟨(R u49 Z2698 49),(R (R Z6054 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z405 u68 68),Z3760,(R Z7380 u75 75),(R Z405 u68 68)⟩,⟨(R (R Z1409 u75 75) u123 123),Z4913,(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,⟨(R u98 Z2170 98),Z5369,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u113 Z2937 113),(R Z6396 u123 123),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z737,Z3886,(R Z7499 u123 123),Z737⟩,⟨(R u96 Z1557 96),Z4997,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z5526,Z2327,Z2327⟩,⟨Z3139,Z6580,Z3139,Z3139⟩⟩,⟨⟨(R u4 Z1008 4),Z4363,(R Z7618 u118 118),(R u4 Z1008 4)⟩,⟨Z1799,Z5097,Z1799,Z1799⟩,⟨(R u48 Z2458 48),Z5738,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3331,Z6960,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z267,Z3589,(R Z7294 u75 75),Z267⟩,⟨Z1284,Z4757,Z7781,Z1284⟩,⟨Z2027,Z5274,Z2027,Z2027⟩,⟨(R Z2759 u50 50),(R (R Z6124 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3813,Z7408,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z4934,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2205,Z5403,Z2205,Z2205⟩,⟨Z2985,(R Z6444 u123 123),Z2985,Z2985⟩⟩,⟨⟨Z774,Z4031,(R Z7520 u123 123),Z774⟩,⟨(R u96 Z1599 96),Z5019,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z5562,Z2344,Z2344⟩,⟨Z3176,(R Z6636 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z1095,Z4457,(R (R Z7637 u21 21) u85 85),Z1095⟩,⟨(R Z1869 u68 68),Z5147,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2481 112),Z5784,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3384,(R (R Z6981 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z308,Z3649,(R (R Z7318 u75 75) u123 123),Z308⟩,⟨Z1335,Z4802,(R Z7813 u123 123),Z1335⟩,⟨(R u112 Z2064 112),Z5319,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2821,(R Z6242 u75 75),Z2821,Z2821⟩⟩,⟨⟨Z638,Z3852,(R (R (R Z7429 u21 21) u85 85) u118 118),Z638⟩,⟨(R Z1488 u21 21),Z4950,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2248 48),Z5437,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3052,(R (R Z6468 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R Z905 u50 50),Z4147,Z7563,(R Z905 u50 50)⟩,⟨(R u96 Z1645 96),Z5049,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2376 112),Z5624,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3232,(R Z6686 u118 118),Z3232,Z3232⟩⟩,⟨⟨Z1148,Z4577,(R (R (R Z7662 u21 21) u85 85) u118 118),Z1148⟩,⟨Z1911,Z5197,Z1911,Z1911⟩,⟨(R u113 Z2613 113),Z5833,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3443,(R (R Z7070 u21 21) u85 85),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3495,(R (R Z7110 u21 21) u85 85),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1203 32),Z4685,(R (R Z7682 u21 21) u85 85),(R u32 Z1203 32)⟩,⟨Z1977,Z5227,Z1977,Z1977⟩,⟨Z2674,Z5872,Z2674,Z2674⟩⟩,⟨⟨Z353,Z3706,(R Z7345 u75 75),Z353⟩,⟨Z1374,Z4877,(R Z7845 u118 118),Z1374⟩,⟨(R (R Z2134 u73 73) u97 97),Z5356,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2872,Z6314,Z2872,Z2872⟩⟩,⟨⟨(R Z697 u10 10),Z3874,(R Z7479 u118 118),(R Z697 u10 10)⟩,⟨(R u32 Z1523 32),Z4977,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,Z5484,Z2302,Z2302⟩,⟨Z3114,Z6500,Z3114,Z3114⟩⟩,⟨⟨(R u67 Z972 67),Z4297,Z7597,(R u67 Z972 67)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5074,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2428 112),Z5704,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3317,(R (R Z6934 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3542,(R Z7147 u118 118),(R u1 Z199 1)⟩,⟨(R u96 Z1242 96),Z4731,Z7717,(R u96 Z1242 96)⟩,⟨Z2009,Z5261,Z2009,Z2009⟩,⟨Z2736,Z6074,Z2736,Z2736⟩⟩,⟨⟨(R u74 Z504 74),Z3764,(R Z7387 u75 75),(R u74 Z504 74)⟩,⟨Z1413,Z4922,Z1413,Z1413⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5375,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z2958,(R (R Z6403 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z741,Z3985,(R (R Z7504 u21 21) u85 85),Z741⟩,⟨(R u96 Z1561 96),Z5001,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,Z5537,Z2332,Z2332⟩,⟨Z3147,Z6592,Z3147,Z3147⟩⟩,⟨⟨Z1017,Z4387,(R Z7623 u118 118),Z1017⟩,⟨(R Z1812 u97 97),Z5122,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2466 48),Z5744,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3339,Z6967,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z287,Z3613,(R Z7303 u75 75),Z287⟩,⟨(R (R Z1305 u73 73) u81 81),Z4768,Z7800,(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z5287,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2790,Z6142,Z2790,Z2790⟩⟩,⟨⟨(R Z588 u10 10),Z3824,Z7412,(R Z588 u10 10)⟩,⟨(R u96 Z1451 96),Z4938,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2214,Z5413,Z2214,Z2214⟩,⟨(R Z2994 u114 114),(R (R Z6450 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4039,Z7538,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),Z5029,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z5573,Z2348,Z2348⟩,⟨Z3184,(R Z6648 u123 123),Z3184,Z3184⟩⟩,⟨⟨Z1114,Z4503,(R (R (R Z7641 u21 21) u85 85) u123 123),Z1114⟩,⟨Z1881,Z5164,Z1881,Z1881⟩,⟨(R u112 Z2485 112),Z5792,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3395,Z7016,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z316,Z3663,(R Z7326 u75 75),Z316⟩,⟨(R u74 Z1341 74),Z4808,Z7819,(R u74 Z1341 74)⟩,⟨(R u112 Z2071 112),Z5332,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2828,(R (R (R Z6248 u21 21) u75 75) u85 85),Z2828,Z2828⟩⟩,⟨⟨(R Z644 u9 9),Z3856,(R (R Z7433 u21 21) u85 85),(R Z644 u9 9)⟩,⟨Z1499,Z4956,Z1499,Z1499⟩,⟨(R u48 Z2255 48),Z5441,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3066,(R (R Z6472 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨Z920,Z4221,(R (R Z7569 u21 21) u85 85),Z920⟩,⟨(R u96 Z1649 96),Z5057,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2386 112),Z5658,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3251,(R Z6696 u123 123),Z3251,Z3251⟩⟩,⟨⟨(R Z1169 u21 21),Z4607,(R (R Z7666 u21 21) u85 85),(R Z1169 u21 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5202,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2628,Z5849,Z2628,Z2628⟩,⟨Z3451,Z7088,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3501,(R (R Z7114 u21 21) u85 85),(R u4 Z153 4)⟩,⟨(R u32 Z1212 32),Z4695,(R (R Z7686 u21 21) u85 85),(R u32 Z1212 32)⟩,⟨Z1989,Z5236,Z1989,Z1989⟩,⟨(R Z2678 u114 114),Z6032,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R u4 Z366 4),Z3716,(R Z7349 u75 75),(R u4 Z366 4)⟩,⟨Z1379,Z4903,Z1379,Z1379⟩,⟨Z2142,Z5360,Z2142,Z2142⟩,⟨(R Z2888 u118 118),(R Z6344 u123 123),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z705,Z3878,Z7485,Z705⟩,⟨(R u32 Z1533 32),Z4983,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z5502,Z2312,Z2312⟩,⟨Z3121,(R Z6516 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z984 u81 81),Z4307,Z7608,(R Z984 u81 81)⟩,⟨(R Z1786 u51 51),Z5078,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2432 112),Z5711,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3321,Z6948,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3560,Z7154,(R u1 Z212 1)⟩,⟨Z1250,Z4737,Z7731,Z1250⟩,⟨Z2017,Z5265,Z2017,Z2017⟩,⟨Z2748,(R Z6094 u123 123),Z2748,Z2748⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3771,(R Z7394 u75 75),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1420 32),Z4926,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5380,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6417,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z749,Z3999,(R (R Z7508 u21 21) u85 85),Z749⟩,⟨(R u32 Z1575 32),Z5007,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,Z5543,Z2336,Z2336⟩,⟨Z3153,Z6602,Z3153,Z3153⟩⟩,⟨⟨Z1028,Z4399,(R Z7628 u123 123),Z1028⟩,⟨(R u4 Z1828 4),Z5138,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u112 Z2473 112),Z5748,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3353,(R (R Z6973 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3617,(R (R (R Z7308 u21 21) u75 75) u85 85),(R (R Z294 u66 66) u69 69)⟩,⟨Z1311,Z4775,Z7804,Z1311⟩,⟨(R u48 Z2041 48),Z5303,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2807,Z6154,Z2807,Z2807⟩⟩,⟨⟨Z620,Z3828,Z7420,Z620⟩,⟨(R u96 Z1458 96),Z4942,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2237 u75 75),Z5418,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3005,(R (R Z6458 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4053,Z7548,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),Z5033,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),Z5581,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3206 u118 118),(R Z6666 u123 123),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1133,Z4511,(R (R Z7654 u21 21) u85 85),Z1133⟩,⟨Z1891,Z5184,Z1891,Z1891⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z5815,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3424,(R (R (R Z7056 u21 21) u75 75) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3670,(R (R Z7330 u75 75) u123 123),(R Z323 u3 3)⟩,⟨(R u74 Z1349 74),Z4818,(R Z7823 u118 118),(R u74 Z1349 74)⟩,⟨Z2083,Z5338,Z2083,Z2083⟩,⟨Z2834,(R Z6264 u75 75),Z2834,Z2834⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3860,(R Z7442 u123 123),(R (R Z665 u69 69) u73 73)⟩,⟨Z1508,Z4961,Z1508,Z1508⟩,⟨(R u112 Z2269 112),Z5454,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3077,(R (R Z6479 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4237,(R (R (R Z7573 u21 21) u85 85) u118 118),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5061,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2390 112),Z5669,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3260 u123 123),Z6708,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z1180,Z4627,(R (R Z7670 u21 21) u85 85),Z1180⟩,⟨Z1932,Z5206,Z1932,Z1932⟩,⟨Z2648,Z5857,Z2648,Z2648⟩,⟨Z3456,(R Z7093 u123 123),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3464,Z7101,(R u1 Z13 1)⟩,⟨(R Z1195 u85 85),Z4643,(R (R Z7675 u21 21) u85 85),(R Z1195 u85 85)⟩,⟨Z1954,Z5212,Z1954,Z1954⟩,⟨Z2659,Z5863,Z2659,Z2659⟩⟩,⟨⟨Z334,Z3680,(R (R (R Z7336 u21 21) u75 75) u85 85),Z334⟩,⟨Z1362,Z4848,(R Z7828 u123 123),Z1362⟩,⟨(R (R Z2108 u9 9) u57 57),Z5345,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2839,(R (R Z6286 u75 75) u123 123),Z2839,Z2839⟩⟩,⟨⟨Z671,Z3867,Z7461,Z671⟩,⟨(R Z1516 u85 85),Z4970,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2280 112),Z5467,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3101 u123 123),(R (R (R Z6485 u21 21) u85 85) u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4247,Z7580,(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1658 96),Z5066,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),Z5684,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6889 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3527,(R Z7123 u118 118),(R u4 Z160 4)⟩,⟨(R u32 Z1221 32),Z4715,Z7702,(R u32 Z1221 32)⟩,⟨Z1997,Z5253,Z1997,Z1997⟩,⟨(R u49 Z2687 49),Z6046,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z401 u68 68),Z3756,(R Z7371 u75 75),(R Z401 u68 68)⟩,⟨Z1397,Z4910,Z1397,Z1397⟩,⟨(R u98 Z2164 98),Z5366,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u113 Z2927 113),(R (R Z6356 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z3883,Z7495,Z724⟩,⟨(R u96 Z1548 96),Z4994,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z5511,Z2318,Z2318⟩,⟨Z3133,Z6570,Z3133,Z3133⟩⟩,⟨⟨Z996,Z4335,Z7614,Z996⟩,⟨Z1796,Z5087,Z1796,Z1796⟩,⟨(R u112 Z2437 112),Z5721,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3326,(R Z6957 u123 123),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z261,Z3569,Z7169,Z261⟩,⟨(R (R Z1279 u9 9) u57 57),Z4749,Z7773,(R (R Z1279 u9 9) u57 57)⟩,⟨Z2024,Z5270,Z2024,Z2024⟩,⟨(R Z2756 u50 50),(R (R Z6121 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z531,Z3799,Z7403,Z531⟩,⟨(R u32 Z1431 32),Z4931,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2202,Z5393,Z2202,Z2202⟩,⟨Z2979,Z6434,Z2979,Z2979⟩⟩,⟨⟨(R Z771 u75 75),Z4023,Z7516,(R Z771 u75 75)⟩,⟨(R u32 Z1580 32),Z5016,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z5548,Z2341,Z2341⟩,⟨Z3158,(R Z6622 u123 123),Z3158,Z3158⟩⟩,⟨⟨(R Z1039 u68 68),Z4419,(R (R Z7634 u21 21) u85 85),(R Z1039 u68 68)⟩,⟨Z1852,Z5144,Z1852,Z1852⟩,⟨(R u112 Z2478 112),Z5771,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3373,(R (R Z6978 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z300,Z3644,(R Z7314 u75 75),Z300⟩,⟨(R Z1330 u10 10),Z4795,(R (R Z7810 u118 118) u123 123),(R Z1330 u10 10)⟩,⟨(R u48 Z2050 48),Z5312,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2815,(R Z6164 u123 123),Z2815,Z2815⟩⟩,⟨⟨Z632,Z3842,(R (R Z7426 u21 21) u85 85),Z632⟩,⟨Z1479,Z4947,Z1479,Z1479⟩,⟨Z2242,Z5434,Z2242,Z2242⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6465 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4109,(R (R Z7559 u118 118) u123 123),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1642 32),Z5043,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2363 48),Z5603,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3222,(R Z6676 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4571,(R (R Z7659 u21 21) u85 85),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1897,Z5194,Z1897,Z1897⟩,⟨(R u113 Z2602 113),Z5827,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,(R (R Z7066 u75 75) u123 123),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3489,Z7106,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1199,Z4671,(R (R (R Z7679 u21 21) u85 85) u118 118),Z1199⟩,⟨(R u98 Z1963 98),Z5223,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2671,Z5869,Z2671,Z2671⟩⟩,⟨⟨(R u67 Z345 67),Z3701,(R (R (R Z7340 u21 21) u75 75) u85 85),(R u67 Z345 67)⟩,⟨Z1371,Z4868,(R Z7832 u123 123),Z1371⟩,⟨(R Z2130 u97 97),Z5351,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2864,Z6296,Z2864,Z2864⟩⟩,⟨⟨(R Z693 u10 10),Z3871,Z7471,(R Z693 u10 10)⟩,⟨(R u32 Z1520 32),Z4974,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z5473,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3107,(R (R Z6491 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨(R u67 Z968 67),Z4259,Z7585,(R u67 Z968 67)⟩,⟨(R u98 Z1749 98),Z5070,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2409 48),Z5695,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6930 u75 75) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3533,Z7144,(R u4 (R Z165 u3 3) 4)⟩,⟨(R u96 Z1236 96),Z4723,Z7708,(R u96 Z1236 96)⟩,⟨Z2004,Z5258,Z2004,Z2004⟩,⟨(R u113 Z2718 113),(R (R Z6055 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3761,(R (R Z7381 u75 75) u123 123),(R u74 Z497 74)⟩,⟨(R (R Z1410 u75 75) u123 123),Z4915,(R (R Z1410 u75 75) u123 123),(R (R Z1410 u75 75) u123 123)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z5370,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨(R u113 Z2939 113),Z6397,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z738,Z3973,Z7500,Z738⟩,⟨(R u96 Z1558 96),Z4998,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z5529,Z2328,Z2328⟩,⟨Z3140,(R Z6582 u118 118),Z3140,Z3140⟩⟩,⟨⟨(R u4 Z1009 4),Z4373,Z7619,(R u4 Z1009 4)⟩,⟨(R u67 Z1800 67),Z5104,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2459 48),Z5741,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3333,Z6964,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z268,Z3591,(R (R (R Z7295 u21 21) u75 75) u85 85),Z268⟩,⟨Z1287,Z4760,Z7797,Z1287⟩,⟨Z2028,Z5275,Z2028,Z2028⟩,⟨(R Z2760 u50 50),Z6126,(R Z2760 u50 50),(R Z2760 u50 50)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3820,(R Z7409 u123 123),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z4935,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,Z5404,Z2208,Z2208⟩,⟨Z2988,Z6446,Z2988,Z2988⟩⟩,⟨⟨(R Z775 u75 75),Z4033,Z7521,(R Z775 u75 75)⟩,⟨(R u96 Z1600 96),Z5020,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,Z5563,Z2345,Z2345⟩,⟨Z3180,Z6640,Z3180,Z3180⟩⟩,⟨⟨Z1107,Z4483,(R (R (R Z7638 u21 21) u85 85) u118 118),Z1107⟩,⟨Z1871,Z5152,Z1871,Z1871⟩,⟨(R u112 Z2482 112),Z5785,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3385,(R Z6990 u123 123),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z309,Z3651,(R Z7319 u75 75),Z309⟩,⟨(R u74 Z1336 74),Z4803,(R Z7815 u123 123),(R u74 Z1336 74)⟩,⟨(R u112 Z2065 112),Z5327,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2822,(R Z6244 u75 75),Z2822,Z2822⟩⟩,⟨⟨(R Z639 u9 9),Z3853,(R (R Z7430 u21 21) u85 85),(R Z639 u9 9)⟩,⟨Z1489,Z4951,Z1489,Z1489⟩,⟨(R u48 Z2249 48),Z5438,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3054,(R (R Z6469 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R Z906 u50 50),Z4197,Z7565,(R Z906 u50 50)⟩,⟨(R u96 Z1646 96),Z5053,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2377 112),Z5628,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3234,(R Z6688 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z1154,Z4579,(R (R Z7663 u21 21) u85 85),Z1154⟩,⟨(R Z1918 u97 97),Z5198,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2614 113),Z5834,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3445,Z7082,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3496,(R (R Z7111 u21 21) u85 85),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1206 32),Z4689,(R (R (R Z7683 u21 21) u85 85) u123 123),(R u32 Z1206 32)⟩,⟨Z1978,Z5229,Z1978,Z1978⟩,⟨(R Z2675 u114 114),(R (R Z5906 u21 21) u85 85),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R u4 Z354 4),Z3708,(R Z7346 u75 75),(R u4 Z354 4)⟩,⟨Z1375,Z4891,(R (R Z7848 u118 118) u123 123),Z1375⟩,⟨(R (R Z2135 u73 73) u97 97),Z5357,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2873,Z6315,Z2873,Z2873⟩⟩,⟨⟨(R u74 Z702 74),Z3875,(R Z7482 u118 118),(R u74 Z702 74)⟩,⟨(R u32 Z1530 32),Z4978,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2306,Z5499,Z2306,Z2306⟩,⟨Z3115,Z6502,Z3115,Z3115⟩⟩,⟨⟨(R u67 Z979 67),Z4299,Z7601,(R u67 Z979 67)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5075,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2429 112),Z5705,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3318,Z6935,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3553,Z7151,(R u1 Z201 1)⟩,⟨(R u96 Z1244 96),Z4733,Z7722,(R u96 Z1244 96)⟩,⟨Z2014,Z5262,Z2014,Z2014⟩,⟨Z2737,(R Z6084 u118 118),Z2737,Z2737⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3765,(R (R Z7391 u75 75) u118 118),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1414 32),Z4923,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2178 74),Z5376,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2959,(R (R Z6404 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z742,Z3987,(R (R Z7505 u21 21) u85 85),Z742⟩,⟨Z1572,Z5002,Z1572,Z1572⟩,⟨Z2333,Z5540,Z2333,Z2333⟩,⟨Z3150,(R Z6594 u123 123),Z3150,Z3150⟩⟩,⟨⟨Z1019,Z4389,(R Z7624 u118 118),Z1019⟩,⟨Z1818,Z5127,Z1818,Z1818⟩,⟨(R u48 Z2467 48),Z5745,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3341,(R Z6969 u123 123),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z288,Z3614,(R (R Z7305 u75 75) u123 123),Z288⟩,⟨(R (R Z1306 u73 73) u81 81),Z4769,(R Z7801 u123 123),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),Z5293,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2795,Z6146,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z607 74),Z3825,Z7417,(R u74 Z607 74)⟩,⟨(R u96 Z1452 96),Z4939,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2217,Z5414,Z2217,Z2217⟩,⟨(R Z2996 u114 114),(R (R Z6451 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4041,Z7539,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z5030,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z5574,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3194,(R Z6656 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z1116 u21 21),Z4505,(R (R Z7642 u21 21) u85 85),(R Z1116 u21 21)⟩,⟨Z1885,Z5167,Z1885,Z1885⟩,⟨(R u112 Z2487 112),Z5794,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3397,(R Z7017 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z320,Z3665,(R (R Z7327 u75 75) u118 118),Z320⟩,⟨Z1342,Z4809,Z7820,Z1342⟩,⟨(R u112 Z2073 112),Z5334,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2830,(R Z6252 u75 75),Z2830,Z2830⟩⟩,⟨⟨Z647,Z3857,Z7435,Z647⟩,⟨Z1502,Z4957,Z1502,Z1502⟩,⟨(R u48 Z2259 48),Z5442,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3067,(R (R (R Z6474 u21 21) u85 85) u118 118),Z3067,Z3067⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4227,(R (R Z7570 u21 21) u85 85),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z5058,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2387 112),Z5662,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3252,Z6698,Z3252,Z3252⟩⟩,⟨⟨(R Z1170 u21 21),Z4609,(R (R Z7667 u21 21) u85 85),(R Z1170 u21 21)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5203,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2645,Z5853,Z2645,Z2645⟩,⟨Z3452,(R Z7090 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3503,(R (R Z7115 u21 21) u85 85),(R u4 Z154 4)⟩,⟨(R u32 Z1215 32),Z4697,(R (R (R Z7687 u21 21) u85 85) u123 123),(R u32 Z1215 32)⟩,⟨Z1990,Z5237,Z1990,Z1990⟩,⟨(R Z2680 u114 114),(R Z6038 u75 75),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z377,Z3719,(R (R Z7351 u75 75) u123 123),Z377⟩,⟨Z1380,Z4904,Z1380,Z1380⟩,⟨(R (R Z2158 u10 10) u34 34),Z5361,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R Z2890 u118 118),Z6350,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z706,Z3879,Z7487,Z706⟩,⟨(R u32 Z1534 32),Z4985,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z5503,Z2313,Z2313⟩,⟨(R Z3126 u57 57),Z6524,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z989,Z4309,Z7609,Z989⟩,⟨(R Z1787 u3 3),Z5080,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2433 112),Z5712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3322,Z6950,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z247,Z3561,(R Z7156 u123 123),Z247⟩,⟨Z1254,Z4742,(R Z7732 u123 123),Z1254⟩,⟨Z2018,Z5266,Z2018,Z2018⟩,⟨Z2749,(R Z6096 u123 123),Z2749,Z2749⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3773,(R (R Z7397 u75 75) u123 123),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1424 32),Z4927,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,Z5381,Z2189,Z2189⟩,⟨(R (R Z2968 u50 50) u57 57),Z6418,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z764,Z4001,(R (R Z7509 u21 21) u85 85),Z764⟩,⟨(R u32 Z1576 32),Z5012,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z5544,Z2337,Z2337⟩,⟨Z3154,Z6604,Z3154,Z3154⟩⟩,⟨⟨Z1030,Z4405,Z7629,Z1030⟩,⟨(R Z1839 u34 34),Z5139,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2474 112),Z5749,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3355,(R (R Z6974 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3618,(R Z7309 u75 75),(R (R Z295 u66 66) u69 69)⟩,⟨Z1312,Z4776,Z7805,Z1312⟩,⟨(R u48 Z2044 48),Z5304,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2808 u51 51),Z6156,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z621,Z3829,(R Z7421 u123 123),Z621⟩,⟨Z1463,Z4943,Z1463,Z1463⟩,⟨(R (R Z2238 u75 75) u123 123),Z5423,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3006,(R (R Z6460 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4067,(R Z7550 u123 123),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),Z5034,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),Z5585,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3207,(R Z6668 u123 123),Z3207,Z3207⟩⟩,⟨⟨Z1138,Z4529,(R (R (R Z7655 u21 21) u85 85) u118 118),Z1138⟩,⟨Z1892,Z5185,Z1892,Z1892⟩,⟨(R u113 Z2511 113),Z5816,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3425,(R Z7057 u75 75),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3671,(R Z7331 u75 75),(R Z326 u3 3)⟩,⟨(R u74 Z1350 74),Z4820,(R Z7824 u118 118),(R u74 Z1350 74)⟩,⟨Z2084,Z5339,Z2084,Z2084⟩,⟨Z2835,(R Z6270 u75 75),Z2835,Z2835⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3861,Z7443,(R (R Z666 u69 69) u73 73)⟩,⟨Z1511,Z4966,Z1511,Z1511⟩,⟨(R u112 Z2273 112),Z5459,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3078,(R (R Z6480 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z936,Z4239,(R (R Z7574 u21 21) u85 85),Z936⟩,⟨(R u96 Z1654 96),Z5062,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,Z5671,Z2401,Z2401⟩,⟨Z3261,(R Z6710 u123 123),Z3261,Z3261⟩⟩,⟨⟨Z1181,Z4631,(R (R (R Z7671 u21 21) u85 85) u123 123),Z1181⟩,⟨Z1934,Z5207,Z1934,Z1934⟩,⟨(R (R Z2649 u50 50) u51 51),Z5858,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3458,Z7094,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37863 ok37863)
