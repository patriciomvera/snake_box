import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s24896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641530511643681980440) (lf 57349) (lf 57349)) (node (lf 11879653521) (lf 9372026952319524274228) (lf 11879653521) (lf 11879653521)) (node (lf 8929206032956583854226) (lf 666609714020384780) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9372081034555501134010) (lf 1126008771648110660) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 918828892453707914) (lf 7896026202248525037592) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094124061) (lf 9372026971011221946454) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 129751902421006) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 47832447049751) (lf 9372026939125384740892) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412161093) (lf 17248698450) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 9224281845351552991252) (lf 1810649) (lf 1810649)) (lf 3293515)) (node (node (lf 1319069) (lf 9150485872852442087464) (lf 1319069) (lf 1319069)) (node (lf 114912724033677) (lf 7748299118475156291592) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174948529) (lf 134153572876356) (lf 16174948529) (lf 16174948529)) (lf 900827138461597726))) (node (node (node (lf 1122313) (lf 8043492068447412797464) (lf 1122313) (lf 1122313)) (node (lf 16443220149) (lf 8855337977568157040698) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771141) (lf 111060070252556) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445872513900345131196) (lf 1126010970805583946) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 113811198697611) (lf 8043681219631762702360) (lf 113811198697611) (lf 113811198697611)) (node (lf 16980091037) (lf 1157559253780561928) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967331868874) (lf 1126008768024231950) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3490073)) (node (node (lf 963870386419851410) (lf 7822230222052832739358) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1646665) (lf 17248600114) (lf 1646665) (lf 1646665)) (node (lf 925737) (lf 945847191279910934) (lf 925737) (lf 925737)) (lf 3318163)) (node (node (lf 11879653543) (lf 9371783753541599313964) (lf 11879653543) (lf 11879653543)) (node (lf 14027448463) (lf 9127215112) (lf 14027448463) (lf 14027448463)) (node (lf 136905641320629) (lf 137453047332946) (lf 136905641320629) (lf 136905641320629)) (lf 1144026468625399884))) (node (node (node (lf 109961364504713) (lf 8855193843688383250456) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825655861) (lf 9372062984415078187066) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1107993269868462092) (lf 119311441649815) (lf 119311441649815)) (lf 2105473)) (node (node (lf 7674638256168252850316) (lf 9371909843336049639448) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292335) (lf 141298385403918) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 9932521492) (lf 16980353237) (lf 16980353237)) (lf 3309867)) (node (node (lf 1286173) (lf 9298059819944828796958) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 1157540566511796298) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 909835986446925846) (lf 62129722466349) (lf 62129722466349)) (lf 3342709)) (node (node (lf 11879686285) (lf 7600959373956556062766) (lf 11879686285) (lf 11879686285)) (node (lf 5436448841) (lf 108860778364936) (lf 5436448841) (lf 5436448841)) (node (lf 140204310421719) (lf 1098986072358944836) (lf 140204310421719) (lf 140204310421719)) (lf 6862900443329807499280))) (node (node (node (lf 24740957921293) (lf 8043564126041450856472) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 9372081006510169096264) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 1107966881723219982) (lf 5973401685) (lf 5973401685)) (lf 3318163)) (node (node (lf 99516339626131) (lf 6862963500321660567580) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548473) (lf 10805755926) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 945837291111596052) (lf 14967070927) (lf 14967070927)) (lf 3522871)) (node (node (lf 52228882882575) (lf 7896017203845363302440) (lf 52228882882575) (lf 52228882882575)) (node (lf 1679437) (lf 1107962483273990152) (lf 1679437) (lf 1679437)) (node (lf 17114734799) (lf 15839051884) (lf 17114734799) (lf 17114734799)) (lf 3441021)) (node (node (lf 855780697969049742) (lf 7896107282434980642868) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 50033618231379) (lf 1126008767621578760) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 108864805044274) (lf 2056315) (lf 2056315)) (lf 7527109330774125920272)))) (node (node (node (node (lf 1597579) (lf 7600761203478323494936) (lf 1597579) (lf 1597579)) (node (lf 168228903354419) (lf 7822320307239519846454) (lf 168228903354419) (lf 168228903354419)) (node (lf 46734814781461) (lf 9002677717688710758412) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 9224281871739832057924) (lf 2072701) (lf 2072701))) (node (node (lf 25839664226311) (lf 9371765728147973521432) (lf 25839664226311) (lf 25839664226311)) (node (lf 8389107765) (lf 9298276025712291807322) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844770185298) (lf 882796795959738382) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3440913)) (node (node (lf 100615582834835) (lf 6715371534432717832222) (lf 100615582834835) (lf 100615582834835)) (node (lf 1459212463857246212) (lf 2015393) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777873) (lf 10066739222) (lf 1777873) (lf 1777873)) (lf 3490125)) (node (node (lf 12081004712) (lf 9150512894450206359592) (lf 12081004712) (lf 12081004712)) (node (lf 130305886822541) (lf 9224038644374604775432) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 14094483538) (lf 16443662547) (lf 16443662547)) (lf 981891931754414110))) (node (node (node (lf 22541129293829) (lf 9371657641756916432920) (lf 22541129293829) (lf 22541129293829)) (node (lf 31339772796951) (lf 8043699252721969889338) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330671253) (lf 137448349712396) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 1126029662503256172) (lf 2089087) (lf 2089087))) (node (node (lf 927837191354318991) (lf 9371846792941266337816) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341791) (lf 10805673996) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 8707809036785230168078) (lf 6241869853) (lf 6241869853)) (lf 3473693)) (node (node (lf 48932092846101) (lf 6863008537417445982238) (lf 48932092846101) (lf 48932092846101)) (node (lf 110514274869385) (lf 141304022384690) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121098313) (lf 882787994900512790) (lf 8121098313) (lf 8121098313)) (lf 3473761)) (node (node (lf 12416524425) (lf 9371864818334892130348) (lf 12416524425) (lf 12416524425)) (node (lf 14966972619) (lf 115457848393736) (lf 14966972619) (lf 14966972619)) (node (lf 139104933028053) (lf 137455329034356) (lf 139104933028053) (lf 139104933028053)) (lf 1144031966183538774))) (node (node (node (lf 1006739467) (lf 6420241640352802766872) (lf 1006739467) (lf 1006739467)) (node (lf 8120639541) (lf 9298077857433082495048) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 135253218918412) (lf 135804116164807) (lf 135804116164807)) (lf 1056881)) (node (node (lf 14161191059) (lf 6198817663272125448220) (lf 14161191059) (lf 14161191059)) (node (lf 17114325167) (lf 17248190484) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 115458653700116) (lf 16980353181) (lf 16980353181)) (lf 3457325)) (node (node (lf 10478164998020239958028) (lf 8855419026968287068190) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 120410416455883) (lf 1098993765584617505) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441399271468) (lf 135253219000342) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3424633)) (node (node (lf 15906349229) (lf 9150485876150976970798) (lf 15906349229) (lf 15906349229)) (node (lf 7583965201) (lf 891820487486242824) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371822294) (lf 16510402726) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 6715389541134645952528))) (node (node (node (lf 81000834017446539126980612) (lf 6715425574329711493144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8254906427) (lf 9371900864724097204300) (lf 8254906427) (lf 8254906427)) (node (lf 8120901705) (lf 891795199121080334) (lf 8120901705) (lf 8120901705)) (lf 3449251)) (node (node (lf 117108525703317) (lf 9371720694350722990108) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515697) (lf 141303754178582) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 891820488291549204) (lf 17114587351) (lf 17114587351)) (lf 3408193)) (node (node (lf 86441664369572614550765582) (lf 8043600163634562908200) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 59928551661581) (lf 7231763262812585050120) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114685615) (lf 13153894450) (lf 17114685615) (lf 17114685615)) (lf 3506559)) (node (node (lf 3288719377) (lf 9371864822732938641460) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 9002956938666584981512) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827243499579) (lf 115462009143346) (lf 69827243499579) (lf 69827243499579)) (lf 8855274904083629555728)))) (node (node (node (node (lf 1409359877) (lf 6641539518842936737816) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864371) (lf 9150539923744552026166) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 675616913275142156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658419804) (lf 9003074065242245660740) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 43433863536647) (lf 8043618169236979400728) (lf 43433863536647) (lf 43433863536647)) (node (lf 12685107381) (lf 9372063014101892137072) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 135249460084750) (lf 122610245066955) (lf 122610245066955)) (lf 3293461)) (node (node (lf 118209782161559) (lf 6862963501421172195358) (lf 118209782161559) (lf 118209782161559)) (node (lf 116561655931074) (lf 13288915105) (lf 116561655931074) (lf 116561655931074)) (node (lf 1712289) (lf 115458787917846) (lf 1712289) (lf 1712289)) (lf 3277139)) (node (node (lf 1474732) (lf 9298140890235679752232) (lf 1474732) (lf 1474732)) (node (lf 8707854109071898132620) (lf 891795198718427144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1126035163149394130) (lf 16778838138) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 954870334661230632))) (node (node (node (lf 79791760533807327459983364) (lf 6715371531134182948888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802102669479) (lf 8855419042361449857082) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 945847190608822284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816759) (lf 9224317903835385970762) (lf 17114816759) (lf 17114816759))) (node (node (lf 26939175854093) (lf 7896134288639582126104) (lf 26939175854093) (lf 26939175854093)) (node (lf 8523341879) (lf 141300532871180) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1126035156303298574) (lf 8389369933) (lf 8389369933)) (lf 3408159)) (node (node (lf 84122774184073) (lf 8043618172535514284062) (lf 84122774184073) (lf 84122774184073)) (node (lf 119310502109321) (lf 1157559257807093828) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 1062931982679687190) (lf 16846266603) (lf 16846266603)) (lf 3244397)) (node (node (lf 163830319906826) (lf 7379508373079091216430) (lf 163830319906826) (lf 163830319906826)) (node (lf 122609439662223) (lf 137448081276936) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135043461982863572) (lf 111061815083058) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6862873421732043227152))) (node (node (node (lf 5033287691) (lf 6641611576436974796824) (lf 5033287691) (lf 5033287691)) (node (lf 12416639145) (lf 9150548940839411433544) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 1108019658147921932) (lf 122609976533143) (lf 122609976533143)) (lf 2105585)) (node (node (lf 15944596496389) (lf 7379409283991684235292) (lf 15944596496389) (lf 15944596496389)) (node (lf 516145) (lf 882794047583322132) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 91269397626900) (lf 8523604059) (lf 8523604059)) (lf 3195187)) (node (node (lf 121508719730837) (lf 9372026940224896368670) (lf 121508719730837) (lf 121508719730837)) (node (lf 120410282221707) (lf 141303754883180) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091565) (lf 9002956946363166375958) (lf 139104396091565) (lf 139104396091565)) (lf 3219847)) (node (node (lf 1433647) (lf 9150404814656219037748) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 9002893888271801679880) (lf 14027448465) (lf 14027448465)) (node (lf 1144050111280234678) (lf 135253487566922) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 8043555114444149587984))) (node (node (node (lf 112710479093899) (lf 7822230218754297856024) (lf 112710479093899) (lf 112710479093899)) (node (lf 137451705696443) (lf 9150539936938691559502) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 1107967981234864142) (lf 16711885015) (lf 16711885015)) (lf 3383707)) (node (node (lf 954848893111279762) (lf 7527109337371195686940) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 2105521) (lf 13154656324) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 1107993270405333012) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 999903581619609742) (lf 8043618178033072422952) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 130306155323595) (lf 8707502788712033533960) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654084772014) (lf 15838576690) (lf 139654084772014) (lf 139654084772014)) (lf 878294296514854936)) (node (node (lf 7583703057) (lf 8855392017465150701620) (lf 7583703057) (lf 7583703057)) (node (lf 133604958691475) (lf 78074720927756) (lf 133604958691475) (lf 133604958691475)) (node (lf 140204713140467) (lf 1098993765584617522) (lf 140204713140467) (lf 140204713140467)) (lf 9298077826646756917264)))) (node (node (node (node (lf 4630683653) (lf 7526983234382605828120) (lf 4630683653) (lf 4630683653)) (node (lf 11363716799950966136852) (lf 7527172404258653405242) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330785989) (lf 11141218316) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067245805) (lf 945866985710436426) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 81605370723245044522893318) (lf 7527172385566955733016) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685058205) (lf 1157502079175065608) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867210) (lf 9224254820455253835790) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277079)) (node (node (lf 819742003801809042) (lf 7822203200455068467230) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 963883583378350274) (lf 141303083221100) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990851) (lf 137449020801046) (lf 1990851) (lf 1990851)) (lf 3424597)) (node (node (lf 12215189671) (lf 7527109346167288709164) (lf 12215189671) (lf 12215189671)) (node (lf 14027448523) (lf 9002686722688942260232) (lf 14027448523) (lf 14027448523)) (node (lf 66528305913909) (lf 16510435402) (lf 66528305913909) (lf 66528305913909)) (lf 981891933633462330))) (node (node (node (lf 110511187435657) (lf 7600815246673852039192) (lf 110511187435657) (lf 110511187435657)) (node (lf 855785096552431766) (lf 9150666026733141884986) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 52232641470487) (lf 135249325867020) (lf 52232641470487) (lf 52232641470487)) (lf 17114783967)) (node (node (lf 82209907429036952849072140) (lf 9371873814539030609944) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325111) (lf 1157559254048997388) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 7453160227091591118868) (lf 14832853197) (lf 14832853197)) (lf 3457321)) (node (node (lf 7969714099905612644488) (lf 7527172388865490616350) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 972888033719779464) (lf 141303620354164) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846250187) (lf 7453367393773962166294) (lf 16846250187) (lf 16846250187)) (lf 3457393)) (node (node (lf 7315267629) (lf 9150422825756193669166) (lf 7315267629) (lf 7315267629)) (node (lf 5436465229) (lf 1062940780652232712) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982617780) (lf 137450094542898) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7526974222785304559632))) (node (node (node (lf 13624270987) (lf 7527055291976643887128) (lf 13624270987) (lf 13624270987)) (node (lf 12416622745) (lf 9150666034429723279432) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 7231790287708884205582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 10182981059645284720644) (lf 6346436651858344083484) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564857) (lf 1157554856539291668) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 1098969578476568596) (lf 8523604047) (lf 8523604047)) (lf 3326259)) (node (node (lf 990895282853224588) (lf 9150368779262130241576) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8043708269824413548682) (lf 76974940848136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063399415980) (lf 13154697284) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342715)) (node (node (lf 11879702695) (lf 9150422829054728552500) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 945864782526431240) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554745) (lf 1126015366704611410) (lf 136905775554745) (lf 136905775554745)) (lf 6862999522521609830416))) (node (node (node (lf 112711552966797) (lf 6863008534118911098904) (lf 112711552966797) (lf 112711552966797)) (node (lf 16778772667) (lf 9150566961834990714964) (lf 16778772667) (lf 16778772667)) (node (lf 14564368537) (lf 107761669537806) (lf 14564368537) (lf 14564368537)) (lf 3326217)) (node (node (lf 1237015) (lf 7822338307344378200092) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 13557309514) (lf 1630403) (lf 1630403)) (node (lf 1827033) (lf 1126008768426885140) (lf 1827033) (lf 1827033)) (lf 3293509)) (node (node (lf 270365) (lf 7600959370658021179432) (lf 270365) (lf 270365)) (node (lf 112713566560397) (lf 666607514997129224) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 13289160772) (lf 1974385) (lf 1974385)) (lf 878288799225069596)) (node (node (lf 16174686383) (lf 9150566944242804670516) (lf 16174686383) (lf 16174686383)) (node (lf 133605361344659) (lf 7748272099076415275020) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204578857147) (lf 945864786552963140) (lf 140204578857147) (lf 140204578857147)) (lf 9372080975723843518480))))) (node (node (node (node (node (lf 90117) (lf 6715317487938654404632) (lf 90117) (lf 90117)) (node (lf 16174686377) (lf 9298276004821570879540) (lf 16174686377) (lf 16174686377)) (node (lf 8929206034056095482002) (lf 7231790286609372577804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372081034554964132026) (lf 7748542345840383574084) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 918828892453732493) (lf 8043600154838469885976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107771) (lf 9150666044325327929434) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978123) (lf 134149948997646) (lf 67626206978123) (lf 67626206978123)) (lf 3244303)) (node (node (lf 10256777031044749778950) (lf 9372080982320913285148) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1459212463857270853) (lf 15839010924) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 8707809040083765051412) (lf 1810641) (lf 1810641)) (lf 3342667)) (node (node (lf 1319065) (lf 9298059825442386935848) (lf 1319065) (lf 1319065)) (node (lf 130306155323533) (lf 8707529810309797806088) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153054011597390000) (lf 16510386244) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 918841536971112478))) (node (node (node (lf 13745036271623) (lf 8855148807692109463576) (lf 13745036271623) (lf 13745036271623)) (node (lf 16443154581) (lf 9150485882748046737466) (lf 16443154581) (lf 16443154581)) (node (lf 119311307415701) (lf 115458116829196) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445872513900345000124) (lf 1098993771087822930) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 113811198828687) (lf 8855337958876459368472) (lf 113811198828687) (lf 113811198828687)) (node (lf 9298010295745849426076) (lf 725160913262510092) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1810525) (lf 7748542316153569624078) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 1253401) (lf 8855247890182446678046) (lf 1253401) (lf 1253401)) (node (lf 4899512329) (lf 141300800766002) (lf 4899512329) (lf 4899512329)) (node (lf 991305) (lf 1062940781591756822) (lf 991305) (lf 991305)) (lf 3375457)) (node (node (lf 12416524455) (lf 7527172396562072010796) (lf 12416524455) (lf 12416524455)) (node (lf 122609439695047) (lf 107761266884616) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664576213) (lf 16510713964) (lf 139104664576213) (lf 139104664576213)) (lf 963886881576763476))) (node (node (node (lf 109962438246537) (lf 9150341748868272947224) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825655849) (lf 9372080998813587701818) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 909835985775837196) (lf 135804250415255) (lf 135804250415255)) (lf 1056895)) (node (node (lf 7674638256168252850312) (lf 9372026936926361485336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292319) (lf 108861180878862) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 107762072190996) (lf 14832803997) (lf 14832803997)) (lf 3326251)) (node (node (lf 10478020867438799912972) (lf 9371864810638310735902) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1486230763086635018) (lf 1157559258209747018) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68726792233005) (lf 945864783465955350) (lf 68726792233005) (lf 68726792233005)) (lf 3252619)) (node (node (lf 15906250925) (lf 7822320302841473335342) (lf 15906250925) (lf 15906250925)) (node (lf 7583965261) (lf 945830694041829384) (lf 7583965261) (lf 7583965261)) (node (lf 140204310421687) (lf 135253084913732) (lf 140204310421687) (lf 140204310421687)) (lf 8043492064049366286352))) (node (node (node (lf 42333143965709) (lf 9150368770466037219352) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 8855392030659290234956) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 82472901722126) (lf 8120901719) (lf 8120901719)) (lf 3326211)) (node (node (lf 117108525670547) (lf 7527046286976412385308) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548465) (lf 141298385469462) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 1062930883168059412) (lf 17114587355) (lf 17114587355)) (lf 3359035)) (node (node (lf 52231030431759) (lf 7379517376979811090472) (lf 52231030431759) (lf 52231030431759)) (node (lf 59928551710789) (lf 5460875831733246869512) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114734767) (lf 16375922804) (lf 17114734767) (lf 17114734767)) (lf 3506557)) (node (node (lf 1450033) (lf 8043681235024925491252) (lf 1450033) (lf 1450033)) (node (lf 1522266157846528083) (lf 7748542312855034740744) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979483) (lf 909834881834975282) (lf 69827377979483) (lf 69827377979483)) (lf 7822257235954015617040)))) (node (node (node (node (lf 1597587) (lf 6198817661073102192664) (lf 1597587) (lf 1597587)) (node (lf 168229171789875) (lf 7896107283534492270646) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158293) (lf 1107966881589002252) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084845) (lf 8707809066472044118084) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 25840603766799) (lf 7379535382582227583000) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009373) (lf 9372063002007264231514) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185290) (lf 909818393724010510) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3457297)) (node (node (lf 118207768879251) (lf 6862945487022662680606) (lf 118207768879251) (lf 118207768879251)) (node (lf 117111747322053) (lf 2105590) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 107762206408726) (lf 2105561) (lf 2105561)) (lf 3162451)) (node (node (lf 12081004712) (lf 7896161319033439420456) (lf 12081004712) (lf 12081004712)) (node (lf 130306960629901) (lf 82472499068936) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846348531) (lf 15839314028) (lf 16846348531) (lf 16846348531)) (lf 1080971123556745246))) (node (node (node (lf 40133315338245) (lf 6346436649659320827928) (lf 40133315338245) (lf 40133315338245)) (node (lf 11437260579666835947542) (lf 8043708259921224646714) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 134704470204565) (lf 91268860755980) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720445434923532350) (lf 135256306401396) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 927837191354310794) (lf 7600977376260437671960) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8523341883) (lf 9396297740) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 9002956941965119864846) (lf 6241820749) (lf 6241820749)) (lf 3490077)) (node (node (lf 84628054252200188107210772) (lf 9297978755151535980574) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 114912455614601) (lf 141300533329988) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121098281) (lf 108861717889046) (lf 8121098281) (lf 8121098281)) (lf 3514795)) (node (node (lf 828759099802173576) (lf 9298140892434703007788) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 122609439694991) (lf 129751499767816) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028021) (lf 16779231354) (lf 139104933028021) (lf 139104933028021)) (lf 1144046259834699888))) (node (node (node (lf 106507) (lf 7379472332187444281368) (lf 106507) (lf 106507)) (node (lf 8120639529) (lf 9371864833728054919240) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 1126008767890014220) (lf 118211661586583) (lf 118211661586583)) (lf 2105599)) (node (node (lf 14161207443) (lf 6346391615862070296604) (lf 14161207443) (lf 14161207443)) (node (lf 17114325151) (lf 91270270844948) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 129752305074196) (lf 1826911) (lf 1826911)) (lf 3506477)) (node (node (lf 85837127663781805736230924) (lf 9298140884738121613342) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129206509478091) (lf 135254024396882) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104127639757) (lf 1126008768561102870) (lf 139104127639757) (lf 139104127639757)) (lf 3449251)) (node (node (lf 15906218125) (lf 9372026949020989390894) (lf 15906218125) (lf 15906218125)) (node (lf 14027448525) (lf 7453367386077380771848) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371822262) (lf 137452242387066) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 6862963493724590800912))) (node (node (node (lf 95117487743115) (lf 6862999526919656341528) (lf 95117487743115) (lf 95117487743115)) (node (lf 8254873651) (lf 9372026965513663807564) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 7453160223793056235534) (lf 8120901657) (lf 8120901657)) (lf 3482023)) (node (node (lf 117110136316053) (lf 6862972507520915324956) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515681) (lf 1360033) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 7453367392674450538516) (lf 14967038111) (lf 14967038111)) (lf 3440961)) (node (node (lf 855771900802154638) (lf 9150404808059149271080) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 100344827939109294114947084) (lf 891790800671850504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772278959) (lf 1622066) (lf 15772278959) (lf 15772278959)) (lf 3539327)) (node (node (lf 3288703017) (lf 7822347327737772490804) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 1108000966181535752) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702429936701104186) (lf 945866977925742642) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 9297996761853464100880)))) (node (node (node (node (lf 4630585349) (lf 6715326495137909162008) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 9372026953419035902006) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 891795198986862604) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672658288700) (lf 1108015263859441732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 43433863667727) (lf 9150422813661565763608) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107373) (lf 9372081028500401651824) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 7453367389375915655182) (lf 138003676356811) (lf 138003676356811)) (lf 3326229)) (node (node (lf 100615985488019) (lf 7379472335485979164702) (lf 100615985488019) (lf 100615985488019)) (node (lf 116561924366530) (lf 17248600230) (lf 116561924366530) (lf 116561924366530)) (node (lf 9445732885817342951584) (lf 129752439291926) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293523)) (node (node (lf 100617059377319) (lf 9371927866530652176424) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898083468) (lf 7453160220494521352200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 115462277578826) (lf 2007157) (lf 2007157)) (lf 900827139535339566))) (node (node (node (lf 79791760605864921497911300) (lf 6862945483724127797272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015642742935) (lf 9150566947541339553850) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834291348) (lf 1062940780920668172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114816735) (lf 1126035160329830474) (lf 17114816735) (lf 17114816735))) (node (node (lf 44531361898509) (lf 8043708241229526974488) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228243487) (lf 945844441829752844) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 82473304375316) (lf 6241755165) (lf 6241755165)) (lf 3473695)) (node (node (lf 119307280507029) (lf 8855274911780210950174) (lf 119307280507029) (lf 119307280507029)) (node (lf 972891882211819716) (lf 141300801781834) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906726091) (lf 135249996955670) (lf 15906726091) (lf 15906726091)) (lf 3342701)) (node (node (lf 163831125213194) (lf 7600896323561772761134) (lf 163831125213194) (lf 163831125213194)) (node (lf 13893165199) (lf 91268592320520) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982863540) (lf 115459861659698) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7526956208386795044880))) (node (node (node (lf 614411) (lf 6715398552731947221016) (lf 614411) (lf 614411)) (node (lf 12416639129) (lf 8855419050058031251528) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 5534689832924518449166) (lf 135804116066455) (lf 135804116066455)) (lf 3162371)) (node (node (lf 29139004497941) (lf 7822131141761518780444) (lf 29139004497941) (lf 29139004497941)) (node (lf 499761) (lf 1157532866306408468) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 882796796362391572) (lf 6376087583) (lf 6376087583)) (lf 3227955)) (node (node (lf 846764701413179532) (lf 9298275992726942973982) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 129207314800843) (lf 5239505895649074839560) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057627309) (lf 9224317875248083648534) (lf 132507057627309) (lf 132507057627309)) (lf 3244411)) (node (node (lf 4228243471) (lf 9297978767246163886132) (lf 4228243471) (lf 4228243471)) (node (lf 14027432137) (lf 1107993269600026632) (lf 14027432137) (lf 14027432137)) (node (lf 66528305946681) (lf 1062964971921309778) (lf 66528305946681) (lf 66528305946681)) (lf 9150359758868735950864))) (node (node (node (lf 112711552835723) (lf 7896017195049270280216) (lf 112711552835723) (lf 112711552835723)) (node (lf 137451705696443) (lf 9298113889528636407886) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 9224047654872394416142) (lf 14564384921) (lf 14564384921)) (lf 3178761)) (node (node (lf 954862087250813074) (lf 8043618171436002656284) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2105505) (lf 13154394180) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 909835986312708116) (lf 778329) (lf 778329)) (lf 3178821)) (node (node (lf 8191210140627843072142) (lf 9297996775047603634216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912724082829) (lf 1107963582785634312) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957100495022) (lf 16375513138) (lf 131957100495022) (lf 131957100495022)) (lf 878297595049787416)) (node (node (lf 11879702701) (lf 9150539922645040398388) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 7231763265011608305676) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204713140459) (lf 135254023749682) (lf 140204713140459) (lf 140204713140459)) (lf 9371864802941729341456)))) (node (node (node (node (lf 1006706695) (lf 7600770210677578252312) (lf 1006706695) (lf 1006706695)) (node (lf 12416622741) (lf 7822320309438543102010) (lf 12416622741) (lf 12416622741)) (node (lf 134704470319301) (lf 9395650572) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067245789) (lf 1062960576022282314) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 96216999387275) (lf 7600959361861928157208) (lf 96216999387275) (lf 96216999387275)) (node (lf 16980091061) (lf 10805641224) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051474) (lf 909835985910054926) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3408153)) (node (node (lf 963857191877664914) (lf 8043564129339985739806) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 113263121064130) (lf 134151559979124) (lf 113263121064130) (lf 113263121064130)) (node (lf 16242262210) (lf 91269531844630) (lf 16242262210) (lf 16242262210)) (lf 3359067)) (node (node (lf 12215238823) (lf 8043618180232095678508) (lf 12215238823) (lf 12215238823)) (node (lf 114912858300559) (lf 1107967980832210952) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329169461) (lf 137452510462026) (lf 68727329169461) (lf 68727329169461)) (lf 963880284506996808))) (node (node (node (lf 110512261177481) (lf 7822176175558769311768) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 9298239979323086733370) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 891820487754678284) (lf 119311441748167) (lf 119311441748167)) (lf 17114783935)) (node (node (lf 82209907429036952849072136) (lf 7896161310237346398232) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325103) (lf 10805690382) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 7748308132271480815636) (lf 16980353243) (lf 16980353243)) (lf 3162411)) (node (node (lf 7969822190145161576596) (lf 7600959365160463040542) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 972891882211819656) (lf 16510402721) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1941613) (lf 7748515298953851863062) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 7315365933) (lf 9297996778346138517550) (lf 7315365933) (lf 7315365933)) (node (lf 5436465225) (lf 135251071401992) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672215) (lf 108864805847108) (lf 140204444672215) (lf 140204444672215)) (lf 7822122127965194256400))) (node (node (node (lf 111060205011083) (lf 7600842268271616311320) (lf 111060205011083) (lf 111060205011083)) (node (lf 16711622837) (lf 9298239987019668127816) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 7453151216593801478158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3252619)) (node (node (lf 86321931657363) (lf 6420223628153316507676) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564849) (lf 1098959680723755028) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 135251071500308) (lf 6375989279) (lf 6375989279)) (lf 3391797)) (node (node (lf 8117414157133615890572) (lf 6715425583125804515368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8634004080183119200394) (lf 7231754255613330292744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218401956012) (lf 1622182) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3375485)) (node (node (lf 105015105872015) (lf 9297996781644673400884) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399313) (lf 1062958372838277128) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302812229816) (lf 1099008062591500396) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7822230214356251344912))) (node (node (node (lf 774704907479523466) (lf 7379517368183718068248) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1548349) (lf 9298239993616737894484) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 13288718350) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 30238650343447) (lf 9298077833243826683932) (lf 30238650343447) (lf 30238650343447)) (node (lf 1663171) (lf 17248632906) (lf 1663171) (lf 1663171)) (node (lf 1827025) (lf 7748542319452104507412) (lf 1827025) (lf 1827025)) (lf 3342661)) (node (node (lf 270361) (lf 7822320299542938452008) (lf 270361) (lf 270361)) (node (lf 130306960629963) (lf 7231790284410349322248) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132188794928) (lf 111063828348996) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 878304192388087836)) (node (node (lf 11879686313) (lf 9298140896832749518900) (lf 11879686313) (lf 11879686313)) (node (lf 8929206034056162730178) (lf 1107963583054069772) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204578791643) (lf 1062958376864809028) (lf 140204578791643) (lf 140204578791643)) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 141837671120900) (lf 6862891440528599253016) (lf 141837671120900) (lf 141837671120900)) (node (lf 16174686353) (lf 9372080995515052818484) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 891794099475218444) (lf 1744981) (lf 1744981)) (node (lf 9298289549712696230074) (lf 9002920942854914785348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 9150404799263056248856) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 9298239996915272777818) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195859) (lf 16509943822) (lf 67626341195859) (lf 67626341195859)) (lf 3375377)) (node (node (lf 10256777044238889312262) (lf 6420223629252828135454) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1459208065542299652) (lf 16375881844) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105565) (lf 9003074038853966594068) (lf 2105565) (lf 2105565)) (lf 3391821)) (node (node (lf 1319057) (lf 9371846801737359360040) (lf 1319057) (lf 1319057)) (node (lf 130306960629957) (lf 9002677715489687502856) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 137452107808836) (lf 16577896691) (lf 16577896691)) (lf 954870333990141982))) (node (node (node (lf 40133315338247) (lf 9150296712871999160344) (lf 40133315338247) (lf 40133315338247)) (node (lf 1098981675520925844) (lf 9298059835337991585850) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771093) (lf 134149814779916) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445872513899808129212) (lf 1126015368852095058) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 783713206245908618) (lf 9150485864056349065240) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564735) (lf 1157506477490077708) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 8707773007988211138574) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 13745439023113) (lf 9150395795362336374814) (lf 13745439023113) (lf 13745439023113)) (node (lf 114912455614661) (lf 115459526115378) (lf 114912455614661) (lf 114912455614661)) (node (lf 991273) (lf 135251071516694) (lf 991273) (lf 991273)) (lf 3408225)) (node (node (lf 11342766217) (lf 8043699245025388494892) (lf 11342766217) (lf 11342766217)) (node (lf 13893198023) (lf 13288669192) (lf 13893198023) (lf 13893198023)) (node (lf 139104664576181) (lf 137454792163436) (lf 139104664576181) (lf 139104664576181)) (lf 1144030866671910996))) (node (node (node (lf 109962438312073) (lf 9297915701458217795608) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655833) (lf 8855355999663247949896) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 1062958373106712588) (lf 122609976631495) (lf 122609976631495)) (lf 1056893)) (node (node (lf 7674638256168252833928) (lf 9372062965723380514840) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325175) (lf 10805739540) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 13288767508) (lf 16980353229) (lf 16980353229)) (lf 3391789)) (node (node (lf 10478164982626875768844) (lf 8043708244528061857822) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1486237360156401674) (lf 141303754604618) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1639378441600868428) (lf 1062958373777801238) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3375481)) (node (node (lf 130304007577741) (lf 7896107279136445759534) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448785) (lf 1098953083654127624) (lf 5436448785) (lf 5436448785)) (node (lf 135805995245751) (lf 115462009831506) (lf 135805995245751) (lf 135805995245751)) (lf 9297870661063897497616))) (node (node (node (lf 42334217707533) (lf 9297942723055982067736) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254890043) (lf 9150539935839179931724) (lf 8254890043) (lf 8254890043)) (node (lf 5973385289) (lf 675618012786769934) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 117110136283283) (lf 8043555121041219354652) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548449) (lf 1157554856673509398) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 1098959680723894292) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 10551960982613844549654) (lf 7600878305864728363048) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 42336231399437) (lf 78074452492296) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174932143) (lf 2015398) (lf 16174932143) (lf 16174932143)) (lf 3359103)) (node (node (lf 3288719405) (lf 9150485879449511854132) (lf 3288719405) (lf 3288719405)) (node (lf 185823237144659) (lf 1107996568134959112) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979451) (lf 945863679390810162) (lf 69827377979451) (lf 69827377979451)) (lf 7896044212248988041232)))) (node (node (node (node (lf 13020315786) (lf 6346391613663047041048) (lf 13020315786) (lf 13020315786)) (node (lf 168229171806259) (lf 8043681236124437119030) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135043605) (lf 82472767504396) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732084797) (lf 1108000970208067652) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 43432789811215) (lf 7600896311467144855576) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107757) (lf 9372081016405773746266) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 945847190743040014) (lf 121510733439179) (lf 121510733439179)) (lf 3178773)) (node (node (lf 100615985504407) (lf 7379454321087469649950) (lf 100615985504407) (lf 100615985504407)) (node (lf 954875284611965122) (lf 16778535034) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1777825) (lf 13288783894) (lf 1777825) (lf 1777825)) (lf 3195219)) (node (node (lf 1409192) (lf 8043744278822639026216) (lf 1409192) (lf 1409192)) (node (lf 8707854109071898132676) (lf 675614714251886600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 16376184948) (lf 16577880275) (lf 16577880275)) (lf 1135014319085289502))) (node (node (node (lf 22541666230281) (lf 6420223625954293252120) (lf 22541666230281) (lf 22541666230281)) (node (lf 1396149973103861782) (lf 9298086856935755857978) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 9003002018649834406084) (lf 108862792368140) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093889002893577273406) (lf 1126034060549767284) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1187857) (lf 9371864807339775852568) (lf 1187857) (lf 1187857)) (node (lf 4228309039) (lf 17248124940) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1108000966584188942) (lf 8389369941) (lf 8389369941)) (lf 3522845)) (node (node (lf 84628054252200188107210760) (lf 7600896314765679738910) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 119310502125705) (lf 945863679390810145) (lf 119310502125705) (lf 119310502125705)) (node (lf 8120770601) (lf 909809593067388950) (lf 8120770601) (lf 8120770601)) (lf 3539297)) (node (node (lf 3959808045) (lf 9372026947921477763116) (lf 3959808045) (lf 3959808045)) (node (lf 13893197967) (lf 134149546344456) (lf 13893197967) (lf 13893197967)) (node (lf 136905641074869) (lf 107763280150578) (lf 136905641074869) (lf 136905641074869)) (lf 1144052856904466556))) (node (node (node (lf 5033271307) (lf 7527046284777389129752) (lf 5033271307) (lf 5033271307)) (node (lf 8120639513) (lf 9150539933640156676168) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 9002956940865608237068) (lf 135804116164759) (lf 135804116164759)) (lf 2105597)) (node (node (lf 115458788458643) (lf 6641539521041959993372) (lf 115458788458643) (lf 115458788458643)) (node (lf 9371806279240076607646) (lf 141298385453076) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087639) (lf 16509992980) (lf 6376087639) (lf 6376087639)) (lf 3522863)) (node (node (lf 103914386137229) (lf 9371927861033094037534) (lf 103914386137229) (lf 103914386137229)) (node (lf 113813212455051) (lf 1157562557281550418) (lf 113813212455051) (lf 113813212455051)) (node (lf 130307900154029) (lf 1107996569074483222) (lf 130307900154029) (lf 130307900154029)) (lf 3506553)) (node (node (lf 130304812884109) (lf 9372080992216517935150) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448521) (lf 7748515291257270468616) (lf 14027448521) (lf 14027448521)) (node (lf 1117028513516011702) (lf 945866983562952778) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7527046280379342618640))) (node (node (node (lf 112709673787531) (lf 7379508360984463310872) (lf 112709673787531) (lf 112709673787531)) (node (lf 11585104751533025091634) (lf 9372062994310682837068) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384981) (lf 7748308128972945932302) (lf 14564384981) (lf 14564384981)) (lf 3514795)) (node (node (lf 117110136348821) (lf 7822230220953321111580) (lf 117110136348821) (lf 117110136348821)) (node (lf 2105529) (lf 1318962) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 7748515297854340235284) (lf 17114587343) (lf 17114587343)) (lf 3506497)) (node (node (lf 999887088878010510) (lf 7379535391378320605224) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 100344827939109294114897932) (lf 7453124191697502322696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114456239) (lf 13556596786) (lf 17114456239) (lf 17114456239)) (lf 981891930814890000)) (node (node (lf 3288702993) (lf 9150512901047276126260) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 1126035155900645384) (lf 118211795902611) (lf 118211795902611)) (node (lf 1702428837122097210) (lf 135253486813234) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 9371783738148436525072)))) (node (node (node (node (lf 1409392645) (lf 6862900447727854010392) (lf 1409392645) (lf 1409392645)) (node (lf 11363464596172608782356) (lf 9298276005921082507318) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311307530437) (lf 7453160222693544607756) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672121417788) (lf 1108019661906018372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 81604190059559036492267526) (lf 9297996766251510611992) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685107357) (lf 9372081032898448162936) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 7748515294555805351950) (lf 138003407855819) (lf 138003407855819)) (lf 3211543)) (node (node (lf 118209782145171) (lf 6862972508620426952734) (lf 118209782145171) (lf 118209782145171)) (node (lf 118211393167559) (lf 141300801519690) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 134150485868566) (lf 1990891) (lf 1990891)) (lf 3342675)) (node (node (lf 100067236446375) (lf 9150666016837537234984) (lf 100067236446375) (lf 100067236446375)) (node (lf 1695823) (lf 7748308125674411048968) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 129755928952906) (lf 68727597867093) (lf 68727597867093)) (lf 954870335063883822))) (node (node (node (lf 79791760605869319544422404) (lf 7379454317788934766616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135802505322663) (lf 9298140900131284402234) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 135251071434764) (lf 1761367) (lf 1761367)) (node (lf 17114816703) (lf 9003074072938827055186) (lf 17114816703) (lf 17114816703))) (node (node (lf 26939175854089) (lf 9150512885654113337368) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341871) (lf 1157540562351046668) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 675621311321653268) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 119307280507017) (lf 9297996769550045495326) (lf 119307280507017) (lf 119307280507017)) (node (lf 7969930299079227113608) (lf 115462009790546) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2056427) (lf 1125982378402398230) (lf 2056427) (lf 2056427)) (lf 3285391)) (node (node (lf 163831125229578) (lf 8043618181331607306286) (lf 163831125229578) (lf 163831125229578)) (node (lf 14966972559) (lf 882796795557085192) (lf 14966972559) (lf 14966972559)) (node (lf 1117027414004367540) (lf 129753513033778) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 6346382602065745772560))) (node (node (node (lf 9597722763) (lf 6862972505321892069400) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 9298140907827865796680) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 81373390077966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075)) (node (node (lf 46731190542357) (lf 8043492070646436053020) (lf 46731190542357) (lf 46731190542357)) (node (lf 96718788214909369626001440) (lf 108862456889364) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 108862792433684) (lf 6376054863) (lf 6376054863)) (lf 3277107)) (node (node (lf 990879889489035404) (lf 9372080983420424912926) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 120410416439435) (lf 5460866824533992112136) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127393965) (lf 9224434968838395494422) (lf 139104127393965) (lf 139104127393965)) (lf 3277179)) (node (node (lf 1360121175547961358) (lf 7822257255745224917044) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 16174948557) (lf 9224254817156718952456) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070710125068344) (lf 1098993768940339282) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9297933711458680799248))) (node (node (node (lf 95118293082253) (lf 8043591147639215128600) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451705696443) (lf 9372026966613175435342) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 11141234702) (lf 14564368585) (lf 14564368585)) (lf 3211529)) (node (node (lf 954862087519248530) (lf 9297996768450533867548) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9445588753034933305504) (lf 17248583748) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 945864783331737620) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227973)) (node (node (lf 1318945) (lf 9371783751342576058408) (lf 1318945) (lf 1318945)) (node (lf 121509793849541) (lf 5534689829625983565832) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654084542638) (lf 2015282) (lf 139654084542638) (lf 139654084542638)) (lf 900827138058944536)) (node (node (lf 11879702697) (lf 9298113875234985246772) (lf 11879702697) (lf 11879702697)) (node (lf 120410953375891) (lf 891790800940285964) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204713140443) (lf 135255768793138) (lf 140204713140443) (lf 140204713140443)) (lf 9298086833846011674640)))) (node (node (node (node (lf 1543577607) (lf 7822131139562495524888) (lf 1543577607) (lf 1543577607)) (node (lf 16443187381) (lf 7896107285733515526202) (lf 16443187381) (lf 16443187381)) (node (lf 117112149942421) (lf 107761535320076) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105067180221) (lf 1098989373041311818) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 113811198713999) (lf 7822320290746845429784) (lf 113811198713999) (lf 113811198713999)) (node (lf 12684992669) (lf 108862456791048) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967399051466) (lf 945864782929084430) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3424537)) (node (node (lf 963870386017198226) (lf 6862999530218191224862) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 117661167575234) (lf 16510140577) (lf 117661167575234) (lf 117661167575234)) (node (lf 991345) (lf 108862792450070) (lf 991345) (lf 991345)) (lf 3391835)) (node (node (lf 1384489) (lf 8855274919476792344620) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 9224047651573859532808) (lf 14027448519) (lf 14027448519)) (node (lf 1675405039931916340) (lf 129756465823826) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 1144024269602144328))) (node (node (node (lf 110512261243017) (lf 7895963151853741735960) (lf 110512261243017) (lf 110512261243017)) (node (lf 1107989974287310998) (lf 9372026955618059157562) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415315) (lf 7453367388276404027404) (lf 135804250415315) (lf 135804250415315)) (lf 140204310257855)) (node (node (lf 82209907429036952849055752) (lf 8043744270026546003992) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325087) (lf 17248141326) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 9002686729286012026900) (lf 14832853149) (lf 14832853149)) (lf 3244331)) (node (node (lf 7969822190145161576584) (lf 7822320294045380313118) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 972891882211803272) (lf 17248993478) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 68727060930637) (lf 9002893895968383074326) (lf 68727060930637) (lf 68727060930637)) (lf 3178869)) (node (node (lf 7315234829) (lf 9371783754641110941742) (lf 7315234829) (lf 7315234829)) (node (lf 7583965263) (lf 1125991175435534344) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672183) (lf 909834888009039940) (lf 140204444672183) (lf 140204444672183)) (lf 9371648630159615164432))) (node (node (node (lf 1155085) (lf 7822203197156533583896) (lf 1155085) (lf 1155085)) (node (lf 12416524441) (lf 9372026963314640552008) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 7748299121773691174926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 99516071190675) (lf 7379454319987958022172) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564833) (lf 1157559254585868308) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 882786895388885012) (lf 8523603999) (lf 8523603999)) (lf 3424565)) (node (node (lf 1302559) (lf 7379508369780556333096) (lf 1302559) (lf 1302559)) (node (lf 8634058123378647646346) (lf 891789701160206344) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135037413930401964) (lf 13557350474) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3391869)) (node (node (lf 12819226791) (lf 7527172400960118521908) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 1098987169857306632) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315055288) (lf 1126029660355772524) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 6863008529720864587792))) (node (node (node (lf 918820095555379338) (lf 7600878297068635340824) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094124085) (lf 9372026969911710318676) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 111060204470286) (lf 14564270233) (lf 14564270233)) (lf 3293453)) (node (node (lf 47830836387863) (lf 9371864809538799108124) (lf 47830836387863) (lf 47830836387863)) (node (lf 1728707) (lf 14094180434) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 9002920916466635718676) (lf 2105567) (lf 2105567)) (lf 3162443)) (node (node (lf 270353) (lf 7896107275837910876200) (lf 270353) (lf 270353)) (node (lf 121509793849485) (lf 891794099206782984) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177937) (lf 115461874925636) (lf 16175177937) (lf 16175177937)) (lf 963877533110681628)) (node (node (lf 11879686289) (lf 9150666023434607001652) (lf 11879686289) (lf 11879686289)) (node (lf 8043744303020015894674) (lf 5534689831825006821388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204578660539) (lf 1098987173883838532) (lf 140204578660539) (lf 140204578660539)) (lf 6198808653873847435288))))) (node (node (node (node (node (lf 1204363) (lf 7379400274593406222360) (lf 1204363) (lf 1204363)) (node (lf 32439284441139) (lf 7379535399074901999670) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 7748299120674179547148) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372076526007534436538) (lf 1107996572161491012) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 17043571204103) (lf 9297978751853001097240) (lf 17043571204103) (lf 17043571204103)) (node (lf 4094074909) (lf 9372026973210245202010) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 137448483930126) (lf 67626072694859) (lf 67626072694859)) (lf 3408145)) (node (node (lf 10256777044239291965446) (lf 6641584558137745408030) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1459212463588810756) (lf 17248977012) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810593) (lf 11141300246) (lf 1810593) (lf 1810593)) (lf 3457357)) (node (node (lf 12148121769) (lf 9371864816135868874792) (lf 12148121769) (lf 12148121769)) (node (lf 121509793800333) (lf 1107966881320566792) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846332147) (lf 13557612618) (lf 16846332147) (lf 16846332147)) (lf 963877533244899358))) (node (node (node (lf 13745036271621) (lf 9297870665461944008728) (lf 13745036271621) (lf 13745036271621)) (node (lf 1499191) (lf 9371846811632964010042) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 16509927436) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872510601273245884) (lf 135255769530476) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 927828394321764490) (lf 9298059816646293913624) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228341815) (lf 1157507577001721868) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 1107996568537612302) (lf 8389369947) (lf 8389369947)) (lf 3440925)) (node (node (lf 48929945329673) (lf 9297969747952281223198) (lf 48929945329673) (lf 48929945329673)) (node (lf 119310502125765) (lf 141301337702450) (lf 119310502125765) (lf 119310502125765)) (node (lf 598057) (lf 1125991176375058454) (lf 598057) (lf 598057)) (lf 3440993)) (node (node (lf 101716168335497) (lf 9298077842039919706156) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813078204559) (lf 111059801817096) (lf 113813078204559) (lf 113813078204559)) (node (lf 134706483601589) (lf 16510779508) (lf 134706483601589) (lf 134706483601589)) (lf 1135024766928781398))) (node (node (node (lf 1138699) (lf 9371702677753190219800) (lf 1138699) (lf 1138699)) (node (lf 8120639543) (lf 9150503904843137646664) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068499) (lf 1098987170125742092) (lf 135804653068499) (lf 135804653068499)) (lf 1056889)) (node (node (lf 10134659219) (lf 9372080980121890029592) (lf 10134659219) (lf 10134659219)) (node (lf 12819226783) (lf 9933168660) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 111060607123476) (lf 14832738461) (lf 14832738461)) (lf 3440941)) (node (node (lf 10478164998020239958036) (lf 9298113863140357341214) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1486237360290619402) (lf 1157562556744679498) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639371844329504812) (lf 1098987170796830742) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3408249)) (node (node (lf 12684992653) (lf 8043681231726390607918) (lf 12684992653) (lf 12684992653)) (node (lf 5436416017) (lf 135249057431560) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 129755660992620) (lf 140204310192311) (lf 140204310192311)) (lf 6641602564839673528336))) (node (node (node (lf 42334217805837) (lf 9371729699350954491928) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341811) (lf 9298113888429124780108) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 7231799294908138962958) (lf 8120901717) (lf 8120901717)) (lf 3416479)) (node (node (lf 99516339658901) (lf 9297933718055750565916) (lf 99516339658901) (lf 99516339658901)) (node (lf 2105533) (lf 1157559254720086038) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 135249862737940) (lf 14967038159) (lf 14967038159)) (lf 3375425)) (node (node (lf 10551960982613844549646) (lf 7822239234749645635624) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 59928551710733) (lf 639585917232857096) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114685647) (lf 16778575994) (lf 17114685647) (lf 17114685647)) (lf 3383707)) (node (node (lf 3288719401) (lf 9150503893848021368884) (lf 3288719401) (lf 3288719401)) (node (lf 185823505580115) (lf 8707809033486695284744) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727731871803) (lf 135253084110898) (lf 68727731871803) (lf 68727731871803)) (lf 8043618164838932889616)))) (node (node (node (node (lf 872488965) (lf 6420178589958019465240) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 9150485880549023481910) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 747680010911006732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329366109) (lf 9224317900536851087428) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 43433863553039) (lf 7896044216647034552344) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 9298276037806919712880) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139083) (lf 945833992576712718) (lf 138003542139083) (lf 138003542139083)) (lf 3277077)) (node (node (lf 118208171548823) (lf 9150341752166807830558) (lf 118208171548823) (lf 118208171548823)) (node (lf 112163609419970) (lf 17249026170) (lf 112163609419970) (lf 112163609419970)) (node (lf 2105553) (lf 111060741341206) (lf 2105553) (lf 2105553)) (lf 3227987)) (node (node (lf 1474728) (lf 9150548923247225389096) (lf 1474728) (lf 1474728)) (node (lf 8117504253868195217548) (lf 7231799291609604079624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846315731) (lf 2015430) (lf 16846315731) (lf 16846315731)) (lf 900827139132686376))) (node (node (node (lf 40133852274697) (lf 6641584554839210524696) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107859607) (lf 9150539925943575281722) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 909818393589792780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1720445434923302974) (lf 137455463874682) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 9346855575561) (lf 7822347312344609701912) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228309023) (lf 91270270779404) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 9224317870850037137422) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 84628054252200188107194376) (lf 7896044219945569435678) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 114912455598217) (lf 1098986069003108385) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941739) (lf 945838390623223830) (lf 1941739) (lf 1941739)) (lf 3178861)) (node (node (lf 163831125229612) (lf 9372080991117006307372) (lf 163831125229612) (lf 163831125229612)) (node (lf 14966972615) (lf 16509894664) (lf 14966972615) (lf 14966972615)) (node (lf 139104664330421) (lf 13288914994) (lf 139104664330421) (lf 139104664330421)) (lf 6346364587667236257808))) (node (node (node (lf 122891) (lf 7600833261072361553944) (lf 122891) (lf 122891)) (node (lf 12416639157) (lf 9298113886230101524552) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 9224317869750525509644) (lf 135804653068487) (lf 135804653068487)) (lf 2105593)) (node (node (lf 1220629) (lf 6862900449926877265948) (lf 1220629) (lf 1220629)) (node (lf 516153) (lf 882786895388745748) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 137448886583316) (lf 6376087631) (lf 6376087631)) (lf 3162419)) (node (node (lf 121506572181645) (lf 9298239963929923944478) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314784459) (lf 1157559260491448428) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091597) (lf 8707809041183276679190) (lf 139104396091597) (lf 139104396091597)) (lf 3187075)) (node (node (lf 1062952877965025420) (lf 7379517383576880857140) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16174948559) (lf 8707745983091911983112) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371592886) (lf 1062960573874798666) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7822194185559232315408))) (node (node (node (lf 95118293049483) (lf 7600869289869380583448) (lf 95118293049483) (lf 95118293049483)) (node (lf 12752224443) (lf 9372081008709192351820) (lf 12752224443) (lf 12752224443)) (node (lf 14564384969) (lf 8707538820807587446798) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 810733705035423890) (lf 9371756723147742019612) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1450145) (lf 2105394) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 8707745989688981749780) (lf 14966972575) (lf 14966972575)) (lf 3522881)) (node (node (lf 999903581619609750) (lf 7600896320263237877800) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 114912724082885) (lf 7748272096877392019464) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654084772046) (lf 14093533234) (lf 139654084772046) (lf 139654084772046)) (lf 878288798956634136)) (node (node (lf 3288670225) (lf 9298086853637220974644) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 5534662810227242549260) (lf 133605361361107) (lf 133605361361107)) (node (lf 1702429936633724986) (lf 1062964968028782642) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 8043699229632225706000)))) (node (node (node (node (lf 4630618117) (lf 7379409281792660979736) (lf 4630618117) (lf 4630618117)) (node (lf 11363716799950966136882) (lf 9372062982216054931510) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134704738771155) (lf 7748308127873434304524) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792886373586534460) (lf 1126035159927177284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 81605370723237347941498886) (lf 9371783742546483036184) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685058221) (lf 1319041) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 1107993270002679822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227927)) (node (node (lf 118209782210711) (lf 7379481342685233922078) (lf 118209782210711) (lf 118209782210711)) (node (lf 963883583378350274) (lf 115459862306898) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1925315) (lf 16510009366) (lf 1925315) (lf 1925315)) (lf 3391829)) (node (node (lf 11678318759) (lf 9372026945722454507560) (lf 11678318759) (lf 11678318759)) (node (lf 114912858300615) (lf 8707538817509052563464) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867061) (lf 134153975529546) (lf 68727597867061) (lf 68727597867061)) (lf 981891932828155950))) (node (node (node (lf 92919001391241) (lf 7527028270378879615000) (lf 92919001391241) (lf 92919001391241)) (node (lf 135801968320663) (lf 9371927876426256826426) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587159) (lf 945832893065084940) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204578693311) (lf 1108015264798965842) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 44531361898505) (lf 9298086838244058185752) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341855) (lf 1157554856002420748) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 7231799298206673846292) (lf 14832853205) (lf 14832853205)) (lf 3522847)) (node (node (lf 6789122479188201341064) (lf 9371783745845017919518) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 936859236700815496) (lf 141303083483244) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1925323) (lf 891820488425766934) (lf 1925323) (lf 1925323)) (lf 3375473)) (node (node (lf 1417261) (lf 8855274920576303972398) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 945847190340386824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135041812513849524) (lf 16510140466) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 6862891436130552741904))) (node (node (node (lf 13624254603) (lf 7379481339386699038744) (lf 13624254603) (lf 13624254603)) (node (lf 12416622761) (lf 9371927884122838220872) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 666610813532012558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 46732801155093) (lf 9297870667660967264284) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 945837291111456788) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 945847191145693204) (lf 6376054815) (lf 6376054815)) (lf 3309875)) (node (node (lf 990895282853224596) (lf 6641611585233067819048) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8634058124478226456770) (lf 5534653800828964536328) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399416012) (lf 1359922) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3309947)) (node (node (lf 97318524477583) (lf 7896044232040197341236) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 909835985507401736) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554777) (lf 135254024437842) (lf 136905775554777) (lf 136905775554777)) (lf 9371720687753653223440))) (node (node (node (lf 112711552868493) (lf 9150395792063801491480) (lf 112711552868493) (lf 112711552868493)) (node (lf 16778756283) (lf 9298276019115222040654) (lf 16778756283) (lf 16778756283)) (node (lf 16711885013) (lf 9529868302) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 954862087519273109) (lf 9371783744745506291740) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1614019) (lf 1622177) (lf 1614019) (lf 1614019)) (node (lf 1827037) (lf 135253218983956) (lf 1827037) (lf 1827037)) (lf 3260741)) (node (node (lf 270367) (lf 7527172394363048755240) (lf 270367) (lf 270367)) (node (lf 130305886871749) (lf 81372987424776) (lf 130305886871749) (lf 130305886871749)) (node (lf 139653681889454) (lf 16778215474) (lf 139653681889454) (lf 139653681889454)) (lf 963877532842246168)) (node (node (lf 11879702673) (lf 9150548929844295155764) (lf 11879702673) (lf 11879702673)) (node (lf 133605092909203) (lf 7453124193896525578252) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204578857179) (lf 909835989533933636) (lf 140204578857179) (lf 140204578857179)) (lf 9372026932528314974224)))) (node (node (node (node (lf 1543626759) (lf 7895918115857467949080) (lf 1543626759) (lf 1543626759)) (node (lf 12685058197) (lf 8043681238323460374586) (lf 12685058197) (lf 12685058197)) (node (lf 134704470319253) (lf 13288701964) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664395965) (lf 135253487829066) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 113810124955787) (lf 7896107267041817853976) (lf 113810124955787) (lf 113810124955787)) (node (lf 16980091053) (lf 141300532838408) (lf 16980091053) (lf 16980091053)) (node (lf 1126020867820241098) (lf 135253218934798) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3473689)) (node (node (lf 963870386419859607) (lf 7379508364282998194206) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 117661570228418) (lf 17248993446) (lf 117661570228418) (lf 117661570228418)) (node (lf 925769) (lf 909818394260881430) (lf 925769) (lf 925769)) (lf 3539291)) (node (node (lf 1333096279248805896) (lf 9297996777246626889772) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 114912858267791) (lf 11141185544) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407238955171892) (lf 16510500946) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 963882483530252364))) (node (node (node (lf 92369178460297) (lf 8043537104443686584344) (lf 92369178460297) (lf 92369178460297)) (node (lf 1515577) (lf 9298276008120105762874) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 7748515293456293724172) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099733975230)) (node (node (lf 79724190736521) (lf 9150548914451132366872) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325179) (lf 91270270795790) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 11141283860) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 7969822190145161560200) (lf 9150485867354883948574) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1663051) (lf 141304023007354) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1107993270539550742) (lf 68727060930605) (lf 68727060930605)) (lf 3309941)) (node (node (lf 11068532865974057410572) (lf 7527172397661583638574) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465169) (lf 882780298319118344) (lf 5436465169) (lf 5436465169)) (node (lf 136905775308983) (lf 945863685028069444) (lf 136905775308983) (lf 136905775308983)) (lf 6346391609265000529936))) (node (node (node (lf 15944059559941) (lf 7895990173451506008088) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711622825) (lf 9298276015816687157320) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 9002677718788222386190) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 117108257235091) (lf 6715389547731715719196) (lf 117108257235091) (lf 117108257235091)) (node (lf 2105535) (lf 135250735955988) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 909808493555761172) (lf 14967070935) (lf 14967070935)) (lf 3359031)) (node (node (lf 34636696838159) (lf 7600869298665473605672) (lf 34636696838159) (lf 34636696838159)) (node (lf 8634058124478159274122) (lf 7748263089678137262088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399170220) (lf 14094221394) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3416479)) (node (node (lf 11745419407) (lf 7822320306140008218676) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 135253218885640) (lf 1728595) (lf 1728595)) (node (lf 1153058410180837560) (lf 137455463612538) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 7896026197850478526480))) (node (node (node (lf 918828891648401546) (lf 7822239225953552613400) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094124077) (lf 9298276022413756923988) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 115458251046926) (lf 16711884953) (lf 16711884953)) (lf 3162383)) (node (node (lf 47832447000599) (lf 9298113862040845713436) (lf 47832447000599) (lf 47832447000599)) (node (lf 1613893) (lf 14093918290) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 1107996568940265492) (lf 1826977) (lf 1826977)) (lf 3244363)) (node (node (lf 1319071) (lf 8043681228427855724584) (lf 1319071) (lf 1319071)) (node (lf 130305886871693) (lf 7453151213295266594824) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177905) (lf 129755526299716) (lf 16175177905) (lf 16175177905)) (lf 878304192522305566)) (node (node (lf 16174686381) (lf 9298239976024551850036) (lf 16174686381) (lf 16174686381)) (node (lf 8929188018558074372242) (lf 81373255860236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372081034555501134042) (lf 135253219377220) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 6420169582758764707864))))))
set_option maxRecDepth 524288 in
private def p24896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12721a5c2d701f205f40568f111d26064400583111ad2307403e81cb071a0c641a4834b15e60ae4511826b1b0a181c30185870c4d2bce2e78d8286330c646bc493b804203e40b5802b0026003c747847d08f2060c09b80ad010a3b6477380f51d56245a207c0f902fa02b4042893b1dce0a9416282bf1d1e11cc23e84790a1213e420780091cfa278a207ce8f08e611fc23e84790a1214040c181371e223a4c0c8800b06223074579807d03960e341a48a23081e2822788c9e31e13061c03d4ee79d1e11cc23e84790a16142427c8183026e3b6407a8ebd13c601ec0048e7d80ae270618e83b6927703e4747847d015a245c1648e7c922f24ec047808d122d24ee49d808b138139f607c8ed91cf93aae0fa8eaa9db33a3c23e8479030604dc00580dd032207ec76381c70622307273ec0f91d1e11cc23e84790a16060c09b80f51d7a278c03d8009063239f2755c183026e087c7634e7d862235e24f1cc1d123f0bdc188416b81f20214784816a8dc718b40b6cee705a905ae4f1817f01f2009c014808502d60b1c371882d011e05b441c484b830e212a489c91f1b051b8e0b582c7058609b601082db1d7505b6277816c8453201c454888b10f6190c14081430d461a9433886670dc61ba416a82470452229413685e10bd2179445088a70b5612ec31148c58b0a172a44ac8b5011e218a449cf11115121de0bf816c90eb0c9c1db416b81f202140b5484f82fa244c3ff88d102860ac41148eaa8b43177c2ee85a10ba12016424808f109d200e321864711892006135820c855709ec400829f100a3c0444488851006221c1558ed8900b20144498879112e225412482b11cf9200643a880110e621dc254814308c6282a788c6431e193c3e0c982389e1b21ec4368f0111153c2e18f833a93c703e4042802113c63c2616c816a9e0f06640f04eeb85623baa506c145141713d4352875f0e49278e0bf80f91d1e13e40b6440f93c6129420789e1042a282a4f1c9e3042a2832504ca4d13be282432382149447288c3238a1b143a287c782c4a5081d3c0e7558142899b128c25e84c310422074207c4cd081d3c0615382149dff1dbc77ec0e300193bee32382191dbe1b6a77cc181098e01e40ac440f88c20f8427a840f1def1c943af87169deb0aec40a82a505820b2440988291de7190c10a46cb895615043654ef189f20eda363c64d0c9e19444138825104612b4146859508ce14fc20981bf0e321d2c3634eef853a0642776c45f08f611d4412881d049216642568ee08e1312c42a186cb837e0db4365872b0e1125060c0814f12813bae1208ee985aa39fc773c6e71dc71d9c3b24941879a2044289845f08f611d441280f3103a092400380c90b323b8403f84a510420d2424c46958ea21a5249fc6410c9619343278829104e209415a893d8512092449cc5971dc9247e17b8e8d00e20c4a10ac27d0482081c16a8ee30429244e433808f11712346429808f10f92026428808f10dd1ffe3ff808f1011074e07c8085030604dc747845f09f21404285847908fa11fc0b6890d127a24fc468864701ce247c2cc824903a63b8425584ad1272250415082f502b20a9403c8913050a3b9610c82d51dc71b6c3af86e89dc3191c20987171dbf199c3a385d483a707ec0fa89131d320a1410c86db0cce1ba40e982d49dbb11ec2ee4edb85720aec0cd4ec59d8a01f276cc2491cf93b5e280833c9dab0f7c0664ed38a36161c2164ed187b2160a767c5310ab93b36145842906162064259814b0d5219ac36481bf0a76150c31388269d97209c2cb88249d9314c42ad4ec783063a3c28582f49d8b0f4c07b84751d653b0e0a582190d4e1d2c36e4ec18b16146a75ac475030e3ad40414ebf8d5606fc33686ca9d7b0a5c0fd82f49d77066c0d54eb9830604da0b5c17f02d53ade23a8eb587a63ace185833c9d6314c428d4eaf911a023c42a490b9216097440a4ead85860b1c0cd4eab8d560b5433686ec9d53077431a8576959b2b2c56682f49d4f139424c4983908a04f44c14ea58c6a15c2751c1a303313a8615c826e9d3f0be40064e9d84363a6e0d1818e9d2703bc74980f49d33245c09e880e9d2f1cd435f4e95836e06c2749c4791d1d3a461a18e479c8e06ca09ec18308fa04f2747c18302793a3617b800c9d17398c3874e898b160bdc7424e87851e39f221cc7430d0510de21c843709e93a1629a851a9d0718c42e8431785f20c5a740c6310a6a15ba317c64309b218ba73fc6430c5d39f632284b505aa052c73dc6e91cf31d7c3524e778e1e1d4e3a187529ceb002418f4e7385f20c7a738c6bb0e5f1d3c3974e6f8362195635d86550e5e1522736c22303211a6639a86989cd7143c17982f100ee0302729c58d1ca5393672683468cb319640024e699c8e06d2332c6650d85399e360865f800a198432f46818ea21a02732c44b0241398e3a186fe8de71bcc3a786ce9cb319443268e589cc30bec1bc83129cbf3904385468d8e9e1a3272ec20b1caa0f9a389c7210e25396e39a87109cb30ddc2ab4e5787d2083472ac7130e421b5a729c64f0c960bb416f85c90b96113411c4e518192107407a4e4f8e6a1b52726c0050dfe1d0c32c4e4b80a60d12724ce430609391e3608e458e421c02721c6fd1c831d3c3794e3f8c9e192c22485c89c7b01540064e3b8e861af271cc44b0805) (q (ReplayFast.packedGroup 6 0xb640568085001e008407780f7000e3adc03e8661028b068c0f0414382d603e40158027005202dc0be8011001e00841088143106a243446e8e8f02c2117c23c847f12f6260425786471419050e108816b01f2009c01480b5016e05f405680850022004c0078021027a202c3fe808b02be0584046882d1072050c0a245d385760bd21a5c5870a3505165628ac919862b1c0c7818d10b607cc14b8144828703e409e87fd1016050c1a5443783e6073a1a5caa9155a3074555818f031a216c10f81f3028b20fc17a84a905920aec0a2884710661a8c2f486710eca18b20a1c0f9027a050c1e682c11062040441e846f04cf0c5419d414381f204f43fe8895138220cc14081430d461a9435486710cce19ac3b286e90e4a1b2421b8007019201ec03e81f304ce0a5c1c38379100a126441f85650ada21044238649069510de07c813d0ffa22544e0883305020f3407888d100ae20ac0f9826700e610dc21588370c82193c58384b305aa210c2e984f4905720ac04181bf061612fc29d838c886f015c1e681f304ce0a5c039880505ea107441b83b715fa2a5c2598315086e20f24e0c29104dd234623a83cd1d3e01f41858334912b03bc07b8007032201f40f9830b04cd224e270851286330c64207485b85ee0f3427082ab10ea144c1a484750625213e26f851290131944768480589fa13fc17a47ff8b1608f235ec30b097e0e3a2c1c6510b050c66047808d1d310aae25b84b9062509b62c58e8484530d241db4211863205ac07c802b004e02d40be80ad0022004c0078229000e084440b808b02be215c1368f1101ca0aaa136c1f503221c04136870110da201c35e80f68e030b2415d82c111251af614381430d4a199c37481f504ce3c3c214842b10f6090474382d5114e1904324829f0c4e154445142ab9e122ffa108c2ab04220b6c1148007015a003c0108f091d7a3ad4330c19b1831103e40d808b10b50aae10882df05ba08a4003831902d6009c05a80ad010a0044009800f004206440db82ab19862ffc563807d06c20f4c1bc8387198e19842078875075e13e419d4661804e02d40be8011000607440d886c10cc21c041a1808d1dea2042207c2a502fa1ffc40488d1050e050c23d86a5112a199c124831f8dd20b52155c21105be0b7418c8013001e03dc23a82ab183a10a421585df063e0f34766434b8bd218b218fc00f05560c6407b8aab08ea084401380b50022008446881dd18310aae18c8229015a001c0108ec4842308a400380ad0022003c10882ab030e01ec4e08bfe85573c2455642118022003c0c881fb042209b65628ac906962ffa108c00f002602b41148007032207ec133800b063203e401380b5016e05f400880c901ee11d4214842b061601f45548aad1556306c61182f50bbe0a4c10883cd0a26132c27084ed09ce0aac11e85c90a2a162c1ae8c29184209ac24388908423003c0568229000e0c6407b8013032207ec133830b00fa03246118405036e002c01380b50022000c10881d103621af432d870f07ca10d418f8c1e842302b407b830b00fa2ab455482f504f605f43ff8809028639ec108426795ea3074578834a84231ffc143817d015a10ac185807d15522ab45558c1b184a0bd4108829305aa099c7574229863205ac0158027016a05f4008800f081e0a9416b82df04da205c045885705920aec1608229112509b620782df05ba02b404280110026003c1368e7d19862ffc0c3807b0106015c1c3880510ea0ebc6624805802239f4007826d0042103c18c816b0056009c05a89e3030e2b1c07c87ff100a3b6414582b9057e213c6604e7d84da103c16f82dd063202b4009800f004203c423a8eab079a39f460e82230852177c766c51309da139c75e85cf184d3af66138235183139f61e680f108ea0b7c16e8e7d066a061c04184bf075e144a755c31901e209b420782db02d6009c05a80110026003c0108ebd183a061c1118eb505be0b5c0be87ff100a3b340458eaa9d7b03c423a82df05ba02b473e8187044601ec041800907a612fc2898335085a111418f426d881e0c6407782db004209b475ac1dd0355278e0ee8cbe84db008400882db04da06ac11a8ccc9277040443e48d185be0b6c152817d0ffe202414381430d4a199c37482d50482092446888950bba08d40d5440f863205ac015802702fa0044007840f102e201c045815f02c2023442b889b03ea24ec425828b02861a8c33887650ada39fc454493b81de2b145648bff05ea1bfe0e38190881f0c6405680850022004c00780210006103c4f1839512762b145648cc317fe3af403d808300ae0d841c38cc706861bfc32d86d310ea13e427684e71d6a3c4c17a4eb59592083c1108cc10bbe082411385cf199921d61e688750a2524ee05680f11d6a2aa4556893a90a7204c045885293c702b420789e3158a2b246618bff1d7a0bdc04183d3070e3b9c2898f0b0676113c6664f13834232fa773c32719893b664028eaf035a3a64755c08d10b5278e05680f113c62ab457a8e7d830e0c2c04149e3815a061c75b808313832aa449dc21f05ea068460c440f81de2b145648bff032207ec1a5c1c705e90c660b580f9005602d405b80110026003c0108183026e3a3c27c85010a12142c23c847d08fe11cc207893b010a0d2c00489e300ae0c444e0831895e70ff41ff8a238b1e) (ReplayFast.packedGroup 6 0xb04230880309960f3425185d30b4222fc460888f117622f4233862c8b43040443f8f05110511862ef85ad0b42164c2d58267116e22e444688af0c8a1d6a158c161011603e40be831904ce217c2e9885d08c20ac4320864d0c9e2194431865b8b2a12b426cc4f51dee104a158c3cd0946218478286450c8e219443185ab0bbd085614c818102fa1dbc32d81f50c5e085427c85010a1611bc23d847505ea207c412881d0592191c78285cf10421b1c0c081590422360c02b8e8c842b1dbc31782b11036099c10a42b18c5e204c40786410c9619343278829104e209426c82b1048e39fc3b286710dce0b541468696901f07d414c818105ea0a9416482bb1052205426c885110b220942e9881d08ce20643168821097a213a316c643094a17a427a880f0c59216632185df0b5a164c2d5881d104e1d6e14185e5095a1d6a428c299030207d417a82c91052190c317881f0b42173c2e9881d1e0a208425e86c70532060448981589033136432183d31032212625584f51cfe203e77187228cb71dbc0be83190cb613e4280846f08f611d440f8825103a191c78288210f271b1c006835504211b1e14c818101c2055a32dc3cd04ce207c32d88250c8e174c40e8f051042128c3638697830e20322e9c2990302174a32dc3cd0c9e177c2d684a30b56207441088270c8a3c1210ac215100e1dbc133881f042a209432383cd0532060425188211e0a20742e9c4c30b5303b40ab44a383021a5a10ac3cd0302193c2ef85a10b5a0cf42768313098e144a081c0210026004405b80b50052009c015816b0286074c0be810302be058404682150946117c285846f08f611d42d4862f03ea060432d8881117e22ec12086470b323c0477d888f04f6174a32dc1f503020404442865b0d073ad417a44cb916218bc49d44a383ea1a0c25183cd0996099c31781810f26220445f86471e02223c14a82bb100e0bd23c9c101110a196c3c988078c9620162e78b0a8f27060417a82c90576222443c827d11061a5e25e88928cb70924323827b05420b5444386e90b2e199c36d8218894707d40c0862f10fa090434b84a3116a191c780888d052a0bd4326865b116d1a5e16482bb11723bcc446468390de099c2d4c873020218bc43444cb83ea193c2ef84a304ce17742c282c90582174210ac08b030203e40be8085063221441e6821508be13e4280850b08de11ec23a885f10c6217432382490b323c147708861095621641a48875071e01e40c84215879a022c0b0815f02fa085443186470492099c42f810110a616a4265864d10ca196e14489388997060426585128b5312f426188611e0a2172265c2490c8e1384276886110ce09f442a880503f61e4c424427d8492191c13e4215879a022c0b0815f030205f4042864f0bbe099c2ee833d0b26217c080885b10a621842de88670c863c1442e85a9100e2192081c0210026004405b80b50052009c015816b0286074c0be8811042a07440fa8ef50c5e204c08184a31049040e0a1818102d6009c05a817d0022000c000864704923c04265881501320a5434182f50cb6193434b882702060a242cb84631df518be0fa81930355132e124864703023c0440a829505ea192c3268829104e0ac4144816d0c5d128e0c0864f1dde0bd210ac811030203e40be80ad010a0c6474c82150946140477688270542055a251c811127e0f340c08267103e128c40788250c8e132a407c3cd0bbe0cf42ee85930b7a216c41488210c86134415a8f05103a16a441388078512129c2f1875b8c5a184c3b287670eb51ff614a86e38302055a251cebb03f6064210ac811127e060410a88250492128c22f84f90a0211d4776881d104e166415081591dc22504266c4ab1df22062251c181102224fc10a88250c8e0f34133881f0946132e26584cd0a25132e124864709961384276882110520ad43fe8805102a09f613e85e90dc520160c0829505720bd23fec2b50492191c0fd880d0f270a147744267879a099a251c811030224fc10a88250c8e204c780881504920f3440f84630f2620742cc8ee11e0a128c44988208f270f340c084c30a2613b42e780e3052a130c0c081591b063a340378190842b0f343b7847b0bbe0cf419d85dd08560c542c2885b103a207c1fd882107c22bfc78241d3830203e40be81371d1e04f407380e901b6117c27c850108fe11cc0e9808b02be1e4c0fa8807100a1ff410a82410492283a402c2c11e1d08563fe8805042a191c5288101141d201e14a82bb1d8d085610a8a0904fa283c2cc8ee4900b281c0808a1c8ffb273c08089e08f2705f448b89c3138a1e4c4d889c90b3209243238ee11e0a12ac4e389bf055b0d24108caf30931074e0a081d2828705ac0158027005202d40be8011001e050c11f8211055a20d448688dd04b209840af895d100a2602156c23f04ae097412f886d102e201c40788a48423050c17482d9047e05ac0138029016a05f40428011001e0844156880b0ffa022c0af808d105a20e44158f03050e20bc1278f069057190c2b68846855b08fc042825904a6098415682e905b23c1a330c2e105b209ba156c17d055a022c0af895711b620144ac42ad9192241c4878909120a0a1c32382ad1e0508460a1801104221982407c15f100b0a1c3238f028d93023c046880e8cc3068c65f421182860974128825705d2))) (q (ReplayFast.packedGroup 6 0x17222d4c541135d06fe328864b037d0a26328864f0c962a444cb852d14b906fe29e85431359038e327864d01c603842dc415f88560c4a0adc64b0c9e29b43288a6b02b614ac4c3415b8c96193c536865114d6056c2948a4a82b7056c02e864b0c9a29bc3288a6b0512008401d87f302fa07c41e480bd0d0e199c362815f13d2061c4d4853f037d057e3258289007a22b401d87f30c9e29b43268a6f0b2e057a144c15b0c96193c536864d14de141417982e70512165c2ca89e914d2061c2d482ad8a1e0bcc178808301020154061428982b60174327864b14da1934537850f0a160bcc17882ed05121fcc0618055055a23f404084b5051e061c4f482490c5a033c06986828c5b05e476142ad85e6056c11f864b0c9a29bc3288a6b0a0a0b9c03a89a90a7e2d3c15681908513056c11f864b0c9a29bc3288a6b0a0a0bcc17380ad0512061c4d480830a7e2d3c156c22302ad0a26325817d02b601743278a6d0c9a29bc28582f305da27a4144824902be22b409f80cf04321b7433486a70c5a0ab447e462d8c9e193407485b9160d057e325850505e60b9c0af80cf01a619ca0afc64f0c9629b423582490c9a29bc144865114d60f240f8817d02b6017432084fd05e60b7c10c86db0cce1a1c34d86e9017204ac16a808501f2057c0b9894282b708fc17882e7039e18b4325864f14da19445358529149614ac4c386970fe608fc3268a6f0a0a0bcc17389a90a7e2adc5a7806111fa39b40ad462d8c96193c536865114d614a4525852b130e1a5c3f9823f0c9a29bc28282f305ce165c2ca89e914d2061c4d4862d11fa03b40ad46978a1e0bcc178803b01891a0e09f88ac8ce7055c47e46618ca2193c32685b30a2a155a32dc6a50ebe1a6a317c66b0e7118b60a081b70a7e01840418ab68c07072c2ac45d381ae035447741bf851a06fa2d5c0130609168602b800c899b039400644cb8512185a251c75f0eb9118639086f8881f162428d43558e961d8218cc64b0c9e285c328851d14250ac6327864d044616ca156c4b5029509fe29a860284fb01441a1423f8ca21934297855683a70fa40b5c0050e221cd432e4161824a051600280350ca6050e3a78672826f112c7394103890e0f9a06dc26b041501e632584ed0a2500ae25e815880530b7c27e8170804f00ac0138029016a02dc0be80850022004c010816b0286060406d823f05da040c09b880b106a022c0af8161011a20b441c882b079a051441d81d308be13e4280846f08f620f442181011e0a20c441f824f105e166477084ab106e0d2443a838f00f206220a2c3cd05da060426184750a26128c27684e7107e211c41e8101106209541278843105e09f441982e11d4104de042813705d20b640a2413784a2040c3648853081e04dc045810110ae217c133c46f04cd04de081825110a6097c12b82e1047e05f440888250c8e3c044858137103a119c2cc8efb050a20342668ee0826f130c3fe84c304ae0b840c08159032201bc77f410382fa096412e825304c2040c0b0808d026e25744b189810c8e3c04330896c826f0984129825d04b20bb411f818101f211f409c80e9026e0f34251827f04ce25844c7898b131a191c2338599094a136213fc10112d2256c4b3896b094a119c2cc8ee0826f26244af89650c8e3c04330896e82070984129825d04b2241c484890f0c8e3c04330890a81b7050c0b580f90056009c01480b5016e05f405680110026003c010810301b6202c41a808b02be0584046882d107204dc13f86410c9a193c4c18843055a16ac41d42ad8ca221040768aa515a60c2c0c68837039614f456c427f85321dc40c0882b0ba620ec0e984f90a0211bc41e81011e0a20c441f82c10d8e0bd40f98181042205641aa834900fd04de07c882f026e1904326864f130624f44214137905e20d40c080f9105604dc41d81d308be11bc23d883d10860404124859910623b8416084ad108a0a8417a81d90471074e41d83cd0946099c41f8f05107904de41a8475106a0f340c084c30a26139c41e810110620b0409b82f503e6062209bc29d0311036e0c080f902fa04dc747813d01ce03a406d845f09f2140423f8473121a1e3c4ae897b130225f404685990c8e092478289791dc225fc25582ad12ed040e0a1818102d600ac0138029016a02dc0be80850022004c007802103a6040c3ba88170116057c0b0808d10ae226c0fa82b105320c6417a827f058221ec080889f08da0c440ee8d5886331904326864f114e229456480ed0b56227213fc29903ea060417a82c9057622a44458319114a174c44e84670c5a228413f84a286331dd42e9831884ff0f3c1e588a31132212c13f86ca86330c4466182230bbd0ac60fa818110da1c0415882f50c82193432788a7127a2292158c70103ea0a5415088a70c8a3c3410ac19303c1040e010800f0026004405b80b50052009c015816b0286074c0c080f902060a6410a82b109f21404285846f08f611d418c81f50d050c6604580f902fa0c643b9885f10c621743238f050f262182158c08d02c2057c0be82b108c21904326864f0996168413388b5116e22bc2d5c4670cb51686317864f100d132e0768ac888c307d414c818105ea0b2415d82c108c2200c26582671172223445a85d3115e119c31688b3097a137c28983d3109222aa265c299030207d417a82c90576) (q (ReplayFast.packedGroup 6 0x3a40d6880480db19343258651152626b414680cf045a254407388c302f601743d5864f15220394076800d12020ab403684b502960c2c3fb86a514ba07b43af81628e8b0bb416f823d063203ec57446df8c9619444d6864d15261eac3278a910a1e142c28282ed05be0cf43a28a5d0b2a1a0c53e831d063610b436f84490479200e11187938c96194411689510ee6039c461805d0a0a0bcc17682e7044a06940c38593135a1d140d6831901f61e3c5748119000e055c480808106f21e4a3c7c64f0c9623123a5c64f0c9a106c2c485b0835b192c328877305ce0b7c0c989cb035a1e3a3a2c64d0c96194454989ad051a08b44a887730c9e2a4407388c3049a11ac0bd87ab0c82143c285833d14ba1a0c18d86df0326272c15981e505aa1bac33487490ba91b7e326864b0ca22a4c146822d12a21dcc3278a9101ce230c126846b02f6190418c819b01f60abc04e87f703da00bc2e9c2d5025a1bac3a5869c813b143c17982f1013a030a116c5d30ca2192c3d582ed05be08b436f823d0226003236fc22d0ee613f417982df046e05ba116c3190ba6192c32887ab045a00322e9c2f300aa00a2116c4fd05e60b7c0b780f90c96193c3288a9101ce230c126846b0c9a2a4c320850505e60b9c16f80c70ba6055c2c989010baa12d414787450e8e19c433386df0eba08b430982a710051dce325865110161eac3b9800d01ce230c2e985930c9e2a44126846b0c823b7c326864b0ca22a4c173880b0f561dcc006850505e6031c0ab8901051e12d407388c302f601743528148901b126c54347738ca2193432582f305e20b7c02a877303c200a44e5895101161fdc036806b02b6157c0df8b188ba7193432586511526193c548850b0a0a0bcc17682e7018e032c112843102ae280453e85d30b2e2b72405c0e715c6192c32888c30ca2192c27e82f305da0b7c0b7823912a2201607d83188ee701545604689896213d205ec17b025e02f434e874b0d1103a6067864b0c9e194454880e711860934235817b00ba19345498ae7025616542cb869b14fa280433380ed0d4a1c4448040e780ba039c40280f90ca2192c3268a930f56193c54886410a1e1414179800d0ee6015402b80e9019e00a4480895102f212d414787110d4e1aac334866d0e321d8c4038793160e185c18c82b10a7604441c68a8105fe10ac231841314f9201e326864b0ca22a4c3278a910b2a165c53e80eb14012016325864f0216042440246e18cde1b823b9c0e701f20174328864b0f560bcc006805500ae03a4014890112a21dcc3c9831902222a0426b864d0c961944549828f096a05e432082e705be052435186ab0ce219b4357876302ca184c15488038bc21ff613a8a3c8f271934325865115260a3c25a81790c82141427e82af02921a8c35586710cda1abc3b181650c26134c2f0849d150d1e3e1378a3c8ee7192c328864d1526193c54882ed05ce164c2cb82251401039e17882ed05ce0b7c0738ec681d3193432586511526193c548850505e60b9c038806f02ae056c2af82b1135a03a42a18a7d0b2a2d3a073c6510c961eac073800d05e60bb4285813b0c9a192c3288a930c9e2a4406f80dd14fa16e42ca8b0682e7126c2f0861281cf0bcc176850b0276033c326864b0ca22a4c3278a9109fa0b7c02a817312a21dcc48080e901ce01c40378a7d02b6157c4d685950eeb150c5a7477382ee0174326864b0ca22a4c3278a910c820b9c25a828f0e221a9433386e90ee626b43ba8997049607ac16a82af05520c647508a3c8eeb192c3278651152200f401b8a5d0fee07b40b147738c9a192c3288a93096a05dc02e87110d4a199c343805500420bc416f806b00e61fdc0ad83c5017a07a40f789cb132e06940f041638ca2192c3268a93096a0f1c320846902f21c9427a84d715021ba4343828f0a160bb405e80b9004200bc0b188c305aa3a3c123811106311dc60bc84d3141605223b7c6510c96143c28282f305e20e3c02c834d018200a453a87f712a2023455e474d8a760e4a350c24d0baa04bc3a6872b0d411d9602c800c8ec3194432581df0ae11d6e328864b0a5e15ba39cc1111d1d1c46147814a8e03194432583c3077229d2362c0c907fd132e2cb84ca8d071b14595452d8ca2192c34185290a591a0e328864b0d062972345c66b0d151be63b386ae86ab0d5438c46e78a5e15c2330c2f706250cd6097865b02950ac632682b10c9e088c2dc42b18562057c19a86610b4e1b2e0d2818e8d93193c326864b0b0a17242e585b3086a089c107869787ca395410446618562161458f462d8262031c08e45a98b0a2cf20afc2f702bd0cd60ad862d0d2e1b14330850b0a1e0cd42d446c586462a7a2d4c5a9166d1a5e3168b2a8cc3088c33045a98ca219343258a610a7a29720dfc6510c9a192c0df85a9152518b60ad850f0a160cf411f862d0d2d14b629689968c5b0bc416f82e705da3b1c07382f90b26033c327864d0a0a13f411181910b7216cc18e841f0b0a161c0888319039e017424d86c5096218b429e8b508c5b1944327864b152224045008247051e18b2362c64f0c9a192c54a8a05151a240c1238287095218b234bc50f0a160cf417c864f0c9a141427e82f305ce088c0c885b90b660c7420f858508b2031c00680ef00de0562341c52b1309039e327864d01d2039c2dc467388ae) (ReplayFast.packedGroup 6 0x1a94326864b0ca22a4c25a817900d6193c548850f05e60bc406287f701be164c2cb8a0100da1c4403089ad030e0a24035864b0ca2143c17882f3018a1fdc3268a93096a05e401486670d4a037c2c9864f1522165c500806d0e22018c0ad803714fa142c759406d8ca2192c01b8a7d0a1e0bc4179806b018a1fdc38286a50c9a2a4c25a850b0a0a0bb4067806d027e10cc46182ff0616056c03183c5017a0db206fc6510c9600a4333803714fa143c17882f300d603143fb875d0d4a1934549828f096a190428582ed0c2e02d4067813f1186034c500806d067a0c2c0ad8063017b06fc54c8187005a265a036c64b0ca20bcc176850b019e04fc46180d31402143c178806b018a1fdc52e828900da02de0c38061135902d632586510c9a2a4c14784b500eb05e40a340378c96194428782f105e601ac06287f70eba1c5c352864d15260a3c25a81790c9e2a4432085050b2a119c30b853b006e1c44209806305fe0e4c0ad40378ca2192c28582f305da033c06a803680db192c328850f05e20bcc03580c50fee1934549828f096a05e428582ed02962a64067802f006f04fc46140298c9a192c3288a93051e05e4035864f1522143c28582f305e21a6c0368a010052230c235824d025a04ac01080d5018a29f43fb802d005e265c52e8187135a018419e81ed05fe0c2c0ad83c50e1100a6325865100da280428582f305da00a409d880704462b9a014c06b0c96193c3288a910a1e0bcc17880290fee00dc06240298c96193c3288a9100ea2a04231806d14021c94358864d152612d40bc806b0c8202d405e82cf0496091c4cb831900520434098895109ae13d40b480b701662a6205ec7470c9619440368a010c9e2a4403a8a8108c6190405e88070ba902f63a382ed0c96193c3288a9108c6190417382250b261752014c2f305da142c09f80210c96193c3288a9108c61c94343864d152612d40bc8641007a29741e384f50176135c042802912a101d6325865100da2804374864d15260a3c0bc806b0c9e2a44320850f05e60bc4087811112a20c6412382af05aa02f409880c500ea1fda05ec64b0ca201b4500864f1522142c17982ed027e02d401b87f6816b1944325807583de07b44cb8187135901b637486b10d361934325865115260a3c0bc806b0c9e2a44320850f05e60bc42cb824900da230c05e84f308c6119c2348a8114fa297406f8075021e04444a88319055e0b540b4808501821fdc07180b480eb01ac328864b0f56142c17982ed02762b9c158842b00e9037e28582f305da042c06f813a81c71944325850b05da0b440f780b1132e05a401e8951021e3a3a05ac64b0ca2193c54880bd08d229742318a8109e61a6c03688c304921ba4358864d15260a3c0bc806b0c822a9c087811112a20c6415782d502d207bc05a8997007a2a6205ec64b0ca2193c54882490c9a2a4c2cb8747013b19042ea4037806e00e429640758ede0032036c24902f211ac069812a80d7193432586511526193c548806b1402165c07388c3049a11ac02e86410baa1d1c33386a500ea01b4480407582f612d4069871080db192c327865115221934549806b1402165c3d5850505e60b9c0ab806d001a038c583406d8c9a192c3288a930c9e2a440358a010b2e01bc03889ad0abe056c158877480d7192c328806d132e08b44a880e711860bb4173806b044a058c0c680bd0e8901ae3b986510c9601b428782890a1601d419d8197033201ac4cb822d12a2193c54880e711860934235817b0c9a2a4c32082ed05be164c04e823d0b0a17242ea85b1062a1d241858a750cd2056c26d83b90e4e1a2204ec64b0c9e194454880e711860934235817b0f5603e404e87f7005a07bc096819f0d3e1cec35c409d8a1e0bcc17880c3013a38f408a8e7280eb01ac03680e7004200fc07480bf0e9601b432586510f56063403a8e6b1202056c18985a70c9a192c3288a93051e12d411689510ee6193c54880e7118611ac02e87ab0c82141427e81970a3614dc29a856b092e1c043b88a8680d701b4144864b0ca21dcc3278a9101ce230c126846b00ba193454987ab0a1e142c282833d0666008401f819701d2164c0d6818d00d601d40068901096a0a3c0f280d514fa169c217851b07da15ac73941e582f60cd20d6c64b0c9e194454880e7118611ac0bd8641019e1a82074c64b0ca201b44cb822d12a2193c54880e711860934235817b05da0b9c11280cf02c604bc3a2869f017a19ac4d686b903d6067a05ec7730ca2192c0cc80cf132e08b44a8864f1522039c461846b02f6193454987ab0c82143c28581cb01d203f454085c50a3602f453e85950d4214b4010802d067a1fdc03b8312817b1dcc328864b032e033c4cb864f1522039c461824d08d601743d580e5001a15ac035807314ea1fdc0ad83b9005a07bc05e40e98c9a192c3288a9315ce03a43078ae482c7033c3258651045a25443278a9101ce230c126846b02f6193454987ab0c820b9c16f80f9018e04ac006869d0cd209bc3758a3d05060aa416a81ef03d61fdc03589ac80db192c328822d12a21dcc3278a9101ce230c126846b02f6193454986410f26033c0c389ad051a01b407c80c70256046434e81930cd2272c37582b303ca0b52036c64b0ca2200c0c389ad0ee606943c9822d12a2039c461864d15261b7c0368a7d095a)))) (q (q (ReplayFast.packedGroup 6 0x4ea1acc2fb06b10d7617d835c89e714cc72c44d78c9a189a265c64f0bbd11a632785dc88cf193c2ed417182fe05c2231c64b0c7d10be32686248823193431143ed8c9a18821e3c4bd0d8d0f1614e8ef88773083419b81b286db0b5437886ee867308340da83379d2e1b5219ac3b31ce502fe02a80bf00fd0c66113820c862708dc33942f38cba00120a3c64d0c96051a04bc0af012d0b4e39a875485a32c042438afa859f193c3258029151614ac4c942b18ca219340148a850bca28c2157c6c30bde1b943ac42ad8bd2179c095428d80a63a42144c99911c2018c3e5424b8bc6267a124c99b0bca26aa116c5a30a3508a6274845484330cdc2848338842f0f2c11440b982ce1abc3b386850d4602e4169814883df0f4c25c851283d70f6c06041e58b5e130431141bf83fa073a0d6c4f709f60e420cfc46f09ce0f3428941738a5e15da0b1c5550625055e2c482fd0192107c200414b80ae0d620a3c58b0c0105062c68e3e825f0de402b807c825b14d424e412b8c9e19343258a950a3a00a2088c44b0235043e17c8329061d03a63b180e78e561aaa071c5850a35037e17382df04dd02f617c80cb0b1238e205bc64d0c96141427e849d093214c42c78600816b19bc35b409d961e09ac577406d8ca219342ac406b8052193c3258a410a5625d201bc6510c9615ba017c02f0f7a019c3eb402f80c6019447440298ca2192c28282f305ce01ac0148159120100b61948040805301ac326864b0ca22a4c3278a910a1e0bcc17882ed05ce0b7c01480f900da031476387f7118600bc0ad8063153204940168aa5132e0ac455c85971402061c2af81bf156d00be325864f0ca22a4417882df05ce0bb401480f900da3b1c461850f05e601ac06287f7006e1934549809d0b2a165c53e8a010d7a2974144802f016e2a6204ec09d0a1e01ac01b864b0ca20bc416f82e705da00a407c806d1d8e230c17980c50fee05045508ab9024a00bc016806115ba29744cb89ad0d7a061c07b409d8a1e01ac01b8505072214ec325864f0ca22a4417882df05ce0bb401480f900da3b1c461824d08d61934549828f096a19042c980bc80db00dc326864b0ca22a4c14784b500d6193c54886410a1e141401080e314fa01b4461846b049a02d42c9809d02b6037c1c8409d82f219343258651152612d4147809d029201ac17882e700ce26b40e7864b0ca2193454984b5051e00840718a7d00da230c3278a9108d6093405a85930c82037e29d80bd81be185a05ac64d0c96194454984b5051e00840718a7d00da230c3278a9108d6093405a80cf01a602f4500409d8c96194401080e314fa01b4461864d152612d4147864f152211ac12680b501a6280406782ed05ce02742c98224813b1a9433387470c96194401080e314fa01b4461864f152211ac126809c816b05e405a406d805203e4326864b0ca22a4c14784b502f2193c548850b05e60bb409d80eb019e28040a386a70cd21b7403640e38c96193c3288a9108ce19345498595006e00a407c828f096a05e403586410a1e142c28282f305da038c461813b019e051c35386ab0cd219b438c87630826185c17f838f02b60ac41b48ab881c7119c0bc824d01aa02d6097865b028d00de19f802901f21944326864b09fa0bcc17682df02de254401b8a8701c6230c07d8319016a2c3c29c87ff0bfd02d6326864b0ca22a4c17382df0169038e325865105be13f401480f905e605bc4a884d30c9a2a4c14784b502f2142c17682e70276033c0a386a30ce21c6c24580b58bc2179c3fe4037805203e4326864b0ca22a4c14784b502f201ac320850f0a16141417982ed016a230c09d80cf100e051c58386ab056219b43b18617006e1d3205ac64b0ca20b7c27e802901f20bcc0b789510c9a2a4c3278a910a16141407e80fb15020c6405a80e314fa0fac24d84590a72171430040e3849a11ac14784b502f219042ca80d5028e3b7c35240b58052192c32882df09fa03e4179816f12a203ec07e864f152211ac240864d15260a3c25a817904c602d40718a7d0b2a03540a386a715de19a472b87190821038e325865105be13f401480f905e605bc4a887ab0a1603f407d8a8106320fac22c85c50a35037e76f875c816b0b9c16f853904e900de14784b50c82141427e85930e9605ca014c037047e1944325864d1526193c548828f0052199c3ae84b50c8200dc29d86170b2a29f42c984cb140202d403587ab0a161414185876f099a10ca01bc0b5006e00a433387170c9a192c3288a93096a01ac3278a910a1e141417882e701be0e4c17f830b14fa1654233841301aa230c01e81cf0319037e0ad806b05e20b9c07180df156d038e03586510c960bc41738067039e26b206fc1cf037d02d601486670eba1934325865115260a3c25a806b0f56193c54886410a1e141452e80b514fa165430b853b06220e4c0ad8301037e2cc42dc8187051102d601486670eba1b6c326864b0ca22a4c14784b50c9e2a443208289016a28042cb82490c26085c2f0864b0ca20b9c16f827304d628f205ac0b5019e00a4333875d0c9a192c3288a93051e12d403586410a1e14140c380bd0b26184c30b853b037e056c1c9841b0bc2193432586511526141427e82e705be09c451e85e7101902d601486670d4a02d205ec2ed05ce0892036c5970492086201bc0290cce) (q (ReplayFast.packedGroup 6 0xf94105859b0b3228fa301c4f30dce064c58a42638a5e194432685590aae06dc1b086e703a2014c0d886c11c8a180c1a140b78a5e08fc17382df016e09d4326864b0b1617fc240826309e61b9c0e88b2300a606d43608e45068e180e1ca875a859f0b9c16f82710b16180c28d82f710ad02de11f852f028e2ca405b84f30dce193c325850509fa1d6c59082cf0282064c24b8b270b9e2c8c243831510a102de27980b700d501b6297864f0c9a16142d884050b6613cc37381d10ca2141427e87d700da155c1b0818710be120424b814704c61c143648b2300a639a4725470589e61c145a0485f8c9e19342c285b1080a192c17382df0bfe09c40358b4d0d922ca242ec05310b91c1629886e703a21944326864b0b0e01b42ab85ff036e0d842408e4b00a61c1211fc4f30dce0744328864d0c9614bc2b7823f168a15641ca836100a606dc42ec70506850ac6158851d10b901ae42f806a859f1b9c328864b05e20b7c0f0852f076615ba035c06b055a0b3a42fc6510c9e193442f82ad0bc628ec51f852b12e5217e32682b110ba14ac4c885e512e12176327864d15121794519485985ce0b7c13a4525860a390c41d45218ca2193c292852114b1180e328864d0c05215e27986510c9a143c282838f0aad214e297851a909f0ab4326864b109d2146326864b143e295c2f28a54909f289c2f18a24908b194432582f105be07841d6856e89e714cc42284f3108f0b9c16f8b3d167e09bc0a344f38a6619443268557108a13cc37381d106c20dfc423484b84d6212673381b4908f1784328864f05ce0b7c5588017009609c4590826b036a1b0423083050a46147c51c44f389e62cac422c5331087194432583a50add0abe15781b4908314cc41fc2fb0a350f8e20383e2907b044c0b744a38946188241dc05306851a7e024869e9073012c1dc4837834a065a41ac531069520ce02581b09063012c13583b88dcf194432586e6905f042409d482d8a660d6a415c25508d120a60aa8159053203ca412c4b70939208614e81ce903f0b1c0b8481d807a097409f481b88ea11b418b48198156029c0fb80c4902f07443574813867a13ec22c480f831a063c0db820f0e590c7e60c805518e90a0e141861309460c7a406c36306120d1420284810801202e73381b2900f0664402c1d1044e0ce235bc01d0d6d1a4634881b2900707ec0e747ff8b1e146a3fec5350fef163c3ebc2fd0a351ef612f85d48f570a5c0f982f48f27301c2068c4c8eeb006c3934773956a2acc17a477196022bf417a476f8a6a077475245af8b0e16bc30247679cce06c23b1c75104060c3c3afc3d50b051c2e2038cd886070c0c37a8e6306860e543858e728ebb11cc22a4759879e0c6a2d5c3230b551d5673183448ea3202410181ff03190c0e1818321063a1c2e21a870a8e9f06f4034474d87ca1d26190843506391c16382870286330c640cd47478612101420047458026007432c4743804e197a393c6590e46398c393473d841a1cee72782f28e6b0e7438047318536135a38cc31b0e320c72396c1b3066f0cdc105472b86520c72394c6ed06111c9e35083428e4b106c330470b87ca1c3c3858e631c820d0c35083028e471bb41824721803a0044179471d868e3a2c1f3471b847a065234ec5350d391c661d784588e2f006c633471188160f92384ce8b068d1c1e739831d072a0c8472483428e0b19940d84701864a0c6a378c3cb061d1bbe33782d48ddb390400246eb86c2101433046e9834a0622365c6cb034a08840cb819905820bd2372c12500220074082869905e51b7e32f86d704111b76128823c843b087474d46db8426082236cc3d701851b5623f80f28d9b087c0c846c58c6615ba361c1d90d7b06840cb46258c4a1b3a35cc3870cc11ade008865e8b570d8c2d546b5879e080c2c146af844e066a356c347086a0e5473946ab803a197a331c6630d811a9e0ef81968d4b0a7c26b46a186420e5418d461b8b0e186c302467d881219f234fc01b015e003c32c863f00d11a7617b834a8d37082c0d98693841e1a460db81908d1f14d417c834a8d13101c1f24687826203c2342c1bd06ce152233ec0190cf70f94317ce5f061115e62b985790a8d188e2bd862f0c4502e60bc80b88cf312e424d467585fa2bca0b1c2f702c505260bc81488c57190c31546138c8a184a30bc6450c2d184632286108c2b191430a457b8c9215ea339c6f10d9919c637886ac8cdf1cac35a45df8dca177a336c6e50db119ae37286928cd31b9433c46678e421a42331c7210cf9197639d87068cb71d7c38e46578ece1c6a329c7350d1d19063a187308c7f1d0c33d46278ea219d2312c74f0e7913d639684f48c471ca427a46218e4a13d2307c72309e90b5637682d4800b194c00245df8cc600122eec6570009176e17b8e3c82cb05dc0b2416782ee059a05dc17d017505a60bb8168842f138410b41e58c9a07922eac64f1db907ae0c281ea82970bec0a5452d85fa1b12155c2f7055500ae0c0802a818b061406240c3830a030a187c2f7061d03060c280c082ab06040aa41538302054a0acc18102b10d6e17d835a82df05fc0b743ff85fa0ffa1fec2fd07f90fee17e83fa861b0bdc186431d85f20c7218dc2f90635100617e840088070bf4201435785f60d5a1afc2fb06bd04fe0c1813e8273060c09c413b8306) (ReplayFast.packedGroup 6 0xb3e01f81eb059d21d619e831c90e70b2c278817090df12ec217486d87a63b5c1c9486988f61722433c47b08ee0c42432c27f0c0e161c26b486389da2186162846290bf15bc2bb885b83f2160a42cc4df01ba11bc236831082b7056c273831108da037242bc66106ba0c3c23a84e1096e0f3406e4851863639cc0cfc4df033d213e275881e908f182c2cf4845890e1c72421c19104ae063241dc323060920be0578032905b06943d5481583be066a3ebc4bf01b90b4e10f82d28f57063414b818e8ec3114c08e474f8b961744365c471099519a633486fa8cff050c33f46b584ba0462341c1250069198e14f809c8ca3080c0cb419f88de067a326ce8b07d109f637a8e6304f9192e1ba832701b9171e27784f10aed16a620683068b4f19ac38a454187b20cea29fc1850306069401f4521809e177a289c29b0a9e0794330450f8ab2156c14d84c50821142e27588768a0b15c42bb86b5032d13f602c853906b9133612a84ca87e311c423443ef819611342c683fe869b097c265431989d20c620b7c0a9022f13ac08b82c302dd0c6616285c708c50bd61bb882c85e30a7c2aa842e85db11fc130813e85cf081406242df88de11f408e413b88fe04ea169c14d01dd0ab62298e7284f306f43a78663106509de2d2829b0a3614d4217424b892a163c1ae8007080109261c4830e842f020403e81fd018507be07a80f104b23a3a014c0290f5506be01486ca833f00a40f7415b8052067a095c02910b503760148512813b00a417a406d84d63302035c27705ae09e2014c06b005214e42f082ac806f1bb41834029813a1f5c28a806b108601b459b87d70a2a1944325857103a20c640358029035e1aec35f872f05a600dc09585490bda0d8440a403785e20b9c03680290496073c03580570fae1454328864b0ae22114421831905f6143c28582df04e200dc0ad85e304920ccc10b8683034a0b3c0068199031e03741764217944214f450c403780d61f5c28a86510c9615c44228037075a210c18c850f0a16085c1bc833307de1a0c4278a1e805301ac3eb85150ca2192c2b88845006e0eb442183190a1e142c0db834d01be0ccc34185410b52085c27e853f0ec200a2125c7d70a2a1944325857103a201ac01b83ad10860c6417382df035e1aec35f872f05a6092c1b082170a9209c44d085e31335092e3eb851500d60c6432882e705be056c12584810bda09c4290899c869b01ac3eb85150ca2192c2b88845006e210c17d850f0a16141406f819106760c3c48f834d0b4e133400683f1086113f6285850f00d61f5c28a86510c9615c44228843066601b4326850507260fbc341885914490fbe06f81a500ee010a124c06b0fae145418c850509fa0924330824b07de126a124c06b0fae145401b83ad10860c64036864d05e20b9c16f821706f2073c1388248902b120412547d780d61e3e17d864f8a6e146a301c9bb137a178c4da4319967e01ac29b8842828306f4419406b80d6141427e81410632149c24c43198c9a192c17382df04de09fa0a0c141161d0b46046808b10b9009e01385de8563074418c415b8c06056a0a0c2b102820b420b0c011003a05820a0c06b02822c2a158c5e10a0a13f424e82b0828f0d1c1ca81471ce50ac632785e105ce0b7c13a82b08c9f193c32580290a3a2a2a2a1c7531c7606cc2a185ec89e7162c27947618bc6294a3adc45304751d2e225840285db142c176882e8dcf101c18346c980a6391c72542ad9086211a125c5e100da193417882e705be0d7402b8275039e0924156824a8c0700a429e812a8a8b0164055452b925e24a407f88148a4314f44cc423f80ae0de41ad406b8a56143c28584fd047e0d84187833b00d60edc589831383be20da11fc23f00d7192c328856f0a6a2cfc28a85750c9e141427e82e705be2cf458985cb032609c424e806a847f0c4c5998521047e193c326850f0a1613f41ca83b710761bf43978603167e182c2a285490a3a06dc5898a5f01be0cea301c5350d910c4e1898b388a5708fc290850f0a0a01b41c6850b06660c4c5998b390a560d8c59545418ca219342a0452b8ca2193c3268a451492291c2d485970a56268c30189dc8a4301b459b431380da2cdc11f806d0ca21934287850b0a0a1484189874b071a0ccc2d485418a82150c52d45a98ca21934522853f14910c4e2d483128a4316a4599823f00da193c326850f0a1614142d983130e960e34199852116560d8c4bb818713450c4e327864b0a1613f459e8b1306261e3a301c18712ed08fe328864b0a1e13f4301823f0a6a15bc1db86c98ec22c4a11fc603047e2cfa301c23f161e13cc2c58b0a8a4f163c279c2f91d09125e2c58458859f0694022423f8bc2147c014823f0bc6148c328864f0a0a13f424e8a82847f147c328864f0c9a08fa131c165016a13d211fc523151d051e21a83e880db13cc131806d0dce1944327864b0a46147c2938147168a26543648b14828f1454279826300da194432785230a3e149c11f89950b0a0b3c59186031685037e0d2818c816f0c1472086ba80db08fc279850509fa01b429780b701be051c1318b471686180c03584970e0b0bf42c6851a8c0713cc373864f0c96180c5a0858d1ca61b260c985ca8c07051c2798b4704d61b9c0e886510c9e193432586030b9e10d42ac81b7035e1b0435f87131c9e))) (q (q (ReplayFast.packedGroup 6 0xa0614085e70bc61fb2140c7eb0bd21fe2093c12f01ce2c3428382e5085e008c58184ff05ba118c0948126825f144428382fb05ee0e32094c1850b0a04a2093c023160606140938129960a182c05987ea824f0bac17285110a0e0bbc16e851b0a6e2be41c684870ee2106c2d888ef07f5039e586802301af06143f380b384d62bb2058c90310c9017e06b82a909a61784013805d0046143427f82eb030a0b74254828102921a8c37c865702ca122407c80fd01f60f7c432863108b208f43ef402780462c0c0c282e50a22141c1778aa9039e06f4013839106ce1f32013c18100460bbc17281cf16062aa40de81850f961f4401385e10f6a0a0425480d709a6060c3d782eb067e14e4245871f0ce201d406780d301aa1f1c3e785af0449009e0c282e50a0e10bc58685e70fa9008e06b8023004e2be4059805f01622a6a059c3610a6e0d7202fc05700b22aa40578aba804f0d84581818503020cfc029836306ce2bc404181b700fa01541878abb011606c436080b100aa2aec0438b0900aa2aec286851115360cec3a1800715c2114c44f402382fe060458180d7030a060c01181b7037a2aa403d8007008e015402b8abb15f2021c046818d06861c0c0588a9b00be009c5708119046e2c2202fc2eb05de06aa011c17f01ae061428885070046017c57c839105a2039c55d405f830202c454d818505de0b9402f81cf025e2bc4011807301ae02cc1b68aba8167004c05940b18a7e2baa02fc18101ae049c554804b025202c40d988e10d82017c27e8abb010e197a094c127155204a427ec05906db0eb445441298302239402f804b1576022c0438e671065049e0c2818100ae01ea059c08b009e021c3b340b181ae134c154833f16062aa402580b11576059c358865b016639bc05dc059030a05fc3fd40b3894e179c24540b19552012c06b8b03011606c435d872f0a92179c0588539161902c658686090c0a162c58440238302035c5818a9702ea0b9417781830b5a2aa40e7804b11c621344d2899900be12a426982a90502008c57c80bb0bc213f42458abb0e3e196c05880b30ce20db4310812900e902ee1728507085e2c342f389a680472a5c0ba82d102ce1ac435986f91cf21a2c03a8023077e09dc30781b1024e1aec05d872f03e2151a011c34310ba1bf438181e90e5e177c2a38023079202ea2d6c8ab00aa015c55d82d115f1135e0c282e50a0e17842f3842f0fe109161918a9a845b19341a240e780aa22a41ca87fb10b9035e073890301ad039e43280d782fe2c3458180d70c162c1427f82dd01ce0914498877f122a178c1168936848b13fc0bf82dd0bce17943c4891b129a08b6231856901c5039e0bf8b0d1606035c3058b0509fe061416e822d0bce17943c487c3129a09dc23180e7128908b60bf8b0d1606035c3058b0509fe061416e89310efe1f042f18277126e24b423180e78ace038a06bc17f161a141c172842f045a035c54b894b126a12a42f4828112aa091413480e685ab1dc42438af881cf05fc0c287c503e2060c413850d02ea0b54073807501aa034c4a389270b5a14744a94245830605fc4138245049a24ac474895284ef07440c2817f072a09da116c2ef0a2205fc28382e5045a10bc5868583126625242f3894e845b035c46688650a220bbc2c1817f129e17cc116427781521de2116c50705ca05fc4a784d70f16060c411818104ee08b449180f701a62b12466c60912091fee0e880a481af06040bf88cf01ae235a3bcc08f1575035e28382e5085e14d426b818102fe1de40c187fb04ee08b446688d301ee035c56248cf82fe060446a88cf0c12179c586890584fe240e3188b089203170428d486585ca141c29a886491fb18c423448ef8a1a0bac2dd846891d3143417585bd08d10d9e57c8aa906ce2c0a365c6310b961b2c741431186f208fc1ae831102560c3a30dc4b90c35222618d8e73064210d44444875918621d246ec4df08ad236e12c80eb11a311e409f45ad84b616b426541fd83fa0312210c421084e0372464c37706b9231611b881491870c741e68e728c0f162c2988606918314c42c386190c09144e0e5845d0712156c289855c881f0bf420748bf883a198245ec6d30e1e082c1f3820f080a03d245dc4f108c5216625c891f07a6216245cc37906b122de193891e916b10241f348b3889239ca458c53706bd17b61f38e770bd922be17a84e106b922b62888507071a22ae0c2818100f91d6e175817f05ba060c08c875b0235221e4558aa887c7101c44383e29157012455d48a9830a05fc05348a7830a05fc1d380a6914b228c0c2817f0302011c0278abb00962aa403e8349014d04460bf818301960442451c05315f1228603a81650df21a8a44fc17f0306046c570489d85ca0b7413a4613851e184a44dc44d0475095e12b824f0331226628a82970536157222ec1cb0321116e22e84f908b522562378454912711d4236831c911f127c24e84e1111b1114739488b8392070c04e41c18382071c04e488987ca221e72f8306910b0e7c1d8815b01ba0c9c18e431585360792188c059074e0d6a0adc2f9062a056c18784bf062115d673985730aea14d418c475990121d642c14883863639cc440c46f067921fe29c8ec082c7058c2dc487d8466066a43dc66b0df50b3e0d280df106e1b0c0c781dd00520b3c43cc2530331) (ReplayFast.packedGroup 6 0x89c091810481331a0434a8099102e041a2d6c2370331169e10980d88b4b102418345a3881a38d22cfc5a701b100d600e81250646040433480348af7040400e86ec8ac31d5437a45558186020a2a5c4610e2614ae3a6830689af112c18e44d380ae0b5406e839706b513461b1872689530d7c1ad84df0cf112861d182d480f701ec36c8080893f096c265448b84b211cc74744898302061403d43c385320a5c1e182e305320a5c061807a878f0f1c040438b8716053c04044838e76082a235c235079307740cd43c381020f5c03d43738572027216ac37305a90efe1d1888c859f066c36e8196856b0ad4167432d865a0c721c8c22f0d6a06621bec6310bfd069e0d3819886d7275c48e80fd10d50d9e1ce857d0ae90d360c1818101dd07360e681c501390d060a7842c867318942cf431186560c6a178c4b7097e0d72173ce730ada174216ac37d01b90b4624d8022859f31742068caa856f11cc18b42b5880e102462f42b3874a0d6c428835e855f0e94444428d86c20c84391416b82d60f9a145c6431dd500be0bd802e84f3012c13c428780ae0c42140c2f710b109de29f82ce84d30c94325426590ae0d6a126c377115d092e25a8612842b14cc46441f18856247a0f6c0cb0e9507a602b88b883cb14e4125417580b2229a0b6c2cb1175059e23d834c82cb0bdc433414987ba0b9a09dc261027504a626282f0824f11f440e410180260c8c18340e7853e130421740d785f2146a05dc41b123d02e625084f7093d02ce0ec819a811b08dc0cd406783e60782032c1cb031901860fa82c10429017e229831c805f11ac12685d2804f14bc07140238046009c58486310c0d009e01184ff05ba0194297802700be00bc046806080bf06140bf80090f121e5c3b680a501ad00be58282e50a0e10440138b0d00ca2a5c28682eb00be019c01781e9099602cc0bf8175030624c44488a35146e28cc15b84dd0c1a39fc126816c80cf05fc0c2862915da09ac49885ef0fce022c3ab82771576391451583ad15f2228c1a3405f816626d2013c2e50a0e009c208805e804f2c3403380230a5e13fc16e8027011b038c231405f82fe2c3403380230a5e13fc0c282dd0306017c017846315da09ac3e0851b0b82170c08f87e50fba0404570405f80ca2c3401184ff05ba02e423180bb00be039c55d405f952e14ec28682eb099602cc0bf81750302060c48a885511d6134c04684a91366158402f40bb80ce008c29780bb0a35039e0bf818501520ecc57b40bb85d605fc17282ef05ba060c2c685c10b861dc4576811f090e09ac5708af90a5602ec06bc08b157502e606b8b05152e143417580b9099607a40bf81750306049c13482650bce231c4aa8a9509a6022c0738166824f07a40bf8175030624dc44b8a431482134c04582b302ce1834073c24d0ddd035e0bf86290bd213442f18603126a0ad404581670cde1da473f40d38b1a112420140b98c06179c4e64065961a2bb41358065005e008c05c8aea817b0eb41af40b995da07440ef8abb009e06d435f8e4f0416083c22e853f155202bc54d406583a22c3427f82dd0c52118c2b4856d00ca2aec0278aed04d60abc033851b0b8239cc57b406583be2baa030c02f02fe2c34011853b0306164c01380b90a2a2bb41358931112228dc03082b709ba28c41e480650ae21cdc0e886f902ce059402780fb067101960f8857a80c3060447980230a7601844cd85510aa628d451484b5051e018c05e4061830223cc011853b00ca0a2c030854f146a12d405ec61701d2052205cc027017202cc58640b980461e64429406785d60b9417782dd05f60bf416a405f936e26e423581f10792188a013caed161a00bc02f802305d60b9417782dd04d6009c033804b03661b044208af9090e1dc40ab8ac515d614fc54d86b715c202f457b406784d6008c55481cb00cd02c6299805706fe0d72033caa9030a05fc0c089a111c2244404184dd056e12a41b0837f15f20a3416883bf0171009e586826b005e008c29d81b703da01940338aa906fe2be4241802705163afc0a4402783022c3447b85e3004e23d2033c18100ca017c011806111ee1dec2f188f50a96146a032c1b7030a06040418aa900ca0184478405f8b0a2c22017c2e50a0e2c340c2805f05021044017806715da061414080230a7605fc0c082eb05ca0bbc16e818304d61f043e587b10f6e1fb43ec84d30aaa154425482b701a60a1c05887e9158a228403a83c302ae03ec354877110721974243836a80cf0b942838181161a061402f82810822060c0f28aed04d61ec43db87e301aa088c562405f81ae2c32017c2e50a0e06045868185050210440db80271552017c0588067005e17a43db40b18fc217a43f9405f9cda2b140c2828100460bac17282ef05ba152c02f8af906ee2bc441f85a30b122bb43b8826b08121f8a02fc2eb05ca0bbc16e8487081e1dc2013c02305ca141c2088181161a0bac0c282ef05ba020c22e837f03ca169403d8af9000e121c20087708047008c05880e68047017c1b082e505de2c0c01388ab00ae2be41b18af10cc2002401184ff05d6061428382dd0682049c2f08487085e1dc4140841b08c62c14094860b0a36159c3fa412781622c3202fc023030206140c181270fc21ecc3f784d70f72017c586412785ca008c0c28507016210bc58680e7024e)) (q (ReplayFast.packedGroup 6 0x177c356460980a6013c6cb86090f2d1c7638e80130a5e1c26045870917551c7629780db01f2022c0058007092e14d46ca87431b4a121c6b081171902007c34086ad83a61c0c356470983e63582383c4070a551b26029826b0e791ace107845c8d6309ac72e4669890e014c38488b4868f014c1a3464d80160b462c58eb084e70b7428382e504e60b4206dc77b00161acc28d85850c9a357c3348d671ac61d5c109866d01b51936005851b0b0a028c17f8d11019a346468a81f3019e101c33d81010dee396c1f384870d621932359c08b0016145435988531ac11ace04580a30a2a002c4298d128d5310243d78683890e0e5438e40a3818e028a33ecda10192333a33bcd9f01923332304c3b318f90f862038c82855f056407b41af9a2e031c666408b811606bc15783e08a8712fc10bc4c3042d0f860d783df011602641f0451d8a720d7a1f0c00b000e0acc3cc80c715950d0e28184fb07a6126c1ac409985fe19da045c1af011602641f081f306c614ec00382ff0a8619ec00987070342014c3ac851d0e4e16ac202840700361bd4731864106860e5418d8609018e0ab466646099a2a18243218c528cf72e2c0638b768a3b0d8c29d82ff0606000c28e867a8a8707cc1b1853b000e0bfc2048707034219f428ec43511860c743ac88750a02224c23d838d14ca147453143e1835e02641b1808b0d6619a204cc08b1aba0bfc003853b0e0e06843ac81f30c9a033c00c84090eae222404c8d990c861a0a04ccb930c8631ac047c01b0a41022e3d9808b013207cc1b180f907be03341f086a900a60c0c2038bad1cda1a3c0db808f17610f863548ba08133355c1b18cbf00a60c0c2038d630d1e39b46b381b7011f121c13586c88117357429d82ff000e1c1c0d08759033a07cc0058d6d174e190c009801d064631f402787450eaa00142ee857b1c76050c6cc803304da366c1358543036a0f84045808f01311ede009857a8f6b09cc01141f38a7e07ca3d9c7b306c61ace20486b28f6714ec00382ff0f5e1ecc383819d034a102400c8035076605a45b647b38f5e00641d98169191500d600c80348f6314d41a541698d021d5a05ac169016a1daa3d7c019081222223ccc3a50a6e0acc739851b05ba0bbc27f850d02ea078422c85c10aed125e1d28537056639cc28d84a909fe143424b4797880e22223bfc5850b6d18261118e6d031e06dc2a486090b6e16e42c287bc81cf16d407385b283e720b441b81a501be06640c781f30582095c04e476984d6359a310c213108d0fde1e988828053095c01441af835e0bfc1fb865d0cee188429d800705fe195c1b18707034a2ea4354c0530ea91a0e0468769075e207a1fbc1af05fe0fdc33b80c9000e2b2c15943f7819206bc29d800705fe19746668707034a163422480d7063a39cc43a856710d106be1fb81ae8cef001c15983a50d5117a600e8682835f06bc00c853b000e0bfc6af8707033a06840d287590bd20d8c32180530e4e31fc00d8ba88c870ecc0ef8575102917a600c800b1ada190c5f1877f1b32007433b862704da393c2ee8e31009e09ac65185e904191e2e02983630ea91e2611081908eff00643218be30e77007439d4707831e06343d58199032e095c0f981cf058222b40e045238b6e16c4250c25b07e10fde0d7800705fe0acc29b86b1162d095629c84a081471da404680a3055a13bc40f41af8032001c0d78aed04aa0ace29b82b284ab35b412a8d74835f06bc29b83f6828b0074092832302890fde005851b07ee1cda0d7c1af019600646cc83630a460fdc68b800b0a360d8c29a8dab00a609ac3aa8baf0bce3592291c70700a20cd464241af803209540d7864284ab11241b180530e0d06be005858d0a361124739831d05fe2be419a856718fa17242e8852304aa11ec6ae81af1b2d1dee005826c835f21d406f883703e606ba3bccd0d01963622051c2ad0ed2028c046476d88a60cd2017c647005d069e11781a6855f006420482ae8ed308dc229805f0332049c08f475780321024346475580261d2a3a6c31d02ce17323a5c323003a1c8a291c019081a084c34085228e87014c6ca474188920cd239dc3230d051cde1d28e728e3f0ec41cf80dc8dfb113c1d88e728a471bec29145618ac20c2237cc44f0ddf0ebc73946cf880e1b3a291c741060e148c2ce46a388121a8a2f2c8370d8606942f246dd86c60c0a269c3630d6512862508493091e134a36cc1171ac51b3e1d988888d6b0cd41d981df102a1a9c0b7803b06351ace02983028bcb06640ee823103821792250c35f09420d72358c007074a0acc354c5110a7e220a351c5210d1b1c5437d852a81ff036407f83e48d1703e42e94117800e0cd40ef88150766045c0554681803e148221fc43f06390cb621f832c8ce319c46604679803210343944671818e3422337cd6f01963422334cd07018e32fa32eccbf0192357a32dc26b0369190e6c980cb1a1d188632180c90c41195e66380c91b25193666380c71a1d192e6ce80c91995190e31080cb1965189602687288c4706f40d946219992031c68846178d1a1b3a309c1df0a09183e20484071a0918360ff85828c0f10242038c088c0703e406645f380921c8a2f4c2271029179e41b81a5100d17960d486e9043e02722f1ce5507d106a60d4821b0311174e06780cc8b5f06644028196820f) (ReplayFast.packedGroup 6 0x14340c2818300820ccc044808f081e1f7a044c2fb05ca0b740068351004620d413a406980e6141c28882ff071e02241b083f900d10226023836d110d01a6286850705fe10cc3da853f036e05fc28882dd0fca1fac19083050e461bd431f833302ea019c58d840d155e2afc0348087011224623f5c185030601023f2c53f05d60b9417782dd15991ed600c801715450fe629f83f9011e032458b43f9830a060c1a68187007d04be17282dd04dd01ce3f2807305fe072c45687b5025e0fe43f547ed913a008a3f5c00d011e2c5a3f4c04f15751f9e28681810a0e060c1a680f1044610b23f2c07303961f9417f88ad0a1a144429f812f067a19f4006808f16691f9603982ff039622b43da812f07f300341fc851a8f6b0b9416e834f0a721ed23f1c4ff0a0e1f8451184ff0a0e12623f0c2e505ba1f723efc09916490fe617282dd07f21f761378022828f1c4c72281468fb31f5c35c88b701b91f5e211842901b91f460fd81aa893f05940b3849f031d198e0c781910342198a36ac16508d111de23b86d4858f02cc0cd82c7013915861b28560840311e408f40c5840203123e7c1870b6d1f3616d82d907b211a426580270b051b8e161811d10ed104614d84108987130c14e806f1dfa1b8a3e5cd871b12121c6c843dd8f7a054a11cc197047103061ee80c08f8f1f1c5968ad7081a2d223e3c7c7159e102c59747c7880e102456d47c583f620823e1c4c3086105ee0bd81771d96204239cc2530e710dce127837287c3102c10983e10db51af60eb86bc8f83077443e47bd81de03cc26181588e7311cc39c47b99b0a35f42438d7a8f67357c6b384871ab91dae3858dbf1b82102c669470b8ed61c2c66b476b881a10246ea467388b61164237831a840b19cc3b540c1840a03023d7c589080107e616081f901391b161d786c481b3049400880d88ab7110409f81188983156c2ab829f098210421bec53506f91e6625b846d09be03720cfc19f123d1e5e15086e28f171b542da474b809a0d941a2473b87b2155a0cfc661033e100238ec91f061e11b43eb443986f20c3a04bc439012d1c26111818e86870f341a145e9802217a2140c2810cc10936299824c856f11f415b45ed809e31ea082c1050bda0822379c36700b51b6617c8e3c8c870bec43f43678c861a9c1b382030eb11b3e32186c30eb11ace2c386b28d6b162c359c2f91d611aae27c849885270a4c13745ff8c3217fa348c539069519f61d2831a8c97102401a464182ea016415945ed841e048c07945eb80ae0aca2f2ce8f0a0205622bdce751161121617d8764811f192c0478d8e86bf1864767430397fe031c60640b1800e02c2145cd49018e33da047c00b04da192c0478d90841b1614716408f8c96023c6b540e59c76393c34d408f811e004c001864b04d62e942f38d5a811f192c6b5808f01ca192c29b820c811f0394325808f041b08346c3408f81ca1024325800706be356c0f98ba5075a040463d808f0df50a160c781910346070210cc23503b6066a106c0530bc90396325867d01ca356c0f98ba50a5e362c29b878b1b0d03963258d6b04d6363c33e800b000e03946c5851b0b0a3634203860b0bda120424384851b0e22c41ae83ad06c20c2437a86fb0c821d4c33686810a9217ac105820d15860a140dc828a81cb192c6b5826b0cfa002c0138d8d080e356c0f980e516fa15ec080804b0df63014336830281cb07cc33e82ff00d62e9410c857b0646012c50d8c1f01ca117233eccc5018e3432338c53701c519a6297855c8c970f7c32543c7839639b2058c0b106fe072c1e3845c8cbb0804061464b8c9602646ab86710cba0bfc1b3866918ed19c600981f3174119a632e86810e2a1bec383800b1ae6009c6ba436787660cd440a81df0d6a0c6c2378367067919760458d708c97026432e87af074a192c6968db1014637b2325c7af072a002c325826d1ae9197604c86708c9719a46bb462f80a2197a06dc0190e75026604c80db1b3d182600587b08ba71bcc36d435f881200641ad835f06c212042e940e18c3216da04cc0e101b6001c04c8b1d0565174e31788b481c3038406d8d6481c3038406d8d9903e6014c2e984070f6e2eba2e9c1f300a62ebc6d38013003a1a3c39e8daa835f126401140e181b603840f987af0eae0ecc00c8baf011e3212070c1af01b7036c07c85d301c11796204848704d622d472e870f041e38ec34845c180962fda2cfc59f1169125e2ef875687c3185c06c40e181b603e40058007092e03821c5c0130d550386070838b00262ea40f9865c87170384045864b0c9a19f432b80db04d6014c32e81f3175200743a5865f06ca1b5c61183038d66082a070c3e10026005c001800b0e3a036c07c8007019a125c005851b0b0a1c2418180e10c121be419687090016146c2c580070bca17041ca839d108a2be406e81cb0715170637c832d000e0c6c739832b086a17041f285770e1e074471d8e950d070e2c24480dc8bcb2c342f28d668c1307cc60c4303880e2eb40f98d6281c3001c5d38b590606072c22e836101c202021f0c00b0e3a036c07c8007092e0f84005851b0b0a18221f0c00b0a3616142c58797003e1b3c6438c7d07c21a0a367c6cf0016146c2c286d88f2f1e5c2ef87451b511a0e34188888f2f1cf42ef8d970e8b101c346474386ca0c0a39ec4870d5b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c5e6801119d91e5e00c801317011dfe2848ef083d339cc38081e889cb139440f477388921dc620183ff87fe39cc46184e1096e224c06e422d80ae08b2134c29104d11b4627083cb01b91a662738284820b1a6472781048bd3082430b86d1080a189c48f83210bd1185e104861701b11d6e16b82e303c116a600c85a88aeb07d40f082d9035505be1d9816f029215d23a3c231046a05fa2c0c6310a6a3a0442f85810ebd1c7e18d8e73064e114406e471d84ba06aa378c30f123e0f2c140412f86360c741e5812e8c9f0f1426382f7001a0644038864e8dc7131c078466391320642327c29902b118a624785f701ba0f642b74625846e023440f81208c1f361c02b8c1e87a302941e880aa8bdf15cc29f856e8bd712043a34401880235342258e1e880311242268d40855320a407840799ce6230c03c4251892a1002101c20304a20272141c6310a6a15c2102c64505520a0a0eace7f040a07522a6c329063514fe16484628a5b0b6c2314511883219821dfc3a50e02106420a83bf01b9002600481cc8a1b005c31244d98b12107c296446788ca0c0426c43d7897e0f4c06e407787ae01da130c47f04c2119a283c5bb07e113fe0b3877f08d1111e2c68447080513f614882bb013905be1d9816f066913262ba819a8913065c0cc818f031a115616080288867037422286ee88430bd410a811102d507a6730827103d10fe629b83f586f204aa1e8c3d101890fce2f781b50c5207440b943dd88f60f3406e439d889e39ca1c6c4e90add0dfe69b832317210df627384e90aed0dce1358daa86d70a0448f4351873a0372074c6e302e101d60748074869307fc2b942ef99de183c68142eb85c60ba411242e584b23ae216ec0c9083a008a16ac007026203bc037829d07b900260048e84848b138425b8415048a037408886f08083046c090847900810b1e029804b185d0ace063813102350a362648796850f11b422a402380460ffa0cfc3cd07b23a02011c023033d00a60118028850b008c38e428180461f5a13ac0230cc507e601181f884e7008c3ec427180461e62134c02306e5099601182c684ab008c142424580461c7a116c02304a907f601182d483cb008c2f541cd80460aca0e1c023039907060118420830b008c428418380460a1a0c0c023110905fe01181c082eb008c445415b80460a02097c02302b504b601182688257008c1324111804604aa03cc02300f1037601180dc813b008c04e40bd86ee1982043c487045901de03b81fc80e7070c101818c80d30164126404184a604fa016c32909ad008e0208b3b05ca0b743ee802305ee13fc2838069005a12743ff8498805b01cc27f802d0a1a010424a84590e6d01ce03482dd0082008c17b84ff0a220bbc1398463074a15bc739858307e6214a034c53709fe141c096404180460bdc043858d0a3614dc01182f70a99008e0c2818302fe2a6c0208af100d2008c088837f1552005c09780bd02ea2aec00f8073051905fe578812f00460d84039875482232bc403485070a22008c1c98057030102f6011812f00e62bc41b080bd0a7e2c4205ec755153901ce03480230a22141c02388a500e60e4c4438533017901ce023802303022bc2034c5070a22008c1c78af10fc601a41a8838d1d620d22011caf106fa008c088807300322b14039801705d60b9417782dd07f205fc3f3407384e201cc011837d04ea07942028049025e007c2ef86fb030a060c18383210082091213ac37d025e09c400f807300920dac13a84810fc10dae21a873715ed09d616e82e505d60bbc0e9877084e30df427e8aba80e72aa4039837c82ff023c3b94097812e1962011c50d05d60b9428382dd04e2193c5768023044a10cc5788b0509121d6c562402395da05fc57882e505ba09c401188a509122bac13a853f153509d6097838b0dae09d4105417f8c9e0b9416e827100460bac13980c907ea08945768ac5025e05fc0c1848906d6084c582475b881a084c4ea464f8c9e09ca348c8171001193e1a4863f8b120bf4327448984d62c321fcc05711550d460048488869b14c417b851a80e7015c039418180d21222097c02d15c101f62c585cc80670db40194073830a0604244807300f900b60168aec82230b9416e84950fb900b60168111019605fc0c1812f023208dc59d412f805a032c175817f05ba060c097811a835f083c36f416b86ee0c3a097c89b0231021e139864306a100b657b802d05f209cc0978691035d00b631f8181030600b406380f1069a1014107817f0306046408d8227086a1a5a016c63f05d60b94112808715aa0fe4175818505de060c0478ad1005a063c0b581aa87f31d6c0b5c3f915bd034600d81d2810f0b9417582250a0e1434218863f030a05fc0c0818315ee2c14109840b11da1f6c438892101a20b9416e835104de05d401187e915761204043816a8c7f2cd458b83f9169509ce27f8272835f13fc28381ae8a9b09b41a443f982fe060c051845302350df61a485350fee0d421b6c6270bb90d4627f850709321f821a4c4ff0a0e12743f64275841e0d32044c58b06f901a617f82e50a22141c16e8073071e01a41a487dc80d301a403981b706c206140bf8089000e029c55d8aa90d3e2a6a044c5070a220bfc039838f05f60b9416e800d06a21f72034c06900e60b9417781cf0a9a141c28882ff071e) (q (ReplayFast.packedGroup 6 0x247c10385990b2e293c2948a7a840f07dc1dd822b14fe28fc50a8207038908ae322859b142229e451782410456133c25386e109e909862838261023d0806236820087bb0f744f589ed0b2a27ba1eec41707ba29c220bc5990b3629da1eec59714e50d4e1ee83ab018e032c2b6819303a2105c1148352882f031c0658e73086a36640298191036e06c436087131b3e1c4466643dd82da18246d343ab89e2077c40f416d818e0b240c9846302da13e42748353823e069409f414b8d860c7473986f905f21614071814b0ace08c42e482210bae0f7443a861f084e16da0fbca4d13ca166c52f41eb8eb615ca083c0790b91026e16c8170808b065c0cc8107008a00fc04d81f703d50b9e18c88631ce5085e32c85df1cc61bec40641e988de115a0c1c323105d052e173819a821f001c1bc8e610872060c0a5810f11260c941d383a3042e03720c1c18306a607a2178c0071cc210e411f82f108ea0eac06e439d882e10f41fd435987b6001c18d839d025a03741558358893306f434f447f864e10ec18e447180a611a624381470d821b5c348833888cb012c60f445b87520372209c66701b10f6e193843e87af142c43b84ef1ce5097612e887887ab0e1c18643cf803e320a1e0c049002a0bca1c7c6af10010e36205861681ff007c027852105e61b7c38a865301fd0db6390865301b10d5600381cc8673014c32d4333878a03da172c8db05ca086c09e891e862b123406e430186d217ca165c453055a0acc09884ef01d10afe2ad8120857b0b0c41e42bb846e0482152c26b0c160ce2147c72b06521cd434c831a840b01341b2875482ef05dc102424f884a1e2a11cc01d047108ae153822a838b164c0e2424b8496064203ac28f00e907e612781f8852700642d2429185f619c213cc47b0f9909de189827681630bec05842518b1e0942137c5350d8909a625c86d084b711d41eb403b87b600ec32e424b8cc20c543344239803204941b640a7800e029c40c422b840e08aa101c36904f107fe1e7857683cf11bc1ed80dc83ab139c1c641c58fee102c2068de4827718c43394075849612d403a40e18962192429e84a30c29035631980dc816b014c0d9408985761d6c13740438b0e14c428d80e104060a5c2c386190b62096c29882fb05f20bdc17e80b501aa010c21a813b03fe07142ab835502a6022423441538a0214241c7413b84b6161c04e8269057e17fc2e884690a021aaa06ac5310c0a180427184990a0223f205ac33307a61cea021c20300860af414940438b0e186407085b104b6080c14b85310a76164c2f083010396061c1e081530aae07fc04e826909fa0a9415f8edb01aa0bb409d804301f2030404281d504720b2c05a87ad0f3a0a443d040b589ba02d431541d58f4a1e143ca879109ba079c0ea423985fa0bdc6af84091ab1035600585870c3216c42c9811908b608e43d1877d01aa1dda1e0c25b03960bf417b82fb06aa17fc15f817486ab12e424c84fb071d0c0611180e085971e143c687830f020a46232830106a908e63c3879f0f4e1e8c3cd87a902ee137432283c08407161c30c853106be20d417d82fd040608e427882910c0a186c24c429184060d7c41a82fb05fa08e416585310c3215642c385b101c2096c3fc42398bfe12e475342038b0e18642d8835f0a6215641ea883505f20bf4238800b01c2096c23f841303f2180416285bd047907e614882b903f2080c11c447f8a6218642c38121023611fc2dd86010afe09a22ddc5bd105511c623886110bfe16ec11446118972137c06e44138b0e18642d888350826116e17e82f908b611c446e85bb0bfd104e2098610866711ec1994611906a0bf417d835f0c2212e424c46118a6218642ac85870b62038412d8804882718642c385b101c2096c27c86330ba211a21aac4ad08260d5430848058bfe230415f87f985221fe218bc449062d0ce619c820a846308d4118809c892b14e424a835685eb0ddc0b584750cc109361bb82f5049a1ffa383c4610e261c1a201c58d08051ffe330830f079a0a02058c057016200323fdc2f91a391eee11180f48de30704330446789f614dc233407780ee03141ed830e872f0e8c1cb82810de204b433044b385fa163442944af895e32f469e84091aa112be2578cbb081a34ea257c40b080e32da0bec49b06ad05e60be81790f8e1eea255c4ab096612b425788fa896712ac47c84b514cd12ae25584b1096623fa3fcc57f0139119e1d4885e87830f0425584668fef3384672840719b91fd627d850908ad1fbe1b780dc81c3161c07045ff8b0e14c42ff427186ae09c47394245855a114c2c683ef03da09143f7439b872e1c02034c06900b207041cd82f48fe70dd41b783a3025a10fc06e45b58a2a16d2053c3cd07b6029a2a1c5030a851fc61cd835a8fdf224c43a436d86da00c21fcc05707f10d461d783508fdb12fc06e47eb8bbe1d123f2c013002e1f945ac47e988a61cda358c4870d611f963f287b50d861f9e3f3819b03ba1f6a3f3c2350fb51f960098bae8fc7005c5b0474f8c7608d43a740b3816602723f0c1db10f91f6e74e87da8fbf145c3eec1dd0a0a0b140cd47db84aa1f6610f809c8e5b09ac39647d78d8602723dac01300322dda146c083051a15722d0c2fb0b411e663cc8019002e004c5aa47998f322dec0078c028f3300540088b5a8f2f) (ReplayFast.packedGroup 6 0x11c1ef839309ee19cc1488d851b0230746bf81bd0c161524399866501a206ca05bc3a50e6e0c6c29b835706ee02da096c4810002019c1ef8009074a14dc39b84350952137c098804709360c6c281812d0a9a00f40a98d8507d21c3c71d875301a20fca0a9c85f063206646ac412d825a1cda098c4810002019c1ef800906aa0e94320843509be126c25e84b701e204b42a683e91cb631e460e8cc30782342c00f8c78825b019c1ef800909be126c2818501074a0c6c19e800900ce0f7c26f849b096e056a03ac5c310c1011600b801316a5000600080090a6e0e9403383df0e6e12a4023831b064210d432082fb00ea0f8c0e9804506ae137c33980e3079e345203ac3a50a6e12041ab804580ce1cdc1b08001001214dc1d283df0952011c18d83210c8201d402281f31a0d01d61d282ff0e6e0c6c1e98880808b1c8c00f81f318e9000629b83a500ce1cdc21a83550002005c00c801317fe30345ac80450d120fa41f28c2509021014736822306ae0f1407a4045874a019c004853707be1cdc25484350e1a1a5460c81a50089019e1d28537025a0d5c458831b07a61cdc02b806705fe002417d80750726217c27b8901011101d61d28537025a0d5c18d80670e6e11bc03a80c3089e367a096c00900ce01d439b84df0936140c17f83a5063611bc19e81f31abd018e00b836900c503ae271846681a700241d285370ae615bc0aa853e80eb01d406981cc81ab118c0f0857681a70e9473a831b087603ac06a407580ea0e9429b83550c8222c41ab80d3008e015c1b0831b0642309c6428017003e1c8a03ac075074a04dc29b800906aa19040e680571cea0c6c1eb844508760c8407580d501ba0d5c3d7837b098a0d840358d191a26318c6068d091a2a005c135860b00c628b4049893481d713ec00483a50a6e0f4c1ec835b0ae615bc73a84490a7d0356248831480cf0e94739806701aa03ac1bb812d0186113c706412d88de19f2075c06701aa00241d2853706ae1cdc26f817d096e02f46be40d580120e9429b831b0e6e11bc224844501860d5c24680d501b9030e1bd837101b901d61d2853706361cdc22283eb04b60d5a033c07500ce0efc1d2831b0e6e02dc330406780120e9429b80c306b60d5c02b8491091a0c6c39b846f0892019c06ac3d90bdd030e06187368113022442f40c3874a0c6c222843b03fa112429b83a506c200241e981cd008e030c068cd8504d635a2061ce13183a06f40d986bb0e5e217c29f857880eb0e9403a831b0e6e35f405bc12d09d2119a044c53f08c615cc16d875e80eb35f41d2853706ae002439b84df02fa12dc33040098a6e0bec1a5800880cf03741c984df06ad00a617780291c16102c70840298812168a004c3a506361cdc23785370c820024033835707a600a41bd837701ba0cf4137837d09d2153c13f81f3011100a61d2831b0a6e0024033835707a600a442f86330259019e1d2831b0e6e11bc29b84930c5100a61d2831b03ca14dc32083d310da00a4306815303e607aa014c0290321018e05b8140805300241d2831b06aa018c29b864105d620242b9856f0c6a17dc01481e106ae06340d283f680c70e9406a86410a6e0d6c18d8357091e124c39b846f01ba0f642b786350ae6030c1928495033e116442785fd05f617d4014855f00ce078417481e300ae1d6c015832b0aea128421a81e70642120402380cf0bc208ec08c80eb09560d2c0318c3500ea36fc6e98bb7191a005c00d830080eb01d464480d1176901d600b83e280c7314403181bd1bb5018e098828902b2018c03a89a682db38ec0d841598fa61efc3e487d5048e05da098c8e111be232c47388d9048605da033c1d907221f62014c02900cd03562d0813101aa030c1d2873702da122c37182a8826303541d2831b1ce6114422083d3025a0cf206ac0c3074a14dc0f2831b0e6e061423783d3065205b412880d501ba0dec263858101e204c422c40d589ee09bc1be84e905520e4c2bf854f04fe096427e40c3874a056416b82e305c205e407980f5056e0a54150815101860c6c0c283d301aa09fa061c3a5056e14dc320835709260c6c39b80dd07b20cac0cf85730ade3a3c39c81e10bee030c0cc4179874a14dc17d881b045a0c6c39b816d092a0d5c13884b7064a3b4a0b6c31b061605b20acc159074a14dc18d817907360c2c138417982b20e9440d822d0e6e14dc17d816d092a0d5c25b8ed281a3003c068416d8636206c1e9818504b612fc22284e9072617fc2164159874a14dc07980f5056e08b40ac802b098e0d5a0aac3a50a6e0754271857a82a710dc1a481ce826b001c04e83c304a9042e0d081a3013903860d081a304aa088404e406980b20ddc17a82150cc20aac03484308187077c2fd84e30186064c28d80d705fa139408c875d0241030e005816d018617ec2fb851a81870eac0b685e10016001c0fa82c90ada064c28e83530ad2077c2b186090a3617e42f882611b4e080422f85090a02031c06580f9013a09ec1ee817b08fa042c09a891f018609540a9815502f2081c11589f313ee07dc50189fd13ce1f1c26a83bb01c105ee100845f018e032c07c811f02f611bc103822b13e607dc4fc89d9124a280c4e884ad0776133c153864504c508ae323822b0b2a277c29489f0845727d44ff89db124e274c4fd84a5077a0a9c26d8262840f))) (q (q (ReplayFast.packedGroup 6 0x32c419f805304b209ac2f38b73003a31c422580cb09ae010410b403980f2041c088801b023600e45e3802d1bcd00e65e381a7026e0e5426b832102321454065844b04fa0d841b28363187237d43e083af02e2070c07482790071046e00f8d328223041c00d8079067e061415b81f317a601060f9813709ae032c225847f091204440d1815b023604fc02080e8856f007c0f982b6830b041c03c801b030a07cc5f6418585fe007c028830d0896032c46184d703e6061419e430d856e0c1641b81a504d6201a180c44b0196135c10bc875030b13e423e80e8820f35d403c82591b5501e663a87fd1aca163408c8079003e341a03cc21700f2030c6ac40799aca085c0288d590b1a1124083848107f6224c20c807903a5041e2ef8703089239341a2839506c20c5c3308185093e041a10bcd650b1a014410b830104c636d2180c58d00a2085c31782f90dae1b0442983011bb900e601c828c84fb09f4182430b8dae1b0418042719ce60f6c138430184d61a6a0c1c0170305071617f81c483b30ddc0ec40418896010204fc0c7013d08ae1158e6c816f1ed405b417b898a05ea01ec03d0e110bc61ba851085df004c41d425f84be13fa171c2d90e9d0b561b2850c842f022c10b42cb83a2393c1c742b79736006c63842b38e2e2e3a155c2ab16ce007c5c642ab80360074632413b8a6a0cd42bb837d02750a961cf8700813f027c74f42a399ea026467641c58fee07142048df0854309b45c342978092310a14ac051009230f2144c26d17bd09ee1368c9e83ff14d431881ff050509e622582b284eb162c1a6424d822210e2036c04b17e101a61bc806d05e1016602c824d00d1010e2158042817f0e2405f427183a6159c28d4269803a1ab2131c2f910a5098600d80510d59096e204810083cb0be411b81e484b309ac02986c9102e2122108c44d0421094e1358d5684a30e2433042478b1a140427c849d0739091627181d28477022c100415b917e0bdc225815b026d07b617b88528187030c0aa4119889607b406583fe820b0464427811c81b3357408282f71b3208ec11382351ada09b46cd80d9032209540db8831184103666cc8d5d047608d4123810b046e343c6b68227048a365c0f98ba701b2083c10f838d198d08ee6ae81051b3207cc5d382f704a2068c0d08d8707b6066c0f2826d102a07747478d6d1a1e366c63e809d003a08ec00780111842331c09a82d284a306646ae42459aba36640f98585043a091411a82470216088413a8d870b6616fc0a5424789123572122cd990b0a357408282f71b0e12241ed819b04da1be439a81dd00d6070406e810b0cc2187c26382210f9e0a8a121c52f0a2507960cd80a3055a114c0f2800d014213bc312412f825e0c3a120c2231cda07c409e822a82c7088c736842b02c504166c38d7b01b204146cb84071aba366404783670df231f41208d0f009e1edc0f98ba6820b361c6ae8d7b1b3207cc3f28ba701b2023c6b683670d1e1be40a58c7d1b36090421a801b009e148411d8d0f05e61d5c3468227198e1014082424188a6189211dcd5d03360744027884a807b088c73681f1007a08aa116c329063a1cd42278284845710ac199866081b303646c342158ba616a2108c58d05fa032c1f782370806174428d84e30bf620920d4c62d05660b0c11d821b05aa06a2103c6ed020103666c980d91af63574103872b02aa35b45d38d97091206746cc858d00ce09143a68cc71a1e089c10985e882ab0564392847f04d239ca061c449088a10ec20d81550186037206ccd9305fe3574103831d064235b40f98ba710ea140427c84750cea195c065808b1a1e36541088d97042610342d4887b01b108462c48043111e0fea103cd9308923662100c58d0ee5027e22982ad0596027c15941fd81ba0d4418840c1866203020fbc3cb0fd9046e22580cb07f903a6074811a80eb13b403a41f5811e022c04c8dee83d7014c0da41d38b9213342e84139827e04e412981d2820f106408341e78ea20c3a0f2c4530241078e29b835703c30e6422d41d98a6613020eac30f0cc207cc23a833a83a7032c73241cd84260a920cfc5150ae5041e2c681068083032c02084ef026d061620a83270619056e0ad841d019212e4270821082f704a4217829b032105e66b5826b1b2105de14b81ce82b7107406483fc82b3106c2c483fa82ab162429184c50e4904c606e833b0261054e1c0830e826310641ea412d88321ae206ac58310b61942069c5030a1210c4061c325061a0f2c38040c1865e037205ec3750fdd01b602c87f080cf163416e400986660642000c537074a0024000831b0fd239cc22880d307b2019c3ac852d10bd019e1d280011ce61104228831b0fd2034c1ec80dd0a6e0dec13880bd1b0600043f48355074a39cc22084510636034c1ec80dd0a6e0dec1ab84bd04e202f419e868703ca019c00b801917fd019e1aa83a5000239cc220845106361fa406983d901ba14dc1bd8357097a09c405e833d0d0e12ec240864103ca0304033800905f610d42bf83df10a607cc2ae80d504f2030c1078187007e048c09685e31982333c036820a825b10242cf40c38b721642000c1e5000102de62c801116d100061d28537000204b41ab831b0e6e11bc05b81310186113c6c1413180ce14dc1d28009000204b44588737016e0d5c18d83d306c2) (ReplayFast.packedGroup 6 0x545ae406d809e01b2143c7b5050e2f2a1bac191031e04441708802850f1ed40088cea850b2254143891e83d31fd40f4828486e32df40078c0486df012c6214245848a111a1b5c36501b101ce039824286d3104c39f435d84da33321adc26d1b1d0d66047877886af120c349880a86ab1a3c5cc435384da33fa1a6c1b7108507661bb81d886930e142138660868f13e4237849d02b10ce6299837702550c5e1358053090506fe29b8704807f06343d581bf007d055e18b82008163014c0258c3c8057107c736870902ae136419c85890f9e0a7426f802b097a21bc058849c867b0cf43de424589f2137c12240e585e6196413580e4868b087c37f408b890e022a19ec5e51d250c462308e4506210ce6064841f0f750c4600b83650bd61d2a14ac33f052a0c420a9c09902a50cce027804b17e507fe0bf818c80c3018416541d38c62162c0ff85770efe0edc27381d28663328c2038c92865f108c45b432d8c66217a039c389039601944218ec900e606aa182c53907e90206128838903961174076808085cf03b401d8082854b22fc0c883c51ca1097e1be85ce82c70f6c37c873501b9057e15286fd060904a62158e6d03e21c240af822302c604a412f422b8e6a0b9c44988b6840309ac10041fb807a07ea081ce450e26392c375810283f739b4384822b03f61c72060c32d061e198421480c0865b0dd41b780c106d505960b284ca83cf1d7c0f342078026081a045c04d0115034e00180d28263000c09841838036060a195c0030e3100ce007803280f3000c03c423f87360d62024c04f009101a6034823e8457088c11541f5800607d2194c33f00710266001809884bf11ec12f4319881609e218bce710d090c561c284290cc10bd631c846681d7159444140898a6e22c41ad80eb06de02220ecc661061e0bd42a081d8848f032c12341e385ea0ddc330840503c50c460268bf2861b1bb4373418580ae0612182c3db01b90a3601d828c8603013c10b42978036197c04f829685470a8c0478ce8857b0af4711404980a61702019c01b009200ca0f1c3e7085212040f142e786a21c7a103c01b040d0b2e2c586ca806702bc019424d8426102c07f423f800e08fc1bc824d06b90af60478dfc8577000401c42b7803e00745b540758a5e07b42b880750ae509f613e8484855b1f74167427d83be20541d685370a8a171c15e42178cb238ec10b40ad815a00ca13cc21306d909c620585a6812f006c04b425985fa032c3b240978092025a123c44d011a091c27282ba848f11342014097801e025a11dc00f1ccd085e13581b505960bca100c04b0c4507ae025801503d507f6205862083d7399c0a04059800e016421040a3814608dc3b041c396c6007c5ba41a996d2007c159405180a21dd204fc01b0c5d017e04f805e829f31343598c4e8233009c5f541078006354c3598d50813f04641564039807207cc6ab403980720362049c4090a9500e614780388083088c083403980a606a40f9800305f2357c6b2803918320104048c26d1acd00e617c8003035202640f9800d1aca0cb46af805300ba0c7c13680b90f6601ac3b48d670df207f40498039197e10243ab80910bbd024e36c809f029e0f5c45e89311c76398c0f58093068d06a60f98d588123014c422810301221c3c71d8338810f0134020c48706ca01043a48086834f08c41e4413b890e051a03cc3b30275000e001874100f1010600b8040830b0324746416784d6346203cc0791ac904e602980d88117005c2b0407980060ecc40a86cf0ffa077c173817280830d94724874a805b09747474003800200b40018ca7027201e40168003194e01046454079805a000c653858d08920be4758808b0ee100b603c8167005a000c09c8d4c80f3000c0b387fd027237b41478be51c6600b40278dd1061601e435b8cfe82cf000c17c81671b7a37442c688530309059e3fe8041000638cc70381a70802059c6a641a79bda07cc5f287e5003e013c135838b10921b5c34841858476373a0b3c0cb063a230c37781f3067a140423a86748117324c0458ca482a70be402d800c826f0c940a94039997e00646ac40038ffa000c09b8039027207cc6ac81f3040200640648cbe826f000c09c8039026e056e3da8ba30022330a0aac7b5176a004466941398b1a112417c815504e104de00180c90401000e01c8003067e00b409b81f31b8607cc17c80cb001a112c00c81a919b504de1808002808b01145f9800f16d1000e001813703e636da09bc003007204dc6db8bc700f200446734137807204dc3f28d68826f2ecc0098dac825b2ecc0078c2a8237046c3f18bd28237003c0098c408007000c1478003023604b4097847f064a10ca08dc039023601e409b8b61002a2e1a09bc00f0022302a03cc0c900f1046e01c8bbb001e30d2001c003023607cc6ef411b8072385c00987e51779000e01c811b1aca000c182411b8072046c5e987e51775046e01c80131b0504661ca83210a4900b622586ef005904460c787d10321041e07a809b831e1f140c8402d8196112c016847f01d2056c09c809b027d03c6202820f06d901e6147847f00f1030e0ee810a80f33a7420e88bf1d1e193c07840398a4e01e419f803900831124461831d03e601040618247067901062c682f90a36112418e88b30ace15ac2e48167032d00e603c80391922)) (q (ReplayFast.packedGroup 6 0x524244819d025e0c840ca803303ca309a0cac06903ca05241478bae823f04d41198159023e114406e85430d7105ee00383050685042617482e1039e210a00ac1090cf600545ac41098022003c181403f834a037c416803f086e04240ca414980d205240bd8de103ca379a0bdc069019605240478de903ca37ca0a4c14901320d620b7c8c51939052603480a59af207946c14069814a01a41ac8d36814b01a405280991a1502960348d29011e0cd2034c06900060f7c3bc406980d2345a04fc53503be0ab2034c77b028e029403481f3029204bc24483250642067404f8d2d1a5e34d45c684870df21b3c632803304c2304400882731969027e0528149091206740978321064a07cc0bd816f172a354c02986f90d9e0c2c636809f0066004460b8273197505ee0528489033a04bc190832503e601a45c986f90d9e31ac0198c1504e603320b7c1031a3105260a480691a8105266958d430206352a004c0090cc1033e27784eb1ce502de29780d703ba18d43b78ea90612066c1db81d50572138412e40a5814a002c13681470ffa033406783bf0515029668380a502dd01d6052848903460b5c0ee8225033601d40c8857d0aa60752052c00b10a612240d186c300060d2405b4081801609b400381f30d4e077c3fe81a3059e03340ac876f01020524052416f80d235046958d4b02061de203cc1df102a07cc03c824302dd01a603483470002001c19c8d44811314dc09583ad0d3a08840bd80890b720ea40e0406980d20d7c6924069868e14dc0348001000e09f413b812b06c22e44609849918d10d7e1a3835f096601621a1c00706f210e41a181d4810b02141e0435f868e002c003826d0a6e0004148806902560d841af8d1b1a62304413e81f3037a319434f8bc086bf0d1c003853702560d84034800106be09f40f98c1306f60dc46a3437b9aaa31cc24c8b9c86e30d3c6a2435f9a4e358c6918c0f069f182c0de865504010d1e1a3808f0cde02643bc4347800234da19acd2f000634aa198c00101b10cae19f831b80722e7a18cc76d18e9021604282b700362e42039c073017d0c262be876e85cf1e642ef42c38342063208dc04505ae1ad40f98191041e06ac0ee819b044e0b0c08d86de8587006c00f8b9a852b38345e98cf11c2a0c6469f427f8332030c0cd426986be14c422e855d10861874112426586f60dc212ec54f04fd094600d800f105d056616b82c304c902ee39280bb0836000c48f846f123e0a546ad40bb88360564330825101b2097420d866102b20d8424080bb0272392c722830a817702ec12e85e1083619840ac84b9068e000c14a8d5684bb097420d8003123e1c94134829587a607cc19d42698836247c31f869d0a020d1a12ec69d0006372a128c34f081d092e1368dc88493006c63a4037881200da104c2c7009e1b6463a41d983b237320b6c16d0e1d07661b18dd283a71edc09d415384ba00b409e843e827731bc36e8c6a81d721d4409832a81c30fc42ea831c808b011463d40d79d3a05d419a818c80cb07cc09481d903da3a74244833503ba066c03a8235058a15f42c88173083a1dfc19d891e80c30fdc18d40458002000c03081f3008a2dbc6518cad195e323c0328c9503ca1f94636801d071d01960018c8f00c232bc0f98b6f017e01945fc83c318d90116361852f01ae000c0308045069212240d180b78b22058c1c2824b039205d411882651db618ec0ee82cc80cb0be4115838506f9011663b800105f201842978065008a038c6588ca7192e021c5fd404583e614bc06b8001000601842c881e5008a00040a94045808a32645b48c9318ce121c14a826880cb000400180610a5e117410780650336089c10486d70cda02dc0708c83080e0cc464c80530275038617c80e30446325c3ab8c60816f1174107806100ca066c11382090dae1c4c230800103e61a5c21a887507ce140405b814b1962121c65340b788ba072c36180010a5e035c001806103e6164420882350aba1f6c1b080b706121ee2032c0650396117429780d703e6077408580e11132143c1c180ea80c3018435a8c8480c3327c297864308d61b0c1de825702ea02740c6822100c2074a05fc0bf08ba0194124838903960b9c12843c38096003c00e80e487830adc63442c98592042a1dfc12f064e0c9424481a3062a0cd406e863703ba0d440b943bd831e06440e4810a87771f040d583350f550df60d588530392198a0d5c6c30f82027411781aa85d708bc1be41ab8f82042c0cc411182220bac11281ab0f550ece00d8c9a875b142427d80bd025501860d180608757087407081fe828f051c68d43a5800207621bec23302e90cd608581750d99045610980190dbd01e61b38335102a077c03c816f022a176a1a4c349043a14bc0978735064e1b0c06e86ef06fa07740ba878901390e7e35287310321040e029830b090e040a0a3c1471a4e1fec1368d24828f34740008d1f1a3a000c6908053090e051c185439d85f2038a1ccc053009e328a1cac053009e326a1c9c6070f2504fe09f82ed088617321b7c05306dd015e02b8379087200ec03f4391811e35a21c7c05301c9039e2c2819101ce04421c6c0530e590e2e0e086b881cf1764073428d880e01360268742817f01940e5824307120924298828c80e7072c05f807285d70ba4175811082af182c0ab437b8022) (ReplayFast.packedGroup 6 0x240884059800e00fc1ef805901b20054326809900d3040c6b34015800e3592004c065047e1fcc1d186f0800f019400080d900ea01a40328007025e0c9400a80f9001201b4167876f077e0352034c03f0012001c04c81031b55001e0328367000d012622e85b50b720d2c2174007802a03e4032803f07be07cc24481a3001203ac06f806d059e068400080070eb21dbc034400780ca00fc1ef801501f207cc00480eb1126001c03d80010912068c06f850100da0b3c16b8099011e117402482af052901ee0c8801501f20194004806d059e066c1628489034603842da85b90a0a15442b84007807e0f7c03280890002005407c81f30912068c00480eb01be140403682cf03360b140d08099011e001c363807b066601a429a811b0a0901d600a80f91daa00fa036c03f07be01b400a80f900ea087c066406d8912030c01f83df00ca12240d18191036e07cc00a80f9038e0a74040812f064a04f406680f7080a0a0406780a700da02c2053c0650762029a058c06503a200fc377843502da0f92040c03f07be064414e829f038e019424481a3001203840f98099011e005407c80eb0a12224c06f88830b7203dc14a8333074e02c203ac0c30911002e143824d192500260048065002a03e40f9815300160004136836700d3019404c803f011e0f7c00a80f901721ee4068806b07ae224449880fb01fa395a004c00900cb00fc04c808f00ca01a46dd80751b9637240408d63013f0a4408180d8810300fc0478dbb0132001c08180d907f214dc0958113185901d603a8069801607cc034808105122f82040c48900ca14ec040876300d2002c04f826d1b21027e00a801d0912068c0f986c30a7603e40058e2f0ede027c167813504f60744624804f04760502040c069007e023c0058e0104da37fa034c03f07be12240d186c300ca14ec04c808f002a17840348117078602040a48dff1876032415141498bc200fc24481a30d86026408181491c3e310c67980c981921f6a0a4c03f07be05ec60f4117807e0f7c0f98099011e001c5e4810317ae05ec29b812b16ba044e1b0834e80d300fc0f98099011e005403483c317922f745ef810305222f5a034c03f07be023c0348113057a37fc08b8c3a822700fc1ef80990206044c0bd8e1f1c3a045e11a83aa8227311c6248291188501a601f8489034607cc3618099011e20540cd81dd026a042c61d8c4700d2040c62140b788d60eaa040c099007e0054109840b06d207f203ac00b0495019603a822700c901d6040848903461b0c0f988150336077409a8099002a02dc03a8bdb188a0f0c71440b7807e0f7c0cd81dd002a03e406b80cc810300fc04c808f07be002c6dd8dc700b203640818dc904da372a032c03f07be0264047801500ca371c6fd81f317b601d471481030786386c0bd8c4480eb002c1368e2680cb356c297803f07be005407c800b0912068c03280e300ea00f40664075807e023c6ff4065801600fc1ef8853011e01942c88dff007e0f7c00a80f9019a016404080b680cb00fc1ef8489033a07cc04c8015001609b4089811700b2019403a83bd041e17a45f0810317ad045e04c803f011e0f7c00a82a317920af4092801107c1044e005826d0912068c06b80c980d608d40ee863b02b20b32032c00b04da00fc04c83df00b2019467c810319e50196032821901ad02b620581cc813302641c8803e8133026405683311b5d026604c80ad9ad635d4004c03f07be002204ccdaf00a600541948bb3003a00fc0058db70df21cd41368db90e7a04b4008827319a100fe01f80031ad6026400180c91989026603f81f3000600545d2801d00221ff40bc8357009e04e413e8c7a80ff000c6ad403f807e375c01f8dc5007e02b46ec807f022e005404c82bb0df236fc5db8735078609cc61840ad807e002c1368dd680ff36cc01fc03f1b1100f601e8240807f01fc01f877b032901fe000801503e60524089801d000e37946f581f50fca0c8c02982050e4e122461b8361033a072c056807e832b052404c8e0f0292000404c8e03002a07cc089801d007e09ac1e18053187e16bc07281a10fce1e5a0a4c03f001312240d081f3002a03e40a98163022e10a4004821f023f069c08541178c060052089cbc301322f3206fc13d08e60c7201fc03f0ced032e19081608113061c0cc8455032d01a610e800705221b54044403f8d160056034803f002a032c6af403f807e00546ab40c780360c6201fc01500d2037c063803f021e00e4003822b0d72150c3b68d64818f0054034803f01be044c01c80d9018e040c6b3811702121a3c0884117802a037c13a8d648227000401f40df802a023c6ac403f9ab6005600a8069007e045c6c581c903550056089811f008a01a4065814900b2037c08b803f032a11945d28d6b002a0a5c1858d911d12363a0cac0bf1b15044e0a48069018e047c089824303960e24134411380d2045c08985ad1b1d044e03481a5000e077c40a811307a1047e08b8d8b007f01a4065803f023e07946cf411f8ef200fe0a4800700d2065429b812b06c209f429d8117023e00fc60f8ba5093231ea0cac1170292002c6b580d902060d6c6c8411f80d206ac3e086c305c220b409a88c51b1d045e0a48069018e001c147812f09121cd41938127034606840ca8117023d065608b8069032a0794642419580d2)))) (q (q (ReplayFast.packedGroup 6 0x21cc040403f800606ac3d5819d007e0a14040815d00e60c8418783610a3e151c7134073989202545ef403f89f606b40ea402b800601c4020800f1d3a008c01f807700561d8c039821f02161dbc2c8878f00fd01de02c80710082008c007803f01ae000c0f6859101fa0c2402d837703a901660388041001e3a74011803f0d7a030c40a81df00b208f416b82c501f20b9403b831502e603ac1d083b5050101de16b87dd0a6a01fa02cc6a703be205474e811b0776087c0c8809b00f601dc03a8479021a02a41da81f70ffd0106011800f007e3a7402c86bd0432035c04e821f0136231406a403f885600fc020405980060164038802305ee02d404480b901620cec28183d3079a09b4050853702f9025600d80af04a219fc04a40b980060224011800f1d3a059402c807103d2173c05e82d7017102f674e80d7017602ca044c00f1d3a008c11a823701ae022405dc21f00e5022600782350462042c1618089031d02e624482c9033502d602c830f123e108c05e80230143016c07e4059801e01c427c84fb067607c4187805902d60bd202cce9d02ca008c0d680d7046a18f42e5851503ba0162038c00f00460024000807100b604bc192832f0912086437e815f03ca042c140815101e901c60078489034204bc192832f001202d403883b10302028414087ff0336131c07a8075043e046a05ac0030002003c0978325065e122400480231ce602e422c80dd050219842638075043e02d408540b9801e39cc097832509123a7401180cf08a201c405d805d03b6087c06b807381360352038c0010012008c02d400f801e00040fd800f004637243218daf1ace0e941358375041e082c3698e3b185a08046e3400f9aca01cc06c8023058e003c17b8071176604b41368d6701231cf4047c01b003a31d43b6814680e30bdc038407381b2003c17b8dc91b5e01c6081809080d7000402d400f80062edc00180231862003c02582f71bae00f41368db31ace0f0c07280c71a4100f60018dc480470bdc01e826d004607ec6b18073068a359c1f683f9000601ac06c80b90f6601c4001826b020628d43058dd280e3000c3d980b900e100f6001802303f6358c0398dc91bae04dc000827301b213dc1d7839f007a359c05c87b3020601c60358253146a182c6da403d8a6a0cb2011c345002a3a7405f806f00e200f404782db00460fe403f81e70edd01fe0018e2b00d60fb405c87cb02f238bc51a860b1c4d008e74e807103e60d1407e802301120634161811e80e30d140d5406f868a122409b810b04e63ab4037845104660202037c015091204bc01d832f00123a740f98023011201bc07a8eb7010501be07680710cc1008e0c8806f01a9000e03f8141026a008c0018d6a817702a40558055018902d63f0805a811f042c0ff402b821206340c787ab02ee10dc16d871a804701fc011827d000600ac047807f17ea07cc0158003011e008c03f80b50fca099409e8c3a816b013c09d801f0169023e036802280cf17b41ab40238056008c0018c1e804701fc07d813f020a1ff409d8003011e2f8471780bb000616341718067004609540788cf8811f01fc08e80fb05fa033409f8105017609ac185880f1c8a068c04784150282163417180f704aa042c0bf813105320e04041803b061d05060018d8e811f000c48f866106c20e04725833b090211bc04740fb800604fc07d8d78823b00ac00182fd023904fe00182fd06de03341ca411d8c1e003207dc0fb020b07cc03f40fb805601fc09d800305fa03ec5ae8105019a0ada082c7e500061ff410b8be081f701fc3f2813b003a02d63fe807f000604aa015c7fd005501760eb81db013900ae03f813b0006012c015805d016a05e41ab81f3020902d600f80c31941017603f8003027600ac0f980b5037e2f7a015c13f00ba01fc09d8003005616340f98bdf016b012c00e800f042d00ae08e800305fa00ac42980b51bfa055c6fd40b580fe0bf4429826b0276000c10280fb0d821b5c1058201016a083c5ed81b70dd1047605d807f0276000c0f983c317ba055c5ed84b317bd0176025807f0276000c717858d00ba02ec0f982dd004638b45f08cf9080a09e202ec05d000607cc08e413f80063884001807f027607cc1e18bd6827b0bc420e82a5030a0b94075413b8006343209ac21104b2091a095c2171b2104a63e083aa8057000c6ad80d9005602ec00182fd06260334090cd791a1a2e941028c1e823b38045f08205189500ae06c800300a601fc3fe81f3010a07cc015800302f202ec6b5815b05e6393c1588848823708bc119809c822f00746a1411398da102409d410f8346095c0c44105801e2f8207ec2f70019001e00382088083001c02040fb800e0c4207cc007067903de003824481eb001c0f740e9800e03a2079c007020903be00382be81d7001c15440e1800e11da011c0070045037e00382d281ab001c74940d1800e093a066c0071c79032600386d88187001c24240b1800e0b7a053c0070239026600380f2811f001c1fe4081800e048203dc00701dd01d600380f4801b001c006406d800e1682032c13f1d7100de00c803680b318e412f4043802e080a01fc0430251005600385da80133a7c003c009007e023c0038d588013001c04c803f001203640818d670ef60052004c05900ca00541168007047e043c1cd83970212) (q (ReplayFast.packedGroup 6 0xda020c015017d00de00c8d6a806300646f0402b824a1b943a4803080471224097819d0195006600c804f00a6008c003804703e6003c63d80030d4e231413e80fd033a37dc5eb8e190c963502011c019000e014c0278e1f04fa327a00ccd8f000e00ac2d681a5174a008c007804104b6001c015808d03a216b40d281a3046e008c00780410812006400686f50df61bdc71d866b1cb606d41f2826b086a029c09182ed00ca169c03e820c805701240168023001e01040158085064600da015c04d0dae0124011800f0082102400388150056089c40087b71a950136024802d0046003c020840900320bfc23086b706fe0c1a024c02d0046003c02084090032001c5c8804917ba084c07f8b6b04fa00ac5eb86b117c1012601680410046001c1488bd7009202dc5ae4049801e102400382d5011602140158be08083000c6c440238006003c00380231bf20bdc0f98bd904da00447128217003605bc08b402d83e6001a011c0231af100ae29a86310b161a9c40a81df118a0864309810b05060ef430e81f90c01008e17b826d000e07cc00780231b22040c185802b17ae1adc71d80111a82196446283b28057040c185826b17ae06d435b81d1011a3502011c00703e60034061802b04d6008c40786bf036606d40db81d10322015c046820f04ca0214241402b800e030c0f9800f17c23284008801b0255008e727800703e6003c135820b0426008c1488bdc8047001c061800f0022085c00d8c7a801f00ac0018023001e00b415d82f9001a2e0408182a1171100ae003800f005a00f407e80470912003409781270056010410b8ccd05f209b46674041801a007400d8c530146318201ec0790d9d008e003800f005a03f40238489001a04bc093802b05760be40118b7f06a633fc68080a3042e007465c402d800600ac00782bb000e008c0068367005a33ec5bf8ceb18b6013c00d87eb19fa1a3c10b8d00805b000c0068cc900a6001c007836700560aec0068cc318aa2ddc191826100361c8c2438ccd06c6333c35a8cca8057003c15d8007001a1f94661800f001a00ac17c835c8057008c06c8003001a33240818cce80470004007c00d1989001e006800f1ab6001c6b380230002036401c8155176a370c047838e8047356c1988003005a00ac0038d6704d6008c00c8d5b00a61aa45db80c904920d5a016c0030046001c6b38d5b0002036416386a91abd00ae15d8d5a8047003465f40079ab600ac06c8007004600b4026803900a6134c01e8bb9186603241038c74807b356c35a8d64805b003c6ad84f31b85008e001800f001a356c347876a800f000c007800d1ab636fc003868f0e15001e001800d1ab600ac0038039176e003c6df81551bae1ad40ec808f0e51003e6ad800f1ac6008c109828f05ee003400080d91aca09b46b3838d069a0442011c003001a0bdc66b800101b2040c6b3826d19b5003e001800d001e335c66a80010d1e01a406c400f801e008c6e48003013e3712013c00101b2014c00880908047000c17b828f0046009c00080d90bc2040c0738bb7041e004404783168047000c00080d90206375a007c69d1acd0036016802308ca000c0118d89007a003403887e50046003c17d80c3174a0c8c6c78c7b0a6e006c071830d1b19003e01e8023174a00f400680710fca003c0028e41004600b4177836b183d003e016803d004600340078d8f174a036400d8121118a31ea016c02d068a06ac006402d807a008c0068041005a021435e87db0432363a020c2e1043e053406a402d801a00b412a800d04361f5a016c2db05b2003401680670a020eac111842505ae03840688519009100b601e800d005a037c02f81a3021601041118e6d078e035404c800d0fbe130a020c00d005a037c02f810b0346068401e8023001e01040c38067010a3ab4066805500ba145c05583a1076a1a0c3ee4067801a008c01e80710fca35ac011800d1b1e08c4165821902f2019a038c023001e35e202fc00d032e0034007802d0e12010410d80df00be0b043eb405f801a01660ee80b28083000c04c834100f500b601e802d001900f60f9800c80470aec006803d001a03240208059001e008c6c1405980060034007812903561b0c06f821f029a071c0998075085a140c25f8554802f005c0d44041801a032402c804100b7321400d8bae80b3016400687e500da002402387eb01b21c9c1b180411b4e0f1c6d14059800600346cf804183ca008e361815300820b5c06f802280831b0c118827e8047035c01180bb013900ce0cc819d0336074404b86a1006500fe19b81b4807b002400780010de5008e17081cf021d005e00e82b280270d545ce400d9ab60cc46ad8023002e004c01e805305f20cac006872700360c7a009c013065500f66ad8017007a31d40648c18807b008c1b18d5b0652014c17c8d57173e358400d80e51ace0b446b240178006008c6ad8017009600ac06c8365007a1c9c00e814700be375c14680871ac61a3c6b3403d9ab60c6c015c0011ab5008e6ac800f801e07cc01182f7051e00f46e48c2d1b5e09b40258d670616040c38980d90182078c17a400f801e3a7401180710082016401581ab077603f410f87ab0322026c3b181b700ea10a4211803f00b61e3c0f0819e807f000c0d587ab0ec6327c02781d1032606c435d872f007e14dc0f0856f0452) (ReplayFast.packedGroup 5 0xb462e8b6f006a31b2016c02916ca040437b800f1cb600d41f28c71086a052a014c00316ce315c647864b18c9004e001805f033607440058019033200340ce802100221ed40278013055600b429085dd0df6189c0148031005e102419a80db178500be6718c0116f201b42d58cde8053002c00680110f6a148437d87150a56010a009c199001a06740088013006600a2009c003002200343da80210332005c2c9802f033a004c0cd81d1005a2f9c0de80288027013c0cd81d10a961a3436085210d0206d400d826b002500be0068011004206643da819b03a2013c01c876700620674014c029005d00e6001801f0036070c2048b94805f013c3da802f05ce1a0400d8b568063000c01981bd17ce10245c1402f80061bec3da8031005e0c8c60b829317f900c60018b550eae2d7a017c145001d00a60cd801703ba0eaa00bc003001a008400887b5006200e40278049002e00a425781bd003e0e4c03684d101b1005e027819b03a2014c1038003009e00bc5f38b81172a06f400f8679002e01b402b402f809e1ed43f587450e0e1a040e1866b0cca19b439f8b9704261b6c2d381b5037206ec2ce82a7005d014e00187b500a62e645c2816917d1014e02782068093000c02787b5038a0aac29086fb00861fac672825b1789010e001804f040e2f0a01cc00300620034010801119060ad401c804316ce1edc6324043801e000c1098049037a010c03681130f6e2d92024cb7106da31ba021cb5306da2fba018c003001a066c0e880110f6a00b415a80310073011c0044031800606c436084610a9604045b7402d80061ed402787670362007c00d81c30d82024c5ca4025806e03bc0678ead02e10086751802104c600da010c199002214541e4817502160ef444c829b0ab2066c02a8036803b018c021802503d50066032805e802f000c60b87b716bd004615d803680170034033800b001e3372005c05f014a35a400e805f00220084005805300320be42388367002e0bcc3298d0b024a09c46c287b11b01007602f803100160cfc016801d00162efc5e7803917a20064238839d0a6a2f5201cc0ad003213cc5ea402d80be002c19f8bd3003b00e401b400b80ba012402e800b005a07cc69c8bcb003a07cc0068019050e1a3c1b38e090602324a02ec00b1bc60a446f3400b80ba0124005802d80320794703400b800601247018e051a72003400c800f005a0d9c005404980020062018c0490062019e0018d7c8063017c6c180311ad2014c35a84691b0901961b3803680c3002401b405f800e355a024c04901b101760248de280af000c5f3836317c501562b28060809b001c6d940498002))) (q (q (ReplayFast.packedGroup 4 0x1ae41c380e9084e1f0c0418747178e01bc00480471982008c6844005806e01ac0044001806e000c02f800b0032004c00280010022003400b8045003a007c00d8b95046e2faa00ec003009e089c3da801d180e33840d7845c803b089c001804f0f6a35bc001865f0dae1b6c36f8217041e11740a740178006017c00580190026005c0008d9c800b000c00b800100220034025801d000a32a468180af064608e46a782371c6d0016002800d0002000c0078ce0800b00340088001002e007402280af0036012c1138005022a0082002c00d00221ed40008017003a011400280af00960086001832304720cd411b8df2800b02bc00d804b044e085c36f8005041e050c015810705d6062c0ce8182803b000c17c822717ce2e0400e802102322fa2010c003042a2f0a00ec321063a000c13185c517d5005e19880030022000400687b5002e0d8c0288ba8802f000c63f400180020034008801d008a1ed409c80210812125c00b805b046e074a010c00f18ad0076006801d001e330200ec00d00221ed4351801f00362e2c11b8bae802f10245d584d301b1004e00c805f001a00440cc81a3004a00dc02f800b00320664006819d004200440cd81d1002e004c014802d003a1024007401d80061ed462e8ca916de31b400e814517f201b41cc402d8006) (ReplayFast.packedGroup 3 0x3740b1826f001e2f1c008803e801f006419080050016066c00a81f30026066400b80f303a20674023801b001e00fc0b081668037006419080050016066c00a81f30026066400b80f3033a011c699816119cd00660978036802f049c468891e8027068c244400580162054002400b801600f401b401184d62ec2005c003006e002c002801109120684020875900de00240238193034604bc01d8327044e13241a886b9070e1f0c04181b70e8e05fc3b783730771004624481a100821d640c9812f064a0c9c26483af07160d42005c005000600dc097848900de049c0d080410eb2064c01d832703e613241d7835104ce)) (q (ReplayFast.packedGroup 2 0xdc1168bb319a209b40138d668007000c0008005009900260008005000e36da002c005001600240c88221043a01640cd40098016205401b800900d6002c002821d079205fa002c00d00c200dc00c832701a6001400a800b033200ec0cd81f3002607440208763008e01640ee81c704aa083c14c8083070e) (ReplayFast.packedGroup 0 0x82f7000a0024001800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24896 : (runProg 6 (evenMask 217) (s24896,get4 s24896 0) p24896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h52 h57 h66 h67 h77 h82 h85 h89 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4908,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1244 96),Z5649,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2134,(R Z6906 u89 89),Z2134,Z2134⟩,⟨Z3153,(R Z7740 u35 35),Z3153,Z3153⟩⟩,⟨⟨(R Z298 u66 66),Z4996,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1522 32),Z5859,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z7077 u13 13) u77 77),Z2295,Z2295⟩,Z3384⟩,⟨⟨Z531,Z5189,Z531,Z531⟩,⟨Z1723,(R (R Z6324 u13 13) u77 77),Z1723,Z1723⟩,⟨(R u112 Z2477 112),Z7271,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3668⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5379,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1963,Z6757,Z1963,Z1963⟩,⟨(R u119 Z2876 119),(R (R Z7450 u13 13) u77 77),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4216⟩⟩,⟨⟨⟨Z141,Z4932,Z141,Z141⟩,⟨(R u82 Z1351 82),Z5713,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2176,(R (R Z6938 u13 13) u77 77),Z2176,Z2176⟩,⟨Z3206,(R Z7775 u35 35),Z3206,Z3206⟩⟩,⟨⟨Z342,Z5016,Z342,Z342⟩,⟨(R u96 Z1561 96),Z6020,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2347 u77 77),(R Z7144 u35 35),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3437⟩,⟨⟨(R Z564 u67 67),Z5240,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1818,(R (R Z6500 u35 35) u89 89),Z1818,Z1818⟩,⟨(R u52 (R u51 Z2635 51) 52),(R Z7325 u19 19),(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩,Z3756⟩,⟨⟨(R u82 Z1016 82),Z5463,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u119 Z2013 119),(R (R (R Z6782 u13 13) u77 77) u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2976,(R (R Z7473 u13 13) u77 77),Z2976,Z2976⟩,Z4620⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4948,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),Z5751,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2224,(R Z6999 u59 59),Z2224,Z2224⟩,Z3264⟩,⟨⟨Z403,Z5046,Z403,Z403⟩,⟨(R u96 Z1603 96),(R Z6120 u19 19),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7191 u13 13) u77 77) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3524⟩,⟨⟨Z671,Z5275,Z671,Z671⟩,⟨Z1873,Z6604,Z1873,Z1873⟩,⟨Z2750,(R Z7362 u35 35),Z2750,Z2750⟩,Z3849⟩,⟨⟨(R u82 Z1133 82),Z5543,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2041 48),(R (R Z6830 u35 35) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3037,(R Z7594 u19 19),Z3037,Z3037⟩,Z4773⟩⟩,⟨⟨⟨Z261,Z4974,Z261,Z261⟩,⟨(R u96 Z1458 96),Z5788,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R Z7051 u59 59),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3326⟩,⟨⟨Z491,Z5091,Z491,Z491⟩,⟨(R u96 Z1648 96),(R (R Z6234 u13 13) u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R Z7241 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3579⟩,⟨⟨Z742,Z5346,Z742,Z742⟩,⟨Z1924,(R Z6729 u59 59),Z1924,Z1924⟩,⟨(R u119 Z2821 119),(R (R (R Z7418 u13 13) u19 19) u77 77),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3876⟩,⟨⟨(R Z1195 u85 85),Z5611,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2084,(R Z6855 u35 35),Z2084,Z2084⟩,⟨Z3105,(R (R Z7688 u35 35) u89 89),Z3105,Z3105⟩,Z4850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4913,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5665,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z6914,Z2145,Z2145⟩,⟨Z3158,Z7747,Z3158,Z3158⟩⟩,⟨⟨Z306,Z5001,Z306,Z306⟩,⟨(R u32 Z1532 32),Z5866,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2318 u13 13),(R Z7097 u19 19),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3394⟩,⟨⟨Z541,Z5196,Z541,Z541⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z6342 u13 13) u59 59) u77 77),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R (R Z7296 u13 13) u77 77) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3677⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5394,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1969,Z6763,Z1969,Z1969⟩,⟨(R u113 Z2927 113),(R (R (R Z7454 u13 13) u35 35) u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4236⟩⟩,⟨⟨⟨Z153,Z4936,Z153,Z153⟩,⟨Z1363,Z5720,Z1363,Z1363⟩,⟨Z2180,(R (R Z6945 u13 13) u77 77),Z2180,Z2180⟩,⟨Z3211,(R Z7790 u35 35),Z3211,Z3211⟩⟩,⟨⟨(R Z351 u67 67),Z5020,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1575 32),(R (R Z6042 u13 13) u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z7153,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3455⟩,⟨⟨Z581,Z5247,Z581,Z581⟩,⟨Z1848,(R Z6532 u89 89),Z1848,Z1848⟩,⟨(R u52 Z2645 52),(R Z7343 u89 89),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3761⟩,⟨⟨(R u82 Z1029 82),Z5480,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u119 Z2017 119),(R (R Z6786 u13 13) u77 77),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2984,(R (R Z7487 u13 13) u77 77),Z2984,Z2984⟩,Z4692⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4952,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1426 32),Z5759,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,(R (R Z7007 u35 35) u59 59),Z2229,Z2229⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u65 Z441 65),Z5057,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1607 96),(R (R Z6176 u13 13) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),(R (R Z7195 u13 13) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3531⟩,⟨⟨(R Z695 u13 13),Z5303,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1899,Z6641,Z1899,Z1899⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7368 u35 35) u59 59),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3860⟩,⟨⟨(R u82 Z1139 82),Z5548,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u48 Z2050 48),(R Z6839 u35 35),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u115 115),(R (R (R Z7603 u19 19) u35 35) u59 59),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4801⟩⟩,⟨⟨⟨Z270,Z4979,Z270,Z270⟩,⟨(R u21 Z1481 21),Z5801,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2259 48),(R Z7059 u35 35),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3333⟩,⟨⟨Z498,Z5101,Z498,Z498⟩,⟨(R u96 Z1652 96),(R Z6288 u59 59),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R Z7248 u35 35),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3615⟩,⟨⟨Z749,Z5358,Z749,Z749⟩,⟨Z1943,Z6738,Z1943,Z1943⟩,⟨(R u119 Z2828 119),(R (R (R Z7434 u13 13) u77 77) u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3885⟩,⟨⟨(R u32 Z1209 32),Z5624,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6866,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R (R Z7698 u35 35) u89 89),Z3121,Z3121⟩,Z4855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4924,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1311,Z5690,Z1311,Z1311⟩,⟨Z2159,(R Z6921 u89 89),Z2159,Z2159⟩,⟨Z3179,Z7760,Z3179,Z3179⟩⟩,⟨⟨Z319,Z5007,Z319,Z319⟩,⟨(R u96 Z1546 96),Z5870,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,(R (R Z7126 u59 59) u89 89),Z2332,Z2332⟩,Z3418⟩,⟨⟨Z548,Z5211,Z548,Z548⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6414 u19 19) u35 35),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2485 112),(R (R Z7300 u13 13) u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3703⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5410,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1974,(R Z6770 u35 35),Z1974,Z1974⟩,⟨(R Z2942 u89 89),(R (R (R Z7460 u13 13) u35 35) u77 77),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4288⟩⟩,⟨⟨⟨Z163,Z4940,Z163,Z163⟩,⟨Z1395,Z5743,Z1395,Z1395⟩,⟨Z2185,(R Z6964 u19 19),Z2185,Z2185⟩,⟨(R u119 Z3248 119),Z7802,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z356,Z5030,Z356,Z356⟩,⟨(R u32 Z1579 32),(R Z6068 u35 35),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R Z7172 u59 59),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3462⟩,⟨⟨Z593,Z5263,Z593,Z593⟩,⟨Z1859,Z6560,Z1859,Z1859⟩,⟨(R u113 Z2712 113),(R Z7348 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3813⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5511,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2021,(R (R Z6792 u13 13) u77 77),Z2021,Z2021⟩,⟨(R Z2993 u114 114),(R (R Z7580 u19 19) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4740⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4966,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1444 96),Z5776,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,(R Z7034 u59 59),Z2233,Z2233⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z470,Z5063,Z470,Z470⟩,⟨(R u32 Z1629 32),Z6194,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R (R Z7216 u19 19) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3555⟩,⟨⟨Z716,Z5309,Z716,Z716⟩,⟨Z1906,(R Z6684 u59 59),Z1906,Z1906⟩,⟨Z2775,Z7380,Z2775,Z2775⟩,Z3868⟩,⟨⟨Z1148,Z5595,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z6845,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3051 u115 115),(R (R Z7610 u19 19) u59 59),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4808⟩⟩,⟨⟨⟨Z282,Z4984,Z282,Z282⟩,⟨(R (R Z1514 u85 85) u89 89),Z5820,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R Z7066 u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3341⟩,⟨⟨(R Z507 u66 66),Z5139,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1656 96),(R (R Z6310 u13 13) u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R Z7255 u59 59),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3620⟩,⟨⟨(R Z774 u77 77),Z5368,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1953,Z6743,Z1953,Z1953⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R (R Z7439 u13 13) u77 77) u89 89),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z4060⟩,⟨⟨(R u32 Z1221 32),Z5634,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2119,(R (R Z6886 u13 13) u77 77),Z2119,Z2119⟩,⟨Z3132,(R Z7715 u89 89),Z3132,Z3132⟩,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4928,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1333 u18 18),Z5708,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2167,(R (R (R Z6933 u13 13) u19 19) u77 77),Z2167,Z2167⟩,⟨Z3189,(R Z7769 u35 35),Z3189,Z3189⟩⟩,⟨⟨Z326,Z5012,Z326,Z326⟩,⟨(R u96 Z1557 96),Z5956,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u77 77),Z7136,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3427⟩,⟨⟨(R Z559 u67 67),Z5228,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1813 u67 67),(R Z6432 u19 19),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2518 113),(R (R Z7306 u13 13) u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3710⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5455,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2006 119),Z6776,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2962,(R (R (R Z7466 u13 13) u59 59) u77 77),Z2962,Z2962⟩,Z4536⟩⟩,⟨⟨⟨Z185,Z4944,Z185,Z185⟩,⟨(R Z1407 u89 89),Z5747,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2202,(R (R Z6990 u59 59) u89 89),Z2202,Z2202⟩,(R u119 Z3254 119)⟩,⟨⟨Z377,Z5035,Z377,Z377⟩,⟨(R u96 Z1599 96),Z6092,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z7180,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3512⟩,⟨⟨Z613,Z5268,Z613,Z613⟩,⟨(R Z1868 u116 116),(R Z6592 u35 35),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2724 113),Z7354,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3829⟩,⟨⟨(R u21 Z1099 21),Z5539,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u48 Z2032 48),(R Z6813 u19 19),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2998 u114 114),(R (R Z7587 u19 19) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4759⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4970,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1451 96),Z5783,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,Z7043,Z2238,Z2238⟩,Z3321⟩,⟨⟨(R Z483 u9 9),Z5073,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1644 96),Z6216,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),(R Z7224 u19 19),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3561⟩,⟨⟨(R Z721 u77 77),Z5337,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1919,(R (R Z6716 u13 13) u77 77),Z1919,Z1919⟩,⟨(R Z2782 u114 114),(R (R (R Z7413 u13 13) u19 19) u77 77),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3872⟩,⟨⟨(R u119 Z1181 119),Z5605,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2073 112),(R Z6849 u35 35),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3082,(R Z7617 u19 19),Z3082,Z3082⟩,Z4827⟩⟩,⟨⟨⟨Z293,Z4991,Z293,Z293⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5844,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z7072 u13 13) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3359⟩,⟨⟨Z512,Z5158,Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6318 u13 13) u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2473 112),(R Z7264 u35 35),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3639⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5374,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1957,(R Z6753 u89 89),Z1957,Z1957⟩,⟨Z2840,(R (R (R Z7444 u13 13) u35 35) u77 77),Z2840,Z2840⟩,Z4124⟩,⟨⟨(R u96 Z1236 96),Z5644,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2128,Z6894,Z2128,Z2128⟩,⟨Z3144,(R Z7734 u35 35),Z3144,Z3144⟩,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4909,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1245 96),Z5650,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2135,Z6907,Z2135,Z2135⟩,⟨Z3155,Z7741,Z3155,Z3155⟩⟩,⟨⟨(R Z299 u66 66),Z4997,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1523 32),Z5863,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2303,(R (R Z7079 u13 13) u77 77),Z2303,Z2303⟩,Z3385⟩,⟨⟨(R Z534 u9 9),Z5192,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6330 u13 13) u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z7273,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3670⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5380,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1966,Z6759,Z1966,Z1966⟩,⟨(R Z2892 u116 116),(R (R (R Z7451 u13 13) u59 59) u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4220⟩⟩,⟨⟨⟨Z146,Z4933,Z146,Z146⟩,⟨(R u82 Z1353 82),Z5714,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2177,(R (R Z6939 u13 13) u77 77),Z2177,Z2177⟩,⟨Z3207,(R Z7779 u35 35),Z3207,Z3207⟩⟩,⟨⟨Z346,Z5017,Z346,Z346⟩,⟨Z1570,Z6034,Z1570,Z1570⟩,⟨Z2348,Z7145,Z2348,Z2348⟩,Z3451⟩,⟨⟨Z565,Z5243,Z565,Z565⟩,⟨(R u52 Z1834 52),(R Z6504 u89 89),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R u51 Z2636 51) 52),(R Z7327 u19 19),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,Z3758⟩,⟨⟨(R u82 Z1017 82),Z5464,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2014,(R (R Z6783 u13 13) u77 77),Z2014,Z2014⟩,⟨Z2978,(R (R (R Z7481 u13 13) u59 59) u77 77),Z2978,Z2978⟩,Z4652⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4949,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1418 32),Z5752,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2225,(R Z7001 u35 35),Z2225,Z2225⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z404,Z5053,Z404,Z404⟩,⟨(R u96 Z1604 96),(R Z6133 u35 35),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),(R (R Z7192 u13 13) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3525⟩,⟨⟨(R Z692 u13 13),Z5284,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6620,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2754,(R Z7363 u35 35),Z2754,Z2754⟩,Z3854⟩,⟨⟨(R u82 Z1134 82),Z5544,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u48 Z2044 48),(R Z6832 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3038,(R (R Z7595 u19 19) u59 59),Z3038,Z3038⟩,Z4779⟩⟩,⟨⟨⟨Z262,Z4976,Z262,Z262⟩,⟨Z1466,Z5798,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R (R Z7053 u13 13) u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3327⟩,⟨⟨Z492,Z5093,Z492,Z492⟩,⟨(R u96 Z1649 96),(R Z6244 u19 19),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),(R Z7243 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3589⟩,⟨⟨Z744,Z5353,Z744,Z744⟩,⟨Z1930,Z6731,Z1930,Z1930⟩,⟨(R u119 Z2822 119),(R (R (R Z7420 u13 13) u19 19) u77 77),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3878⟩,⟨⟨Z1201,Z5612,Z1201,Z1201⟩,⟨(R (R Z2105 u9 9) u33 33),Z6856,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3108,(R Z7689 u89 89),Z3108,Z3108⟩,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4921,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5666,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R Z6915 u59 59),Z2146,Z2146⟩,⟨Z3163,Z7749,Z3163,Z3163⟩⟩,⟨⟨Z308,Z5002,Z308,Z308⟩,⟨(R u32 Z1533 32),Z5867,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2319 u13 13),(R Z7099 u19 19),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3395⟩,⟨⟨Z542,Z5197,Z542,Z542⟩,⟨Z1749,(R (R (R Z6344 u13 13) u59 59) u77 77),Z1749,Z1749⟩,⟨(R u112 Z2482 112),(R (R Z7297 u13 13) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3697⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5397,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1970,(R (R Z6764 u13 13) u77 77),Z1970,Z1970⟩,⟨(R u113 Z2930 113),(R (R (R Z7456 u13 13) u35 35) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4240⟩⟩,⟨⟨⟨Z154,Z4937,Z154,Z154⟩,⟨(R Z1381 u19 19),Z5727,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2182,(R (R Z6960 u19 19) u89 89),Z2182,Z2182⟩,⟨(R (R Z3233 u55 55) u59 59),(R (R Z7794 u35 35) u59 59),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨(R Z352 u67 67),Z5021,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1576 32),(R (R Z6043 u13 13) u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z7155,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3456⟩,⟨⟨Z588,Z5256,Z588,Z588⟩,⟨Z1851,(R Z6536 u35 35),Z1851,Z1851⟩,⟨(R u52 Z2646 52),(R (R Z7344 u35 35) u89 89),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3763⟩,⟨⟨(R Z1040 u116 116),Z5501,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2018,(R (R Z6788 u13 13) u77 77),Z2018,Z2018⟩,⟨Z2985,(R (R (R Z7488 u13 13) u59 59) u77 77),Z2985,Z2985⟩,Z4720⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4956,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1431 32),Z5760,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,(R Z7008 u35 35),Z2230,Z2230⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u65 Z447 65),Z5058,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1608 96),(R Z6182 u19 19),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,(R (R Z7197 u13 13) u77 77),Z2401,Z2401⟩,Z3533⟩,⟨⟨Z697,Z5305,Z697,Z697⟩,⟨Z1900,(R Z6646 u59 59),Z1900,Z1900⟩,⟨Z2768,(R Z7369 u35 35),Z2768,Z2768⟩,Z3861⟩,⟨⟨(R u82 Z1140 82),Z5583,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u112 Z2058 112),Z6840,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u115 115),(R (R Z7604 u19 19) u35 35),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4802⟩⟩,⟨⟨⟨Z276,Z4980,Z276,Z276⟩,⟨(R u21 Z1484 21),Z5813,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2261 48),Z7060,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3335⟩,⟨⟨Z501,Z5104,Z501,Z501⟩,⟨(R u96 Z1653 96),(R (R (R Z6298 u13 13) u19 19) u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),Z7249,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3616⟩,⟨⟨(R Z771 u77 77),Z5360,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1948,(R Z6739 u35 35),Z1948,Z1948⟩,⟨(R u119 Z2829 119),(R (R (R (R Z7435 u13 13) u35 35) u77 77) u89 89),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3886⟩,⟨⟨(R u32 Z1212 32),Z5625,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,(R Z6867 u59 59),Z2110,Z2110⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7705 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4925,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1317,Z5704,Z1317,Z1317⟩,⟨Z2162,(R Z6923 u35 35),Z2162,Z2162⟩,⟨Z3181,(R Z7761 u59 59),Z3181,Z3181⟩⟩,⟨⟨Z320,Z5009,Z320,Z320⟩,⟨(R u96 Z1547 96),Z5871,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,Z7129,Z2335,Z2335⟩,Z3420⟩,⟨⟨Z550,Z5212,Z550,Z550⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6416 u19 19) u35 35),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2487 112),(R (R Z7302 u13 13) u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3704⟩,⟨⟨Z967,Z5411,Z967,Z967⟩,⟨Z1976,Z6771,Z1976,Z1976⟩,⟨Z2946,(R (R Z7461 u13 13) u77 77),Z2946,Z2946⟩,Z4384⟩⟩,⟨⟨⟨Z164,Z4941,Z164,Z164⟩,⟨Z1403,Z5744,Z1403,Z1403⟩,⟨Z2188,(R Z6966 u19 19),Z2188,Z2188⟩,⟨(R u119 Z3251 119),(R Z7817 u59 59),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z357,Z5031,Z357,Z357⟩,⟨(R u32 Z1580 32),Z6074,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R (R Z7173 u13 13) u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3464⟩,⟨⟨Z595,Z5264,Z595,Z595⟩,⟨(R Z1865 u116 116),(R Z6572 u35 35),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2713 113),(R (R Z7351 u59 59) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3817⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5534,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u119 Z2022 119),(R (R Z6807 u19 19) u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2994 u114 114),(R (R Z7581 u19 19) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4742⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4967,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1445 96),Z5779,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2235,Z7037,Z2235,Z2235⟩,Z3317⟩,⟨⟨Z471,Z5066,Z471,Z471⟩,⟨(R u32 Z1633 32),Z6196,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R Z7217 u19 19),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3557⟩,⟨⟨(R Z718 u77 77),Z5310,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1911,Z6713,Z1911,Z1911⟩,⟨Z2776,Z7382,Z2776,Z2776⟩,Z3869⟩,⟨⟨(R u21 Z1162 21),Z5596,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2067 112),(R Z6846 u59 59),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3068,(R Z7613 u19 19),Z3068,Z3068⟩,Z4810⟩⟩,⟨⟨⟨Z283,Z4985,Z283,Z283⟩,⟨(R (R Z1515 u77 77) u89 89),Z5821,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2275 112),Z7067,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3351⟩,⟨⟨(R Z509 u66 66),Z5143,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1657 96),(R (R Z6311 u13 13) u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R Z7257 u35 35),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3632⟩,⟨⟨Z775,Z5371,Z775,Z775⟩,⟨Z1954,(R Z6746 u59 59),Z1954,Z1954⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R (R Z7441 u13 13) u77 77) u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z4068⟩,⟨⟨(R u96 Z1229 96),Z5635,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,Z6891,Z2121,Z2121⟩,⟨Z3133,(R (R Z7716 u59 59) u89 89),Z3133,Z3133⟩,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4929,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1347 82),Z5710,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2170,(R (R (R Z6935 u13 13) u77 77) u89 89),Z2170,Z2170⟩,⟨Z3190,(R Z7771 u35 35),Z3190,Z3190⟩⟩,⟨⟨Z329,Z5013,Z329,Z329⟩,⟨(R u96 Z1558 96),(R (R Z5970 u13 13) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u77 77),(R Z7137 u35 35),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3433⟩,⟨⟨(R Z560 u67 67),Z5230,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6438 u19 19),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R Z7321 u19 19) u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3733⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5459,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2007,(R Z6777 u59 59),Z2007,Z2007⟩,⟨Z2965,(R (R Z7467 u13 13) u77 77),Z2965,Z2965⟩,Z4568⟩⟩,⟨⟨⟨Z186,Z4945,Z186,Z186⟩,⟨(R Z1408 u89 89),Z5748,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2217,(R Z6992 u35 35),Z2217,Z2217⟩,(R u119 Z3255 119)⟩,⟨⟨Z378,Z5036,Z378,Z378⟩,⟨(R u96 Z1600 96),(R (R Z6110 u13 13) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z7181,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3517⟩,⟨⟨Z614,Z5269,Z614,Z614⟩,⟨(R Z1869 u116 116),(R (R Z6594 u35 35) u59 59),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2734,Z7355,Z2734,Z2734⟩,Z3830⟩,⟨⟨(R u21 Z1104 21),Z5540,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2035 48),(R (R Z6816 u19 19) u59 59),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3031,(R (R Z7588 u19 19) u35 35),Z3031,Z3031⟩,Z4761⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4971,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1452 96),Z5784,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,Z7045,Z2239,Z2239⟩,Z3322⟩,⟨⟨Z486,Z5074,Z486,Z486⟩,⟨(R u96 Z1645 96),Z6221,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),(R (R Z7225 u19 19) u59 59),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3564⟩,⟨⟨Z723,Z5340,Z723,Z723⟩,⟨Z1920,Z6721,Z1920,Z1920⟩,⟨(R Z2783 u114 114),(R (R (R (R Z7414 u13 13) u19 19) u35 35) u77 77),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3873⟩,⟨⟨Z1191,Z5606,Z1191,Z1191⟩,⟨(R u112 Z2074 112),(R Z6851 u35 35),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3101,(R Z7624 u19 19),Z3101,Z3101⟩,Z4831⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4992,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1519,Z5848,Z1519,Z1519⟩,⟨(R u112 Z2285 112),(R (R (R Z7073 u13 13) u35 35) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3375⟩,⟨⟨Z518,Z5163,Z518,Z518⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6320 u13 13) u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2474 112),Z7265,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3641⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5375,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1958,Z6754,Z1958,Z1958⟩,⟨(R Z2864 u55 55),(R (R Z7445 u13 13) u77 77),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4148⟩,⟨⟨(R u96 Z1238 96),Z5645,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2130,(R Z6899 u59 59),Z2130,Z2130⟩,⟨Z3145,(R Z7736 u35 35),Z3145,Z3145⟩,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4910,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1247 96),Z5652,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z6908 u35 35),Z2136,Z2136⟩,⟨Z3156,Z7745,Z3156,Z3156⟩⟩,⟨⟨Z300,Z4999,Z300,Z300⟩,⟨(R u32 Z1530 32),Z5864,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2307,(R (R (R Z7080 u13 13) u59 59) u77 77),Z2307,Z2307⟩,Z3392⟩,⟨⟨(R Z536 u9 9),Z5194,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6338 u13 13) u77 77),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z7284,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3672⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5381,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1967,Z6761,Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R (R Z7452 u13 13) u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4228⟩⟩,⟨⟨⟨Z148,Z4934,Z148,Z148⟩,⟨(R Z1356 u89 89),Z5715,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2178,(R (R Z6943 u13 13) u77 77),Z2178,Z2178⟩,⟨Z3208,(R Z7781 u35 35),Z3208,Z3208⟩⟩,⟨⟨(R Z347 u67 67),Z5018,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1572,Z6036,Z1572,Z1572⟩,⟨(R u48 Z2349 48),Z7147,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452⟩,⟨⟨Z567,Z5244,Z567,Z567⟩,⟨Z1845,(R Z6506 u89 89),Z1845,Z1845⟩,⟨(R u52 (R u51 Z2637 51) 52),(R (R Z7330 u19 19) u59 59),(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,Z3759⟩,⟨⟨(R u82 Z1018 82),Z5476,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u119 Z2015 119),(R (R (R Z6784 u13 13) u35 35) u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2979,(R (R Z7482 u13 13) u77 77),Z2979,Z2979⟩,Z4672⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4950,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),Z5757,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,(R Z7004 u35 35),Z2226,Z2226⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z405,Z5055,Z405,Z405⟩,⟨(R u96 Z1605 96),(R (R Z6174 u13 13) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7193 u13 13) u35 35) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3528⟩,⟨⟨(R Z693 u13 13),Z5287,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6624 u59 59),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7365 u35 35),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3858⟩,⟨⟨Z1137,Z5545,Z1137,Z1137⟩,⟨(R u48 Z2045 48),(R Z6836 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3041,(R (R Z7598 u19 19) u35 35),Z3041,Z3041⟩,Z4782⟩⟩,⟨⟨⟨Z263,Z4977,Z263,Z263⟩,⟨(R u21 Z1475 21),Z5799,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2253 48),(R Z7057 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3328⟩,⟨⟨Z495,Z5097,Z495,Z495⟩,⟨(R u96 Z1650 96),Z6276,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),(R Z7245 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3613⟩,⟨⟨(R Z747 u13 13),Z5355,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1931,(R (R Z6733 u13 13) u77 77),Z1931,Z1931⟩,⟨(R u119 Z2823 119),(R (R (R (R Z7421 u13 13) u19 19) u59 59) u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3880⟩,⟨⟨(R u32 Z1203 32),Z5614,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6861 u59 59),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R Z7690 u89 89),Z3109,Z3109⟩,Z4853⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z4922,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5667,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R (R Z6917 u13 13) u77 77),Z2156,Z2156⟩,⟨Z3165,(R Z7752 u59 59),Z3165,Z3165⟩⟩,⟨⟨Z309,Z5004,Z309,Z309⟩,⟨(R u32 Z1534 32),Z5868,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,(R Z7100 u19 19),Z2326,Z2326⟩,Z3412⟩,⟨⟨Z544,Z5198,Z544,Z544⟩,⟨(R Z1759 u114 114),(R (R Z6346 u13 13) u77 77),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2483 112),(R (R (R Z7298 u13 13) u35 35) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3699⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5403,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1971,(R Z6768 u89 89),Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R (R (R Z7458 u13 13) u35 35) u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4248⟩⟩,⟨⟨⟨Z158,Z4938,Z158,Z158⟩,⟨(R (R Z1385 u19 19) u59 59),Z5730,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2183,(R (R Z6962 u19 19) u35 35),Z2183,Z2183⟩,⟨(R Z3234 u59 59),(R Z7795 u35 35),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z353,Z5028,Z353,Z353⟩,⟨(R u32 Z1577 32),(R (R Z6044 u13 13) u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R Z7156 u59 59),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3458⟩,⟨⟨Z590,Z5260,Z590,Z590⟩,⟨Z1853,Z6541,Z1853,Z1853⟩,⟨(R u52 Z2648 52),(R Z7345 u89 89),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3764⟩,⟨⟨(R u21 Z1044 21),Z5505,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u119 Z2019 119),(R (R Z6790 u13 13) u77 77),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2988,(R (R Z7578 u19 19) u89 89),Z2988,Z2988⟩,Z4732⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4957,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1432 32),Z5771,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,Z7019,Z2231,Z2231⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5060,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1624,(R Z6184 u19 19),Z1624,Z1624⟩,⟨(R u48 Z2402 48),(R (R (R Z7200 u13 13) u59 59) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3543⟩,⟨⟨Z714,Z5306,Z714,Z714⟩,⟨Z1901,Z6652,Z1901,Z1901⟩,⟨Z2770,(R Z7375 u59 59),Z2770,Z2770⟩,Z3863⟩,⟨⟨Z1141,Z5586,Z1141,Z1141⟩,⟨(R u112 Z2061 112),Z6841,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3049 u115 115),(R Z7605 u19 19),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4804⟩⟩,⟨⟨⟨Z277,Z4981,Z277,Z277⟩,⟨(R Z1489 u13 13),Z5815,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2269 112),Z7061,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3337⟩,⟨⟨Z504,Z5120,Z504,Z504⟩,⟨(R u96 Z1654 96),(R (R (R Z6306 u13 13) u77 77) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z7250,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3618⟩,⟨⟨(R Z772 u77 77),Z5363,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1950,Z6740,Z1950,Z1950⟩,⟨(R u119 Z2833 119),(R (R (R Z7436 u13 13) u77 77) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4032⟩,⟨⟨(R u32 Z1215 32),Z5629,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,(R Z6883 u59 59),Z2113,Z2113⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7710 u59 59) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4926,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1328 u18 18),Z5705,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2164,Z6924,Z2164,Z2164⟩,⟨Z3182,(R Z7766 u59 59),Z3182,Z3182⟩⟩,⟨⟨Z321,Z5010,Z321,Z321⟩,⟨(R u96 Z1548 96),Z5872,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,Z7130,Z2338,Z2338⟩,Z3424⟩,⟨⟨Z554,Z5224,Z554,Z554⟩,⟨Z1796,(R Z6420 u19 19),Z1796,Z1796⟩,⟨(R u113 Z2515 113),(R (R Z7304 u13 13) u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3706⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5412,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1977,Z6772,Z1977,Z1977⟩,⟨Z2958,(R (R Z7463 u13 13) u77 77),Z2958,Z2958⟩,Z4396⟩⟩,⟨⟨⟨Z165,Z4942,Z165,Z165⟩,⟨Z1404,Z5745,Z1404,Z1404⟩,⟨Z2189,(R (R Z6969 u19 19) u59 59),Z2189,Z2189⟩,⟨(R u119 Z3252 119),Z7824,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z359,Z5033,Z359,Z359⟩,⟨(R u32 Z1581 32),Z6076,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R Z7177 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3465⟩,⟨⟨Z600,Z5266,Z600,Z600⟩,⟨Z1866,(R Z6574 u35 35),Z1866,Z1866⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7352 u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3823⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5537,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u119 Z2023 119),(R Z6808 u19 19),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2996 u114 114),(R (R Z7583 u19 19) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4753⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4968,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1446 96),Z5781,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,(R (R Z7038 u13 13) u77 77),Z2236,Z2236⟩,Z3318⟩,⟨⟨Z472,Z5068,Z472,Z472⟩,⟨(R u32 Z1642 32),(R Z6198 u35 35),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R (R Z7218 u19 19) u35 35),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3559⟩,⟨⟨(R Z719 u77 77),Z5312,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1912,Z6714,Z1912,Z1912⟩,⟨Z2780,Z7391,Z2780,Z2780⟩,Z3870⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z5601,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R u112 Z2070 112),Z6847,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3075 u59 59),(R Z7615 u19 19),(R Z3075 u59 59),(R Z3075 u59 59)⟩,Z4811⟩⟩,⟨⟨⟨Z287,Z4986,Z287,Z287⟩,⟨(R (R Z1516 u77 77) u85 85),Z5834,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2279 112),(R (R (R Z7069 u13 13) u19 19) u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3352⟩,⟨⟨(R Z510 u66 66),Z5146,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1658 96),(R (R Z6312 u13 13) u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R Z7258 u35 35),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3635⟩,⟨⟨Z777,Z5372,Z777,Z777⟩,⟨Z1955,Z6748,Z1955,Z1955⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R (R (R Z7442 u13 13) u59 59) u77 77) u89 89),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4084⟩,⟨⟨(R u96 Z1232 96),Z5636,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2122,(R Z6892 u35 35),Z2122,Z2122⟩,⟨Z3134,(R (R Z7725 u59 59) u89 89),Z3134,Z3134⟩,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4930,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z1348 82),Z5711,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2171,(R (R Z6936 u13 13) u77 77),Z2171,Z2171⟩,⟨Z3193,(R Z7773 u35 35),Z3193,Z3193⟩⟩,⟨⟨Z336,Z5014,Z336,Z336⟩,⟨(R u96 Z1559 96),(R Z5994 u35 35),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2345 u77 77),(R Z7138 u35 35),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3434⟩,⟨⟨(R Z562 u67 67),Z5236,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6442 u19 19) u59 59),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R Z7323 u19 19) u35 35),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,Z3735⟩,⟨⟨Z989,Z5460,Z989,Z989⟩,⟨(R u119 Z2009 119),Z6778,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7469 u13 13) u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4588⟩⟩,⟨⟨⟨Z187,Z4946,Z187,Z187⟩,⟨(R Z1409 u89 89),Z5749,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2218,Z6993,Z2218,Z2218⟩,Z3256⟩,⟨⟨Z379,Z5042,Z379,Z379⟩,⟨(R u96 Z1601 96),(R (R Z6112 u13 13) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z7185,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3521⟩,⟨⟨Z616,Z5270,Z616,Z616⟩,⟨(R Z1870 u116 116),(R (R Z6596 u35 35) u59 59),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2748,Z7359,Z2748,Z2748⟩,Z3842⟩,⟨⟨(R u21 Z1105 21),Z5541,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2038 48),(R Z6817 u19 19),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3032,(R Z7589 u19 19),Z3032,Z3032⟩,Z4767⟩⟩,⟨⟨⟨Z247,Z4972,Z247,Z247⟩,⟨(R u96 Z1456 96),Z5785,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,Z7046,Z2241,Z2241⟩,Z3323⟩,⟨⟨Z488,Z5078,Z488,Z488⟩,⟨(R u96 Z1646 96),Z6224,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),(R Z7238 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3566⟩,⟨⟨Z724,Z5342,Z724,Z724⟩,⟨Z1922,(R Z6722 u35 35),Z1922,Z1922⟩,⟨(R Z2785 u114 114),(R (R (R Z7415 u13 13) u19 19) u77 77),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3874⟩,⟨⟨(R u119 Z1192 119),Z5608,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2076 112),(R Z6853 u35 35),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3103 u116 116),(R Z7626 u19 19),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4838⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4994,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1520 32),Z5849,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),(R (R Z7074 u13 13) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3378⟩,⟨⟨Z519,Z5164,Z519,Z519⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6322 u13 13) u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),Z7269,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5376,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1959,(R Z6755 u35 35),Z1959,Z1959⟩,⟨(R u119 Z2869 119),(R (R Z7446 u13 13) u77 77),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4168⟩,⟨⟨(R u96 Z1241 96),Z5647,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2131,Z6901,Z2131,Z2131⟩,⟨Z3147,(R Z7738 u35 35),Z3147,Z3147⟩,Z4905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4911,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1255,Z5653,Z1255,Z1255⟩,⟨Z2144,Z6910,Z2144,Z2144⟩,⟨Z3157,(R Z7746 u59 59),Z3157,Z3157⟩⟩,⟨⟨Z305,Z5000,Z305,Z305⟩,⟨(R u32 Z1531 32),Z5865,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,(R (R Z7081 u13 13) u77 77),Z2312,Z2312⟩,Z3393⟩,⟨⟨(R Z538 u9 9),Z5195,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6340 u13 13) u77 77),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R (R Z7294 u13 13) u19 19) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3675⟩,⟨⟨(R u82 Z920 82),Z5389,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1968,(R Z6762 u59 59),Z1968,Z1968⟩,⟨(R u113 Z2924 113),(R (R (R Z7453 u13 13) u35 35) u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4232⟩⟩,⟨⟨⟨Z152,Z4935,Z152,Z152⟩,⟨Z1360,Z5716,Z1360,Z1360⟩,⟨Z2179,(R (R (R Z6944 u13 13) u59 59) u77 77),Z2179,Z2179⟩,⟨Z3210,(R (R Z7789 u35 35) u59 59),Z3210,Z3210⟩⟩,⟨⟨(R Z348 u67 67),Z5019,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1573 32),Z6040,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),(R Z7150 u59 59),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3454⟩,⟨⟨Z580,Z5245,Z580,Z580⟩,⟨Z1846,(R Z6508 u89 89),Z1846,Z1846⟩,⟨(R u52 (R u51 Z2638 51) 52),(R Z7331 u19 19),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,Z3760⟩,⟨⟨Z1023,Z5479,Z1023,Z1023⟩,⟨Z2016,(R (R Z6785 u13 13) u77 77),Z2016,Z2016⟩,⟨Z2982,(R (R (R Z7486 u13 13) u59 59) u77 77),Z2982,Z2982⟩,Z4688⟩⟩,⟨⟨⟨Z194,Z4951,Z194,Z194⟩,⟨(R u32 Z1420 32),Z5758,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2227,(R Z7006 u35 35),Z2227,Z2227⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u65 Z434 65),Z5056,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1606 96),(R (R Z6175 u13 13) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),(R (R Z7194 u13 13) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3530⟩,⟨⟨(R Z694 u13 13),Z5296,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6628,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7367 u35 35),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3859⟩,⟨⟨(R u82 Z1138 82),Z5546,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2048 48),(R (R Z6837 u59 59) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,(R (R Z7600 u19 19) u35 35),Z3044,Z3044⟩,Z4800⟩⟩,⟨⟨⟨Z267,Z4978,Z267,Z267⟩,⟨(R u21 Z1477 21),Z5800,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2254 48),Z7058,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3331⟩,⟨⟨Z497,Z5100,Z497,Z497⟩,⟨(R u96 Z1651 96),Z6284,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R (R Z7246 u59 59) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3614⟩,⟨⟨(R Z748 u13 13),Z5356,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1934,(R Z6737 u89 89),Z1934,Z1934⟩,⟨(R u119 Z2827 119),(R (R (R Z7422 u13 13) u19 19) u77 77),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3881⟩,⟨⟨(R u32 Z1206 32),Z5622,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6864,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R (R Z7695 u59 59) u89 89),Z3115,Z3115⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4923,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,Z5669,Z1307,Z1307⟩,⟨Z2158,(R Z6919 u19 19),Z2158,Z2158⟩,⟨Z3175,Z7753,Z3175,Z3175⟩⟩,⟨⟨Z310,Z5006,Z310,Z310⟩,⟨(R u32 Z1535 32),Z5869,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2329,(R Z7121 u89 89),Z2329,Z2329⟩,Z3417⟩,⟨⟨Z545,Z5205,Z545,Z545⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6348 u13 13) u77 77),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2484 112),(R (R Z7299 u13 13) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3701⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5405,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1972,Z6769,Z1972,Z1972⟩,⟨(R u113 Z2936 113),(R (R (R (R Z7459 u13 13) u35 35) u59 59) u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4276⟩⟩,⟨⟨⟨Z159,Z4939,Z159,Z159⟩,⟨Z1394,Z5735,Z1394,Z1394⟩,⟨Z2184,(R Z6963 u19 19),Z2184,Z2184⟩,⟨(R (R Z3236 u55 55) u59 59),(R (R Z7796 u35 35) u59 59),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z354,Z5029,Z354,Z354⟩,⟨(R u32 Z1578 32),(R Z6050 u19 19),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z7157,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3460⟩,⟨⟨Z591,Z5262,Z591,Z591⟩,⟨Z1857,Z6557,Z1857,Z1857⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7346 u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3810⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5508,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u119 Z2020 119),(R (R (R Z6791 u13 13) u59 59) u77 77),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2991,(R (R (R Z7579 u19 19) u35 35) u89 89),Z2991,Z2991⟩,Z4736⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4958,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1440 96),Z5772,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z7021,Z2232,Z2232⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z459,Z5062,Z459,Z459⟩,⟨(R u32 Z1628 32),Z6193,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R (R Z7201 u13 13) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3553⟩,⟨⟨Z715,Z5308,Z715,Z715⟩,⟨Z1905,Z6680,Z1905,Z1905⟩,⟨Z2774,Z7378,Z2774,Z2774⟩,Z3866⟩,⟨⟨(R Z1145 u85 85),Z5588,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2064 112),Z6843,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3050 u115 115),(R Z7607 u19 19),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4806⟩⟩,⟨⟨⟨Z281,Z4983,Z281,Z281⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5816,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z7063,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3339⟩,⟨⟨(R Z506 u66 66),Z5126,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1655 96),(R (R (R Z6308 u13 13) u77 77) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z7252,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3619⟩,⟨⟨(R Z773 u77 77),Z5365,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1951,Z6741,Z1951,Z1951⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R (R Z7437 u13 13) u77 77) u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z4056⟩,⟨⟨(R u32 Z1218 32),Z5630,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2115,Z6885,Z2115,Z2115⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7713 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4927,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1329 u18 18),Z5706,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2165,Z6925,Z2165,Z2165⟩,⟨Z3184,(R Z7768 u59 59),Z3184,Z3184⟩⟩,⟨⟨Z323,Z5011,Z323,Z323⟩,⟨(R u96 Z1556 96),(R (R Z5895 u13 13) u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,(R Z7135 u59 59),Z2342,Z2342⟩,Z3425⟩,⟨⟨Z557,Z5225,Z557,Z557⟩,⟨(R Z1812 u115 115),(R Z6422 u19 19),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2516 113),(R (R (R Z7305 u13 13) u59 59) u77 77),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5414,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2004,Z6774,Z2004,Z2004⟩,⟨Z2959,(R (R Z7465 u13 13) u77 77),Z2959,Z2959⟩,Z4404⟩⟩,⟨⟨⟨Z184,Z4943,Z184,Z184⟩,⟨Z1406,Z5746,Z1406,Z1406⟩,⟨Z2193,(R Z6985 u89 89),Z2193,Z2193⟩,⟨Z3253,(R Z7825 u59 59),Z3253,Z3253⟩⟩,⟨⟨Z360,Z5034,Z360,Z360⟩,⟨(R u32 Z1582 32),Z6084,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z7178,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3467⟩,⟨⟨Z612,Z5267,Z612,Z612⟩,⟨(R Z1867 u116 116),(R Z6584 u35 35),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7353 u35 35),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3826⟩,⟨⟨Z1095,Z5538,Z1095,Z1095⟩,⟨Z2025,(R Z6811 u19 19),Z2025,Z2025⟩,⟨(R Z2997 u114 114),(R (R (R Z7586 u19 19) u59 59) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4757⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4969,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1450 96),Z5782,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,(R Z7042 u89 89),Z2237,Z2237⟩,Z3319⟩,⟨⟨Z475,Z5071,Z475,Z475⟩,⟨(R u96 Z1643 96),Z6205,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R Z7220 u19 19),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3560⟩,⟨⟨(R Z720 u77 77),Z5327,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1918,Z6715,Z1918,Z1918⟩,⟨(R Z2781 u114 114),(R (R (R (R Z7412 u13 13) u19 19) u77 77) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3871⟩,⟨⟨Z1180,Z5602,Z1180,Z1180⟩,⟨(R u112 Z2071 112),(R Z6848 u35 35),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3081,(R (R Z7616 u19 19) u59 59),Z3081,Z3081⟩,Z4812⟩⟩,⟨⟨⟨Z289,Z4988,Z289,Z289⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5835,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R (R (R Z7071 u13 13) u77 77) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3355⟩,⟨⟨(R Z511 u66 66),Z5147,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6314 u13 13) u35 35) u77 77),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2472 112),(R (R Z7263 u35 35) u59 59),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3637⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5373,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1956,(R (R Z6749 u13 13) u77 77),Z1956,Z1956⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R (R Z7443 u13 13) u77 77) u89 89),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z4100⟩,⟨⟨(R u96 Z1235 96),Z5640,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2125,Z6893,Z2125,Z2125⟩,⟨Z3143,(R Z7733 u35 35),Z3143,Z3143⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4931,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1350 82),Z5712,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2172,(R (R (R Z6937 u13 13) u35 35) u77 77),Z2172,Z2172⟩,⟨Z3203,(R (R Z7774 u35 35) u59 59),Z3203,Z3203⟩⟩,⟨⟨Z341,Z5015,Z341,Z341⟩,⟨(R u96 Z1560 96),(R Z5996 u35 35),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2346 u77 77),(R (R Z7143 u35 35) u59 59),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3436⟩,⟨⟨(R Z563 u67 67),Z5237,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6444 u19 19) u59 59),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u52 (R u51 Z2634 51) 52),(R Z7324 u19 19),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,Z3741⟩,⟨⟨(R (R Z1010 u18 18) u19 19),Z5462,(R (R Z1010 u18 18) u19 19),(R (R Z1010 u18 18) u19 19)⟩,⟨Z2010,(R (R (R Z6780 u13 13) u19 19) u77 77),Z2010,Z2010⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7472 u13 13) u59 59) u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4600⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4947,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1413,Z5750,Z1413,Z1413⟩,⟨Z2223,Z6994,Z2223,Z2223⟩,Z3260⟩,⟨⟨Z380,Z5044,Z380,Z380⟩,⟨(R u96 Z1602 96),(R Z6118 u19 19),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7189 u13 13) u19 19) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3522⟩,⟨⟨Z617,Z5274,Z617,Z617⟩,⟨Z1871,(R Z6600 u35 35),Z1871,Z1871⟩,⟨Z2749,(R Z7360 u59 59),Z2749,Z2749⟩,Z3848⟩,⟨⟨(R Z1121 u18 18),Z5542,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u48 Z2039 48),(R Z6829 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3035,(R Z7590 u19 19),Z3035,Z3035⟩,Z4769⟩⟩,⟨⟨⟨Z258,Z4973,Z258,Z258⟩,⟨(R u96 Z1457 96),Z5786,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z7050,Z2242,Z2242⟩,Z3325⟩,⟨⟨Z489,Z5090,Z489,Z489⟩,⟨(R u96 Z1647 96),(R Z6226 u59 59),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R Z7240 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3572⟩,⟨⟨Z741,Z5344,Z741,Z741⟩,⟨Z1923,Z6724,Z1923,Z1923⟩,⟨(R Z2786 u114 114),(R (R (R Z7416 u13 13) u19 19) u77 77),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3875⟩,⟨⟨(R u119 Z1193 119),Z5610,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2083,(R (R Z6854 u35 35) u59 59),Z2083,Z2083⟩,⟨(R Z3104 u116 116),(R (R Z7632 u19 19) u59 59),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4843⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4995,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1521 32),Z5850,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R (R Z7075 u13 13) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3382⟩,⟨⟨Z522,Z5176,Z522,Z522⟩,⟨Z1712,(R (R Z6323 u13 13) u77 77),Z1712,Z1712⟩,⟨(R u112 Z2476 112),(R Z7270 u59 59),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5377,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1960,Z6756,Z1960,Z1960⟩,⟨(R u119 Z2870 119),(R (R Z7448 u13 13) u77 77),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4212⟩,⟨⟨(R u96 Z1242 96),Z5648,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2133,(R (R Z6902 u13 13) u77 77),Z2133,Z2133⟩,⟨Z3152,(R (R Z7739 u35 35) u59 59),Z3152,Z3152⟩,Z4907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24896 ok24896)
