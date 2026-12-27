import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s41869 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 9002758787979561713686) (lf 57349)) (node (lf 3154452519) (lf 7527082313574408159256) (lf 3154452519) (lf 3154452519)) (node (lf 2105529) (lf 9371909859828724056118) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 1126010968322555978) (lf 2105567) (lf 2105567))) (node (node (lf 95117487743115) (lf 3227987) (lf 9076680881059448520742) (lf 95117487743115)) (node (lf 105015105904807) (lf 7379454319987958022172) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 9298276025712291807322) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957100495022) (lf 747674510937079820) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 29139004497941) (lf 5829855753602429288464) (lf 9002920932959310135346) (lf 29139004497941)) (node (lf 31339772796951) (lf 9150503881753393463326) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 1157559254183215118) (lf 1744981) (lf 1744981)) (node (lf 1144050661371822262) (lf 675618016410648590) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14698127507) (lf 6198808653873847435288) (lf 9224480056511715786868) (lf 14698127507)) (node (lf 16845889723) (lf 9371873825534146887724) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 91268123000870) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 8707538824106122330132) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 2617368583) (lf 3309867) (lf 9076599807470062682134) (lf 2617368583)) (node (lf 1400875) (lf 7600896311467144855576) (lf 1400875) (lf 1400875)) (node (lf 13691846853) (lf 8855419042361449857082) (lf 13691846853) (lf 13691846853)) (node (lf 974887) (lf 135247849914401) (lf 974887) (lf 974887))) (node (node (lf 17043571204107) (lf 3473761) (lf 1125991174495862822) (lf 17043571204107)) (node (lf 7583703057) (lf 7527109337371195686940) (lf 7583703057) (lf 7583703057)) (node (lf 52232104534031) (lf 666609719321985036) (lf 52232104534031) (lf 52232104534031)) (node (lf 16577880275) (lf 801717706465624076) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525703317) (lf 7895909104260166680592) (lf 9002920942854914785348) (lf 117108525703317)) (node (lf 135802102669463) (lf 7822230227550390878248) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771141) (lf 1157536164841340948) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812229816) (lf 7231889366900686536718) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 7379409281792660979736) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 7896107279136445759534) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1157540564364312618) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 7453250299084138692628) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740205152083657146372) (lf 3424567) (lf 9002956946363166375958) (lf 9740205152083657146372)) (node (lf 1053937981860438154) (lf 7822347312344609701912) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 50033081294923) (lf 9372081006510169096264) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925291) (lf 7231763265011608305676) (lf 1925291) (lf 1925291))) (node (node (lf 96217938911371) (lf 3309941) (lf 7748515309948968140842) (lf 96217938911371)) (node (lf 102816619602099) (lf 9372080982320913285148) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 88520082128908) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576181) (lf 9224281840953506480140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256632915856673923078) (lf 7822194185559232315408) (lf 9224471022924181962820) (lf 10256632915856673923078)) (node (lf 3825655861) (lf 9150485872852442087464) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254295) (lf 765700457405693974) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204578857179) (lf 7748515294555805351950) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1302559) (lf 7527028270378879615000) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 7822338320538517733428) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 97863514603553) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 7748515297854340235284) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1663115) (lf 3342661) (lf 9002776811174164250662) (lf 1663115)) (node (lf 11879686285) (lf 9371927857734559154200) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921925) (lf 9372026966613175435342) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057627309) (lf 8707529812508821061644) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 936836693155233932) (lf 3277179) (lf 1107978974741200938) (lf 936836693155233932)) (node (lf 64325524299797) (lf 7600878300367170224158) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728595) (lf 747686058359308302) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 6272559595874242691086) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910037) (lf 7896125277042280857616) (lf 1108000964973756498) (lf 1677910037)) (node (lf 1531963) (lf 7379535393577343860780) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1157559254720086038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 1062927584633618446) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1318945) (lf 8855211858086892765208) (lf 1318945) (lf 1318945)) (node (lf 9371806279240076607646) (lf 7896107283534492270646) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 1157554859760517188) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 1062930883168501780) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 7231889371298733047830) (lf 1204363)) (node (lf 3154436103) (lf 6863008534118911098904) (lf 3154436103) (lf 3154436103)) (node (lf 9445588753034933305504) (lf 9372026953419035902006) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 141301337882706) (lf 2105565) (lf 2105565))) (node (node (lf 112711552835723) (lf 3391829) (lf 8707773021182350671910) (lf 112711552835723)) (node (lf 11745452175) (lf 7379472334386467536924) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323533) (lf 9372063014101892137072) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722499121) (lf 9224119711366920847372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801155093) (lf 7526956208386795044880) (lf 9002956961756329164850) (lf 46732801155093)) (node (lf 34638307680279) (lf 8043744273325080887326) (lf 34638307680279) (lf 34638307680279)) (node (lf 46734814781461) (lf 1157562552718147598) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 9224047654872394416142) (lf 2039929) (lf 2039929))) (node (node (lf 12550660243) (lf 7379400274593406222360) (lf 12550660243) (lf 12550660243)) (node (lf 16845856939) (lf 8855419034664868462636) (lf 16845856939) (lf 16845856939)) (node (lf 51133398278219) (lf 1157559255793827878) (lf 51133398278219) (lf 51133398278219)) (node (lf 17114816703) (lf 6272640663966070390804) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 4899151879) (lf 3440941) (lf 882787997316579350) (lf 4899151879)) (node (lf 1342097980676988938) (lf 7822320290746845429784) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14362984648) (lf 9298239979323086733370) (lf 14362984648) (lf 14362984648)) (node (lf 8121032777) (lf 1157559260491448428) (lf 8121032777) (lf 8121032777))) (node (node (lf 43433863553039) (lf 3178861) (lf 9076897053841562697766) (lf 43433863553039)) (node (lf 16174686383) (lf 7600977378459460927516) (lf 16174686383) (lf 16174686383)) (node (lf 1712335) (lf 747686058225090572) (lf 1712335) (lf 1712335)) (node (lf 16309182643) (lf 9224173754562449391628) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848893111279762) (lf 6715326490739862650896) (lf 8707809066472044118084) (lf 954848893111279762)) (node (lf 135801968418983) (lf 7822239234749645635624) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 141297177133076) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 9002776797980024717326) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958028) (lf 7895918115857467949080) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 1157554858015686698) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 9002776801278559600660) (lf 3195139) (lf 3195139)))) (node (node (node (lf 5033271307) (lf 3375425) (lf 1098960780235964438) (lf 5033271307)) (node (lf 26941055131661) (lf 9298086838244058185752) (lf 26941055131661) (lf 26941055131661)) (node (lf 1486237360156401674) (lf 9150548943038434689100) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1941613) (lf 8707502790911056789516) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786698) (lf 3228023) (lf 9224254835848416624682) (lf 927837190414786698)) (node (lf 102816619585683) (lf 6862945487022662680606) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436416017) (lf 1157554856002420748) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 9076743917160580661260) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100615985504407) (lf 7822230214356251344912) (lf 9002956974950468698186) (lf 100615985504407)) (node (lf 8120639529) (lf 9371900844932887904296) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 882794047717539862) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372081034555501134042) (lf 9076680867865308987406) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 52231030431759) (lf 8043537104443686584344) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341871) (lf 9150566944242804670516) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1157554858552557618) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 9076680871163843870740) (lf 3211529) (lf 3211529)))) (node (node (node (lf 15944059559941) (lf 3195211) (lf 7453286337776762372134) (lf 15944059559941)) (node (lf 15906218125) (lf 9298275989428408090648) (lf 15906218125) (lf 15906218125)) (node (lf 42336231399437) (lf 9150666041026793046100) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218401956012) (lf 6124994649384040972300) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10134659219) (lf 3391869) (lf 9224471008630530801706) (lf 10134659219)) (node (lf 11363716799950966136852) (lf 9297978755151535980574) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 185823505580115) (lf 882794047180668942) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826975031351) (lf 7748299121773691174926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825410069) (lf 9371900831738748370960) (lf 9224435001823744327762) (lf 3825410069)) (node (lf 67623924949035) (lf 7822320301741961707564) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901719) (lf 1157562553255018518) (lf 8120901719) (lf 8120901719)) (node (lf 139105067180221) (lf 9003074035555431710734) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270353) (lf 6862972505321892069400) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 7896125297933001785398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 1157560357318737988) (lf 17114587343) (lf 17114587343)) (node (lf 3293461) (lf 9003074038853966594068) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 565253) (lf 3490079) (lf 8707628897198181531670) (lf 565253)) (node (lf 11678318759) (lf 7822239225953552613400) (lf 11678318759) (lf 11678318759)) (node (lf 1459212463857270853) (lf 7896107285733515526202) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 1157559258746617938) (lf 1777825) (lf 1777825))) (node (node (lf 112711552966797) (lf 3424599) (lf 945847188192903206) (lf 112711552966797)) (node (lf 12819226767) (lf 7600842270470639566876) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898132676) (lf 111061479989322) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177937) (lf 7748398199865981878284) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182981059645284720644) (lf 8043465042451602014224) (lf 1107983372787712050) (lf 10182981059645284720644)) (node (lf 65424633258007) (lf 9372026940224896368670) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 1157516373631746068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305946681) (lf 7453232281387094294542) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373267) (lf 8043483061248158040088) (lf 14698373267) (lf 14698373267)) (node (lf 4094124077) (lf 9372026947921477763116) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185290) (lf 1157562554328760358) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445881521099733975230) (lf 7748380189865518874644) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2751668229) (lf 3195187) (lf 9224254824853300346902) (lf 2751668229)) (node (lf 96218878664843) (lf 9150485864056349065240) (lf 96218878664843) (lf 96218878664843)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1157562559563251828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 3285391) (lf 7453286339975785627690) (lf 43433863667727)) (node (lf 11879653521) (lf 9371900838335818137628) (lf 11879653521) (lf 11879653521)) (node (lf 13893197967) (lf 801729253753634828) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 8707745985290935238668) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 8043492064049366286352) (lf 1062957271447568452) (lf 1237015)) (node (lf 135801968320663) (lf 7379535391378320605224) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 1107974028952256532) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827243499579) (lf 7453286324582622838798) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14832345237) (lf 9297870665461944008728) (lf 14832345237) (lf 14832345237)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1157560355573907498) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 7453286327881157722132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597722763) (lf 3506497) (lf 9224470997635414523926) (lf 9597722763)) (node (lf 59926403964941) (lf 9371900836136794882072) (lf 59926403964941) (lf 59926403964941)) (node (lf 129207314784459) (lf 9371927886321861476428) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792233005) (lf 5534689831825006821388) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140973581) (lf 3342711) (lf 9002920928561263624234) (lf 1140973581)) (node (lf 1089971177462849682) (lf 7527046288075924013086) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16174948559) (lf 1107974028415385612) (lf 16174948559) (lf 16174948559)) (node (lf 1117027414004367540) (lf 1107962482066784268) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 118208171532435) (lf 9150404794865009737744) (lf 1098989367538286666) (lf 118208171532435)) (node (lf 12416639129) (lf 9150666016837537234984) (lf 12416639129) (lf 12416639129)) (node (lf 16577667287) (lf 1157540563022135318) (lf 16577667287) (lf 16577667287)) (node (lf 9372076526007534436538) (lf 8707773007988211138574) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10551960982613844549646) (lf 9371702677753190219800) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819325087) (lf 9372026952319524274228) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 1157560356110778418) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 8707773011286746021908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 42334217707533) (lf 3342667) (lf 9002812839971183280166) (lf 42334217707533)) (node (lf 26941189349391) (lf 6346391615862070296604) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132458639373) (lf 9150666042126304673878) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734767) (lf 7748308127873434304524) (lf 17114734767) (lf 17114734767))) (node (node (lf 1237139) (lf 3359103) (lf 882803390479368242) (lf 1237139)) (node (lf 16443154611) (lf 7600959365160463040542) (lf 16443154611) (lf 16443154611)) (node (lf 118211795902611) (lf 945844441963970574) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672215) (lf 9076464695083194810382) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7969822190145161576596) (lf 9298140877041540218896) (lf 1099008059235991656) (lf 7969822190145161576596)) (node (lf 12685107379) (lf 7600977387255553949740) (lf 12685107379) (lf 12685107379)) (node (lf 8120901657) (lf 882796797234806822) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 9224480000436622770190) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319057) (lf 7822203197156533583896) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 9150512902146787754038) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 1157540566511796298) (lf 761945) (lf 761945)) (node (lf 3227927) (lf 9224480003735157653524) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 122887) (lf 3162411) (lf 7453286328980669349910) (lf 122887)) (node (lf 7046766631) (lf 9150404799263056248856) (lf 7046766631) (lf 7046766631)) (node (lf 1459212463857246212) (lf 9371846811632964010042) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1990891) (lf 1157562557281550418) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582794) (lf 3318163) (lf 9224317884044176670758) (lf 7527046286980976582794)) (node (lf 3288702993) (lf 7896026204447548293148) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 141303753916449) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846332147) (lf 9076563773175485513740) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235091) (lf 6715317483540607893520) (lf 9224471013028577312818) (lf 117108257235091)) (node (lf 101717107957927) (lf 7379481348182792060968) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785941) (lf 1157522970701611028) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554777) (lf 9002758783581515202574) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 981886983952629906) (lf 6420178589958019465240) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 4094074909) (lf 7896044228741662457902) (lf 4094074909) (lf 4094074909)) (node (lf 16846119123) (lf 1157532867782803498) (lf 16846119123) (lf 16846119123)) (node (lf 1056889) (lf 9076545763175022510100) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4899282969) (lf 3326259) (lf 9002920917566147346454) (lf 4899282969)) (node (lf 102816082649227) (lf 7822338305145354944536) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027399365) (lf 9298140907827865796680) (lf 14027399365) (lf 14027399365)) (node (lf 15906726091) (lf 5534662810227242549260) (lf 15906726091) (lf 15906726091))) (node (node (lf 81605370723245044522893318) (lf 3457393) (lf 9002812842170206535722) (lf 81605370723245044522893318)) (node (lf 32439284441139) (lf 9371927859933582409756) (lf 32439284441139) (lf 32439284441139)) (node (lf 14966972559) (lf 909815644810723340) (lf 14966972559) (lf 14966972559)) (node (lf 1675407239156768820) (lf 7748542315054057996300) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 30238247673863) (lf 6420241635954756255760) (lf 9003074065242245660740) (lf 30238247673863)) (node (lf 9076626847213796245654) (lf 9297996775047603634216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 747680004065992726) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204713140467) (lf 9002812826777043746830) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 103914386137229) (lf 6641584554839210524696) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 7822320306140008218676) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 909824992068845618) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171595) (lf 3195205) (lf 7453250308979743342630) (lf 1171595)) (node (lf 12684992683) (lf 9371909843336049639448) (lf 12684992683) (lf 12684992683)) (node (lf 1053955576194228362) (lf 9298276018015710412876) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1639378441399271468) (lf 7231790286609372577804) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 5435957261) (lf 3506553) (lf 9002956957358282653738) (lf 5435957261)) (node (lf 31339638579221) (lf 7379508364282998194206) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432081) (lf 725160913396727822) (lf 14027432081) (lf 14027432081)) (node (lf 8523817079) (lf 9224470992137856385036) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191877664914) (lf 7527172381168909221904) (lf 9224471026222716846154) (lf 963857191877664914)) (node (lf 16711622837) (lf 7527055302971760164908) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 141297311350806) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 8707809036785230168078) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12819095695) (lf 7527046284777389129752) (lf 12819095695) (lf 12819095695)) (node (lf 17114325175) (lf 8043618185729653817398) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 945863684692525124) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 945837292588253204) (lf 3244303) (lf 3244303)))) (node (node (node (lf 81000833945388945089052676) (lf 3359055) (lf 7748515307749944885286) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 7895918118056491204636) (lf 11879702699) (lf 11879702699)) (node (lf 100344827939109294114897932) (lf 9372081014206750490710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772278959) (lf 6567788564747913576460) (lf 15772278959) (lf 15772278959))) (node (node (lf 1728659) (lf 3473791) (lf 9224254840246463135794) (lf 1728659)) (node (lf 16443220149) (lf 9150485867354883948574) (lf 16443220149) (lf 16443220149)) (node (lf 981902380739747986) (lf 1157554856136638478) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310421687) (lf 6567716508253387145230) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671595659) (lf 9298275985030361579536) (lf 1126034055449444456) (lf 10671595659)) (node (lf 16845873339) (lf 8855355984270085161004) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 945847192018108454) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893577470046) (lf 7231799298206673846292) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1409192) (lf 9297942723055982067736) (lf 1409192) (lf 1409192)) (node (lf 1548449) (lf 8043744286519220420662) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 1098989370558283850) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375385) (lf 7453232285785140805654) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 9076545764274534137878) (lf 90117)) (node (lf 3691323431) (lf 7600869289869380583448) (lf 3691323431) (lf 3691323431)) (node (lf 1450145) (lf 9298140897932261146678) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 1157562556744679498) (lf 1826977) (lf 1826977))) (node (node (lf 112709673787531) (lf 3277139) (lf 9224254833649393369126) (lf 112709673787531)) (node (lf 96218744414351) (lf 7600815248872875294748) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 9372063002007264231514) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654084542638) (lf 8707610877302113878028) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 46731190542357) (lf 6346364587667236257808) (lf 9076707909254282559538) (lf 46731190542357)) (node (lf 65424767508531) (lf 9371864810638310735902) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327403610195) (lf 1107974028549603342) (lf 64327403610195) (lf 64327403610195)) (node (lf 1117028513516011702) (lf 8707538820807587446798) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12550643851) (lf 6346382606463792283672) (lf 12550643851) (lf 12550643851)) (node (lf 12550824107) (lf 9371900847131911159852) (lf 12550824107) (lf 12550824107)) (node (lf 14564270233) (lf 141298385092646) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 9002686729286012026900) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 2617434119) (lf 3326251) (lf 9224173760060007530518) (lf 2617434119)) (node (lf 32438747504683) (lf 7896044216647034552344) (lf 32438747504683) (lf 32438747504683)) (node (lf 14228717765) (lf 9150566947541339553850) (lf 14228717765) (lf 14228717765)) (node (lf 8121098345) (lf 135250735710312) (lf 8121098345) (lf 8121098345))) (node (node (lf 43431850270731) (lf 3490145) (lf 9003074048749571244070) (lf 43431850270731)) (node (lf 11879702701) (lf 7527172387765978988572) (lf 11879702701) (lf 11879702701)) (node (lf 1504253957957607498) (lf 1157506477490077708) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 16577880243) (lf 8707664920497642422284) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 9150287701274697891856) (lf 9076707919149887209540) (lf 117110136316053)) (node (lf 105015642841255) (lf 7896017203845363302440) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 945844442366623764) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 7453250295785603809294) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10478020867438799912972) (lf 7526983234382605828120) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685107381) (lf 8043681231726390607918) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 93469293740074) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 7748398204264028389396) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1138699) (lf 3359035) (lf 9076743922658138800150) (lf 1138699)) (node (lf 1053944578930204810) (lf 7896134288639582126104) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1486237360290627659) (lf 8855392030659290234956) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846250187) (lf 7453124193896525578252) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198828687) (lf 3342709) (lf 882798992432857130) (lf 113811198828687)) (node (lf 100617462112403) (lf 6420223629252828135454) (lf 100617462112403) (lf 100617462112403)) (node (lf 7583965261) (lf 76974471839756) (lf 7583965261) (lf 7583965261)) (node (lf 134706483601589) (lf 945832894541742092) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777031044749778950) (lf 9371720687753653223440) (lf 9224480030123436720196) (lf 10256777031044749778950)) (node (lf 3825655833) (lf 9298059825442386935848) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907539) (lf 1157518572789252118) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204578857147) (lf 882783599270068238) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 34636696838159) (lf 7600815246673852039192) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 9371864822732938641460) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 97867340251186) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 882786897804951572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624500363) (lf 3375433) (lf 9076563787469136674854) (lf 13624500363)) (node (lf 15906250925) (lf 9150666008041444212760) (lf 15906250925) (lf 15906250925)) (node (lf 59928820162635) (lf 9298276019115222040654) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127393965) (lf 9002677717688710758412) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252850316) (lf 3309947) (lf 1125993373519118378) (lf 7674638256168252850316)) (node (lf 11363464596172608782356) (lf 8043600158137004769310) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 50033618231379) (lf 765700456868823054) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 6567707501054132387854) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 31337759301653) (lf 9298077826646756917264) (lf 1126015363751673938) (lf 31337759301653)) (node (lf 33539064487979) (lf 7527109346167288709164) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 1107974029086474262) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 1098956382189453326) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270367) (lf 9371720692151699734552) (lf 270367) (lf 270367)) (node (lf 516153) (lf 8043681236124437119030) (lf 516153) (lf 516153)) (node (lf 14967038159) (lf 1098986072023400516) (lf 14967038159) (lf 14967038159)) (node (lf 3178773) (lf 1098959680724336660) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1196170) (lf 3522845) (lf 7453250300183650320406) (lf 1196170)) (node (lf 3691307015) (lf 7379517368183718068248) (lf 3691307015) (lf 3691307015)) (node (lf 1613893) (lf 9372062982216054931510) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 1062964971585765458) (lf 1810593) (lf 1810593))) (node (node (lf 95118293082253) (lf 3424597) (lf 9002920926362240368678) (lf 95118293082253)) (node (lf 105015105872015) (lf 9371720694350722990108) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 9372081028500401651824) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577380161132188794928) (lf 6567806579146423091212) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 46732801187861) (lf 7600743184681767469072) (lf 9076743938051301589042) (lf 46732801187861)) (node (lf 65425170161715) (lf 9150548917749667250206) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135158293) (lf 725162013311025172) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 6272640660667535507470) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698143891) (lf 7526974227183351070744) (lf 14698143891) (lf 14698143891)) (node (lf 9224227824150620029098) (lf 9298140892434703007788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905995) (lf 1107976778603741222) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578693311) (lf 6567788569145960087572) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1677860869) (lf 3457325) (lf 8707745990788493377558) (lf 1677860869)) (node (lf 1342104577746755594) (lf 7896107267041817853976) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1687752) (lf 9372026955618059157562) (lf 1687752) (lf 1687752)) (node (lf 8121032745) (lf 1157560360003092588) (lf 8121032745) (lf 8121032745))) (node (node (lf 43432789794827) (lf 3244397) (lf 9224471006431507546150) (lf 43432789794827)) (node (lf 11879686313) (lf 7822338307344378200092) (lf 11879686313) (lf 11879686313)) (node (lf 14027448463) (lf 1157516373094875148) (lf 14027448463) (lf 14027448463)) (node (lf 9224480056519836713138) (lf 7453367388276404027404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813074) (lf 7526983229984559317008) (lf 9002956971651933814852) (lf 954862087250813074)) (node (lf 135801968418967) (lf 7896026211044618059816) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206549) (lf 1062938032678469652) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827377979483) (lf 9076563774274997141518) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736230924) (lf 8043492068447412797464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 9372026949020989390894) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1098971778372239402) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 9076563777573532024852) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2885804043) (lf 3408193) (lf 1107967979624923158) (lf 2885804043)) (node (lf 59926672416811) (lf 9371873814539030609944) (lf 59926672416811) (lf 59926672416811)) (node (lf 1486237360290619402) (lf 8855419052257054507084) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 68727060930637) (lf 9002650696090946486284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837191354318991) (lf 3252619) (lf 7748542331546732412970) (lf 927837191354318991)) (node (lf 133603213631667) (lf 7379454321087469649950) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965201) (lf 1098966829160628236) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 9224317869750525509644) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171548823) (lf 7527091316375616405520) (lf 9076743951245441122378) (lf 118208171548823)) (node (lf 8120639513) (lf 9371909852132142661672) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822162) (lf 1157532866440626198) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372081034555501134010) (lf 9224254820455253835790) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10551816850933027094542) (lf 8855193843688383250456) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8523341855) (lf 9298140896832749518900) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 1098976176418750514) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 9224254823753788719124) (lf 3260681) (lf 3260681)))) (node (node (node (lf 42332338626565) (lf 3244363) (lf 7748434242956652068902) (lf 42332338626565)) (node (lf 8707709976289488486540) (lf 9372062965723380514840) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59929625469003) (lf 9372026969911710318676) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135037413930401964) (lf 6272568601973985820684) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1220755) (lf 3416479) (lf 9224480015829785559082) (lf 1220755)) (node (lf 12416622771) (lf 9371765731446508404766) (lf 12416622771) (lf 12416622771)) (node (lf 185823505596499) (lf 1157532865903755278) (lf 185823505596499) (lf 185823505596499)) (node (lf 7986667575) (lf 666610817155891214) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210772) (lf 8043744265628499492880) (lf 9076897078030818508882) (lf 84628054252200188107210772)) (node (lf 11585104751533025091634) (lf 7896107278036934131756) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401625) (lf 765703206922960934) (lf 5973401625) (lf 5973401625)) (node (lf 139104664395965) (lf 9076861011850404134926) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319071) (lf 7379481339386699038744) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 9150503894947532996662) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 1126007669787672644) (lf 14966972575) (lf 14966972575)) (node (lf 3326229) (lf 9224434967738883866644) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1409392645) (lf 3211559) (lf 9076563778673043652630) (lf 1409392645)) (node (lf 12215189671) (lf 7896026202248525037592) (lf 12215189671) (lf 12215189671)) (node (lf 11953868503918762827780) (lf 8043681238323460374586) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 2105553) (lf 1108000967859552338) (lf 2105553) (lf 2105553))) (node (node (lf 774704907479523466) (lf 3490135) (lf 8707809049979369701414) (lf 774704907479523466)) (node (lf 7010555477762724118670) (lf 7822230220953321111580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 141301337702433) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177905) (lf 765688909446594572) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182981059645553156100) (lf 9371630615761105649680) (lf 1125997771565629490) (lf 10182981059645553156100)) (node (lf 65425170161687) (lf 9372080983420424912926) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974726248130400518164) (lf 765700457271476244) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 7748380186566983991310) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373259) (lf 9371648634557661675544) (lf 14698373259) (lf 14698373259)) (node (lf 4094124061) (lf 9372062976718496792620) (lf 4094124061) (lf 4094124061)) (node (lf 14967070931) (lf 801734202965245994) (lf 14967070931) (lf 14967070931)) (node (lf 2105473) (lf 747678908983590932) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751668241) (lf 3227955) (lf 7748542320551616135190) (lf 2751668241)) (node (lf 129204361732267) (lf 9298059816646293913624) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436416069) (lf 9150539933640156676168) (lf 5436416069) (lf 5436416069)) (node (lf 66527500509225) (lf 1126035157578367094) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81604190059559036492267526) (lf 3375473) (lf 7748434245155675324458) (lf 81604190059559036492267526)) (node (lf 16174686377) (lf 8043744272225569259548) (lf 16174686377) (lf 16174686377)) (node (lf 14966972619) (lf 1157522970164740108) (lf 14966972619) (lf 14966972619)) (node (lf 66528305913909) (lf 9002893890470824935436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 17044108140551) (lf 9371657637358869921808) (lf 1098986069003403332) (lf 17044108140551)) (node (lf 7010591510958326464662) (lf 7822257249148155150376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 1157560354097512468) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1702429936701104186) (lf 7748434229762512535566) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 12684861581) (lf 9371657641756916432920) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 7896026217641687826484) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1125993376136511530) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 7748434233061047418900) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155211) (lf 3522881) (lf 9224480004834669281302) (lf 1155211)) (node (lf 11068316686594672508940) (lf 8043744270026546003992) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 129207314800843) (lf 9150666036628746534988) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868428) (lf 6124985642184786214924) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 3288473615) (lf 3408249) (lf 9076707904856236048426) (lf 3288473615)) (node (lf 1089973376486105234) (lf 9371720695450234617886) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027448465) (lf 1157560353560641548) (lf 14027448465) (lf 14027448465)) (node (lf 1135041812513849524) (lf 1125976880844701708) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782145171) (lf 9371765723749927010320) (lf 1107996566927245386) (lf 118209782145171)) (node (lf 16711622839) (lf 9372026945722454507560) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 82470351675414) (lf 14967038163) (lf 14967038163)) (node (lf 2072701) (lf 9002920913168100835342) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550765582) (lf 6420241640352802766872) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 9372062981116543303732) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 1125997774183022642) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 9002920916466635718676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42333143932933) (lf 3391821) (lf 9076599816266155704358) (lf 42333143932933)) (node (lf 25841409253391) (lf 6715326497336932417564) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 9372026971011221946454) (lf 59928551661581) (lf 59928551661581)) (node (lf 16174932143) (lf 675616916899020812) (lf 16174932143) (lf 16174932143))) (node (node (lf 12013723795) (lf 3383707) (lf 8707746006181656166450) (lf 12013723795)) (node (lf 12416622741) (lf 7822320294045380313118) (lf 12416622741) (lf 12416622741)) (node (lf 133605361361107) (lf 88520216346638) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204444672183) (lf 9224038647673139658766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454294) (lf 9371927853336512643088) (lf 1108015258624950376) (lf 972878685320454294)) (node (lf 138001394393267) (lf 7822338316140471222316) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384981) (lf 1157532867514368038) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 6124994653782087483412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12148121769) (lf 7895990173451506008088) (lf 12148121769) (lf 12148121769)) (node (lf 2105535) (lf 9371873831031705026614) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 111061479784522) (lf 761937) (lf 761937)) (node (lf 3277079) (lf 6272640665065582018582) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 188423) (lf 3195179) (lf 7748434234160559046678) (lf 188423)) (node (lf 11879653543) (lf 9297978751853001097240) (lf 11879653543) (lf 11879653543)) (node (lf 117111747322053) (lf 8043699252721969889338) (lf 117111747322053) (lf 117111747322053)) (node (lf 1982698) (lf 141303082745960) (lf 1982698) (lf 1982698))) (node (node (lf 918828892453707914) (lf 3375457) (lf 1062940778773151782) (lf 918828892453707914)) (node (lf 7583703085) (lf 9150404801462079504412) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898083468) (lf 141304022384673) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 9224137725765430362124) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 7379400270195359711248) (lf 9224480020227832070194) (lf 99516339626131)) (node (lf 101717107957911) (lf 9150368779262130241576) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 882794047583322132) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 9076545759876487626766) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 981886983952629898) (lf 6641539518842936737816) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 8389107765) (lf 7527172397661583638574) (lf 8389107765) (lf 8389107765)) (node (lf 16846119115) (lf 909820594022334506) (lf 16846119115) (lf 16846119115)) (node (lf 1056881) (lf 9224119715764967358484) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9740061028098951397380) (lf 3391797) (lf 9076707893861119770646) (lf 9740061028098951397380)) (node (lf 129205167055019) (lf 8855355973274968883224) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564270277) (lf 9371927884122838220872) (lf 14564270277) (lf 14564270277)) (node (lf 15906726059) (lf 6124958620587021942796) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 3482023) (lf 9076599818465178959914) (lf 96217938927759)) (node (lf 168228903354419) (lf 9150666010240467468316) (lf 168228903354419) (lf 168228903354419)) (node (lf 1695887) (lf 945844441829752844) (lf 1695887) (lf 1695887)) (node (lf 1675405039931916340) (lf 909804097522712588) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47832447000599) (lf 7379472327789397770256) (lf 9076861041537218084932) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 9371783751342576058408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 747686058896179222) (lf 1761367) (lf 1761367)) (node (lf 139105067229403) (lf 9076599803072016171022) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 121506572181645) (lf 6715371531134182948888) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341815) (lf 7896107282434980642868) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 1157536166854606898) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 9076599806370551054356) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11476787339) (lf 3227973) (lf 7748398214159633039398) (lf 11476787339)) (node (lf 11611234445) (lf 8855419023669752184856) (lf 11611234445) (lf 11611234445)) (node (lf 1053962173263995018) (lf 9372062994310682837068) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 130307900154029) (lf 7453151215494289850380) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 9076743933653255077930) (lf 82209907429036952849072140)) (node (lf 64325255864371) (lf 7822230222052832739358) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948553) (lf 1157506477624295438) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 9224479999337111142412) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386017198226) (lf 9371846788543219826704) (lf 9224480033421971603530) (lf 963870386017198226)) (node (lf 12416524441) (lf 7822230229749414133804) (lf 12416524441) (lf 12416524441)) (node (lf 16577716439) (lf 1062938032812687382) (lf 16577716439) (lf 16577716439)) (node (lf 68727329366077) (lf 9002956941965119864846) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14966579343) (lf 7600833261072361553944) (lf 14966579343) (lf 14966579343)) (node (lf 12819226783) (lf 9297996782744185028662) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 107762944901188) (lf 14967070935) (lf 14967070935)) (node (lf 3408145) (lf 8707809040083765051412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 882796793409601574) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 8043492070646436053020) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 9150666044325327929434) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114456239) (lf 7231871351402665394188) (lf 17114456239) (lf 17114456239))) (node (node (lf 14161436819) (lf 3506559) (lf 7748542335944778924082) (lf 14161436819)) (node (lf 16443154581) (lf 9371846796239801221150) (lf 16443154581) (lf 16443154581)) (node (lf 1089988771796639890) (lf 1098956382188871694) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805995245751) (lf 7231799294908138962958) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12550660253) (lf 9372062961325334003728) (lf 1126035154961088616) (lf 12550660253)) (node (lf 12819325107) (lf 9150503889449974857772) (lf 12819325107) (lf 12819325107)) (node (lf 14564368585) (lf 1157540564095877158) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470014) (lf 7453160227091591118868) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1474728) (lf 9371729699350954491928) (lf 1474728) (lf 1474728)) (node (lf 2105533) (lf 8855401025763917086774) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 1157559258209747018) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 7748380190965030502422) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 9224119716864478986262) (lf 90119)) (node (lf 30239724199943) (lf 7822230218754297856024) (lf 30239724199943) (lf 30239724199943)) (node (lf 2105521) (lf 9371927874227233570870) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 115455700910113) (lf 1810649) (lf 1810649))) (node (node (lf 95118293049483) (lf 3293523) (lf 7748542329347709157414) (lf 95118293049483)) (node (lf 11745452199) (lf 9371702679952213475356) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323589) (lf 9372081016405773746266) (lf 130306155323589) (lf 130306155323589)) (node (lf 139653681889454) (lf 9002758782482003574796) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 29138736029701) (lf 6715299469142098378768) (lf 945853785262669874) (lf 29138736029701)) (node (lf 65424767508503) (lf 7896134291938117009438) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327672045651) (lf 1157560353694859278) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144050661371592886) (lf 9002686725987477143566) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14698127499) (lf 6420169582758764707864) (lf 14698127499) (lf 14698127499)) (node (lf 138001260109995) (lf 8043744281021662281772) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711884953) (lf 1157554857747251238) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889919) (lf 9076473705580984451092) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1677860871) (lf 3375405) (lf 7453367393773962166294) (lf 1677860871)) (node (lf 32438747488267) (lf 7527172385566955733016) (lf 32438747488267) (lf 32438747488267)) (node (lf 14228750533) (lf 9298140900131284402234) (lf 14228750533) (lf 14228750533)) (node (lf 7584161865) (lf 141303753916520) (lf 7584161865) (lf 7584161865))) (node (node (lf 25840603766799) (lf 3514795) (lf 9076861025044543668262) (lf 25840603766799)) (node (lf 11879702697) (lf 9150485866255372320796) (lf 11879702697) (lf 11879702697)) (node (lf 1504253957957607438) (lf 725162012774154252) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16846315731) (lf 9002812825677532119052) (lf 16846315731) (lf 16846315731))) (node (node (lf 117110136348821) (lf 9371648630159615164432) (lf 9224281871739832057924) (lf 117110136348821)) (node (lf 135802505322675) (lf 8043591156435308150824) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 1157540562887917588) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153058410315055288) (lf 7748398200965493506062) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10478164982626875768844) (lf 7600770210677578252312) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12685107373) (lf 9150485876150976970798) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 141298653528106) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 765693307493105684) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006739467) (lf 3506491) (lf 9224317875248083648534) (lf 1006739467)) (node (lf 1053944579064422538) (lf 8043708241229526974488) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12175256455500821782538) (lf 9150539935839179931724) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16846250155) (lf 7748272099076415275020) (lf 16846250155) (lf 16846250155))) (node (node (lf 783713206245908618) (lf 3162487) (lf 9002893906963499352106) (lf 783713206245908618)) (node (lf 133602945179827) (lf 6641584558137745408030) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 141296640262156) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 8707809035685718540300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10256777044238889312262) (lf 7527055287578597376016) (lf 945866979402203210) (lf 10256777044238889312262)) (node (lf 8120639543) (lf 9371846801737359360040) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470487) (lf 801729254424723478) (lf 52232641470487) (lf 52232641470487)) (node (lf 138005018534075) (lf 8707745986390446866446) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 52228882882575) (lf 7822176175558769311768) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341879) (lf 9298113875234985246772) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 141299190399026) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 8707745989688981749780) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155085) (lf 3408201) (lf 9224137740059081523238) (lf 1155085)) (node (lf 12684992653) (lf 9298239960631389061144) (lf 12684992653) (lf 12684992653)) (node (lf 51132458688581) (lf 9372081009808703979598) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416012) (lf 9076464693983683182604) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 936845490254913678) (lf 3342715) (lf 9076861027243566923818) (lf 936845490254913678)) (node (lf 11363716799950966136882) (lf 8855256897381701435422) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1522266157846528083) (lf 1157518572252381198) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8523800663) (lf 7231790287708884205582) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410071) (lf 9371864802941729341456) (lf 9003074072938827055186) (lf 3825410071)) (node (lf 34638576115755) (lf 8043618180232095678508) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401685) (lf 1157560354231730198) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 1107963581578412046) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270365) (lf 6641611576436974796824) (lf 270365) (lf 270365)) (node (lf 499769) (lf 9150485880549023481910) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 1157559257807093828) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 1107966880113295380) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 106501) (lf 3359007) (lf 7748398205363540017174) (lf 106501)) (node (lf 10846928735012546469894) (lf 7527091320773662916632) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 46734412161093) (lf 9372080996614564446262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 1157554860700041298) (lf 1777873) (lf 1777873))) (node (node (lf 112710479126669) (lf 3359063) (lf 9076707902657212792870) (lf 112710479126669)) (node (lf 12819226791) (lf 7379481341585722294300) (lf 12819226791) (lf 12819226791)) (node (lf 121509793800333) (lf 9372081032898448162936) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577380161131920359472) (lf 7231889365801174908940) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10182836931263069331460) (lf 7822104113566684741648) (lf 1062947375842918450) (lf 10182836931263069331460)) (node (lf 30239992635415) (lf 9298122870339612098590) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 1157507577538592788) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393817) (lf 6567788565847425204238) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12550660235) (lf 7600761203478323494936) (lf 12550660235) (lf 12550660235)) (node (lf 1548349) (lf 9371927868729675431980) (lf 1548349) (lf 1548349)) (node (lf 67626341195859) (lf 1157560355305472038) (lf 67626341195859) (lf 67626341195859)) (node (lf 17114783967) (lf 7231871355800711905300) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 2751602693) (lf 3506477) (lf 9002893895968383074326) (lf 2751602693)) (node (lf 1342104577880973322) (lf 8043681219631762702360) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1753288) (lf 9298276008120105762874) (lf 1753288) (lf 1753288)) (node (lf 7047028777) (lf 1157562559026380908) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789794823) (lf 3309933) (lf 9224480013630762303526) (lf 43432789794823)) (node (lf 11879686289) (lf 9150503880653881835548) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 765700456734605324) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 7748515293456293724172) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519248530) (lf 7822131135164449013776) (lf 9076743947946906239044) (lf 954862087519248530)) (node (lf 105015642742935) (lf 8043600163634562908200) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 1157554856539291668) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827377979451) (lf 9224137726864941989902) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10537312397) (lf 8855148807692109463576) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 9298276001523035996206) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1157559256062263338) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 9224137730163476873236) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5033287691) (lf 3440961) (lf 1125982378402840598) (lf 5033287691)) (node (lf 33538124898317) (lf 7896161310237346398232) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410416455883) (lf 9150566957436944203852) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 9076437672385918910476) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837191354310794) (lf 3277175) (lf 909820590197129258) (lf 927837191354310794)) (node (lf 133602945163411) (lf 9150341752166807830558) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027448525) (lf 1157559254048997388) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863572) (lf 1062926485121990668) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118209782161559) (lf 7600878292670588829712) (lf 9224317903835385970762) (lf 118209782161559)) (node (lf 12416639157) (lf 9298140890235679752232) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856315822102) (lf 909815645481811990) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 9372081034554964132026) (lf 7748542316153569624078) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10551960966121102950414) (lf 9150341748868272947224) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12819325111) (lf 9371927873127721943092) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 1157559256599134258) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 7748542319452104507412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 24740957921293) (lf 3260747) (lf 801732000116785190) (lf 24740957921293)) (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 9372062998708729348180) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399170220) (lf 6567716507153875517452) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 12013707411) (lf 3473789) (lf 7453367409167124955186) (lf 12013707411)) (node (lf 12685058227) (lf 7379535385880762466334) (lf 12685058227) (lf 12685058227)) (node (lf 120410953392339) (lf 909815644944941070) (lf 120410953392339) (lf 120410953392339)) (node (lf 13798732086666477617206) (lf 8707529813608332689422) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 828750302635278484) (lf 9371909838938003128336) (lf 9224471030620763357266) (lf 828750302635278484)) (node (lf 11585104751533025091626) (lf 9150485875051465343020) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901717) (lf 801732003941990438) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345131228) (lf 9076897040647423164430) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319069) (lf 7527055291976643887128) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 9371864823832450269238) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 1157562556342026308) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 9076897043945958047764) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 4630618117) (lf 3309863) (lf 9224137731262988501014) (lf 4630618117)) (node (lf 12215238823) (lf 8043600154838469885976) (lf 12215238823) (lf 12215238823)) (node (lf 1459208065542299652) (lf 9150485882748046737466) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1712289) (lf 1157560358258262098) (lf 1712289) (lf 1712289))) (node (node (lf 918820095555379338) (lf 3359067) (lf 9002956955159259398182) (lf 918820095555379338)) (node (lf 3288719405) (lf 7379517370382741323804) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 17247830049) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153054011597390000) (lf 8707628891700623392780) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 86321931657363) (lf 5829873768000938803216) (lf 9076861031641613434930) (lf 86321931657363)) (node (lf 65424633159703) (lf 6641611585233067819048) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 1157518572655034388) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445145505848) (lf 747675610448707598) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 837756402579685514) (lf 6198817661073102192664) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 8389107771) (lf 9372080991117006307372) (lf 8389107771) (lf 8389107771)) (node (lf 16846151899) (lf 1157522972178006058) (lf 16846151899) (lf 16846151899)) (node (lf 1056895) (lf 8707610881700160389140) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4899151889) (lf 3277107) (lf 909809595080851478) (lf 4899151889)) (node (lf 102815948431499) (lf 9371846792941266337816) (lf 102815948431499) (lf 102815948431499)) (node (lf 7047028805) (lf 9150548940839411433544) (lf 7047028805) (lf 7047028805)) (node (lf 1941739) (lf 1157562559697469558) (lf 1941739) (lf 1941739))) (node (node (lf 81605370651179753903570950) (lf 3408241) (lf 801734199140040746) (lf 81605370651179753903570950)) (node (lf 16174686353) (lf 9371909845535072895004) (lf 16174686353) (lf 16174686353)) (node (lf 13893197967) (lf 882794047046451212) (lf 13893197967) (lf 13893197967)) (node (lf 68727329169461) (lf 9076680866765797359628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650343447) (lf 6715371526736136437776) (lf 1107993268392362052) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 7896044225443127574568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 1125988427461771284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1702428837122097210) (lf 801718805977251854) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14832345229) (lf 6346436649659320827928) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 9371765743541136310324) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 1157562554597195818) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 801722104512135188) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 3547567) (lf 6567806593440074252326) (lf 11476770955)) (node (lf 11068532865974057410572) (lf 9150548914451132366872) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 120410416439435) (lf 9298239989218691383372) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868396) (lf 6272559594774731063308) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 5435957263) (lf 3424633) (lf 945849387216158762) (lf 5435957263)) (node (lf 1089973376620322962) (lf 7379481342685233922078) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027432137) (lf 1125988426924900364) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982617780) (lf 9003074034455920082956) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782210711) (lf 7527109330774125920272) (lf 1126010965705162826) (lf 118209782210711)) (node (lf 12416622761) (lf 9372062974519473537064) (lf 12416622761) (lf 12416622761)) (node (lf 16577650899) (lf 88520753217558) (lf 16577650899) (lf 16577650899)) (node (lf 68727732084845) (lf 9076707889463073259534) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10671546511) (lf 6641602569237720039448) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 9372080995515052818484) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 1157562555134066738) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 9076707892761608142868) (lf 3162383) (lf 3162383)))) (node (node (node (lf 42334217674757) (lf 3457357) (lf 9224173768856100552742) (lf 42334217674757)) (node (lf 34637770743823) (lf 7526983236581629083676) (lf 34637770743823) (lf 34637770743823)) (node (lf 59929625468941) (lf 9298276023513268551766) (lf 59929625468941) (lf 59929625468941)) (node (lf 17114685647) (lf 9224047653772882788364) (lf 17114685647) (lf 17114685647))) (node (node (lf 14161207443) (lf 3408255) (lf 9002893911361545863218) (lf 14161207443)) (node (lf 16443187381) (lf 7896107270340352737310) (lf 16443187381) (lf 16443187381)) (node (lf 133605361377491) (lf 141296774479886) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775308983) (lf 6124994650483552600078) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454292) (lf 9150666003643397701648) (lf 1126029657402867816) (lf 972878685320454292)) (node (lf 12685107371) (lf 7896125292435443646508) (lf 12685107371) (lf 12685107371)) (node (lf 14564384969) (lf 909818394999078950) (lf 14564384969) (lf 14564384969)) (node (lf 9445872510601273245884) (lf 6272568606372032331796) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12081004712) (lf 8043564126041450856472) (lf 12081004712) (lf 12081004712)) (node (lf 1548473) (lf 8043735279319965663286) (lf 1548473) (lf 1548473)) (node (lf 1056861) (lf 141300801011786) (lf 1056861) (lf 1056861)) (node (lf 3293463) (lf 6567788570245471715350) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 319495) (lf 3244331) (lf 801723204023762966) (lf 319495)) (node (lf 12416524455) (lf 9371765728147973521432) (lf 12416524455) (lf 12416524455)) (node (lf 116561924391109) (lf 9298077849736501100602) (lf 116561924391109) (lf 116561924391109)) (node (lf 974953) (lf 134148204068897) (lf 974953) (lf 974953))) (node (node (lf 918828892453732493) (lf 3408225) (lf 1098969576328986662) (lf 918828892453732493)) (node (lf 3288670225) (lf 9371765730346996776988) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 725157614727577612) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 7231925394598193938444) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 7600761199080276983824) (lf 7748542345840383574084) (lf 117110136283283)) (node (lf 101717107859607) (lf 7379508369780556333096) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1157532866306408468) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284696) (lf 9224119712466432475150) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 981886983818330250) (lf 6715326495137909162008) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 4094009373) (lf 7600959373956556062766) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 1157536166317735978) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105599) (lf 6567806583544469602324) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9740205143287027253252) (lf 3424565) (lf 945838392099880982) (lf 9740205143287027253252)) (node (lf 837765199746654346) (lf 9150503878454858579992) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 118761216090308) (lf 9372026963314640552008) (lf 118761216090308) (lf 118761216090308)) (node (lf 2056427) (lf 6272532573176966791180) (lf 2056427) (lf 2056427))) (node (node (lf 113810124972175) (lf 3178869) (lf 9224173771055123808298) (lf 113810124972175)) (node (lf 168229171789875) (lf 9372026939125384740892) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465229) (lf 1157540562351046668) (lf 5436465229) (lf 5436465229)) (node (lf 1675407238955171892) (lf 9002920912068589207564) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 30238650327047) (lf 7527046280379342618640) (lf 9224434994127162933316) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 7822320299542938452008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254355) (lf 747680010172940310) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105067229371) (lf 9224173755661961019406) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 121508719730829) (lf 6862945483724127797272) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341807) (lf 8043681235024925491252) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 945853789087875122) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 9224173758960495902740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 3260741) (lf 765703203097755686) (lf 13624270987)) (node (lf 15906218155) (lf 9150566928849641881624) (lf 15906218155) (lf 15906218155)) (node (lf 1053962173398212746) (lf 9372081008709192351820) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104396091597) (lf 7748299120674179547148) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316511015053) (lf 3219847) (lf 1062942977796407338) (lf 97316511015053)) (node (lf 33538661834773) (lf 7896017198347805163550) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 725162012908371982) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 5534689832924518449166) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419851410) (lf 7600977371862391160848) (lf 1062964968028962898) (lf 963870386419851410)) (node (lf 16711622825) (lf 9371756731943835041836) (lf 16711622825) (lf 16711622825)) (node (lf 14967038103) (lf 1157554856673509398) (lf 14967038103) (lf 14967038103)) (node (lf 114852675792889672658288700) (lf 9076743918260092289038) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966841503) (lf 7895981166252251250712) (lf 14966841503) (lf 14966841503)) (node (lf 17114325167) (lf 9371783759039157452854) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 141300398358596) (lf 14967070927) (lf 14967070927)) (node (lf 3440913) (lf 9076743921558627172372) (lf 3440913) (lf 3440913)))) (node (node (node (lf 81000834017453136398098442) (lf 3162451) (lf 8707745999584586399782) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 9371657643955939688476) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 9298239996915272777818) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654084772046) (lf 7453232280287582666764) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 1220629) (lf 3539327) (lf 909824988243640370) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7600977379558972555294) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1089990970819895442) (lf 1098966829294845966) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204310192311) (lf 7453160223793056235534) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14698143901) (lf 9372080975723843518480) (lf 9076897092324469669996) (lf 14698143901)) (node (lf 12819325099) (lf 9298077842039919706156) (lf 12819325099) (lf 12819325099)) (node (lf 16711885013) (lf 91266444738593) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 7748308132271480815636) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1474732) (lf 6715425574329711493144) (lf 1474732) (lf 1474732)) (node (lf 1515697) (lf 9150548930943806783542) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 1107996569813041226) (lf 1827033) (lf 1827033)) (node (lf 3424537) (lf 747680008495218710) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 141837671120900) (lf 3473693) (lf 6567806584643981230102) (lf 141837671120900)) (node (lf 3691372583) (lf 7896017195049270280216) (lf 3691372583) (lf 3691372583)) (node (lf 2105505) (lf 9150666024534118629430) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 115459526295634) (lf 1810641) (lf 1810641))) (node (node (lf 112710479093899) (lf 3342675) (lf 909818391173873702) (lf 112710479093899)) (node (lf 12819226795) (lf 6641602571436743295004) (lf 12819226795) (lf 12819226795)) (node (lf 114912724033677) (lf 9298276037806919712880) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 9076545758776975998988) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074117) (lf 6862873421732043227152) (lf 8707809056576439468082) (lf 46730922074117)) (node (lf 34638307680295) (lf 9371900839435329765406) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158341) (lf 1125988427059118094) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050111280234678) (lf 9076473702282449567758) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14698373277) (lf 6715317487938654404632) (lf 14698373277) (lf 14698373277)) (node (lf 16845856947) (lf 9371909854331165917228) (lf 16845856947) (lf 16845856947)) (node (lf 1794139) (lf 1098969579348983846) (lf 1794139) (lf 1794139)) (node (lf 17114816735) (lf 9224047658170929299476) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 4899086343) (lf 3391789) (lf 7748515298953851863062) (lf 4899086343)) (node (lf 1342104577880981547) (lf 7600959361861928157208) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14430101705) (lf 9150666026733141884986) (lf 14430101705) (lf 14430101705)) (node (lf 7584161833) (lf 141304022384744) (lf 7584161833) (lf 7584161833))) (node (node (lf 43432789811215) (lf 3539297) (lf 9224434977634488516646) (lf 43432789811215)) (node (lf 11879702673) (lf 9371846795140289593372) (lf 11879702673) (lf 11879702673)) (node (lf 14027448523) (lf 1157507577001721868) (lf 14027448523) (lf 14027448523)) (node (lf 16846315699) (lf 9076599801972504543244) (lf 16846315699) (lf 16846315699))) (node (node (lf 810733705035423890) (lf 6346391609265000529936) (lf 945863680867319876) (lf 810733705035423890)) (node (lf 100617327796375) (lf 7379517376979811090472) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 88520618999828) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410180837560) (lf 765690008958222350) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10478164998020239958036) (lf 7822131139562495524888) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12685107357) (lf 9298059828740921819182) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 1062942981353209898) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 8707628896098669903892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 3350935) (lf 1062931982680129558) (lf 2885787659)) (node (lf 1417261) (lf 9150512885654113337368) (lf 1417261) (lf 1417261)) (node (lf 1486230763086635018) (lf 9371900864724097204300) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 15772246187) (lf 639588119879991308) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394321764490) (lf 3211639) (lf 9076680883258471776298) (lf 927828394321764490)) (node (lf 133603213615283) (lf 6715371534432717832222) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965257) (lf 1062938032141598732) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 9002956940865608237068) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256777044239291965446) (lf 9297942718657935556624) (lf 8707809069770579001418) (lf 10256777044239291965446)) (node (lf 8120639541) (lf 9371864816135868874792) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 1157522970835828758) (lf 65426781003799) (lf 65426781003799)) (node (lf 138004481663163) (lf 9002893891570336563214) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52231030431767) (lf 7895963151853741735960) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228243487) (lf 8043744285419708792884) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 1062947379399721010) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 9002893894868871446548) (lf 3178761) (lf 3178761)))) (node (node (node (lf 15944059559947) (lf 3162443) (lf 7231925408891845099558) (lf 15944059559947)) (node (lf 15906349229) (lf 9372026936926361485336) (lf 15906349229) (lf 15906349229)) (node (lf 59928551710789) (lf 9371909876321398472788) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399415980) (lf 9224038646573628030988) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 936845490254913676) (lf 3375485) (lf 9076897056040585953322) (lf 936845490254913676)) (node (lf 11363716799950764785684) (lf 9150404802561591132190) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 185823237144659) (lf 801729253887852558) (lf 185823237144659) (lf 185823237144659)) (node (lf 8523800631) (lf 7453151216593801478158) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 7822347307946563190800) (lf 9076861049233799479378) (lf 5972893719)) (node (lf 67624193450035) (lf 7527172396562072010796) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401673) (lf 1125988427595989014) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180253) (lf 1125977980356329486) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270361) (lf 6715398552731947221016) (lf 270361) (lf 270361)) (node (lf 466993) (lf 9371846809433940754486) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 1107993271278157892) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 1125981278891212820) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 172037) (lf 3408159) (lf 765694407004733462) (lf 172037)) (node (lf 100617059377319) (lf 7600878297068635340824) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412128261) (lf 7822320309438543102010) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105561) (lf 1098993768604794962) (lf 2105561) (lf 2105561))) (node (node (lf 112711552868493) (lf 3408215) (lf 9224281855247157641254) (lf 112711552868493)) (node (lf 11745419407) (lf 7527055294175667142684) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 88520216551438) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279994892218925104) (lf 7453250294686092181516) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10182981046451145187332) (lf 7895891089861657165840) (lf 1098976173398753330) (lf 10182981046451145187332)) (node (lf 65424633258023) (lf 9150666011339979096094) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 747686058761961492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393785) (lf 7231871352502177021966) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698143883) (lf 7895909108658213191704) (lf 14698143883) (lf 14698143883)) (node (lf 4094124085) (lf 9150666019036560490540) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 1125991177113255974) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114783935) (lf 7453232284685629177876) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 4899086341) (lf 3162419) (lf 9076680872263355498518) (lf 4899086341)) (node (lf 102816082665643) (lf 8855337958876459368472) (lf 102816082665643) (lf 102816082665643)) (node (lf 1753294) (lf 9372062984415078187066) (lf 1753294) (lf 1753294)) (node (lf 66528037642313) (lf 1157560360539963508) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863536647) (lf 3342701) (lf 7231925411090868355114) (lf 43433863536647)) (node (lf 16174686381) (lf 9371864809538799108124) (lf 16174686381) (lf 16174686381)) (node (lf 1695947) (lf 1157518572118163468) (lf 1695947) (lf 1695947)) (node (lf 68727597867093) (lf 882782499758440460) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087519273109) (lf 7895918111459421437968) (lf 9224317900536851087428) (lf 954862087519273109)) (node (lf 135802505322663) (lf 9371765736944066543656) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 1157559254585868308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727731871803) (lf 7231925395697705566222) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12684861589) (lf 9150296712871999160344) (lf 12684861589) (lf 12684861589)) (node (lf 16980091061) (lf 9372080992216517935150) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1107978977626996778) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 7231925398996240449556) (lf 3260675) (lf 3260675)))) (node (node (node (lf 5033517067) (lf 3473729) (lf 9076861016248450646038) (lf 5033517067)) (node (lf 59927477723179) (lf 9150539907251877609496) (lf 59927477723179) (lf 59927477723179)) (node (lf 129206509478091) (lf 9298140910026889052236) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722466349) (lf 9224011624975863758860) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 3309943) (lf 8707773023381373927466) (lf 1187857)) (node (lf 837769598330101906) (lf 7379472335485979164702) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027448521) (lf 1107962482066202636) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863540) (lf 1098955282677825548) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 100615985488019) (lf 8043600150440423374864) (lf 1062960569982451786) (lf 100615985488019)) (node (lf 12416639145) (lf 9371927866530652176424) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 945844442500841494) (lf 14564384979) (lf 14564384979)) (node (lf 9298289549712696230074) (lf 909805197034340366) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10551960982613844549654) (lf 9297915701458217795608) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819325103) (lf 9150666023434607001652) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 1107983375673507890) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 909808495569223700) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42333143965709) (lf 3293515) (lf 8707664934791293583398) (lf 42333143965709)) (node (lf 26941189349415) (lf 6198817663272125448220) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 9372081013107238862932) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734799) (lf 7453160222693544607756) (lf 17114734799) (lf 17114734799))) (node (node (lf 14161191059) (lf 3506557) (lf 7748515314347014651954) (lf 14161191059)) (node (lf 12148170901) (lf 7896044219945569435678) (lf 12148170901) (lf 12148170901)) (node (lf 133605092925651) (lf 1157536164438687758) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775538391) (lf 9002677718788222386190) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 972865490711134356) (lf 9150566924451595370512) (lf 9224480037820018114642) (lf 972865490711134356)) (node (lf 103916399648939) (lf 9371846803936382615596) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 1157522971909570598) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345131196) (lf 9224470993237368012814) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319065) (lf 7600842268271616311320) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 7822347328837284118582) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 945866983227408458) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 9224470996535902896148) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 4630683653) (lf 3326247) (lf 7231925400095752077334) (lf 4630683653)) (node (lf 1384489) (lf 8855256894083166552088) (lf 1384489) (lf 1384489)) (node (lf 1459212463588810756) (lf 9298059835337991585850) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9445732885817342951584) (lf 1126015366369067090) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828891648401546) (lf 3391835) (lf 9076743931454231822374) (lf 918828891648401546)) (node (lf 7583703087) (lf 7527091322972686172188) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 141303082745889) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 9002776796880513089548) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 6420169578360718196752) (lf 9076897060438632464434) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 6715398561528040243240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785989) (lf 801729254290505748) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955257345633878072) (lf 8707610878401625505806) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 981871590655541386) (lf 6346391613663047041048) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 4094074925) (lf 7379508373079091216430) (lf 4094074925) (lf 4094074925)) (node (lf 14698569931) (lf 882798996258062378) (lf 14698569931) (lf 14698569931)) (node (lf 1056893) (lf 9002758786880050085908) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4899282961) (lf 3309875) (lf 8707773012386257649686) (lf 4899282961)) (node (lf 129205167038635) (lf 7600977376260437671960) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098593321028) (lf 9371909869724328706120) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16846266603) (lf 5460875833932270125068) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 8707664936990316838954) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 1157532865769537548) (lf 1827023) (lf 1827023)) (node (lf 1675407239156768852) (lf 9224254819355742208012) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47830836387863) (lf 9371702673355143708688) (lf 1126007667170279492) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 8043618178033072422952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1157562553120800788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1702429936633724986) (lf 8707664921597154050062) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14832607389) (lf 6420223625954293252120) (lf 14832607389) (lf 14832607389)) (node (lf 9298010295745849426076) (lf 7822257255745224917044) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853197) (lf 882803394304573490) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 8707664924895688933396) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624254603) (lf 3178821) (lf 7231889380094826070054) (lf 13624254603)) (node (lf 11879686315) (lf 9298122867041077215256) (lf 11879686315) (lf 11879686315)) (node (lf 981897982156300426) (lf 9372026965513663807564) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1639371844329504812) (lf 6567707499954620760076) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 3288473613) (lf 3449251) (lf 8707809052178392956970) (lf 3288473613)) (node (lf 1482805) (lf 6715425577628246376478) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 1157562552583929868) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 9076897039547911536652) (lf 2023543) (lf 2023543))) (node (node (lf 819742003801809042) (lf 7896044212248988041232) (lf 9076897073632771997770) (lf 819742003801809042)) (node (lf 12416622745) (lf 9372080988917983051816) (lf 12416622745) (lf 12416622745)) (node (lf 14430134423) (lf 82472029978646) (lf 14430134423) (lf 14430134423)) (node (lf 68727732019261) (lf 945833994053369870) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12819095703) (lf 7379472332187444281368) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 7379535399074901999670) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 909834887673495620) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 9224281845351552991252) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 7453367402570055188518) (lf 42334217805837)) (node (lf 97318524510375) (lf 7600770212876601507868) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 9372062999808240975958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114685615) (lf 6272640659568023879692) (lf 17114685615) (lf 17114685615))) (node (node (lf 1466515) (lf 3441023) (lf 9076680887656518287410) (lf 1466515)) (node (lf 12685058197) (lf 8043681222930297585694) (lf 12685058197) (lf 12685058197)) (node (lf 1089990970954121427) (lf 1062938032275816462) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310421719) (lf 6272568603073497448462) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671595667) (lf 9372026932528314974224) (lf 1108019656671527016) (lf 10671595667)) (node (lf 138001394393259) (lf 8043699245025388494892) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711885015) (lf 1157536166049300518) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 6567716511551922028564) (lf 2089087) (lf 2089087))) (node (node (lf 12081004712) (lf 9150368770466037219352) (lf 12081004712) (lf 12081004712)) (node (lf 1548465) (lf 9371900852629469298742) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 1062960573539254346) (lf 729169) (lf 729169)) (node (lf 3326231) (lf 7231871356900223533078) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1543626759) (lf 3260715) (lf 8707664925995200561174) (lf 1543626759)) (node (lf 101166882300070) (lf 7379535382582227583000) (lf 101166882300070) (lf 101166882300070)) (node (lf 116561924391109) (lf 9371864826031473524794) (lf 116561924391109) (lf 116561924391109)) (node (lf 860199) (lf 141303619682408) (lf 860199) (lf 860199))) (node (node (lf 1171471) (lf 3440993) (lf 1107976775717945382) (lf 1171471)) (node (lf 7583703081) (lf 7379535384781250838556) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139599) (lf 725160913262510092) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846348531) (lf 7748434228663000907788) (lf 16846348531) (lf 16846348531))) (node (node (lf 99516339658901) (lf 7822122127965194256400) (lf 909834883848290372) (lf 99516339658901)) (node (lf 135802102669479) (lf 7600869298665473605672) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 909815645347594260) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153058410315284664) (lf 6567806580245934718990) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983952547978) (lf 6862900447727854010392) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 8389107757) (lf 7822320302841473335342) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 945849391041364010) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 7231889370199221420052) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740205152083120275460) (lf 3359031) (lf 8707809041183276679190) (lf 9740205152083120275460)) (node (lf 1053944579064430763) (lf 9371864807339775852568) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1663051) (lf 9372062992111659581512) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 6567680478356856487948) (lf 1925323) (lf 1925323))) (node (node (lf 113811198713999) (lf 3277173) (lf 7453367404769078444074) (lf 113811198713999)) (node (lf 168229171806259) (lf 9372062967922403770396) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965263) (lf 76972793536524) (lf 7583965263) (lf 7583965263)) (node (lf 136905641320629) (lf 9076707888363561631756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832447049751) (lf 7600833256674315042832) (lf 9076897070334237114436) (lf 47832447049751)) (node (lf 1515577) (lf 7896107275837910876200) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 1157516373765963798) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067032763) (lf 7453367389375915655182) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8117414157133615890572) (lf 7379454317788934766616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341791) (lf 9371846808334429126708) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 1157540564901183538) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 7453367392674450538516) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1400971) (lf 3293509) (lf 8707628905994274553894) (lf 1400971)) (node (lf 130303739125901) (lf 9298140881439586730008) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 9150666037728258162766) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 666609717644263436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 792721505079378060) (lf 3244411) (lf 1098971775352242218) (lf 792721505079378060)) (node (lf 64324987412501) (lf 7527091324072197799966) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 1157507577135939598) (lf 16174948497) (lf 16174948497)) (node (lf 8121147479) (lf 6124985643284297842702) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 7822338300747308433424) (lf 1098993765584797778) (lf 1253401)) (node (lf 16711622809) (lf 9371765739143089799212) (lf 16711622809) (lf 16711622809)) (node (lf 16577650839) (lf 1098966829831716886) (lf 16577650839) (lf 16577650839)) (node (lf 114852675792889672121417788) (lf 9224317870850037137422) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627843072142) (lf 8043555118842196099096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 7822320307239519846454) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 1062957275004371012) (lf 17114587355) (lf 17114587355)) (node (lf 3457297) (lf 9224317874148572020756) (lf 3457297) (lf 3457297)))) (node (node (node (lf 81000834017453136196747268) (lf 3195219) (lf 9002893904764476096550) (lf 81000834017453136196747268)) (node (lf 11879702671) (lf 6420223628153316507676) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871749) (lf 9372026973210245202010) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654084772014) (lf 7748380185467472363532) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 15944596496389) (lf 5756068777307456864272) (lf 8707773027779420438578) (lf 15944596496389)) (node (lf 1499191) (lf 7896125284738862252062) (lf 1499191) (lf 1499191)) (node (lf 1089990970954113170) (lf 1098956383061966862) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1144050661371822294) (lf 7748308128972945932302) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12550643859) (lf 5829873772398985314328) (lf 9224480052113669275756) (lf 12550643859)) (node (lf 138001528610987) (lf 9371864818334892130348) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 91270270484518) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 675621314945531924) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1368103) (lf 7379508360984463310872) (lf 1368103) (lf 1368103)) (node (lf 1515681) (lf 9298122883533751631926) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 1157560357721391178) (lf 1827025) (lf 1827025)) (node (lf 3490073) (lf 8707610882799672016918) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p41869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17042e281b50362107c72c430986123994421c1f3012d0c2609281ad084a3ad2180cb2b07be0f6c1eb83d107e60ee418481eb005e00ac01680d303d2003c0068be3137e26044e889bd137626dc3ca83930152068c4e18801100617ac26787c50f76210c42583e9068a0c044e6836b0b021cc43968617139216e44e74c33931228d450f8a0b0f2a0e4c0d1880110061f143dd884310960fa41a2830114620dac39487310e5a28b451986c70b721dc260ac6970e01303e52380a913ed2f8e59583db07ae0fbc9104b21964228d25f0c1e92486485c91f92410beb0d042fa4bdf82ee05e40054bbd9d4e0c3410d8e8697730c347cc4ba786762db635182d296d718ec24b4b6980a6024a35fc7270e4a1afc3834b618d3e1bfa59ac7950f3229aa599c369057d2cb63e188a6965704c404f8b2983d62c960ef8b238bd6179c2174b218f2a143a58bc20f0665143e50589ff0776287a184c1eb026200bc01680d301aa07a404f800f00220034287833f07da0ff41ab835b06a20d7c0ef85fd0bc2179c2f585ed02de03ac58b830902f604845908b2307762cb4595888b16512c8e59a8b3711162cca590cb251642222c5914309805a2c5c069809f001e00341848b318016017c58fc21305252c5e3ca879916a92a961e292548fdf46a43f74a9f8f7a2352546c1a5150717e440188eb11390c260f48a8d15060e640d18803100a1eec3de884b107a0fa41718309165e0f2458b4a83950602a453f4a8d962a02a458f450f83d604c40b691f50ac617f4302860f0afe160c2c2857903be03ac1dc83d107ae0f6c1ef850f02fa047c5468a95153e1e543cc8c3e953f2a7c2d0925f177648ec5f04a9f977a48ec5f14a9598662ee45ef879924752a3660a8799181e3044609888b8b42497a287c3b90a1e2cc45a08b2715020e4c3cc83450a8b48540d1450f825a0ee42878a8d152a2a9c5528a9f0f2a0d140f98a890722088c1f48253109623ac413450f87d62d840d18803100a201c3dd87bd0f7e2274445882b03e60bec5b485ad0a1e144c932854504aa094c32482230eea2e943578ba68a8b2dac2a28b6ca4cb304460a85458f3215125b4cb69181e2e7c111825296c30e4c1ce81f316c1498e2cf85bb0b8226ac4d3925f8b96497a930c41b012d0eee1dd923a86271e64174883b0f76212c46983e906261c4a92fc56509c617e4287925d913a496e475888891471f0445185f8a4b30f3c4cf83b907aa0f744ce89b324af1e5491d49ad873e21da416c5a90c9e20b2414c79f0f421e8c4d889af135a16ac1cf86af0ada193428982551116235c41448778b5e1944416c25508f220b44528876a4ab0d04374925387d2476c928c849249f23cc478524d91ba1fba925c7930f3a1e7c3d089b3136226bc1e4924987360d1c923c6b12479491636e86e914a948ee1c7834105720fa491d82e2a487279c0548a0ea48327940548a02a47f2614054898ca47b0ba41f4923b907623ac42552398f32144c44487bb113a234c2fc85490e252b3e15582a5159e48241cb82e9107620f43dd87bd109620a41f4827504a548de2c08724a46b0154005523389b61a52918c6370cd548be1ce85290836268c2d881ab100e1efc41582550c9219443ba89b0a45b18dc33445f5873217d2915c65b0c3548a60f791f50c1e1022913c1ab05d2201446b883ca44b1a7c30d52238112002a2fac2b9077617d41715221842a087a90fc1ef02d948762bd84d52437106c21e52198c6e186a90bca21015227a2564cac906b6267a90ac80907d21f044284d119a1e34442045213939e47dc5a152119b2a364c204520f8f1219fa906c2f3241708740fd520995aa47dc4cc51bfa37e1fba903c35b24054816458881ea40715fc8fa520185de049a8ffcd131a2a10228fec00323f7111c8cad195045547e6353861aa3ef07bc2c18172a3eb07bc0b947d78fae237443451f389d211248f8c86b110147be322861aa3db1a7c8f051eb8c82186a8f4c8cb0fb1479e323845c8a8b151429f85f8a3cb1a9c8f051e391e6210a8f0c63d0c35477e3c1870688ef110423b51dd8c7a19f23c0c7950bae1e028edc7950f0147663cb85b307d206ac42591d791d6200a8eac79b0d1a0fa445c88bb109d474e3cb879b0ca9474644088df9196237a8e7c05504b6024a8e6c6a30c3522ce479888c90f322cc4798878910b13a444286bd0f6a2302454c8db1151472e17d81fc8beb20ec41e87bb0f7a212c40283e90bea06aa3f9c8b10fe515663508558a393467422547ab8f56001a8e3c04f089647168ca822c9047012c139822c8f731ee441151c390421ece00387b50f65205e3dc8816a38323743eb51bf91ba21fa435c8cb10d546f68c7887ca3671e8c3cf91b28fc7236c3f151bb8d621abc8dcc2bd235e13a28dbc899110946d64588882a367097433351b189d60afc8d7c885113220da8d6ce2f0a0e37a28d5c30f234946a646e88308ab31e843ce840107e61bfc38085590665469e0848d2ea34b0c346b251a3861e0afa3e7c8db0f9d46864588834a33f11248cec00710d6232c3d5519b809e11228ccc7a10f3e0bc43675197a32210528cac82123272264437519190ce463e46d8856a31b1e843ce85550dfd462e07d82d4a31303cc005518780a2002a40ec8cb10394616327865118f9204e46e8812a3071e8c3ce82850cfd) (ReplayFast.packedGroup 6 0x4c48fb898105c603ac094857b2482017c0309255138216c40d288070f7e21d423c8649087a49945ce83f907f6066a5cec1f910df0a8c13542e381d61c8a129c301026200bc01580d303d2033c04f800f001a2e7417189a1131202940e181c5014e27ac5138c0f1866328c6508c9f04a60fac9214253854a094c437840913ae09641d28293041e143a619c00f00a62da404a8723099a03dc61991fd164130ce4c4800f001a07cc90b8b1713fe287c2fa8a0a981f2624932886f07d60fcc1ee83cf07aa30ca437c25316551c8e029800a85c72e74180802b019e003c008800d05c61c8c1f883f310de47f472c922f17c206641e78c0ea45f1c8c5ce802b005e04c4180830507de4852437c72307e60fc45ce8301005e00ac07581290af621bc1e781990b6a48bc267923f8bba185a917cb9d01d604a41808723001a00ac01782e310de0f3c0cc85b507aa07cc2bd83f307e20fac069800f05f648bc29784ed085d48be17d81e924da176c91f897f245e265a936c5b50af610e430b523f814e283c09f8a4290df15ec1f983f102620c14267886f033217742da861690df0fbc91f472385c62e741808131005e00ac067800f001a1c8c43781f316d2328c64f830524da0a94204526d80560c045ce886f05c61c8c006800f019e07cc5b480111cb20e8c17682f90332395c93680f90b320654733805f1caa0da44cf80a7144149b61738c9f194648cc21284d50876185c2ed842ea46715ec2994305860a27ba437c72305c60c04067800f0022003443782ab16d2086c7298cb38c3e397a437c1f316d2328c72c8c9f0812066e1d18be10333066c00481988e470b8c5ce8301005e00ac067809f0022003407581290af647f443782a5246606640ca85b500be0184149820f24da19e42ee82f705f60bbc65b861b0a3a167434f872324e610246598ccd19a649c466252739962332c6688cc124e30c443858a18a4db04a4098926ca4df176c30b526d854a16d42bd82f7196e49a428e859d0c7a186c34f926b8ac210ba919c2a5001a07cc0758011074632dc20d800b00be0bbc919838b0cf2186c34f926b0812334c30e8cc4a4d7334430e8cc0a4670e8c177838b0c7a186c3a1873d0cfa19ac5dec7a3246521be06780eb025247f4098830513de49ac0cc819500c22ef42ee85b505ee0bbc65b851d10de1672935c0cf01d604a48fe81312482017c9358bbd880a100c267857b02620bec177821b0e4e0ccc21e89e70a52109c61f85e90e0a2ef418883151cf149ae1d182ef10de0e2a65bccb5196e1022934c6010c061022437c63d10dd495620d85bd09254906075800aa3fb07cc5b442e383fa0aac8fe921523fa0034008800f173a499417181fd055603e407b8009060204c401580d303d22c5c9348ca31cb2327c20483a50336263692082e7014e49544c65269a4ca00ac06981e9019e003c006809509aa485c0cd85b72482029c4c685dd089a167431e82ab04ca186c34f9267081234cc30e8d28a4cf34c430e8d26931b26345018a210bea283a920c97f133a267c2fa899aa42f0aac1d2822f0f6a0e2c24e82690c7a186c3a1867d0d2b1e8c34a51fd801a004400780cf173a499417181fd01f203dc0048301026200bc015830513de47f41f883f3248239646079216a4ab177461f5241819e04c41808b9d24ca0b8c00480f701f207f4015802f060a27bc8fe83f307e2133c04a9241033617742db844d187e167431e87890cfe19842485241819e0b8c004813106022e7493280f701f207f4015802f060a27bc8fe82ab247f0f3491051fd8556003c008800d23fa328c72c8c9f08120e9490bcbe1033547f615580950f6a066c2db85dd089a167431e82ab10df186c34f833724411ed622f8247001e00441b083a5239e47fc8fe87b5081234842408d1c8f6b346c2408d1e860b02a4053920885c72e7493283010056034c0f4800f0022003400182e3060a09b41e78199032a161c029805f00c207f472a8e5b048e08a441087b510de4954225430587e60fc4932800b00a6328472c8305181e2f840cc4c0f86f60f3472b89e7061a085472942e3973a4994180802b01a607a404f800f0022003400182e304da0a94005805300be01846518ca103fa327c72a82931cb6091c204820f074a08a40cc88210b0e1ed4437844b014e26744cf83bb13350b8e93281310016014c02f8ca31cb207f464f8e55055610241d2819905c62f862ee8c3f05cf16d42db842485c7328c64f8409071a07a491f924117c2485c0d188050f7a20f417182b706d20cdc8f68e6685c70b8c17383470d5a303c3d085810e4d4996075812696430f741e783d51641497e320867e93df269405289eea4ab029c92c899a860b0ee40f4923f24820c141cc81a30b02200c60787bb068e494642583e8a4870f741e783d518662c8290ac28d043d46a609f8a0e860b0fcc1f783b903d248fc92083990346200c3dd884b07d20d041a39243181e1c94197821e84a70a941ce81a31002200c40387c50f761efc478884b1056094c1108293041e19ec5058a350f2a476c18283e8987f133c21d861693cf267405289e6973b04c45784b258af210b2578d1f50af2160c2164ad595e202a40538ad495e32bc40528b9c86032c941804be38efa2f7e92883e8964b04c404f81eb07da2c92180cbdf06012cae0f989d6883f)) (q (ReplayFast.packedGroup 6 0x16ec93748298f2a168439885f910521df24f2c3ad03da170409281bf00a6002c02984f113c926d63ca87270d921c9435686c7134e1b5c4d88395872a1cb42d589b493130eb40f682a508120f744d98795152a26744d486e90d7e1c141848989134d2b162eb879509aa268c561c5a90bf2476c414d24f11350c261d681ed0b8204940df8fc900a6106c18447f183d2033c1828a7f099e109c4d487f1135e1e644fd89a7111626ac2d88829148707cc4cb49fb875a07b42e08125037e014c005805313d303e44f2c53103e649823f8c4cf0f421c9c36485b10d8e269c4d589b10f2e222a3d6c79d0e0a29ba2d8c1ed13d10f2626781ed0f421c9c35f86c9087a17a421285c50c2d0f060068011001e0354069802b005e0c040cd811503d20f240e181c5014e0f043d685630c1e15d42c0857b0fe22a5415281ed13ca284c52a8a4d06821e6435983bb0626288c1c685b093cb0a940f6813f143227944c0d21508111f665218a9523511eb615289810f5a133c3ec8427152a07b44fd8a1314aa1e641dd8a23074e0f3c204879d0e0a296436e8a6e93f704fc50c89e513f61e7450e8705151b1b6c537cd33035a334a4fdc1ed08120f741e78a1d14121b6c3798a1513d316ec91f49e5868e1e641c683b507d2286c42586b113a71eec41d82e88f5b0a940f68a95141e0d044e98a8d148e1e641dd8a21074e10243cf87ad1491274e1ee83cf1496495c51049819406109c3f8ca07027e2a544fe47d9854a1e843938a8d084e1c9434b83dd07aa1c1a1e0c0a503da04c40f4830513ca133c1e085630bfa181430785750b0215ec4f989f713e21e641a386b3111648e44fa85a913da1e062268c3f0926021c362c18100150f0626780a5038a070c0f486c513ee1e641a3842713e604fc4f3878107821e7c4fc87ad8736491a1e0c1ed0782185a3c0c5bb0b8227d444589f087830d1c3cc85dd0bd227d44fd86db0de627a42fa82ab0782274a379c3470f322602362c4cf014a07140e181ed03d21e8439384270e4a10f435689f30dae04fc5f089e713ea1bcc4fd8795111627c43628a6f13f10f260068011001e0354069802b005e0c040cd811503d2266c1e4826d054a496454a899d0f022a344d74781833607b4180802b01a607a4007800300021e641a383bb0f02267c05c83a70fb210243d6879f0fe226c40a1839b0d6215a41894a95854a083c10f4781868e1e640f683bb133e0e9c204879d0f3e26cc4d883c50dba0e6c5ef8780951b07b43d0840915030ec40fe43c9826207a41829209079229fe2ba85810af626a44d789a70f32262644589ab0a8b06040c2800a8793266c92584cf03da109c4d48989079226bc3cc85448793133c393843d0e4a1ab436b86f317c226cc4d587950b9e0f2444589a70d8a26c4537c39b0b4a1cac4dac77d0eba23c447988e6933305fc4c6c1830015262691082ab03f915162a292630c2d15161a387990b9217742f489ab13661b6c1e485450bea267c4c0c38f0e622f8a2fac1ed074e0f34204454587920d1c3cc82ab132e0f061cb9252873314b40d1c0eb025504560f6813103d205b48fa91f7023e048408a85630c0a18342c28579034602940e18399054a17d42d683c10a8a0d041a38be48b5b0f541078ba7162d15161e085450b5a1e6461a813f17c917d61d383cf245116b691d8a95071e2f94359923c8a8b2f5c09f8c1087832ec409f8bba873307a456a8b9f17422e5c5d286b3068e1e6491c888b0b522e8c5cd844d035a0d7e2118492834704c48fa85790b0a07b40b68121023e47dc57a8af315b22be435981af068e1e64567888b24522bdc1dc818715da0e3c91e419b860200bc015802d01a607a4007800d03360cfc0d18399137e2b2c540835706be070c58e85ad16810e6619f835506b60d744ff89a1131217d451841a383360ff41f6833f060200ac01680d303d2027c007800d03460f044ca8981014a070c05389b713861ed42a2839307320e744de89b9136a0d341178b1e8f6b1e5433d89d087830ffc1fe83ed067e04c404f858306ae0d441af816f078203ac59843c183d20f0405281c3162a29fc2d68b1a878329bc5628acd158e2b0c1cc8799078215120d1c19b08020ffc1fe83ed067e0c0401580d303d2027c0078011001a0d541a7835b06ba068c3da89991cb208740fe8293045e26340cc4999819e027c8e7898587fa0fb443ac21d05251ed60f489e70f6a02941e0897f133616b44d747b5933226144f289f70beb070c2d6c3990f321512129c0a9014e26620d1c19b06b60d54932419b860204c4017802b005a03540f4800f001a094c0cd89bf15962a048fa81c50ac615fc2c28b3d168216b43cc8a8c8337094c1808131005600b406980d503d2033c0078011001a47dc4ca80a50386071405389b71386066c0d18ca31cb2327c0fd81f917c20eac15181990b630f3c20441a3826247dc4ca89c3099e014c04a81a3137216c41f883f3079e0f540cc89bb0bba16dc09f86170aea271a2d8cb6907560a8c02980950f6a49a40cc81950b6e113407b80f905fa167433c81a58d32186a0d1c981001e00341cc81a310021f1447881a5079e0f544de85f5137506965b482a300a602544e18981001e00343da8199137a06542ee85b7089a17d407b80f913761674339867b066e1ca44e589d10dae1e6c3be419b899e) (q (ReplayFast.packedGroup 6 0x267634d861a932b06fc54e49898f3a1e8460587a30c4630224c2cdf51c4e1e7430486010b3a38242c78c04930334cc3858d2891e30e2c5ee488b97e6176457548758b6606aa421ce311b5a0da46e6482d81ee002a414d1d711a51f1e3e38a9c8fb3182420383fb0fb11fc63ce8609080e0fec37987c7153a1f6607581be8f8f1e74307840708020fec07b80f101d60bf40b88d2f176a040450e46f38016333402c86f28f6b09ac3d6c05f00151e0631e874c8de734043ce8613080e101407280d112a51b1e353838701ee0b5235fc04d088d175e34e91988b630da48d8454580b2067a287c7a30f3e18d4332441f89d60f06003888311621eba1dcc7a30f3a47721cbc38703290e560b0838f800e01043d2833f91b61f1a189c61d1c350c262ab842e860303e4129c059001507d62c784e883370da415e41158f3a17a430b40d38b4e172c54181aa805f00bc015802d01a603540f4800f00220c040cd81ed022a0cfc200816d03ea26544df80a50386071405389b713861ed42678253138a0c242b185fd0c0a15d42c089c7139a04fc44589bb13920d344dc86b3247216a43c089c084a7133c20081ed0b8215ec30b85b10bd2178c4e489d1138e04fc4dd8353069a27344dc86db0de626644de41f582da07a404f8355069e0d7412981f503860714053831314621e644cc850e86270d741a7835508020cfc1dc83c1072a109c3638a13140e29542b686b306260e5c4ee8985071e08bc511439586ba0d3c1aa83fd07da0cfc5018a0f148e29043cc856d0d660eec1898a21072e0e544ed43c183da14ec09f86c7141e27f450c856d0d6648e426787990b3e16a435f8a0d0bba1e021dcc35d069e0d541dc83c1084e284c5038a550f320eec4cc8a2287830d741a783551406283c52387990776266451043b98af617041ae834f06aa10040f6813f141e27f450c84cf0b62185c50a85e9143a1b6c3798999141107d61ae834f06aa07a44cd81f513390e561178874872305fc0054253869e05b412989e713de0e44052813f13d6109c4f9439182da0d3c4f3835d06aa07a44cd81f5935e1e641dd8999159105b61ad835703f504560cd8301026200bc015802d01a603540f480cf001e0044006811502da26544df80a50386071405389b7138607d41c887930f3e1e8490989cd072a175c4e243958f46272c0928ca31a3a106c0fc89c104d2192c69643918f6a0e444e283090aea271c445854513910e461d684cf03da17042bd81250c2e06fc2f18053138e04fc4dd83d508120a8c90d809683eb04c44dc81f50f261e7c3d09213249227320fac9b9137e07b409887b503ea271418485630aea16044e389cd027e0d1c35989bb24720f542d589cf076a102433c827d0c360cec35183328613271426785b1084e272444589c683eb26fc2bd89bf099e07b42e086170bc6271c09f89bb07aa2a040fa430580a6025a0b6c1ed026207a40b691f523ee047c09085630c1e16142bc8acb163a2cf45a08b3f014a1acc1a3813f163248e459385ab07aa2d0c1da81f588120a8c0fa4115833607b41808131005e00ac06980d503d2033c04f800f0022003408a8305134202940e181c5014e27ac51382a506120eb41ca840907220f741e783d50ac628d450f8a0b027e28ac2b98577145228c436e88290a8a28b21cac7930f3e1e845198a31072a04942eb8a28872b1e8c517879f1466328c68e81f300a6275c04b864d091e34b21c8c3ad054a07b420483dd079e0f5451a8a1f141604fc51585e3072a28c436e83b9145215b44148a2d072216c21dcc3ad03da17040928617037e13341d3c05310850e5650f81ed072a28a420f8617072313442668a2f144a2cac1c8882c872b0eb409286c905fa1c8407b86a305a90c2615281ed13fe2c8418484090f261e7c3d08a33249228c2184cb21054a0e9c1d883b514661e5c287820f0b5a0a4c004867904850c160068011001e0354069802b005e0c040cd811503da04c41e083ad06120c1430785750b0215ec1ca82a513010e5605281e913e627dc4f88799111615144fa4305814e07140e181e9019e0c141ca87930f3e1e841dc87ad084e291c5248a410baf15b42eb47ad952a1e843ce87050f5a284c52c924514dd1eb63d0879d027e28745468a188d8f284409f8a4c877304946518d1d03e6014c9304395854a0eb40f6840907ba0f3c1ea8395166a0ee42138a4b1442283c52386dd13ca29042b68829148a16ec2ed861709aa2b0c51b43b9875a07b4152840907ba0f3c1ea8395166a1f6426785b107721afc5098a5514b2288c5268a530ada491441446bf827e28444458a1487730eb40f685c1024a06fc02989e9033d0e5639386c90d7e1c9435686c7084e1b5c5248a4b144229043cb8394860b0714052813103d2033c182842713e627ec4f8856507721e4c3cf87a113f227dc2ebc6af0b560f262fc925d0a250ee626785b113ea222c3cb879913f227dc3638726861307a406787f114fe2a544ce83b9134a109c4d483c9135e1b8c3d6899d135226bc3718799099e0a941d681ed081216c41ee89ab0e0a222c18489a687732a544ce83b90f261e743cf87a1136626c44d785d7078a0d1436e91db11e21f1442483e9073e290a1dcca95133a0a941d681ed08120ee41ee83cf1366267c2eb8989136a26bc36e89e5134e15b456288291356) (ReplayFast.packedGroup 6 0x17c62b888f08a230684123864d00da027466444c78f421e7438043e784d2199a11ac6a30e01048607c800a82330484032879d046a287408c8be70c26101c2028035134d04863ce87a3181204645f384c70f42302c317879f181a04845af864d0f260a6c34788b50f76209c1cf825482431e743d18c090f42302c08c8be70c5e04843cf8c0d07ce1e7411a8a1d02322f9c01a899d12a508d6288879d0f4630243d08c0b02322f9c317856f0f3e30343c982350be203f40918bb507360d1c38b89d311a517c63ce87a318121e7c60685f1024208d4714864b17da1ed4288860f0c12101c200853302e203d400580890de508d63da85f10a220464090879d0f42302c3cf8c0d0c1e1824202840107f61ac45da81230a72265417e80fb0d5217dc16a8421011208d413547b58f3a1e8c60487a1181604645f3862f02421e7c3da8c0c8bef183c2038401231205c22f8c6ad0f3a1e8c60487a1181604645f3862f0ade04843cf8c0d0c26182470d864d0c962d7c5f685f109360194047809112a62a742fb88648be31e743d18c090f3e303409087a1181604645f3862f1c36192c5f6864d16be1ab4288856f0a5a146c44580650902023c048898512a62a7434c88650d9e0d242f8488b8f3a1e8c60487a1181604645f3862f1a521e7c60681211c36192c5f6864d16be184c3078609080e101420083fb04d6125c0df8063153a222c50e89b902e1222e3ce811917ce04045da81f300722cba288c119084614423dacb5f0d17193470d45118f3a2fdc304861302421e743cf8c0d0f46302408c8be70a222fb424d80650f42302c3178e1b0c9a2d7c047809112a62a742fb89a08a23192c2068de08233184c30785110232109421e41198f8e102c090879d0f4630243cf8c0d0a222fb43258c97098616bc3d08c0b0f2610142008e1b0c622cbc10f82150f6a01940298479023221cc3dd889d116a17e4445895305421a2a445c79d0c26101c20280e5017e02ec44547b58f3a14445f68613080e101407387b512a51f1e307861308791446309860f24361e743d18c090f42302c3e38b2f0c620d24090879f181a1e4c309860f0c12101c2008bf70d5e15b42d5871711a61eec44485110c9a2d7c4ce8953006628740ba91f501fa03a4289840b092226bc24d45118f3a1e8460587a318121f1c59786310a211f1e090879d0f421e7c309860f0c12101c20083fb0f8e26d4714843d08362fdc36a82fb1a5a05d450e810302c22a746ae81bf010e26e6078800a936f004420a49b582421e743d08c0b0f3e3034309860f0c121ab435786b117ee2ed420d85390922126c08e89af80ae002a3e3c6130c1e1f1c21e49a9823a002a08cc79d0f42302c3078407080215c450e81750232002a432c79f0f3a30341d085b303d21e84605879310c926863cf879d181a0e842d981e90f42302c3c986af0ada219638b886511a51f1e3cf879d181a106c5fb87a118161abc3d18c090c9a2d7c090840508020fec10f81f3042a1b54142826b011202443e3800a8f6b1e743d18c090f3e30343258121080a0fec664806f00e22a745af87d90f692626030800a916f07cc36a48658f76200c0d445f786920d1c59781f3176917c60f98b2e8a23048470d43e797da192c70d4121931218d4324879d0f42302c3d18c090f3e30343c9860f0c12199c332851107ce17c42fb856d0ade15c45fb8be7143a106c29785310d5a048454e83a10ec223a43dd899d116a254c150868e87cf14443d1879f0c6a19944c4879d0f42302c606860f0c12268407e83e70d5a1abc3588bf7176a14bc09181250816106c50e8a9d17ce079c2d983a110ca1eec40181a690cb1e743d18c09098e219421b43e7934203f44c486490f3a1e8460587a318121e7c60687930c26101c20288b7153a07942d983a111e21d841f388e911de1eec3e088b510121a3c0d584cb00ca269e0738952916f26843d1879f0c6a199433389890c921e743d08c0b18121e4c4d3871711aa1ef445b899d12a60a84265868e934f0d2c1a38a1d023e2ed24d0c5110f461e7c31a86650cce1e74304840707f626544d08a9d012206fa4d0c9890c921e743d08c0b0f3e30343c9860f080e1004478834b02ea28724cac79d0f42302c3cf8c0d0c1e182435686af0a662fda478c3a10b661c5c3b087f191a617ce47588e88a231e8c3cf86350cca199c4c486490f3a1e846058c09181a1e4c304840707f61fc45978349053e144407e88f113421c5c46988d50f761ef447488b70d1e17cc265876112a60e8404789949343144407e879d0f42302c3078407080215a42b88c01143a155c0b848f18a2203f431a879f0f3a1e846058c0d08020fec35686b1176a23c417e45118f3a1e8460587f1165e0d2427087a30f3e18d43328667131230343c9860f080e10042888bf71342269c38b86b1176a26744a98033143a048c0ba499d8c26101c202899c934f1e4c3cf879d181a1e84605898909c21fc459783490a222fdc31a8569180213bc30d49a18f3a1e8c604829f0f3e18d43328667131219243c98613080e101446a87bd116e1a3c2658953133b023c07345118d5e15b42d587170a22496c469485f9132217a478c6a90c351fc63d1879f0c6a199c3ce87a1181630341fd83f3133a186c35486a503e62ed435887f1108623c23f8c6350f461e7c333825f0fe1)))) (q (q (ReplayFast.packedGroup 6 0x1e843cf879d17a20b944f286ce85cb1e7c3ce87a319161e8464486b101ee0b924f2c7a30f3a183c300840107e61a5c34d833b0ac227924f9c13b18e527c609a811886cf31ac1b38bd0843334fc3d1879d080a10046ac821f043127be3d1879d24bd27ae25d8682843308645a949e981f60bf22d7c5af0bf1279e635812517a12796639813b0231277607e879d0f421e8c644856f14ce0d2c2b881e700ca1e7c6458d6102d61abc35887fb18d62f443dd81251006270c55e456f8ade276e078872293af1e7c3ce87a319161e8464486af0d6231ac0918bd0907f0a4c33f47db91e620fa2b7c0530016101c200860f01d605c20e4c7a30f3a1e7c64585b309921e4c2b781e5113a17e42ea8c7310961f6c1d0860f0802036c01a81c914ce0fa48fa8345029a04624e9c053136b184c30489b48fff236445287fe939b18d433349cb8f461e7431a867c939303ac12949c7829a47d24e2c45f0a1d270e1d081aa85cb37346c4840107e6358419982e490571e8c3d0879f0d9a186433346338f461e74415862f0c6520ae3d1879d105630f24dfc5010fbf03ac09447bf8f7e1f7a4dec76111de1f0440481a6936b018424949a791e620324d0c6350cfd231e46e88c6933b05e40ab499582f20562476c2fb0da9147e288851e91731e843cf879d0d2e1bfc38086cf0a760bfc16b88b589ce46bc15d48839aba372420083f3066e38ac188811886270c4c71547578c1e18042b087570d151f0e3d0879d08020fcc19983350d2e157c37f47578f461e843ce87c28bdf1e8c3cf879d0bde1d5c64548758b1e16c2432cdc91c5610041f988829077039c4bb451f8c26183c21e850f0a3e20ec42bc2fb03f518ce3198b52907710141f983fb080248a4074821f05f607f4005842d029a0854118872304d5147e309860f087a1e843cf8601080a0fec17d81fd0daa1b3c216851f0d2e1584074800b024e021402f826a905718c45a2482594d61b8c52c47e18f3e1e74309860f087a00d462047c38f4e192c64487b18dc631ca3d3c7a10f3e1e7464686e318f11d5e3278b948bdf1e8c3ce85ee80731e8c3ce8a6716a600e461e468b9ba246946c645ef8c9619445c845118a5a10921d3c0f1066d0d9e35891a685cb0c3408c429f8f861f82045c50f0f3a1e8462d879f18ba1e8c62b808b168e18c414f868b16fd0a7e3d0879d18b61e8c62b808b168e18c4288825b053e175c1728dc51b4a1e741fd83f31c4e0e2c1b48c1e85cb1e843ce8c5b0f46315c0458b470c620a7c17288b923c10a7e172851104b6091c16b87a10f3a316c3d18c5701162d1c318829f06920194287879f18ba10041fd83670d5e311c6d28e1b192a1d543ad8e27074e18f430d86a70d3e1a9417e8dc51c4a382407e81250f4e2abc3d891d9103e0d9411343a78c7a09b43ce87a30cfd0d9e3d0879d18b61e8c62b808b11690b9604581fa85371e843cf860f0c121b3c36a869b0a61022e288879d0f42316c3cf8c5d0c1e182420083fb01161ab435886af1786311c0f9817b024a14cc17e817d80a603ec005417b8c26101c202809d01360144072408b8a2201943d0879d18b61e7c62e86130c1e101c202840102f62594072805101162abc04d85b3074207cc5e1834702fa03f442b417d83ca489a045c613080a101c072809f0a220194287879d0f3e31743d18c570f26183c200808b16fe0a6c326839f192e38a412a8825105607f43e287bf05f6203447681751a5a1d8451f81610bde35740e681d5160505ee28880cf074e1e740f4851100ca1e8462d879f18ba183c203840117860e6c1a3817b147e05d407e82e9107a1ef440281ad10ea2aba0bdc7a10f3a316c1a3879f18ba0e6c3d18c57054207a4288879308020fcc2b8875702022abc02989950f7620ec47482e5056e05ec1f4884d0f7a235438986d71332002c60f80f105720cdc08c417b8f3a1e7c62e879310ca2c0c0bd817d183e31441b385a50eb921963ce83bf10c926563d0879d18b60d1c3cf8c5d07361e8c62b82a103d21e4c42583e91332002c60f8177077e2c0a3abc7a10f3a316c2b883470f3e31741cd87a318ae132c15081e90a2201943c98601080e0fcc174883b0f761f6c3fd884b01b605ac1f4809f0262070c0ef8b028a23143c3d0879d18b61e8c62b840508020fec3ab8631168e1444135821f130b19048c145118a221e743d18c5712a62594287879f18ba182420383fb16fe19346648e2900da2abc8e581be8a231e743d08c5b0f46315c3ab8631168e254c4b2850f0f3e3174304840707f61ac43578bc3188e07cc5bf8511155e04940df49538c26101c20280e69107361419a830f02311d5e1fd850f080a1e743d18c570f3e317470d864d16fe09ac3ab8e1f0eaa389c32291ef0d3e389431091831b051e9e41a888305761b8c273475787f6143c202879d0f46315c3cf8c5d1c3619345bf826b0c82186c356879d0f3e31742878e1b198a1e8462d860f0c12101c20083fb0d321a6c71388b90eae2f0c36a87a70a5a06fc6948aaf10af04040ba8a3e8f4f14041a38e090f26183c30485311bba03f400a841905d2215c41d87a70f7621f446984e70ad21c5a45cc69b1c121e7417d8d290d86109462385091bb922d65a386311c3d222e07c853290cb266460f47b58f461e843cf86cf0c321992379c80311d61fea347c7bf1171) (q (ReplayFast.packedGroup 6 0x1e7c64585b30c1e182420080fd02fa05d429c8a670816106c045806f098a074c23c41cd8f461e7406a87bb029a31ac3098405080e02fc073897711d2200c3cf8c8b074216cc3c9860f08021d840e680fd02ea299c0808bd102fa10f420d808b03a717bc0f9803316a505f63ce87a3080e100430780fd02ea299c0808bd10c26101405f80e712ee30f401c817d03e601b45c841cd8f3a1e8c3cf8c8b074216cc0e5c1e5034d053e3ce87a30c26101420380bf01ce25dc3078401029d05363ce87a30c26101420380bf01ce25dc474888910061e7c64583a10b6607943d08c890f261824357856d0ec219240a689c30a2601bc205849b011505363d1879d0c1e101c20080fd020605320bec79d0f46184c2028407017e039c4bb879f19160e842d981e50c1e10040d580fd029f00d40a6c17514cd03563cf879d0f46322c1d081e5017e1e8464486130c1e101c20287fb029e2f4406a8a670ae20d2c0b5810301ce31ac4bb8033006a2d4c61e81f3172201b421e82990816106c04584c510ed03563ce87a3029e2f443078407080203540b889d705f6358206ac0bf0f3a1e8c3098407080a20ec3ce87a10f4632240a68c730ad22274407879f191616cc0f2879302fa0f8c1a2811902922c442ea85f901aa074a0bec8d30f3a1e8c3d08c89029a31cc2b4889d101e1e7c64585b303ca1e4c0be89d70e261b8c08c8149162217542fc80d5039905f620384010c1e05d20a6c79d0f46212c3cf8c8b074207943d08c890f26052c0a68b1102320d141e183e90f3a1e8c0a78bd1101e079405f8613080e10140be897701c6027c0e5417d8f461e7414e829916a607cc5c841518a5a05f20a7c79d0f461e8464487fb029e299c30784070802054407e817482fb26d400541518f3a1e843d18c89068e1e7c64586b1074216cc0f282e9107a1ef440281a6829f0d1c0f28571020205aa05fc79f0f3a1e8c64587a1191201942b78a6703ce15c41a580bf17a2054417281510f3a1e8c0a78b110ade299c0f38053133205f40058c2b11ce06041df87c518fe20342e881ce82fb1e7c3ce87a319161e8464480bf17a21ac41cd879300a626640058c2b030231fc2d2872f0eb905463cf879d0f46322c3d08c89017e2f44358814f162215bc533834b0ae201943c9840107e604c409b813518e604640a883370dae1bec38988d30f76200c0be8abd00a606b400580f90d9e0d9a0bec1e70b6604044e141518f461e742b78a67029e2c4409b8c73026208643078601039205f42b040bf817e175c05f879d0f46053c588856f14ce0544029800b01e60b0c4f88d6082a302fc0a8879d0f461e7c64587a11912183c30486af18d605f42994235930234ba0e4c7a10f3a0ca411a415185de02fe0a8840107f602fc17e825503f102fe10c87a30f3a05442638211042618cc5a9814f16221e84644856f14ce0d2c2b881e70f3e322c3c9840107e61ab405f83370dae1a5c37f87130d9a109c46a841b18c21ef404585d9097a227c2d740bf8f3a1e8c2b78a670392184c203840501ca02fc8c38153085d18ce0a887c7098f15bc01c42558f461e745a987a1191215bc533879f1916184c307825518d61abc70f8633006610f44bb808f084909563d1879d16a615bc533811d001602040e4c03312ed05463ce87a3029e2c4410c87a1191215bc533834b0ae2079c3cf8c8b0f261ec407e81f317220e7c0a8813101d205ac0ab87fd041e1ef45d5884d078e0a541f441518f3a1e8c4e981f317221ec40a78b110ade299c3cf8c8b0f4232240a881c918d616ac35789dd098e27c20e4c79f0f3a1e8c6458b91073e03f40a78b110ade299c0f380650f42322408e812500162af40bd80830b6606ac20d8977100630f414c88eb039105463ce87a30f3e322c3d08c890c26183c304840107e610f412a8c3d0d5e31ac216842b0a5e05442aa833693a70bec3d8c79d0f46053c588856f14ce10041fd82fd03e61ab45c88255098e046409a86f3104e1ec4414c0f102ad209e3d0879d18291ec63ce87a10f46322430786011aca15843d846f38f421e7c28d869b0d99131e3cf879d0f46322c1cf814f162208643d08c890ade299c1a5857103ce1e4c20083f3041e2eac1e3829507d221343de88d50e261b5c4ed833684ab1e7c3ce87a319162e441cf814f162208643d08c890ade299c1a5857103ce01943c986130c1e10041f9843d187a10ac2168151041e2eac1e3829507d2212c42687bb0f7a209c46a82550e2617bc36b808b066e274c0a9800a82a31e743d182190ade299c10a80bf006a25da05fc613080e101405f80e4829f014c416805308020fcc0a884c7066e053c00544c780a6002c3ce87a300a6490436b87a1191215bc533834b0ae2079c032879f19161e4c0bb80f9157a0d9c2d983a10d5a06a4414871282a3014c3ce87a30ade299c3d081510e021a5c350924106cf1e7c3ce87a319161e84644860f0c1210041fd82fd0a660d9a0a8c11900a6054400542e5957a16cc08089c30de605aa0a8c79d0f421e8c644860f0c020b943718c7302a203e42b042e58f3a1e8c2b78a670c1e180407880f91aca15844f9421993b61e743d1856f14ce10041fd821900a6002c07582e5098e279607b82fc898f1e8c3d0879f0f3a183c300840107e6175c4f283330d9a046409d8c7309e2131c2b042e58f46) (ReplayFast.packedGroup 6 0x8cc1358649248206fc00580f101f20a6c0b88513132629ac53685b307421d8447487bb11a60f0c08c8827068a158452c84530ad21c4a1e1c79d080e100405f83fb080a08cc920860f001603c40b88609037e0a6c289899303ca1e7c53685b3074209ac32486ad0f261d8447787c1101206a42eb861307e60cdc34b861b01ce196c489806f01150a6e05f82332482002c07c80f10bae1e843cf840107e6351c6a8854907f610142eb8d4704d6183c30082ff104e15848d58d3f042607cc3da83c30535144e2eb80bf2482002c07880f902c21e843cf840107e634646868d250a26152608c83370a3f1a5c45c85010d99144e17f8311104e34ca119c0bf248208ca263c5b3074226f2262c8ef08f3229440443e3869617c21a4c6970c3508ce05f86130c1e182430084070802175c12e82330f8604644138865001603c407c834902e21a2c2b0808b09360f0c0f984530f3a184c203840501ce11e41f1896c88f31e843ce86e316aa00cc4bd44538f421e7441243e38f3a00cc5a543c38f421e7c36a83bb883610b21a4c0f101f21d5a119c0bf04ba175c3d0879f0692022c00580f101f20eec34b86cf0c3607cc1198210877700e43cf879d0c1e1804203840107e615844418171066e192c08c87a718f229b41b3c13b1ac90d2612e85d70f421e7c309860f0c12180420083f30936125c37986470016186c07886970ac20cdc2168213083622da174c0f10ac10b963d1879f0ccd0b0e3d1879f011619b42f782c282a300e43d0879d185e18c459d414d8f461e7433e40bf8c261824203840507f60534030805900be038c05f81bf02a2022c28782c38f3a10141fd8cc904d60a7610c892500ee250a10cc06f00e22a2a0a8c3fb0c12101c030805f017e06fc309840500b2038c0a680390f461e843cf879d0c1e18041f9849709261bcc0a892550c6a199c10c85d70d9e1a6434b842d0b3a0e2c2b081990296055408c829d058618bc4bd803514d50b0e01c879d0f26256c5538a3518322efc0f482a102020eea14ec6010c1216743098405080e038c3ce8cc51bea33d47048e2701a2163c4b942198d8648aa0a8c6090c26125c24986f307f6101c05f81bf0d5a1e843cf879d0c1e180420083f30daa20ac36681f30d321a740ba859d0716054410c897b16aa00cc5354219880e1004307817500721e7c3ce8793058615c41a5821912fa0a7449b42c380721e7c3ce879314a22744536856d06920a7631888f084331e7c3ce8033169e2d245ab8b3b0e5e040c69b41518f3a2a144928033132502fe3d0879f0c26182428f84930a5a23b201cc29d017e086416180bf0f3a1e8c01c8abd0fb20fec3048407037e1e7c3d082e502a21b52172c79d0f4600e455e83fb017e182420382fb037d0b0e1fd80bf0c12101c3ce87a300722af40df851f053a086610c8ccc853b0fec05f8609080e1e743d18039157a06fc3cf8c8b0f42322435786b113cd08663ce87a30c26101420380bf01ce25dc01c8abd0fb203441298d00807302fc3cf879d0f46322c3d08c890c26101c202840107f60fcc01c813101ce48a44bb8a670432022c03781610066328c5a9851f199a1ac45e881f304ab19b42f78cc884331e743d087a3191210141f983fb080200e4098922914ce184c20380bf01ce25dc10c879f191609543578c6b24aa00d461e425584aa184c05f82190f3a1e8c20283f307f6100401c81312452299c20380e712ee06846668161006a00cc0368d2f187a2d4c5c8925503e604ba12ac613017e08643048493092e19243ce87a10f46322420283f307f6100401c81312452299c1a58571080e039c4bb879f19160e842d981e50f26183c30086ad0de61d8447487bb113a234c38986d70ac231cc2a38549197a03642fc42198f461e7410c8c7f00c200e409880bf0c26101c202840107f60fcc073922912ee299c4c480f703162c4409a8137023231cc19b86fb0c3618e4323845308a209ac63080c7011617bc0538cf8843300e4098879d0f46180420383f3043217342e88c61162212c40ef42198b0e01840d0879f0f3a1e8c64582191856067439780f7053908660308255105a01841fd83f30716191c1619241007204c405f87a30f3a183c203840102e2328c10c8a66858700e409887a30f3a183c203840107f603f40b88a670202040c5e88c6b05fa1b0c30d429d887e1e7c3ce87a319160e842d981e50f4232243c9840107f6164444a87c51002239c0d3875d01fa1ab435882fd17a109562c3843f007204c43cf879d0f46322c1d085b303ca183c300840708020fcc39483870c8616443a488950d3e1a943e283370ac2200408c8c73034e04ec07e817114cd08663ce87a10f4632242b8879f19160e842d981e5017e1e4c3098407080a069c40187bb113a17e406c883a83a70e842d9875d039b1fc4389417d80c6002a0a7c1e50351053632486130c1210141fd805f00c209ac24b85ef0115035602c89b8807303543dd88030f3e1e743d18c8b0b66079405f87a11912184c203840501ce25dc0a68c6b039a1ab43588bd102fa270c0368b9103e6074c61e80390246053a0e9c0bf0f3a1e8c3098405080e039c4bb879f191616cc0f280d50f76200c0e686ad0f4232243588bd102fa270c037808b029a31ac307921a82fb1e8c3ce814d18d6184c2028407017e039c4bb88731006))) (q (ReplayFast.packedGroup 6 0x10141fd80e712fa036c62e817904d610f43328c410c7218bc6fa8ddd08d233120bcc79d0f3e31745ca80710399036e3098033006e1824249849b0c7212c40a6403380660204307860901b6108c00592411115034e1418244806700dc3cf879d0f42323401c80330c622d5c069825301021e7c3ce84070c1e182420083fb001203c492080f902e208d417e8533035229b2069c0f701a505ce63781031581034e129803680671e7c3ce803316ae1004202821f01a6045e92080db80b200da069c0811c3e00dc3cf879d080e183c20083fb1a5205d453681611ab2034c17e8dc505be2f52069c0f3064e002c0ab80c1042900ce01b80810f3e1e7420386130c12101420083fb042e07ec0fc80d314da00cc4be80e7011e461c212811d13d248ca069c037080e183c200817500b2045a01bc79f0f3a1e846468039080e184c20280e512fa05cc01b8c410c5e33d406889db198900de06980db0f3e1e7401b817301d2002c3098405080e03944be87a1191a00e43078401087a087c5ab81fb03f218c40918cf5084a03440448cc481a7036c3cf879d006e05cc074800b0072184c202840701ca25f426581e901fa02043d08c8d0f26183c21e8367084e31e42b483bb02f206340a4818f158230c43828c85072608e406880d28777036c3cf879d006e05cc074800b0c26101420380e512fa02043d08c8d00722c4c0ae8331047203440528baf041e2d5c0fd81f90c62048c662808908490d9e06d81730f3a1e7c3098405080e03944be80810f423234632842f0296157c58980a70473340467a870b1a09036e3cf879d006e05cc074800b0c26101420380e512fa29b401a803318822d5c11c87e10776109c06d820f133a0d9a1ddc0e90c26101420380e5132a0d9e0298129024e017c20d81f3058508e63ce879f0c26101420380e512fa00cc5ab8401043d05ce3ce879f0c26101420380e512fa07a401b80fd0c1e180420083f302e6077c5368b13006a00cc6208b5706ce109c63280db014e337c09a8c0d162e083c07682ef0526002c11c85ac86cf1e7c3ce87a1191a15c41a5808118f204dc2ea8d6102d61fe4479888d0a9a1c2c6ac43458c7646ca119c05f248100de3cf879d080e184c202803701ca25f201bc79f0f3a101c307840102ea29b401b823300662d5c11ac0811a5e1e7c3ce87a1191a183c304840508020fec11a821f03920bf45ea86b318de14cc172c6a1231908ce3cf879d05ca08cc62042e58f3a1e7c20384010c1e05d401a8a6c806f1e743cf84070802183c0ba8a6d010218241fd81bf05ca2b04081810118de2f5429c834500da01bc5ca8c5d03e6106c01b43458f3e1e7401a803318822d5c20d81f303990b9665180d119b509562408057012908ce040879f0f3a101c307860908020fec07e817514da014c00580f901ee48cc17e81a998de04245ea417b86661a8c37f40db8f3a1e8c34140bf8542132c06d408184661e7c3ce87a1191a00e4203860f0c1210041fd8081037e014c0ba8a6d017e31043178d2902c20d9a05fc79f0f3a1e846468407080208cc307817514da15c41a583fb0c1202040df806500a61ab401c87930c2610f420586f3001605dc0c080f101ee2c4c64281a90dae1a5c38986cd0dfe234c20d842711d6317463288730986168c23b40818f3a1e7c11987a1191a00e420386130c1e1014200808102ea10f45368c410fc218bc4be8d2902f602fc072816100a2356407a800a82f71e7c3ce860f0c1214c412a8c6e81031e743cf82330102310401c879f0f3a1e84646862f1a52101c309860f080a10040ba8a6d006a05844be8d5901ce0394078918681031e743cf82e517aa2b0411987a1191a00e4203860f080205d453680bf068a05ec0f98b570c6200cc694897d02c202041b3c9b91ab10d1637982330f421e7c3ce86090c02106c2408c6f0d9a040c34c8d251a6e34842ce858f19090b963cf879d158208cc203860f08020b940ba8a6c85cb1e843cf82330f3a323401c81010c4634a214dc053024109566948ddd0a12382208bc117001500de5ab8037188108ce17180be83531e7c3ce87a1191a183c300840107e6158419b8c7902321b8c09f8d64817f02fc92080bf137206a210cc55702b107363d1879f04aa022a0d4c6090c2608cc0e681a9023210041f980bf053620b419b86970c361e843cf86cd083610ac2278635092d073620384010c1e05c41fd8609037e1e8c3cf879d0c261014045866d0bde34b46ae8cc90432039c0b08912835308cc17f882703521bcc14d808b0bde1e7c3d181cd0537184c3048493093618e417241cd8cda175c44141a985fe209c20384010c1e05c41fd8609037e08cc35680390f421e743008561039a0a6c1b3864d03522afc1a28ab486cf1e843ce8b93170e0d16371836683530bfc413860f0c021584356823307f6182420381bf080205c40e6829b03ce1e8c3d0879f0f3a1e4c0d484c718ee040c09d8c6d1aba14c41dd866c85371e7c3ce87a706ce31e20d4c5710686079c01c879d0f26183c30484c70b660e841f181030ec218bc47488ef0f761f0446988090e2606a43718b8718ce30dc03680770a62254c20d8964839b00e43d0879f0f3a1e4c4f1899314d629b452c8453073e16cc1a2864d0ad207343b04233817e1ab43d0879f0f3a1e4c30786090c02101c202840107f6) (q (ReplayFast.packedGroup 6 0x85c136821090a30af4115884f85ae091c0fe484b8c7a0692424c3a504d5211e28384e690830bc43a647f5802e10623f7c25108da19623a6c6a7070e20ea03ec61d0c7a01f48fc906c8d1b005c06dc4e7237a106203ec61d0c7a069484e909b10a201f402780db09ce2204443881d10d6209411682bf0d1a0c447fe40db8a02142c2838f9320f6108c212845f01b608ac40c881f1152468432c85a18d6a0af206dc0eb048e09440fe8e8105e6276c0d691f7025101f630e863d034a427484d8851009e1b5c429807d06221b8415c8ffd01b6220443e8887103a1fc434686bb0452142c128884681b70d8484e8d811afa35fc84d8d83087e139c275874d0a021684281850b0a0e161c2c58e811f2641ec361846d084610ec78a8447084a10e438e849f02f2185c07085f90362034440580db124501f630e83610c7a069484e909b10a201f41288e810e9a221c41282bb05be21023a6c4e709d6142c2c38f930e13014c07581ad0339041615d87ef028901f630e909b10a2214c027807d10fe2204443924d103a209411482bb0d1a3ff4082801b0f6d041616b8001028a057c0828f9324ca06b4424468d84da212c3db868d015e213a2a2c46d088d01f61b0863d009e139c27585a10b0e162c2a2882f0fda206446282bb04521d34384826d115a1bb43e988770eee3ff4342807d09761ecc00f8f148a8b13ac2c5858709ce16841b0804f0f9e22a442a87f510ca08a443b8ffd00fa041e00d87b280fb00040a381450382041c0cc8f93034206b40758e810a8a11b478a80a500f921de361884b1e2a21ce00c87b290cb206c40f88c723421d3242ac837119e1d32429c361009e21a4433886d118e22a48d091b509ce13ac2d085870b161d341888ffd0d863c54425884c8f5f08a413892510be61d7432c474d86c60d941b0863d1b0235f439482bb0e121bb43bb877f0ea21d3447d88fd0d321d4c84e82db0a061ebc451824b0d121952384c2d70a021c24359909d0d321b42428c61d0a76151c7fe842f093a12ec78a804f10962134427c44708da276c740484d90d600643d5484b93b621260068e80908f3a04420c2e31f2520f616b883b81ee0b4a41cc61d2135074e3cb81d2906b07944e1482b869e2c5a38bc7990e2d1c563cc87148efb1e543be477f8f2a1dfa3bcc7950ef11dee3ca877a8e271e64389416b83ce05aa3aec7970eb91d7e3cb875e901721544054827914a224a408c8a510211ede42387b6904b211c41c47f7908e1fda3f5c8470fd51f3642387cc8feb22643fa47e991321fa23e9c8990fa5203e45d887a901b235c448480991ae2102401c8eb112d1ff647988948ff722c445f47e791621f9a3fcc8cb11551f4646587d08f9323743e447f191b622f22fcc8a70bf11f8645085f88f8f227c2fc47c5913a17e23e1c89b0bf10fa642883e88f4b213c1f440078f4a001a3dbc7b7000d1ea63d48006839f078c0e741d183c607420d5c5e7035506a63cf81a88b4f1e8491b418d874a063205fc1e9017d036e2d380da81cf07c407340e183e2038206fc1f101bd03960f880e481c707c407141df83d6077a0bac1ef02e905be0f7816e82e307bc0b847758f3e1dd2393c7a10e4d1c963d087248e431e84390471f8f421c7a38ec7a10e391e463ce87908ee71e7c3b947718f3e1dc23b7c79f0edd1db63cf876c8d17015434547c180c6479a346c68d1e291ef615f876104551eee343849d0d011ed61f485f9165a214a3d8c84907d11ebe1f4885510a51e9e15f822d0ec3481441a475783aa031a398c4bb085d1b2e31e874d0ea61954343867e8d8703c40ea85448d1b12ec229c05908a5034e02d80d2870b19141c2468b8c76097c121465b8f5e001a0c7c79f0f3a063a319c05b019917de06880b68be3161c1b091b0870b1e7c3ce86a70709144e2898d908bdf2b9c05389508ba322c446645af916223822d6c6311c4d0e161c2874a8b471e843ce8039190618c45a7456f8c1218042b4c0f90b39101e20383e30f3e0464203872d180515263d1879f007231f43968c208a2737541868d68862b0c5469f868b062235ba263c73723a213aa23bc0f103aa057218ac68b061e0c546a3445383aa0332227ce2f1c2a1bcc6f444078f3e04645ec872b17b50f8e398872f00650f0e3cf808b183a1cac60d43bb809e47ea1cecb650e5a2e2a1c9ccd708da38b21b3c94512ba02c44954239989e312c3268b76837f184430283ad037d08d626a85b70c2d07363cd868c835707bc0a581de83531b2c2df8770834f07b40df418d845e21ba0bcc5fb0bfe125a0b9c5750bc6133c30b41178c6a1a1206dc1e50726069a040c663084900de0f2839d00da06aa019c3fb0802182430784070f3a1e7c04080370066036c02d817314da045c29c81a902f231bc0df8ac1021606345ea4173806e036c02d8173248205e601b80db00b605e40054173806602043cf879d080e183c30483fb01fa14e40d481bf02e5036e06d81a9006e014492041a9810210041fd879d0f3e183c01986090a7231bc3d08c8d03521acc5ea82fd006e014441641a98f3a1e7c20384010c1e05d453680811a5e05844ed8d60831f1a7c3a5418d8bee0bf20bcc79f0f3a020430780330c1214e463787a1191a10041fd8d2f1a3a1acc2838bd513d2349206dc0330f3e1e743d08c8d00721e8c20386130c1e) (ReplayFast.packedGroup 6 0x1a3b2c27304511d3e30e81aa8e83085c109471f8e161aea17ac24b05e91c3600c87b68d970584007801b0ba305143f9865a8b0b0c44446453d8f6620dc15d4373801e1eda185c1d501890c0e1b982d284970de412542f58d3218f43a8874f0f121d9420442e185ea482a16dc2df0575093e26c80e484970e0420441e98b0a04aa0d5c04f0dae0b6c0d5825103d2212c46784e11192276c125889509ce12ec8f882e08497014c171800b01ee443c2858fb483d306ac127825104960b6c42588cf0c7a013c27086d70a7a0bfc37086e706160c0c10a8213051a0a3c10e871f03d205342158895177a091c4ed8cc3198232fc7678e470812494400c837923ae1744365849f23aa309c15c8bcf075e0eb46438abb0eb2053a365cc5f0c9e111a2e8c8710f6e003c72f85c785ee07f20f4c4a90cf619cc0728c8912f607a426591d48a7b093c128824b048e212c467863d009e138436b853d085622545de89db0d0219f46618cbf1d9e09b414787770f4e391c1b285d10b8e1bb4386870f0d96127c25087b50b1211ac8cd46cb888e112c23584630b161ed22e3c8d1104a171a2e8c86910da231c8d091b50ba21bb229ec84b119e013c24e84a9096e12ec365844710ca14f2365c24710da46842e3c2bb05ae07f22a1c21504220ed610e833686d7171c1da81a683570b6c467804f0dae0dac17f86e10dce0854109826d051a0a3c10e8229104220643e99193236e06ac10a828f119e138436382e1112a04c446542e1893a12a43a0844683571b5c425871f06220c2c18184e709d6161c280884b0c7a10fc27082e1085e10ac44a8431177a276c07888c50cfa10e4212861b08be125c2e28743033206ac09488b70a163bac43d8e5e85c31274254867b0ce6111c0728b93191225ec22f846d08c607cc0f482a1084a47545e9888305c222421b5c2db119e138436b836b112a127425484bb0a86212c31e804f09c21d043dd84470776220443386cb06c2139c27588a90b0e19643a986af0e9e1a9c88747419096233c22f846d08ce1d04464d1e51d411d0602982e300161d042b6c0f721e1150e36b84e1119e0dac44a82db0a8615b244ac63d085e10ac2ba8bbd0ac221de3c3867c8a87013c3de836306ca212c31e8729093a12a425d88650f76111c419888110ce21c42a186ca90cb0b8c270845f08ce1d04899888d11211d060298425084215ec29980e5036a02521b5c2db0e8204c442588cf0c7a013c43288950f7623241b5842b177a1a04136828f045220843e9861b0d4e232a1b5c63d009e1ca424e84a90d2a111c1dd886710e20d8445487b910ee474c32b86590452370414b875b04da0ef433f836b0eee478c376870f0f61225623688948d9721c436587b911a70d84115474185b6233c4ed856c8ba3139c35982ba8adb013c3de8363109618f4394874108562ef434085d104da08a44108819103e46dc45491a109ce13ac15d86b30ada16241a38ecf0e2e1fbc46985f30eb91d0625d8740919f09f43d7c21b04211d0602787bd06c60d941b0884b0c7a1ca424e84b70a7a111c3dd886710e21b2c41988810a8722a43dc87990576139c27583470d66162470e87af1ec514f622f846d08ce33146608ecf1d5e22342128e5f084214a461f42db90961b5c375853d0a8e150c36f874104a20b6c8248e73119e479480e48cf85c63dfc28582df05761aec45ec7f1105d0b6e16d87409017123421242db84a214ec21784bb093a212c02789db1d9e391c8f28ea105b60afc41b882f23261fc4225844709c6194435b42db84a232fc661824f0496013c11183651016112c223858909c6118c32887b50d6e0b6c46188250575202e65f8cc310d221b48e091a105760b6c1f48811039e006405c47418a7610bc24e842d119e1d0425d84b71096479480e8f012092355c6ac8d551aa60d8424e804f06c622f422584470b0e1624236846708c639cc81485f9087630fc405871d036a053c0cc8a9b11ab0f5c0ef48bd809e219c43687cf23420aec16f8f7f05c622f473948cf809e0eec23687bd11291d0629d842f097612dc24e842d009e276c3a09193088e117c2368467198a33047238eaf187e109429480191cbe233600787b28e83276c1b0853b085e12ec254849d109618f40278221104220dc456822923a609b41de821504220c9c10d86950cfe1d04433844b088e162423684631d4232fc7678e4711460d8c15d82db04e20fa23a0c327109618f43e787411197225445e8f348e831d0415d48c5a31e1f3c45f8eaf117a3d0a45fc467136d1d0616b80f113b6186c0fe874104d60ec40cc8149024e22dc16f8e5f1dd622f623688bb801a22c245bc8831ec63f8c23680131163034403d48ab85ae0af2453c4d105661a523fac4670a121fd2452c2ff04292286225889f8a761274217489da3e2466a44dc49d10d6112a44cc7d31041225644a901d1ce6225e07b8722912b276c42a8ea091270a3c10847bb809e207443587f90452111c32b826d0f75224623684671d5e0b8c7e1488d8a160b7c45a488b84da0852444c431093a10aa441d04913b63b3a346c5090d191746340867d04da1ddc11486ed0ba2207a43dc01901a200343d587d100f51b2e434886710da21c446388a9236a1ee437684eb04521ddc2c3826d0d9521de35380f3064e0b52432d10f2092215619386c690a7))))) (q (q (q (ReplayFast.packedGroup 6 0x2d046ea4b4b831e2c543048601169305445a3c59d0d42186a5a2c63506912d0e304860109da167245cc7a10f3e1a5c36685011b4222e46ca4b418392168a59fcb37164d21ee2478caf08be091c43d8ce4918b013c4624b3d8c3a38d259dc3870e952ce61c4868a9417085c5054b37962a268413687a30f3e1e7430e86350cfa143c6ff8667093a2cd622f804f048e23164628446966315243118b3082a32cd40a845a393421e8c3ce840507e60a4c31a84bb0cf905460a883e30b452cd63d187a10f3e2cd41f1872b185230b43188b38966b1e7c2a48b310c622d343968b3696631e843cf8c810e5a308a597c60f0c0203ec0798560965b0fec1f98abe964f187430f8db1130a36321f3c3e7164d2cae20a919115c90f9e3d1879f07cd2c9e58a87a30f3e184c30484930cc92c8634d8b1f8c6a186a58dc3e30f3e1e7458d4b1d8f3e1e746098c3b0e5a30e258dcc190e56305a58cc369162f470c1164b158c722c4e3d1879d095e19f2588c5af103d2c0e41b82be95f318ec12f805504812bde07d84fe95eb0b942ce4af38c26101439180e295db14ec43a4aeb8b1e13aa562c6fb15892b96027844695b3017c1c48244942f2fec50b813715c922c602288b095ab011443d4acf87060912566cdf107763682565c55f0e092b2624e8442958f1cb48dd4ac58c1e180420083f3066e1aa42b04ac38b1e2272560c2c103f92afe07b838a957b07241c54ab58c6e0692557c63900ae120c22c4a9d808e08a254dc04706d21ef24d0c7a30f3a26824b0c63908b1254e0328b7500da254c4b04a8d86a61c92153c2a713b6038a542c3b104d52a0e1ad8174950333a4675861692cb1a942cc896494ff033406382a701cd29be13688a494db10f42ff856094cf35646aa840894b3151c3654a5182ae29362bc8174949717cc9284a498a8e139a523c46708321124280858709f9290e8e1822a948309b417f87a692ef013c128801512ee08aa455c8ab03f928fe00d88cc946f00544b948fd8b3203e447e4a35835e0662519c21d0632084a518c2ab04d528be00f897280fb28a403e4a2b81ea155c2cc88fc945318f4512c6a50c35287e1ae85a693d30eac151840889b70b5c50f41ab9cba1434763407d835601f4324804f0c3a27a489384670022136c7ab89b5803225ca26dc28f09b513063a8874b0b7226d20d5c1ab048e09440fc84c103f91f4e65e8cbb081113061aa864909ae18f403e804f0c3a27a430d8e071c12233c51386a70812441417b8a291fb246844748a08835718f403e81ab0c92013c11488211032207c3e991931152468430e89e90c36381c70488cf0d4e26dc34a9105144a08745138409145211b400689f92336111c32b84c101a2035c2e684a510f20732514cec304ca07f416b82bb06222822513c63d051a483a512c8cf03f207ec108821307560a341a684089447470c1144a218a0e1af250fc30f057501f6310807c89af10cc159842109ae1a52508c5071f2d283e23684671cf527ee0f7860b03da1844297812891e327ec42d886b088e1274478842e86071a9c17683028ec3001c8c789d28e9f07ec0fc82d7048e0aec3b0822880fb19243a7807c94170b5c0fd48e791ce07ea504cec313b640f2501c4d108550dce00e8372917f10d445f49f190d61122469c24711a5277612381f903fa231e1aa821e8e1f0bc416844db8c7a12ec215842f0d0215d426d843c8ddb14ec2174433977a0acc15781f8874f005c3da87f484e3151c4ee41ab8c3a09b4324827113e2084410d81ab1eae18f425d86ec84eb03ac7cb42718c3a09b4324804f04e209d41d389f10422085410d821d05fe06ac8938e071c12381431e884b08ce457c2198447093a1bb62158bbd0d0110ce00884670c7a1874324886910ce231c8c788a9117e274c2188433085610b4254853b0d2a19fc3bb87890dda1024357870f071a475432949ff802e14344e945858a8e16124fdc411086210b4478c53b11e127e6128807a93ef139c4f9c431117714ec21643a78c921b5c45d89f10422085410d821d0c7a26dc30d86950d4e19fc3c483a69177027c30e8649009e27c4108821b043a1d3c7038e090c7a26dc34a80e50d0219fc24e84b70f1210244f989f7088e219c3e7872311763b0a4fbce091c0e117c23684211d8630fc13285c1013927ce24e8e091c0e013c212842308be30fc223880b10ce3b0c3e788bb84a222ea4f8c64913d31874310807d2121279e22f8424918b231443849dd86221b2a4ebc01100361eaa4e9c46708312746136822c92e71eac475886b12e5270e15f89bda342196a4dbc4a9116d26d61d78774933b0c4415f499581f60b4a46ec42b11ba10b24c0c22b067b1d8415e4339867a0fb419c497d86c2468a4bdc7b5083125de410885f232610544b9c889088d259607c84fc92b718844a8c61d20f5251630e9090926f41e41398f409247146c21248fd8d4a13fa06ec0dd012523ce1b0819891e3139c440887d10d6463c2238889082123b6218842a913b227427548eb8f6a1052474c01b001e196a473c2d70575238622591f109d1237625b856091b7006477d48d7832e07b40da861691a3142c27348cba3e2112a464c3c109cd23163dc8228916f10e4215489590220fa2448c5870895211640888449107117c432c50108491c862bb87208f771b8435d47b5a31e) (q (ReplayFast.packedGroup 6 0x386c3d0879f0de6387c3aa80330db21b9463a86b7084e14042114b1b86d203dc6e24843880e36922d8c18f1c560944669414d9bea1e8c3ce814d0cfe18f470186191086085417f8683130a36743d083fb07e600dc30e8dff05ca072437f8df11b760e2c29d8427163616c20a6c843130a36741478cef009637d401b826d0f421e74304860107f60fcc30e8dff05ca07246f88dbb23da380c2ce838b06d20544116820f10421c1438091b70a761864275814d084e2c6a3abc0590ead27ae3d1879d13d52b663228ad882f71e843ce840107e605ec38243358abe0cd2565c7a10f3a2b2a5abc05f01ee067a5aac3690f4d210e4218df496a3155c27f4b3f930a2cfa5a7c38305a92d36640862318f9143e0c7850f1c592d2e1b083e316931e7c0458c4f0e5a0f0a327c64f07392d1e626862318952d063958c550c46316211cc7a30f3e08e241fc18f130a20fa59fc61f1b212cf6202840107f60fcc59e846d196e119c59ec18f1bc211a46644b3b8f421e74307860108020fcc07c80f101ee15841998700966f0c9c0ab4b358f421e7c62c864d16f52cbe694851d1c112c5654f87c691db23b420b4b0f8a0e105a57ac04f138b46548cd49a180a606b404d4975a36a1392415c04b016d20260d686b381d604b2316c7f90cad0d1601c864b00650d0e03182428573018c12242a78f461e7c3ce863d23c21e0433f869f06c209b41168db0823f1a9c3cf879d167500de1a28037023e0b94566411f806e0d1408f861f159a07246c8411f868a00dc70c86090c02167470186291baa063c71684310f461e843cf8601080a0fec1f9861d0c4a18b430f8acd0072321c63d8b511b22162c2c4842b130a1de425d842d1b6a0e2c47a853b0abe309c2f98d6903be0d8c58781990eba1ab408f8c07111a20ac69b89c505c6088c1358b8e823f1e8c3d0840107f60ae409a8bcf14c6047c17e40378c520d1421887a30f421e743078601134228a431e91e10cfe053435386990d3e12ec57a86b3085a158430e86250c5a00dc5a8820f180d00de17f8213026207fc3d187a10f3e184c20083fb1c5e189401c8c87054e0f143ac89750ef623d447b91d710120c5c1a08343179e298c17e81f301fa047c5c7803715752bd68f0869f04422c9a4e5c25b03f127163d187a10f3e2eb45d4864b0c9a10ac24e88c49343063c30e91ed1c5520fe30f8d848d671e8c3ce863d0cfa1e8c3ce840507e612ec31e883e8baf1a7c2b0450f9c06119c6f643458e52189401c850f0e560d14314818f0f461e84309860918f6314c2b784f38e46125a1a2c3450a1e1d5431280390e561cb439484310f461e8422f86510c5231ec6138b8f08421824300859d07f60fcc279861b046e0e2c2eb86b289e71e8c3d084f30d3631a42068de48a1f18943d187a10f3e143a43dd1d7029d1ace6fd84671bc90d1631287a30f421e7c1a2850f8c52321a1a2c62500721ca4395834487cf14ec2754345831e1e8c3d086090c0218743148e2b15ea31ea113c5d70715063e1a28b1507ce37d40c789a10f461e843ce861d0c521894316861f044e37fc5a886b31aed089e30c8b1507ce36746fa818f0f461e8431486250c5a2cdc5a886a30d2e2d2c6dd82271bf50f9e28783e7068a36921f3c9c50a1e272c25d8635031e1e8c3d0879f0c52189462983450cce33941f3804d10f52b3659e8e268a1f18d44e5849d134209b43d1879f0a1e2cd43334ac79b4a3564694804f0d95273620083f3165e0cda0c7c345158e272c24e818f091e143a0c7c18f1b4a331456689a104da1e8c3cf88710f72273454e4acd962a063c6fa8da5138a2b92563c63507cd273612389cc958710548c788188b4728fc410455984be124a203ce250c4226146c1418f868a2cfc58a86090c022d1431a85a3169e063c2038e031b3a37ec5a48227856e2c544d087a10f3a089c6f886a10ab21ace1078700844f063c58a8e0306d2268413687a30f421e7c3ce8ac30e0a14ec3338247044e208440f91b72342139c15e86b50d6630b2561cb151342083c421c61f1aed101e59f86350b462d3c0c782b7134209b420283f3168e101c4218ac316ae0542561c2ff168236d2421cb4f031e2d143d187a10f3e1e7438087050d4214ec3338665048e117c5af824702a207cc4218e11158636b2421cb1510862d3456648438f421e7c2c78ac718461ac46124407968e2cfc31a85a3169e063c15b8b450f461e843cf879d10862d5438086a10cce1994123845f16be0da41f184071b420ae456381f302a12b1e3d0879f0f3a2f245e58ac717992d7e4d0826d1b6a013c114882123262d342234b558b460adc59f8635169e2d1c4d0840507e60bfc5aa8b57841e20ac361829296ab168c59f8635169e063c5a381511b6a013c6da89a104da1d3a5a3cb3f0c6a168c5a7818f162a18243008b4696a70da40278d690d9634da5a7c2b7162a268413687a10f3e1e741fd83f306c20e2c34f87490dfe1c042c385990a760bfc8d88df11b422d0602787a68b4718d459f83fb07e6168c5a78b4107152d3e3cf879d0d3e1d241c3858706c22c544d0826d080a10041fd83f31b764844027822d1042464c2258b4d893a272a5a5c3fb07e62d04912838a8b472cfc31a818f169a2d2c58a89a10f421e7430486011396168c172820f039216746df87051b76163c2138b1c969b) (ReplayFast.packedGroup 6 0x1f1208cc08d031e184c30482270116125c0328491007200cc32681510f3a1e4c0f3834b0ae204640e381c3038a0b0c18983a10b66053c23c91d707d21a243e243139516023c49242c3803e05340268227068a029c2238871005e1eda11cc5b30b562a9c20d8ab0838f01945698a7d011e0e842d98933029e00d423c8afb11de106c3ae86af160d0466046818f0c261824113808b092e019401c80330c9a1e7408c8ad314fa023c1d085b31266053c05f87bf100d04662b8834b03ce184c304818f044e022c24b8065007200cc0988793026a04dc08c80830112023c11c82a1099602fc3ee87bf153e071c38b861d0e25071e3ad87590f4a071c3f042398ae20d2c3098609031e089c045849700ca00e4019879d12da24941d085b30016053c4e688050dae2a7c31187148107184c304818f044e022c24b8065007200cc32681510f3a183c5458b87074216cc0a7880708f21efc47780bf0eba250c35686af0d62020c5c18b5d001613c408e8532811b184c304818f044e022c2488497007200cc32681310f421e7c3ce80870122023456989e3128604d409b803502322e1c5b78ac5084e106c3668b81018e2e0c05386af1a01074e1a5857103a5089e0c7831302a2063c8f68e2c81170d14045417b8f461e7c0bd8b771716192c5c4417b848e1e8c3cf918504710546113815105ca2c9c0a882e5044e210a0a8c14d02a238242c7879d0f46089c6d286410cfa12744f7828919ea0134225886d236a468430d89851b060b0c02a800b09d613a429d8501073a387c2858d29080e03a40bd439d8f421e7c34b869d0daa389426d8dc482a3089c0c78151107e36a20a8c0370586182439486010b3a089c0a6818f0f421e7c3ce8613078636842c78b4b02a2152458e844f0eaa192c3268dad1692124420d86d503e60e745c643c38c121ca4300859d0786187c593844f0eaa261432083491b11113e3d187a10f3e2d321f1c7a10f3e147a1e1c14d0b1e261430f8d7a8587182439486010b3a089c0c782c3078636a441f8e1a8787063c3098609092e089c0a683c31b4a33142368239169206344f743c3831e184c3048497029a1e8c3d0861f078632bc4c28caa878711b45a342c3831e184c3048497029a1e8c3d0879f080a10041fd83f30b1e382470687d308da2d0404542278e5205340c783fb07e6088411382c30b0e163c1f1861f0c3a113c6bd8e1503920e2c2d883c31c1916c61618587044e1ca41fd83f30442187c0a6858f089e35ec30e8e1503920e2c0a88217006e013c1718d2513b635441cac00f00360e521e1c14d031e184c304840508020fec1f984970fa611b41e1444f844e18741618221031e1e7c3098609080a0fec17280f90c9e0a6c24b826b0b62022c3958b7c8587089c39486090c020b0c2b7859d05ca113c327c14d031e1874715846d0e46334a227c18f05ca138401b814d009e1124433918f11521874715864f089e1d5439187ef19a5193e1728415002a0a6c66942c3844e063c3d187a10c2618241618491168e0b0c1138221029a1e843ce864f158e2cba1f3c44b093a0f9c217464f84420d14233872907f60fcc30f861d166235cc55e8de88587089c1108729029a063c3098609080a0fec1f98b4308be1bcc1728b5f04d6039c3278b2d07161aa427e851d16ca069c58d82c296cb11b430e8cd28c9f10143098b4308be2d7c073822107f6063c13586f30f3e18242a484250a3a069c161864f16352d0e1108729031e10141fd8b4316362d9411c8b49169609aa5b2c18f0c26182424b8b5f9686089c110872916622d2e59687229687089c3d0879d165d1bce11387a10f3a1bcc597c0390c46320a44fc89f09c91bce22f8227163621943794b1b844e0884563c729031e0fec1f9861f0c3a2cc46c28abd1c551bce11086f30e520fec1f9861f0c3a2cc46bd8abd1c291bce0a6804f158e139429d842f093a112c43688710b5e1ee459883610de52b1e440897706c22cc24bbc8df103a1bce11586510e69089e0a6804f04421ca40c78e1b16be1274217853b12ee2dd4379845f068a11b466284250a022d0c5638e0916361394440881d11be089a563c42f0a7605343d0860f080a10041fd83f309c20b94184851d165e389453391f5158e058436e8a5c8de72dd44bb818f1c36053402787290c121804224886711522d2c2ce86f31c3e1d543f78b7a969705344bb804f089221c43dc886d0b5e063c3098609044e2d945a54b7592ee2d7c24e842b0862063c70d814d009e3774233844910ce463c20a8017002a34a41718cc492ef2d7c24e842b031e386c0a685870882163c1f18e0905ca03e45ba8ddd12ee2dee14d8cc496eb38940c78e1b0f461e843cf879d0de6387c3aa80330cfa186427e841b0db231625afc18f1c3605340278b5f15ca112c236858f198a0a6c7044b5f829a013c39486090c02219c4368871115216bc3dc8b5f0b3a38242c78227029a38242c7818f1c362dd43968b1b0fde3312113c18f1c36088439483fb07e61cd411587550c9a387c113854896372c6c3914b75831e386c3098609068a1cdc0458b65963613ca5afc8710f72219c3f8818f1c361e843cf82e51c4a2d943798b5f1c3e1d5401986d918c52d960c78e1b029a013c3d187a10f3e184c30484911bba119c04586d918b2314c396864d04552d7e1728e25031e))) (q (ReplayFast.packedGroup 6 0x5440e48acc81a705841718d368107054459f4037806604c43d0840107e60e148f7869f066e2fac4c28314806b141c06d4033806a05dc071808301a6002c0bd8033006a05dc07180370106034c0a6822705c603dc161807d23da183c200813102e200cc01a817701c600dc04180d300ca05443cf860107e615840bf83371ba234cc0e983c507220f0c1ce8a57026a2c321e1ca79026a263a1cec151074216cc0a78801249e1dea1c8c3c50ba604fc09d877d136225fc47a83a10b6621ea0e9c03700ca05dc01a803302a21e7c0e985d3073a0e44574813714350e765398137130d0e460a883a10b66053c400924f0ef1074e5ff8a99142622340e942c39a2a0b0c189c6d91b610b0e1f983fb080210149088da10f421e7434f88b90e021bfc6d681e385fe14ec44640d383c6002a041c03302a2020c17280d3053f1a948f74083853e020c046c69f23dd020e14f80e3001600dc0328177006a00cc11381510c1e182420083fb0ade386404682e301ee066469b8dd506c20f8c71882fd0a66020c28582df0eb646ec3ac814f15b6173c40083cb249e1dfa153c0f7066d0a7e019815101a6038c01b82398c8a0e240e5c25b048500de0718035026205340c786130c1e1824300840107e6125c00581cb006e0e148f786990d4a1a7c2b08337130a0c5407581710a66109459e8a0d15be04dc5f4403782a2053466b8049006d072e0bb80e3001600d40e581e38ade2cb40cc41cb880a0fec0c7826b01c6002c20080f701d6478434c818585fa07f20bdc0f90b32065a071c177006a010c02980e300be05ec2c3819906c20e1c0a687a30f3a101420083fb07e6060c1dc863d0cfe1274136844710da21c48d087b9054e08b44ce921082f700d402980e3080a0fec0c7805f04d6184c304849700860534113817b0b32060c224886d236a47b48f0817f0d3213a427585010a8e10948d64183844e05342368caf00fa47b4669417f829a089c70a807d1b4105de0bb817f030a1e7c3ce81830f0105fe0bb879f0f3a1b141c8878082ef00d4098822702a205343d1860f08020fcc04680e3001603ac0bf80f702e205dc123864d006e013c0268db51a1208f412182830c320ccc2898b3b142d00de0a8803501c6002c0758d371c4e00dc0c5c01b001e05843d487c90c5601020bbc1510262023401a80e3001603dc6ea80f91c3203ac69b87d9029a05dc0c5825b1b6a071c3de8a3f106e0aec3588e3107c638d42a38b52838f054409882ff0a26085413685a30451062e0a8814d009e096c6da41778c1e1004098803501c6002c075817102a234dc3d18e2702c2188c4f040e3844e05440a6818f0c26182420283fb00be014c02c8db504d6125c071839319ae342408cc25115a224f405fc0a7014a2312046c033044e05440a6818f0f3e184c304840507f60234005805f00a636d413584970726335c1288b7c811b1e7c307860908020fec07580f901ee34dc70c8dd5011a0f8c71882fd0a660b7c2858bc4811b3864098879f0c1e180420083f30ac238d419b85470dba2ffa01ac1310c020fcc0ef8059011a04c430083f303be016492081511a6e04c430083f303be00d4307840102e205840a88e270f461e7c202840114ca18c44e7821f051e27aa05ec6450712090a01ac035074202fa01ac1310c020fcc0ef805902a200d405e40d38db238d205fc151026218041f981df00b202f6005840107f603dc075817701f200e470c8dd5017a0f8c17e8082817b375470c81310c1e180420083f3066e158471a83110a8e2a62041c60f0c1214cc71886af0d622a4a01ac1310c020fcc0ef80590c1e100401a924102e100d62d981310c020fcc0ef8059044e05440a6818f0f46184c3048035092e020c357875d11de11e40e5814f0206042c2368a3b140219344ec81f30016270401c85ac810704c430083f303be016401a92410106063c3098609092e01640a8814d080a0fec005830103fa07ec0c4803904d60e4c05e860f0c1238c429986b1178102f63d0879f080a1004367861901a6087a041c1310c020fcc0ef8059006a49040c786130c12125c0a8840508020fec05e808304d60884005830101ee00e470c82fd1baa389c1f18b26817b054466b808d8072002a041c14d044e11b4098860107e6077c02c81510c1e10041fd800b060203dc01c8e1905fa37541f185611c6a151c4a940398f3e1e740c581890f0100d62d9815100ca053c23c88ef0eba1ab435786b105c604c430083f303be01640a8800b0f3e1e74307860908020fec0c5818901ee03e43c082fd0a6634dc0b08a04806704c430083f30066071c04681df006a0e840414035831e184c30482270116125c04f849100ca00e4019864d02a205343cf879d0f2602f4048899302320c4c0f385710316062407c84cb006a02fc55c878104720a7c70c858b0bf102f63ce8a8b02ee461a041c18f0c261824113808b092e078c04f8065006600e40a881a10b66053c40384790f7e23bc05f875d0d5a1abc161808f017a1bb404142c38f3a183c3048969053614ca0f1c18f0c261824113808b05c6125a0e3c40508020fec1f992288233488c545408d831e184c30482270116125c0328039006619340a8879d0f26023408c89b31326278c0f183a10b66053c047880708f2475c48987bf11de0a8426580bf0eba070c0e283e90e22) (q (ReplayFast.packedGroup 6 0x19f434282a90d2905ce0b985e3084615cc0714711884a116c210857b0bba16d426780e28dfb03c47fa46f3885610bc0bbc5db02ed1ba623484148dbb0974335464f84b6272c30b864f03f91b663aa86bc8d8b163c47046af80be090a328c243048207e40fe863107461942327c3a30c9d1a2632082408687191c1a182410ca30f3c327c2a501a519362e281a68c9717040d3463183fa0d540fc461784b6272c1aa81fc8c27034401f460f851e0852304c5bd01c506e617b81b88c0307e41d581fa8bf3157c0ad449980c6116224ac4990c0e12522fac7010e0e15dc39345d78f9a21822e7c33f0fa916ce052803a8b630d6c0ab45ad82c201022d5c3b301a5168e14282408adf190412141778aea05da2a4c44b0a8347c4275451f90b621ac35f45138b6e124a12fc2110a26091204cc25f0d16061c04c451988fa10ec071451384820f34287c34f09d905561eb81550bce077a279c7d7017113c62f585ed0d090d0e323834289db0aac1d280d289b70d3c06944c583d607bc59b446b83d607b41c1819488c707b40f780ed2401113e204841885070a0c062441180961eda204d1bd09d1101e1c58194880b1aa427d4401875e19740d4842487f7199c33483af0b861dc21f9c28504290f8e3c186fe879719fc34288a704210f160af82ff02b50f0e2338ae486a70d4c39343b98aee1c921cec57309da15821c9c35d0e4d0e462d980770ca2053c262875e868b17941a2438580b203221a2c3d90dfa1e4218ac47f12c10c4e1d986630ee50bd617a806f00ee24ea17aca8900e2246a15ac2b501cd0b962ba858302b506e60dc81268587157c217424b84a227e444c8a9c846b123c210422780aa09041e7824283a7026c04a82ad01c906ee30281bb039314640e3c12d02520d5c8fa4033806627a20c7c03305e9060e01988d682ff00cc1254177806608d20b9c03302e505460198be0829b00cc2fa411f806630fa071c0330c2d034e019840881170eb44f240838f6a105a019c033010618645894083806600e631f861a806f085c0fd4033806e054471380331ad22b3430f8acb0662364201bc0370016010c06982270106022c01c814d031e1e8c3d0879d080a0fec1dc863d0cfe47b44ed826b01c6047c2368c5316f20944189411f829a089c657807d19a5038e24e80e301a610141fd818f04d609b41138083029a111c59a88710f72188c1138cc51b4a04661288a9c81c7060c069c0370f59020e01b86130c12063c2794039806e002c02f80331a86089c0a6818f0c261824300840507f60fcc0298059092e329c13581df15e6337c2368118806f00cc0a68227031e184c3078609006e125c0788ca701ee11b46a380f901d6354404184250a661a641f191ef00723592041c0331a1a3544113808b0f42183c30485311a961a34284853b188a047c36d8d64807301f46a14037a3ca00dc01980f11a86351c019814d044e1e843ce829b05c63544686807d1aca1a7c380811f07c60bfc29d888d1ac100de01991ef0d3e03c46b289850c4234fa019c033006e1e843cf8131010600e40698c74806f020c01c8227006e00cc09887a30f42192c63880d381c64782041c037006604c41138151029a063c3078401072647d406987a30f421e7c0bb4039806e117c0198131044e05443d187a10f3e183c20080830a8e00e42878e1923ea109428e8d3702c205de531864b14d100e61138037068a020c37485410a8e1b5c2e9814d08d611b42318033026205443d08793080a10041fd83f3145201f43e98c931b42228c1c288fb00720cdc57383cb0efd020e29d8151010614fc0bb82e5145238d20bbce19023e3852041c1510a76020c1138037068a174c0a6846b08c61e4c45188fb0ef1020e64d811f193100de0a687a30f3a020c51480370a7610bc24e811f0c7a12ec33f826d02ee3894682801b009a1afc4348871164e47043db802f105505de0418a29006e151c30e8e08823f1e843ce8b60806f04c4041818f0c26182401b8497007200cc3d0860f0c0210041f9863d23da047c2b0833716162ff409a91f514a9038e30786010d4a175a01cc60107e6077c01c9186806f020c1dc87a1006604c4307840101c647d451e8421044e1e8c6298b35080a0fec0c78083006e09ac3918427189204dc01c8b0081c700cc041803701c6089c3d187a118a62cd420283fb031e09ac0a6860f0c1210041f9804f1b320a6c1718da10a6247fc2848c4481c7020c01b80e31b320534113807d23da37a2071c22700661e8c3d08c53166a10141fd818f010600dc13581310c1e1804071842d23da0a6c2b040e3844e022c3d187a118a61e7c62c843101c6005c59a840507f6063c1358065029a05441dc849d084e111c62488670dca174c8c78779082223d447b85ab0aca475c40688350a962ab427180850d8a3132071c14d082a216c4358447093a0ee2041c1511c4e00cc113818f0f461e843098609080a0fec071849718a62cd4041826a81c7054471381770106038a0bbc1510262183c20091f500661e840698a3c81c7038c12381511b6a2d2c0448091001615bc0a6804f0036054407b82e3033234dc0e08161038e05c647487f30281038e0a881310c1e10048fa80330f421e74300840507f60fcc0fe81f9043e038c6ea829b05c6386469b82fd07c6058471a83370ac229ac9228a1881c7) (ReplayFast.packedGroup 6 0x12bc22c86f38de61172563c4af0fb9026604c8a16958b117c21888ea954b0f0427449f98f2a2a92421c3cd1085092e023824a8307014c0c149e983ce27a2327c3cf0c9d146621c851884bf097c10a47118e221162458c04713f1132e1a784ca89b703dc26d409980ae02621cfc00d11610e461cf8390957b09dc3d7408b8236022a11fc63b047d28f62b88a3c939f18e44e74ab98a5a108a558c6a915ed2abe07a8b50873b176c1ce44c581e61312141c05b05052ab634f91de87c71a7c1f14a9987062d5a4e6c05f159d1b263238a9881230ec404845ed8afa1b2226fc05b13990f7e1ef85ec88d7017c23543938b020e4a15ac4df056902f602f80bc880b03ec20243138b860c4a15cc64705712a0e2c18a82954f1aa48c549958d522652550c011086a105a54cc06308b52a561d98a8b8b7e1dca544c2f903ed2a1e1f783fd06652a0613e821494fb0cc410a4a798d3a1b42535c2a30525298e1d4873d0ee1295e13481f8839b0a5c0e64a55854a0f541078292947b0d2c38a4a3b8abe10b250dc01512f508fe12e823e8ea31e0c3a84a178c72015c241845a940701b4550480183d607b40cc47fd8ffa2002500c0250f65254e02e89528e5f1694397859093df0a1410845418a8211224f5c1eb07f218543058403092e09ac56849e98f320d2c2b88b150e29279630a84030d290cee1a6833a8fbb10ac21784310a761f724f1c0f706e20b4a3adc9c50eb51d96025876482470d5c09189e18afe05d24eac6410d01126632384988123024432646c986b21b2439342ad855a039a290c5210a4e038a4e7c47f08b5273632082890489271621684cf085d1d8602787609383011c128846d138910061348869091e19a4200866a9367147421244db8706017c17782cf05a61864567824303f60a8c1ea825909b526c6280812c8bdb17b43c849a585e21a7436949938c321b341ac86d28a1f0f340fe850f03f5263e21d8422908b142427443bf8aaa10ba1b6c3bf06da21140e840a39286028a4b6cd8b0c3e388a1cbc0f7072d250e021892f83e207ac25d80c69237185430584910669028e051893b125e244e4898045009a32e2489cced0092327233ec1ed03de27540818a86814712bc0514451993e011466c433583e207b404a40ab87fe07ac1f881ef02ae0cd40ac40a383e207ac02180c708a2185420180a30cfa33cc0228cc1155e1a54021846b12da370c1ff83f908060fc46bf86211c460b0c1998a67061a02aa33ec0a30086114422c845f12260ffc0f881eb03da0fe430a840307e2161c30f8993008a246c6548255155e166c6b886951b1e19f43bb86ed00861a342638d1106c2250a48dc6150806246c22c896d050a263a4c9c615080633844b682850d2a263e330824092db0a1434040a38086114422c845f122607c40f68587129a09544c7896d0096028c6d1496d8b0e244c021845108b2117c0f881ed129a09544c78cf30147187430d8697014511460f881ed0086191c2288969012a25364b68cad00963272494cca5008e3502406c5472361028e27081eb03da07bc02189691a06012c6d7846b1b9e264c021804b1b5e11ac308860307fe07c40f583f103de158419b8d630156253449480a3101a04ec480494d83e207ac0f780a1027e2032494c1eb03de269409d8b04815707c40f580ab129a028457040ab83e207ac05180ab1251264e078819506c2055c0ac82ff0a7646c24c7c98f0eb236ac0258cfc931f184430186150c162a040258d968eb3000c3ac49858eaa22124b6c047008a338a4a1c0eb03292496186888c9227010c48989531226250c02289249287250c4c2891292d307c40f580c692a707c40f584b488d703dc235494383e207b48e7891303e207ac0f6804312d2250c4a9804712da26161ff83f908060fc42cb87d292a7254c489496d812a113406349699226012c4a9c5971b3d250e48989258b2e33c2489c913124a24ee49d804f009a338a49dcd9b009633b2492c913124a0124026892f193924ce670861f19e524be0f881ed239d249648981f103da33b402291cf1971246e14286950d01244e48988ef1236013c14d8d9e92370a6c6f748ef91ea23ba489c1f1008607ac47bc289018908660f581ef01ea086247ac04f008e32e2477ccad0092366a46bc3ff07f2100c1f887d30a1232d204cc1f10906026225ac4b5018d22e60f581ed0329229e0628c9c91330d541a6821290f718641d583af0cd500a63f4885f0f660444014841690d309a40fe484381a60dc419b483f80b2075436180f1106b06542ddc5bb034d20364978135121d132e1a681fa85430a8426581cc8f8f118423287c6900f0d3c54a48058af615cc21647e184ce098c069426184c2099406947dd89ce46f420b47d9895612e40b980e3087610b20d4c3af03511f5e02e879282e7109c0b984210b7a108a3eac42f0d021a0c31e83448f7f2ef450186948f4710ac217857508791e8632192248f3f020436a479d8c7e1e4e25a84588eff0cb410a477d8fd621823bdc50102511de61a88212839701540e5475b887a10b2269c4d301cd0a06121824504b2095c14080d2844f096c11344d189a219cc120825704ba1a52113c2410486089c32747598a0e113a395c5810afa108a1a1c0630c8e18c40fe81f904860e8c1a147178bd20f643c8471380c6191c38884988553)))) (q (q (ReplayFast.packedGroup 6 0x13486a81891ead340651f8cf9904220dc4284cf58da22a5654a86ce99e71a9c8f74cef803a25ca675c3f107fe0cda672c84b22f51b6616f86d899bf13543d14cdb809e25ca66bc8990065331632281a497cb002469a8aca945f28bc3248009081603e45f2861d119e33143df8bf7196e2ef45ef8467197e31ba5f2c61f17c9334e1088285054533363208226945f32f45174c19895e30622d6c01b0b593326078900c971b096c5a14a2f81f2005c32480090816187c30e8a2f19920a8c10b821b0f7e2e342338bf7197e25cc637801901e23bfa65fc04f009a3c925fbc4bb051e1f543074b8d802e2fdc0f290cb197e326c00d87cb0f9247b48d087a9229a012c1b48f4d171a0afa664d05b210a013c078846712e6006c7fd4a2f802e19240048a2f198b19041f982850c360f2c12f86f91c25330e17c81fc945f4214078818908ce3fec5178f12997f005c0f28c538036314a151c1fb03f21804109821111320a8c13583d5123609821acc6d30d9a0d641dc4cbd881632de31f8c1a959718fc5654caf90e2466a655c01b02c210d41c74ca78ea60b5c3694ca381d63e8a650c0eb1fbd326e07c914a970703dc5c14c99848e02f264bc55f0e61325630e910a971300845c44c9381ee2ffa646c0eb1f05322e25d8ef6958f005c2848ac69913470c4114c8586c20afa641c0170a123052640c61f206931fe16f8c7d861a14f263dc61f21a931e630f8fe098ef187c7da4c75861a270a639c0f901ee3cca638c04f169131be0088c6298db18747cc4c6b885a0e4c3814c69a13a319e30e90a898cb41b430e907298c710d400d88ea98c318747ee4c5f8c3a436a62ec7890e95316e30f914498b3187c7ab4c578c3e441262ac50d1f45314e21a85ac88bb002456584af01461172628c53b189f12bc21744b98ab612e42174c4d8c3e3f62625c59b142d31260758f9c93e327c420c4c4185be3102623c61f1ec131060888139057530fe3db8c14987b156c61dc4b7085d116e2cd845a982f141c60b4c3981d63ee261bc61f2169227e44f8442986b062479e4c338c3e43f2618c04d074d2e263d98b88985f11cc022897a985b008c4bd4c2b8c5a1062614c3b30e95309e00486f2984b119c478428988ce0a22611c4af17f518ce29d87308513013c478418989be0a2425d81890c6528be0268a2e940f005c346841910c21fac4128a06984303ac7c74c1f81d63b9a60ec0eb1fa51bce4a986f2983700242578acb183318543d1449b801212bc56584590c1618540f681f1239e126a60bc411182b221c4308b509827044409d84e69823007c2084c0f83be06623ebc55108591bce3eb84b10de530360758fb4970703ac5c14c0b8c3a44b2604c61d22cd301e28584e8980b005c286897a976703dc5d94c0381e2401a600c0f120392ffe078901897f703dc0758fb097ef03e407b90fa97e70b7c59d4bed81f203c48134beb97d603d40748f9097d73fec0778f7297d303c40758f7497cf03c40758f7297cb03ac07c8f9097c703ac7d04be186d208b25ddc0f91775079607c80f1206504360f281e702192f7e07580f91f992f760789034979703ac5e54b9d81d62e725edc0eb1f9d2f6607c80eb1fb52f5e0758fe0977f03e45df4bd581f2435a5e9c0f922892f460789046977b03e45de4bcf81d603e47ec4bcd81d63e925e5c0f11ef52f2616f82bc978b09441154bc381e241025dfc0f1207d2ef607580f11ef92eee078903c976b03e407b8e9e976703c480b4bb184da04625d7c0f71f692eb6239897a975703c480f4ba98fc620ba5d3c01500263e7a5d2cba5002a004c7e54ba59d6e005c7334b978a122e5a5d1c5090a0e3fa25d0c5090a0e3f8a157c2af0d292e7e28485071cc52e760788f7e97370bfc1f94b978a0e3ea25cac0450f652e4e02288ea9723470405a4b8f8c3e457a5c6c2ff0c1d23662cd845c904f209c46c4b8b81f244125c4c8210ec92e1e16f91b8970703c47bb4a41842629041084b8185c63ed20a3d1c1249a02e4537814696ff03ac0788f8096fb0cc41094b7b85be04425bcc82511c92dde284841696eb14348b24b6f8a162a92316c62d10b52d9600d8161086a2a842eb804096c32a8400d87b493e327c442d4b5f9ece2d7630e8f709137226c2174b579eae18747ae4b5390be46dc5a8c9f7082d2bee3108afa969b155c2164b4b835a04a25a4c46712e50dbe1b783ab0485093e049824f01352d1e1ac8726968707b40f88092965f0eb41d58b2f07ee0eb41d580e5012526162c7898496831d5439a41818302026a59fc61d1ed92cf630e8eea967726f415e4b37865e2cd6146821496630f743804b2f813613640494ad3879a034a566cacd15a52b761e68ad68b630c742d8821295af0f3c10a4a07857604ec08847498f061d224fecbb315ae04dc4fe499b93362b7409a8a06933704fc09d899a962713ec58984fe965b0f6c0ef4b278c3a3d8a58ec4a90d221f5258dc1ef03da049a58acf350c3a3cea589c5b50a7122f645e86bc961b03b419482d096170ca407b82d0960f03ec1684b058b6a16f422d4b019602188430e8f1496033c6c57dc61f1ec92b6e56d842e95ef3c6430f8f6295e73c4430f8f4e95d321c42244537870620ea29ac5370c0a14d2570c7550cb12b6e33d870695a73ba42868f5a959f049c901812c959b141c2848eee9597) (q (ReplayFast.packedGroup 6 0x3282622c0f91945310e07c80eb1fb9227e078889e985f002412f8ceb07e5307e0108ac497d303ac7d54b8981d63f92517c4bb183d287e0258b8894171d4c39a4a0781d63e6a44fc0eb1db9209e07880f720411fde07880eb1f090b7607b82dc828f32f40a347f584b2171a3bec0f11ff9158e2b1877d1541074e3fb87eb0f9a142400b8009003605843db8111021e0b5c0d081fb042e16b401d843100ce10b429d868d0286117c05081d31c8d158e00b8a0a83cf3c046ab900e828f079c5178147140e30bc23386490012102c3fa8011104e0a8c5f4821b009e2e743df856312e622fc28085070032216c43587f9088e127421580f1191a287c5fb8edc904f03c400480eb1a16097a2b1c4670c92102c478800313a6036c3ee885b0ac61274435858b08851fd623386490012102c28487f510b6217443591b5113e162c62182a30436209a621c4670a121fd442d886b10ba46d444f858b0c92102c55e88278d1a158e29d89c5085a1efc3ad86050ac620142c08583092231146218a390dbe188c1a5854d104e1c52617ca2f03ce281c2338147185e2f9c28488f1009e03c47f94c2f945e079c5038467028e351c5f34a07828e281c20580090c9230bc151821b0f7e2f2c00b8c831a8603c45fb8efd1aaf00642084d4381e2402a617cc2f0a1200242058bdd154221748da8d4309cd30be0048d5701d2353412f4a07828e11460788ff8828f1924004840b185e051c2288a070546086c3df8a0708ce03ac008801b12e6013c0268bf71dc1281e07b8d0908ce03ac7c4804f11e2141c13a884b18da3e6c34b858f140e186c44e82ff0a76349e3838675085d34260758f8a88a3051c6178d090012119c075825f171a0624693845118dd350e29d875b0c22097a684c4670c82342430d850704ea1a5c6364cd38a8e107a636c0eb12ef31b47c94147985e334c610864908160024151821b0f7e085c5fd8be317b62fdc008801b086a307c02589d718de001c3d48b61103a187419f8d37007e47b46a1836912ee08b427180a50152051a6acc01116c1334e6178d5119a5355e68f825e9aa3002412f80eb1a3d334e6108c2f8c9200242058c2f08ce354466982a304361efc23385090fea216c435885d236a227c2c78bf711e21a34027804d0a8e3cac8f68f2c99a703dc09886490012102c669825f07e60a14320821d07e2354e19b83cb0df2186a6a8cd470a12312447884bb1a97013c0268f0a9a8f1424684c009171a06244788cf3809a012471d4c2f8a121924004840b189230bc68482a3042e33cc00b8d2f190612ec6088f4e9a5f14245b24d099a12142432480090816334c10b8b64941705845b28a0b022130be6248509002e12ec788801f185e126c82c4c2f80122e346178e7c9a3b03dc83a4d098a12005c00d8c830f6e1f343f581610222043c16b81fb03fa085c12d803b00ce3aea679d0cd16cb005c5b24c8b81ee41a224dcc111905097e142864104bd079e51784e103fe079c24d80f100121bda624c0170a121f72564c0f115911d3e13987b30e9e205410b820c8def12bc31f8acb085e186c1f884030c0618444a982930ac21bdc342449b8c92102c323849a986b141c3ee4ba5836a074a1dec49d0585079e0f38a2f077a187c5ce43bd877a03c43fa885b10d6119c284885d236a227c2c780171a3a1f744788621009e322c5d281891e112e96046838909be3c1a564c0f72045216607b9006877b142400b8c830fba03c400484bb1dfa00842088c2f20162e3473741e7945e079c1de80f701d631da1deca2f1a12079c233830d0c42187c1de804f11e2141c42c8a07149703ac7f34a078b1e0da4564485981d647b44258fec877b28bc0118d0903ce187c31083bd179a03ac2338a2f001219040c48b8d0c36281c2c78a4b0d2e3bc442c8e649497292c0018015173e23c2525c9731a3a01243ac8e4a940f102c5d28d1d1de5216600a8d1c8ebb096c8e543bd81d60db68f68fe485bb03ac7dd42d981ee03ac7de429781ee31220f3cd0908ce008c00b85090fea30c43b0885910b6218442e924d102621ac3fc8825236a227c2c785890b161f7431081e7186a47b46a38cf309763cea0f3c50900460c346978a07057e0b5c16e82d903f607f41b68217048e050410686590cae474c0f383bd0eba0a5c5254d4781ee42ea61ac0f7186a42f26a1c0eb1fad3426684861f17b53426684861f044a205e07b90fc844b005c011830d1906205c41287b7057e0aec11282d7006e0832684c023001234245f186210c8206245c6861b1a6e1a5c60e850701d6396c7738d3f802a30ba69bc0eb1fa9342607b8d089a671a8c8f54d098c3e342487e8d2f861a320c41282da9a13188430f8d09220234bc8814d098c42187c0118009061a320c40b8825057e0aec1b082d703f6085c106826d1a6634248684d33801234bc68490d29a5f1a5c30d86412199287e17d91cb03f6091c32c87530da61b5434b8a1e9a5b187c7e74b8d971a3332694c61f2199349631090d29a0b096c0fe4ac9857e46c441b853b23262b242174a2f945e34145e74d2181d6348a682ca2f1a0a2eea68ec04d004225ca68cc2c309763d3268ac62122c1341607c8a2f1a0a005c686c00915962b144a9801f19e12b1600484af0c7e11742158ac508b1341600b801b1a09342632082449a0b45142338973009e) (ReplayFast.packedGroup 6 0x1b0630186110ac21d6a174c009159612bc301861105d210ba19cc50721cd0a8e0108410844b11a476a41d38d82074c19c862101fa187c15b81e513ee0a8c11290e093ef07944fb433983a60794310861f1711074e0e981e506722d86846889b8c3a421a19cc1d303ca0adc0a38b6101fa0ce4151883990724292209c01b02c2051219ccb610a12074c15b81e50d8204c419c8c1f18420c442a3889b111a139c24e8887104a0aec16b88690c3a104c8308e77156a012436290648827104c2348e809843005c8318c49190612ec6088b00983f051c82f804f18412d860e98b6097eb1cf43354bef88d23a0a5cec0eb05452d860f28c6c93ef051c8b942a38816002431d865104ba0a8c0c244138a12005c572886710da463c8da89f70825226e284801701fa102c215842f086214ec2ba856109ce17ec2ed887d0a62463c5f78bf50882104a360c1d303ca1b023bec61d21191b06360877d0c4203c482546c18c3e187407890028547186c305861503fa2d0c24986c10cd5079e00e80111141074e0f381d305451fde00f87b685470adc0f281e702620a8c617814701d62f5c5c48bdb179a0c4402780110036041c4b9883708d20aec60f8e5e85470adc0f281e7026230bc0f381e501d60a8c30e8d3685470a8c30e85071f5600440278b6085470a8c30e8faa8547013c30e8fed1096004400d89d71fe1079e0f287f7002e002415185a31892320c25d889b0c3a03c40f3489b802e03c48098d571e0d1fde5ce81e50c3a1fda151c14701e2413c30e904683cb079444d8017054631d46864bd58c760d22151cc7503ca226c0a382a3228e45142b1850d168a4522151cc7505462f5463f8c27113603f415b8b45030a31ea63fcbd5168a013c0f2889b002e47b4680909922da008c63f4bd5828e079444d801723da45a4849802319922f540a3800903122e347ac8ec5009a2f7a664c04f06d22f92151cc7503ca226c0a382a31a8e350a631c01722c6006c21a8c63000e11a419f8ecb199216b26a3c009168a35446808d470b4718d412e85a29a8f43646a390d49aa345b48b18d478a1a158a6a1c2a322d245742b1850d22ca1a5c30d8d010c822f52680c04f06d23402151c0170816002434f91ef059a0a8c5ea915d042e013c6554c8d808e390a0c2c65104ba0fe41ff818498eb226c0f281d38a12158c6248c83095212ec0e94c21802e051c6248c830f6e12ec6104bd98f6e320a44dcbd9113600246908aca820f00440834c458c3e458a61ad15d0c3e424a5cdcb9b057d309e6bc905b0ca318ec3284bdf88d225ca5ecc01111362f7c62280eb1136051c5ec863b1a4619425efc89b028e2f641668c8d17be07941b4804f01d62f3c00d8c630f6611a441b8e5d183e0af2610c023003e3c5a60ec61f22e92f960118c749137004444d4be3965e0bf244dc0eb11352b1647087dc945f141c60a48f188d223c24ebc58f11431edc450489b93ae186c34b81e50d3e2f9400d8ac5113628bc0c48be3183a187c7e7804d1dd53076610804d1dbd2f8e0048d5104be013466c4a2f945e2f8c5cb804d0fba12ec770489b80361edc44d88871f9e2e840fa4a2f809e012c60e8a2f1869226e5b08507183a163c44d4be5801234d45258fef0a0e2d8430f8be5140e097c7eb804f1f59275e00889d69143107c43888a093af18d432089d69137006c44d49d7a3da079431f8147184e03ac00d81471fa23e9c2c7804f1137107c4eb853b113534262838b509993085c52b4c89809e0da44e14c2781d63faa60fc2d710d1079600881e49837163c1b491c6980714348a44be78c3e41225e5c8b30a99079607881e4913f163c02788cb10890816027844a83cb0794102861f20791946004825d0ca10b3634f9218840b47b40f282cd0c361a5c1028ac7113d2f0e01083690096322244fcc27183e227a102c61f209a2e7464188251a120814004903905be0af41b083691786350a102c7b90b1e0814422887d231e14240048d55201e089c20c84691ce50b360f286190c3e2c7c6844205904a013c1b487b7057e081411641e5859a07943be42cd81e207945dd91ed03ca0b341a48b9d190641345ce882517952f76004825e979700246aa904905be0b6c15e82ff06c20da4109900f043a0a02166c14717a218e48f68d090c762e74826900f06d20b3444388450b1e2f72166c7b9104a0afc17f821504da08b40278bdc83cb0b3430d869723da051c00480f103ca300c7ff8be72002401464182df104a0af41b083691fe62f0e12e824283cb102c60d81e50c352ef61fd81fc83cb03c434b840b1ac22f2c0f28bbd208a2f0c664804f06d2143416f82bd005220da5e5c0f11796320c62484bb1a8e35726b0c00904be0fcc30886fb8df61d6a6aecef71a8601343864d47904a1ee46a38369057a0afc16f82ff2072085402789d09a8f355c7844bcb81d603c47c38bcb1f06163c28384e9237a2a82166c63f0c32051c07882cd163e3ffa166c0f10c32051c1668b1f207d0b3607882cc96ff142462488e18b1e127447042cd828e18d41668b7f202240dc6418c49009e1edc25d80191e0534260a38bd099d703c482149e5861a0c4484b42cd8c820fcc30d82cd13c9300e0788ffa90b3300c0798858997b06246504ca381ee3422650c0f701d63b8a4f2c00907e60a1412f8c2f0df2279433f4c8d81f2))) (q (ReplayFast.packedGroup 6 0x371602980949b8333f42868cd89b7f180c0f581ed0c16065c0ca83890b3936ee68f85ad1a9936d607c8d4e8ab31854305855909211d2634f87489b630bec58d4dad802e005464f4da98132051c7054da39002184430181eb07f218541f88da29b4b34d451f8d6681130224134840b1832246a6d1c38b01ee060a6d0c1f103d60a3c06247458c0607ac0f6860b0b3a1d140ca4d9d809e36668ce8ae49b2b026407c8dee87cf46dc8c983e69b233634405898f01c53636291852901c5362635182d09b0b0d746c1c2ab043d36063958393168e07ea387c69d0e1d35f610e82128b5707ec0fe821b0b5535ee39587249aef2a0410a83db01a529e61788a78999b11a44f8470183f613b40fe45778d461c046668577168d2c363518b0c9ae70ac40734695968a1a522b9c5730b7e038a6b7c3af0ee116463e288030b2135a607b82529acb015412d823c99471a741788ca2972b00845ca4a8585562a126b0c5c10a65357624284209aaf0b0407d8ab11a0204940cc819d00b205526aac3ad0c95271e1a889c69aa30f1c0e84d47808e004c3d44ad3869a2b4a6a1c6350d260fea3d7c27b0f5d34de146877e9a3b003450f418980b6062400549fd8d3a0b4a4e3c579138d266e07d86a90d9623a417f87e705a20b5c6504287933627f213cc28704f13436844907708e639f2680c6a901f613f236ec63b0db933ae07985b0999b1a8c194870686772a9c19d89949993284483c907f0a163e32508ccc914223e42664c50d0a12425265ec5610aea10aa65bc0f7032a0f5c16a4ca784b20bb40fe4b078d522c1a651c50f05a521de25b8876994305840078110955b0f8c1a98aac99371a6c28d84fa8e9318f43a44c938b6a15cc2ed80e298fb31f421141e983d21b4263fc04908d211221e8c38b07a2065a63ec42502ee13f2304c423084215cc3044c558a0e31522fbd1e90bed31b617f820c98c709cc50f820d048e085c0fb4c538086002a570c1ad049d27e62398ae08ba7174c4fc423980aa08e22d6c00f0b5906ee07781ba88bb18fc22e41cd897e073222dc06108b5236603088d88053005c0144bab835a06520a2c14517560aea624c2730f4d134634284d10cfd09e613c80d297ff2fdc4498bff18730acc3df4c2f85560ecc1354c27a0c6187482e4c23a11a303630f91529803187c8704bfb8c3e45ea5eec61f1e4d2ebe30f90e297570b5c0af812a844f01541134b8d80aa2e325cec02318f922163a988848de701743794b898ec648c237ec0f70df9060600481808c872ebc0768c0c88b7190c22d48d98c8623625c1c25d01792e0640e91a110a12b263209058958f07ec0fe821d04c110262c784088f2b1e543cb8732942f163c2338af4881310244e946eb8c7e0d22372c6eb0dca2e2415f49f78d2e47aa44fc69710b346842d782bd194e1cd2406c31110190b6633b8214852f18d4335409989c203dc14b81d305b2005404c42d985b20a5c0e98859142e227c5638ac90a12320c0c489f71702440c3108c8a97032e043db804d1e7618847864b81800a008c5628d1c959303f46628184913f285c44f829710b210fc5ce4a1785b2074c16e8b8302620a5c617862119450b6614b8d3305b2005414b81d30133285c3288b9d013232c250bc015028e00247518dc71999227e62481d3095e324a16cc297113e18ec30d86a30692074c16c80fd03091f760268bd885b318ec30d86a30692023416c8c390a0e1f746118ac5009a32f244fc2971a6621660e98147113e074c14b814710b241bc50b8023159201340c48f369593051c3db8c831701285e0a38baa90b3074c0a38dc717ba0a5a413cfab0c3a3e9237bc2f103f90a5e07b8296893718747a744838a0e2b120c0ca17090609a40c040e58562039214bc1d300120a5c24d90b11b262b2a24dc1d3052e209c24d8297104e04c40e980090dee41a442c8bfa8937051c44f840b17fe00440a3889f1592141c3ee84af17f6126c7984ac99802126c6134297904e074c5648297002e312464184bb1e3e007c02687b69593209c0e98ac8984f3ce45a28b14970303ac7db4ac9809e2b2400b85091892320c56284bb18223cf48f68b1495932b24651802318a6309c00a8b8098a72b2430f8ca2984f013c4b9861f08d22e065c08ea095930044564840b17fe32845648c11110e21846848c0181d62ebc7dc861d168a0b725ffc4bb0e62183c147842b0aea2c7421e4ac9828e03ac7db80171892320c25d8c111e6d209e07b81d315923124257882717fd2d6e30e90fc90b3005c6248c83095e12ec85882a31e61209e6008c49093a187442c91ed104d2b260e98b82913f00246e38acb21fd216642c889f1591074e5ad81d297132de439b4563803e079602687b283a7051c0e9856303ca309c00485a318d92d6e0e981e50c422e2233ec67d16b525164a2909697a7005c629456383a607942b18bbba1b6187486a45638816074c65b8c1f177607940a3856317a645748b0804f062234046318a3f109620dc16d915e8ac7102c0e98cb703ca051c636861d183e074c0f28c9b009e34042b18c630a1a212c8b54c758c3a425a636d1670c3a45725ddc1d303ca33ac30e8bba984f35e432890929843188486d4c1f983e074c30e8bce983f074c0f28c429713187c8b049f7826230ba4dec369003e012c174c9bd1339074e0e981e505d1) (q (ReplayFast.packedGroup 6 0x4262a481eb07f207bc07881e305be276c665815702b2004c17f853b0212139c4438825057e0d84400883f0b0e028c67e8019083d04260f881ed03de042408588ff01a2035467e41e381e21524308860303d607b430a81ef03c6055c0ac82ff0a760aec41b91b709d6161c0cb8183008601646658cfd001a21ca0f1c0f103d607bc0ab81e302b11f0625787c09377017c41649b983da07bc094454991221522416c1eb03da0fe41f88de1071615de030819485b30b6441685768bdb11b42f68ae892db11a460245ed938224e22bbc2d923da2a4216cc745016e07f430d85ed05e2245c19482d90aed24fe3058615092e02dc0f8846d088e21c449c8251127a02fc4f549399a2624d600987b6922f02dc0fc83ff0806087a482c0211861239e6fc8d1f180a375a2f6d1ed0e8a02dc30d81fd001217b46f048cd83e207ac46688e7120a01dc49380b1127124160f881eb03da245c058891491cf07ac0f68071014e01bc53848cd919a01bc53548cd83e207b449f8077123917b62aa842f09f619d42f686fe8e8b1a8c46240b7919a02dc3a288c507f2100c58f829b04d5233605b874523da3782462c6a10d3e3782448c1eb03de03c42af81588e8b1d1405b86a30652084c0f98b0a816f1d1405b80591b411c7e6dc8d1f05be37e2360c60303d607b43058de10b3a03dc27ac059032d02de3a282470c22180c1fc860b080602dc26284f50ac210bc24e86c110020d848f28dd104d60b2c58f8635042a1a7453186730cca117c36d83bb19c62b5465646db99da2b5465c46c18c06182c8f2859c8b0b058468f44f5816e1aa407d8d11001513be66e86cb19b102de05b89b9016e2a443a282470c22180c1ff860b07e20cdc10a826d0c7a212c51285610d8249042178533093a109422f84ef09ea23146dc8dfd1bde37e42c28d1e89eb364c6d78d9f1b56161468944ef9a9a23146a040b78e8a0ffc1f880b709de0cdc10a44ef8e8a02dc36d800903d60fe420181ef02ae056417f853b09ea13bc10c821100a637846f781f304d62ad458d8df9111a347a27ac1ef03d600240ac853b0e8a055c17f83f90806086410880531bc2367c0f9826b156a2c6c6d5888d1a2513be0f781eb0012056429d874502ae0bfc05b86db1276091c30883f90c2a182c201821900a637841358ab50c6e08440f98b1b0a6613bc3d1849d09ea1526709861d1c0d13d63de83611002161c2a444ef8846109421386610d0102de00481eb03de13bc05b815689df13d46a684ef1a8102de05b88310db60bfc52a88e6816f470405b8dfd0c3a37ca05bc26d09ea002449d824703d607bc2778ce31a8208640ac801900a6367c29d8cad01a2003456a80b70882107a277c26d0db613d4004893b048e07ac0f782290e3e337410c815702b233c417f853b09de377466c471f90420fc427a800912761d141ff81eb03de224419b8a5502b213bc0fd83ff07f20bf468886990d363782277c53b10321fc441091b7001207b40f78db1163604a416b850109ce1c7c2778d108e3f384c707871f1c0d22460f581ef02ae084c0f980191636233468546db9b9e18746e144f592761d141ff83f102620cdc27a82151b260024123826d0452084c41081f3147e2c6c68b44f58262002449d8745048e184430189050622224467682150db6084c136856103e613d2482c0090e8a091c6d78215042609b411481f310422c6c51f8d30912304c4004893b0e8a091c3088603062222442b08213042a07cc13684f5963614ec09884f50d96344a27ac7bd04520d841b488211002369427a91e09123007c3a2893b120a1b6e1888009048e18441ff81ef042a10bc109826d0cf612740f98b1b0e4a1b6c44881611a2522463de822906c22084400919311211b6e50c8a130db62872482c131001210b41098431042e07cc58d8d1f1b76003c018c7c90f5100b6310896c805707c40f7802d126a00ac4dd402d83e207bc018802d1209368e1c38599100134461fc8403163e014c1354a91880e378253bc0f1032d29ae0f581ed1522029453b48e18d4a48623a2c1eb07f2100c0f78de908c603dc5358d1104d623bc31a8b1f23ca4734354869d05961d140ab80591b9a33b466c8d0719e2238467e4d11848e184430181f103d607b430a8053230e02540c1819519c637b46764a6b9bd203dc12386110c0607c40f581ed07f2185420183f1013e24ec5358da31aea35ac688826b00a602546f881829a230fc423183f908060ffc68886030c6a2c7c8f291cd0d521a743c88d8f1af2361c08b88e18a162382165c6030c16479458f859d059620026d1cde91bca027c49d80f708c6184430181f103d607b41fc861508061a8c58f826b00a602540c1845f0b0e368c6cd8d1308920dcc4384da3848e368c68f800f143d246e1fc840304d6014c48d4da3848e07c40f581ed07f2100c8f68b1f04d6014c04a8da31be306546f6c45f0b0e0d8457a4de9848e0fe42018de90432101c029826b0c6a186c35086a51bca35ac6b68d8b1b1e32a469d8311153537a66f091ed1bca362c30e8d7e9bcb187c3108e229bc3180c1fc860b07e20e2c2ce88009bbb21d44468d07109633f26eac05901891d1630181eb03da182c0cb859d0e8a48626e8c6030c1616746d1440783d607b41fc83f101f205ec2034dcd8c22180c354926a9b9307c40f680090129) (ReplayFast.packedGroup 6 0x161c0ca836103c6353c28e844f1a9233346a64597820603fc08e84630b2e1c2e0f581ed00c21cfc0cb459788c6040c07f811d008a21340558d4d016e0fe41f885970896117c23685871ab6200431a838b17ea186a081c0ab03da07bc081870b0d5a0fe407f83ff01fa0bf407b846b131202da081c0d1015607c40f681ef1402342c3c9891d1216040c4b34793815603445008d0b00261ab41fc80ff07fe0bf4022806503e207ac0f686150c16247c3c9894100ee03dc235895f1a8209446ad8a130926113452a4a138156006423f87b71a9a21c45724a01808a02ac0f681ef01fa118c6a2812901de307c6a48019084610c40fc800d042e233248fc0d103e207b40f7891f0fbe1e4e07f86ad01560ffc1fc82fd1a16142c2868d4f1a92101421384228e171f7c68545978156111457285870e8e3502227c1eb03da299a07fc6ad015603fc535844f19ba165c6528a1301a202ac308860b1a1614e4500459781fe165c38580ab0f263522385c0ab1a9235342348467194a21a46ad4597815629ac07f86ad0c22185430585970e16342c29c8a39092221a4249470b81fe1ab4509459781fe1ab430881ed0c1607bc38580ab01fe35242cb8ca50f27015c04445978156342c53586ad0c22182c07f85391402113c0688cdc889f29ac05580ff0d5a184430a860b143201945098d0b0a721e4c51c84930b2e113a51cc1ed03de2f0455581011471113e3c980ff015635245358a19002a353c04c844f0b0e13123c9c0ab01fe352450c845f08d211cc6a68d5b00ba18e43c94a6b815603fc6a481ed03de1404286812f1a15286605580ff1a9232940288088940b07ac0f68a6a81ff02ac07f8a7719b9165e07c8597098903fe0558a191a16281416f80fe940b02ac53e80ff9a8a281405580ff1a9e0fe4201846b03fa02dc135859700c2273a547c0b716d129f604f8a7d003202ac07f8d4f1432342c5478a0519492a3e05581eb03da004c3d980f9106e0af41b08801032a166402f8d6706d23502502c1ed03e2095450281fc94fb02ac66e81f103da01144ac8255194929de07f83011a9d29ae02c819494cf165c52ac061032d03fe0558a191a161ab4308860b09c2142c29980ff14aa2802531c4310845295605581f103da03446528a2584aa2da4502d1cf016d28060f881ed03de252448f8101121903fe27080ab19ba03fc6a2846b0e9a254c36040ff81562864685850b0c161ab430884e10a6607bc16f8a0503da2a4c07f81f1129207f45008067194a473c50ec255016d280616f850b1402221c01287b6940313a42c3880106c20af45008836943307b40f79264942718440f6860b03de1c2e097852f01de2c6a2f7c43f08060fc41ff80ab07f2299c30e82d91ac500b6046802d01560ffc23583f106661844393829f03e207ac0f78d3b1afe361c6b6808d1b160c4438585ef14322b9c5f88137084e2ff24bac69f0e0525660558cdd009a353214fc42d01561844301808d053d255e12e81f8853f0a7c2b045458092151247bcc9f01a23362466c031007d08662318d22815702ac10c80f102f913d604c8dbc843303c4055805f043236fa02dc1f103d6016c47b44c583d607b427a410999aa163c65d40ab919a02dc0fe81f901e21314400810903d607bc0ab82c11b86035452a80ab14fa18746e748cd898a07ac0f6806114ed22760f881eb17322bbc05289568e1b00343db44c58e1a1314079898886cf07c40f581ed119a0d9c44e8b5900da2a3a44ec0a501522bf2262c70d01e6131405185870c0607ac0f6860b08060fc40f780b7043216741cb86c700b2014c1958159052614ec4ac889d0a02284c3108e131b5e340c66889eb12ea21b24f5c0a30b0e27aa509c40307e20a4c6bc8ce11ad632a4272888110d627aa44ec587005a35e46b58ca9113a117c23484251ae127ae8cd844b093a23324accdfd0c4235d2386c219021203c439f8db9016e364c051858703e207b46f080d516d2339c6588959233621c4006870c9373069417e495988be11b46e386370cd61cec30d473f8b2e166c41645f18c16185448d840b092636e405b8cb11b26161c0f581ed032a2a441b0873f0be227043358dc69237014c044c1f103da2d0c04480948213086408448ed80b2101a17ac1f103da0bd4551895900da2d9a448c2d70a7921ce31f8641152120fe05b809c8e8f07ac0f6805f032d115611d823708a917c61fc83f10e8e0e2a27ec3f907e2200427e86a5071515260f681ef0a3a04a2275c47f084111560f881ed0c2a182c5b48b6b0481078e15b83ff03da0fe40f782d705fa1dec8dc410b883e1ecc2c38837190a2002084c0f1021215240f581ef02ae056444882ff0a7613ac41f810b1bce18746ed410b82120adc2a481e303d607bc0ab889102b214ec17f84eb107e17c44dd8ab510e6142400b810b09ce0b5c43e8887231e209415f83611002246c22a88ec9237017c48d81fc90e70adc4dd8d311a56262468f807d00be344a2f8c2ff03d607b42f8483f856e07ac0f68723107e17c60ca85f1032d20fe30a860b137601842128ab5092d13ae0f781eb02b214ec0ab82ff056e04242a481ed0a02139c4438825057e0d840ca884b1375078e2a480e903c626e2084c54903da07bc08480e90252078e58d850105ae042e0f581ef02ae056417f853b11690426084889124cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8be1178214827302b40f581ef0271126605682c719ce1fdc438413d80be02ac1ff83f1066604f40568d6d058e008c8ce412180be02b40f581ef15be283409987ab10d60484163cdd3089207ac0f685870b1e065c07c8dbc827b02b40f581ef17ca363c09082c7089221c43db8139827204f44d142c783d607b42c3858f032e03e46bc4121815a07ac0f782bf15be283441b807382661eca034c10300be02b405583ff03e207b41f88db7058e375c09083331ae20c3424c84b506c22f9404a8cb500e6252c0348a9680e707c40f6807300d6246225ac60303d607b430588010ad2065224cc1eb03da028c02481971b9232d2090c103050a0b1c6eb81f1020607ac1418ce9009a37ac6db86030c16085417f81210b3a3764400858f06c20f9c581412180be0482163c103095e12620f1c5f70f55040e08181e3105a0fe41f8838b100207ac0f681950e1623b402982c7001a174a163ccb519aa0b1c656410383c60fe41f8838b1b6e040c40080a30b0e07b40f7870b123636e46588129002a11a428089f0820736dc0818dcb03c60fe430883ff0c160bf429c8d170a1a28e4385891b1b7211a465841e3820603e41fc83f1071618441ff860b0a5e13d407582fd096a378c6cb8deb1bb2346c1b4850b03c512d604c8e0f1c2e367c69083690a1a078e16f8bb682070fe41f8838b07fe100c0f1882d1bc2372407584f502061f4c04c8cb48207182c3088531020600540098d1a820700240f881eb096a20040518103048e074c0568d971bd633a41b4801f1485040e40080a30b0e02b40818d971bd633a46ec8369003e203432d889f1bcd040e40080a30b0e02b404c8cf11c2e367c00f8c1106d2196c4728735020621643a98e0b0c3219aa27ac4f51b6d078e1fc83f1071620040518587015a07ac0f680f9032a1c2c4768053016e078c2f785d31b6e364c6dc8ce708d2007c8ce919a8ba702dc40080a30b0e02b42e98d971b36338c234801f233d174e05688010b0e174c6f58e011a0e11a46088cae8ba707c40f683690ba633a4676846916c6280c4aa45d386d202b440080a30b0e078400f87b30f56208441b88e310d608ac1168b33133a0af439b8249049a09b42e989eb113a15546fe45ef802a004c8e58d1a83c70fe41f8838b1002028c0568c9d196232d466a8cad003e078c6d88dac83c70da405687b303c5165e5378b32858f0da405680a3020e00440f1c821106e2f941168b3314de32a2081c47304a22d8a056c0ab0b2e02b46a480991b6902b62cb80f7015602b46af81e308be165c4918d4f084a14040818dc9194a0fe41f882c709d2161c400838b08b6353405b846d1712356a163c0ab03c6117c2cb81031b92329400682c7110e1edc00c8cdd12a617ba081c0ab03c6117c2cb8dc9194a003416380f91a9e02646a484250a021a2432d91b509d2161c40086c9071235340818d668d1302ac0f881eb00323374141801d1a75165e0f1845f0d12109436e80ab0d1202b46af85970a36017c6df46dd815602b46af86890b2e35340f1845f03e207b405b809d194a11b46ad8b89084a07f4178851b1bc11a2605585971a9a078c22f81f103da35242348467194a356c134809c8bdf02ac0568d5f1a9a078c22f81f103da02dc04e8ca508da356c5c489230d81165e01c80ab015a357c34e869b0d3226ec005433580ae0cd2163c1e308be184430181eb0c2a028c1638dc903050b1e05181e308be02ac652892900921b246a641e38156078c6a6863f058d113e07c844e8a930a1434442c7815602b46af81e31a9a184430183490c361a6c2b08c4e83c7078c05580ad1096357a0f1c43f03c602dc05580ad1abe0fe41f882c710021bdc1c542c783c610fc0558d41009e180c0f581ed0c16161c2ce919b01f221c43dc82c7032a28140298cdd194a02ac0568d5f003236c449a8d0a858f02ac0568d5f0c06182c2ce869b016e35041b08193045602ac0f881ed058e024c65242c78156094458f8d5a83c702ac0f18587020620041c48d6683c710fc02d8959015602b46af844910da4684662843f015602b46af860307fe182c1f886410692358c30d869d0d36351419b859d07e620044be8d3a820702ac2c3858f1a9e03e43a340ff83e207b430a860b239e124c36e40ad815607c40f680ad194a473c05580ad194a014c05581f103da02245a18a1d1a9102b605580ad19ba016c055810301fe02b466e84631a8a1ab407584c5140a23b42c3836103c6353a08ec1f912ae02da081c6ad07fe03fc1fc80ab05fa02b46b48cdc815b00341638103093a011405580ad1a9200644bd845f08d204740308d4c815b003416380ad008a03fc16b80ab003203bc6a787b70f66221c41b84e90b0e20041b082bd08c63512077c0ef0a910b1e05681ed03de26fa08ec0ab08d211cc6a689611ab502b60558d0b015a142c08e8d4e815b02ac68580130d5a0ffc07f83f905fa040c06880450c2207c40f5860b08d604746a08d4f0a6624b405680b10f6e1ecc443882109d204642c38d5b10020b1c58f411d8d5a0fe407f83ff05fa1aa407d80d100ca02ac0f886150c16113c6d18d4d1ace1dc458f8d5b092e11b43aa8962820703fc081811d0d5a0fe41ff82fd0c16184429980fb015611ac22785ef1a99047600680ab08c6351408180ff023a140402286ad03d607b42cb874700be) (q (ReplayFast.packedGroup 6 0x922039c06903d607b4039813d01d6092602f817b1b7d04f603980eb015a02dc0658249020604cc09e81ed03de1dec4bd4249816e01cc09e806903da07bc2348473011237dc5c481391b4616646dc880124ca0d8416b8b3a827303ac4fd4073827a01a439480ad0c220784305807308d211cc23784711922347c6fb8139016e02240658b890f6e14e46fc888712ca14346f784e7108a175429f8590827307ac0f6805f02f604e46df413d80ca028c024813d11dd01ce03480ad00e6016c05b8103019604cc09b81350f6e21c402d81eb03da01640bd83970492026408585f1032d09264b4849d1b3e2b946f740cb819613d2081c1ed03de040c4c5407380d201cc19a82491a3e02b400f80b71a2615dc43884c4866b02b40348073003e30143db8871066a02dc22c8b891b5613144734459816e02b400f87ab103a001c3e784591b3637dc12882291162029427a4459816e02b400f87b710e211646d384c595ca466c24e858706ce20041368361162d1166056801f00ca24fc44488ea866b01a4124c1eb03da017c05e838902f6065412e8da880e707ac0f68cd900e6017c1c4817b032a0264678407399da02b405b8ce3003601ca081c1f103de2764036890880e71edc602887119fa466c5c4858719ee2004128836100e5032e0f881eb03da032c53a806d1255032e0f881eb03da01dc03889148113006c05640698492040c0658069066a11ac030808919590cd612480cb00d211ac15cc1f103da20fc656424980d2032c0328459049211ac6cd810308d223bc00a82b90b0e0cd424cc059125d0cd6065845900d211ac6cd810308d20194477844910e2005405687f719c50ae607b846b098a34046718501015a007c4bd424988d6366c4778db30d82367c2c782b880bb01743ce4103819601a42358d96819707c40f682210196040c65a809d066a02da081c0cb020601a40f881eb0492375c07b84990dba33a224cc0cb0492375c03481d1008e37ac11080ad003e12643a286a91bce37642c78cd2893301a406581d10206126227ac1f103d607b45688a7100de249a24cc0ad003e011c52183bb84a22c7c6ef42f581622c5a124c0ad019601a4081895319d2007c0e88047162e09b4257872c83a3004c2318d1a82c71a8c58f40cb820601a427a845905ea032c6b48cec8197088405b8015008e11a403980cb15ca1bdc43883bb0f722742065c46901ee011c0f881eb093a058c26280cb0b0e09b48e2849882c7011c0568163045a118c4108a3f19b101ce05681eb03de08ac4ec8ad100e620820b1cc8f015a07c40f581e103de0924126846319b20744036890902c624aa0e8c0ad03d607840f681ef14ea262c0b1c3c70bb207440b188948def07c40f6895d16e201b455443bb844202dc0f881eb093a0eec1288dd507f2182c67b86350ded0bd622c8221016e13d400a8047020602b400f873f04da0d9c24e82f508d2366217ac221016e184430a8df3087a10d417a4793815a007c0238b168e7f011c00a80ad003e2c5a396c047015a007c2e983668def2c7c335869d0ee11a26056801f008e00c227ac10300d21a2427a891b193a07c40f58953197203dc36ec059098a031c0628587093a09b48e3468983e207b400b8dc50bef118c64f44f5815a304422c84f48ba7091c52144598c7e12bc030845889eb21c4025822100d207c40f680b7013a335465c84f52336112c233849d198e18d430d853181561d146e644f5997221842c3858f197634042808aa119810a760f881eb03de02c40548900820701a4056861106c2200405180ff01f61aa44ca8aa705fe040c029829d08c60bc427a8c9e853b01a41b0880101fe2654553810300a603ec02f844f140a161c05182b90a6202dc00a829d08d21264438857708c60bc46e089f08aef3044056429d802a0d8407f899505ae2a9c35480fb1002028c056861103e207b47008ced003e118c1788d1f162637e41a28c050a1a304414e88c30e5a1af2298c2ff0d5203ec05180ad0c22118c1788d1b09eb2c4c29d86ca893311a48cd42b9815a365c6568ce31b3611a400f844910e2118c49c410380d20d8407f80fb117103fe400860303d607b4305859d01ee15da034c1eb03da040c02f806901fe0d840ca80f903a613d207fc10300be03fc005422f85be0d2470740ff820601a407f813d014602b4301860b1b9203e407581910132167427a8dad05722f941428d78827b017c0f581ed0d9236540cb4139813237ba07fc0690206017c1ff81eb03da0fe420183f101fe028c02481971b9203e4090c0990fa503fe034810300be048407f80170112490464f40ff8206017c090843f00d202b40f881eb0272119c07f808919622f9415f8ca9106e0a0c3d9801f193903fe081805f00d2022405683f90c1632c4663831119a22f543b880fe8273017c05681f103d604f41418499045e04e418887b3106e0af40448cd1193a10fc02f80ad03d607b4298813b026a2bfc53a8101193e03ac2aa8dbe845f07c40f5822e8a6307bc0f8890903d6268c052828513d90486081806902420bfc0f881eb002a11a4117c13d050602b4117801f00be270c24c422f83e207ac14180ad19ce0afc0838836824307c408181eb00d20054234813d00be10fc25a80ad03da04842988135125629d4036822f15a114c60f881ed03de262c484806d13b2) (ReplayFast.packedGroup 6 0x584488859b0322385c1b4890680e700dc22781ed005602b40f7846b011201cc0bd80a7038605840e8889124c9070e01585d1015905ee015841f1b79029e17f8037089e254c0448073088a01a40f881ed04aa00ac056841f061a32ec6bc80d10426085c0538161006300c401d40a7806e01cc030844f03da07bc0e88d2124ca26a4094407381461f0201bc08900e6017c19a846b03d6029c0f6817b0712200405181d1015a191401583ff07f21ea43e4829f034a10c417e80370b5901ce053802b03e207ac0f681c300e60164477817b01121edc43880c7093a107c2258dee83a302b400d82f48387029c49d81c303a224ec015808905d2022449d81ed03de03ac094850108e208640f781ed24ca0b5c01580ad1b7a14f418882d91c250bd601582e9883e348a0e8c02b00d202b407788fd0b32368c66c85551002345c00f8d3106c20ba20e1c0a7038603f449d802b015a02ac04481d109de339c20f831119e2340c164c55511f90746056893b03a2364c365831123da36ba0e8c089127602dc164836103a20efa164c02b0f6e21c407e81f103d6101c07c859905920bd42258b17015224c2164c0ad0b0a0b22203c02b015a1ea4926816102860bd420f8dee85eb1edc43882f508950efe015893b015a02243d487c90f6e21c405b840307e220042cc81610d960bfc0e28def197627ac068829305071d0401d41c58056107a0e1c0ad1276029c36382ff0d95029e24c80ad00d2029c077828301f21d1c051805f096a0d84235808900561ecc41b81c31b72267415e8dfd0e3e155464d41c381f21d1c05181c310d6028c0e2439d80be12d41b0846b011200ac0568d170f662f9441b8b9b1a1d0a0e0f7806903e2029c07c80ef015a184430181eb07f218541f880b705060e744008183071623dc4988911026a2b044a7439d80d2029c07782831a3e34d466c8d13127602dc044840307e2074464f839d03260efc136846f0526101c68b446f80562c62203c06901de2a9c1949266877f00ac05689eb182221c21cec06901de02dc0e88c9f1a3e24ec04484b5080e0d8435485ed163e34aa141c93b016e01a404480a701f203bc056828319da1614164839d03a232e21cec1ef00d207c405680ef0b0a00ac05580d1121e1ea42aa839d0f92298c01e42c98c22180c0f881eb03da18540f78183132224444ef806d19710a0e056893b014e0fe41f8828310020e2c680850113350a0e015808912761edc43880a7038b112c224845f093a01a405583bf085e0e7421241c3805602243d540a789320a0c0f886030592182c2ce846f03da022405384451276473c48940a783e207bc48881eb13561b5c05681c50386029c0528a4513ea109c51686730cf6296c53091db11f21a3c150862f14ba1bbc1dd447180560f0427244458056107c67842838c06182c2ce846f088a180c305859d10020d8405683f907e20e2c02f8335011216140b0802b015a07c40f58d231a2e11c420f830d009a343c1418cd8898b058405642c98c06182c2ce880106c202b40f583f907e207bc5298b09026a0b241c5805f066a0584238cd232362345a164c1ef14a602b40f58b09026a2fe40f68ab303e225ac40086110c061854164446f900202b405586110c060ffc0f881eb03da18541f881ef0ac225ac5298b09156604d45fc833705930b24160846b03062c6c5e380b702022e140368c9e80e7014402d807288b3163c224433580d203bc0758dbe805700ac0f881ed239e01a412a8a8e80570034034800f193e17dc1f883ff01de02ac0158335066d00ae6608069001e327c2fb802b01de085430e8cd123da0a14075882c805732c405680ab07fe100c1f88ca90666087c186802a877747ac1dd861a888b34cc8e683bb8c7e0b621cbc00924810cd68f680eb13764902034cc1900d10ae607b898882732afc0cb406980d207c40f686150c16124c09c8b6883a307c40f68b688273156405b4133a33a1112039c0b7168501a6034845b00e50486081807100de02fe03b890280e307c40f681ef0206260c03888fe80e701a405f86a700e6375c05681eb03da0e5c23583870086014c02c8d97016e200465a8ce903a2007c60887b310e220844f5826d077608a205fc0731bae01a40568121196a012405f80b700b633a400f813d071203e407588011bb2346c2c38013083e151c0468de6817f01cc6eb8121196a0cd406582b91b2e01246db8069015a07c409c8de30bde2e246ef846d020624f409a8133026e02fc0858ce911da376209cc0731b6e01a430881ed0c1607bc356813924ca346c29c82df0cf904e635683ff07f20b5c17e81390b3220041b08980866b01cc15c8d9700d20ffc1fc82511bbe2e240fe82fd11c204e215cc0bd00d109262368ad4824301a40f881ed1b92027409e80b680e70044034845b00e601a41ff81eb03da0fe420183f10492017c09e817b1b920482124c24900e60ffc0f881ed07f2100c1f880b70572027447a8cb9193e0cd43e988d7011230fa19ac0ad03e207b404e80690c2207ac305817b12ca01642808539193a2e2400f8334849301cc03480ad03e207b40f780eb027a02dc15c809d11ea32e4124805924ca04a464e82d70a02007c22c8da30b3232c44008361167511660f881ed013a01a409c8b89066b1d84663424983da01a40f5817b239604e209ec1eb03da))) (q (ReplayFast.packedGroup 6 0x2fc13688a680e307ac0f680f900e2024c0cb407180e201a402d8cad089e32e401b845f00ce00ac02c8089193a1edc438919b0d7e161c24e805d1a0101c6034805b195a113c65c80f9006e117c033802b11da022464e87b710e2466c35f8587093a13f402ec41b0855016e050802d00b632e465d81eb03da161c2c781990712335202dc46b196202b402f8067005607ac0f68647005a02242c387b30332065c41b836101d6267415e8c9f19a20b7c1a48cca806f00b401b805d00be07ac0f685870332065c364838901f2042465c403780ba016c050803719e200b40f581ed0b0e0664364838919da163c6834037811211ac02f8067005602b40f581ed014610fc19a87b30f5220dc3e4802d0b0e06641b08389006e163c6e98d3517ca0afc6c782ff01a20584141403783d607b4016858703320d8402f80a1087e36fc23580ad1b7a34844ce8037057a384c06882df00e2383c11b834881470224235805f00ce00ac05681eb03da00b42c38199032e1b241b080eb1b721ecc41b82bd17ca0afc4ce871f1aea0bfc6fe834904760852050c0f901261d1a03bc6a123d501760448067005607ac0f6802d0b0e06641b080a700ba028405f8077162e161c05380b7019607ac0f6819900ce00ac0568d9b0b1e03446d98071070e04dc09a810b1b2501de0168587014e02dc065802b0112019c05687b710e21ecc41081eb03da066413680a501620d9c0388137026a042c03b8d9b1b26163c1c38db280ef07ac0f6802d0b0e06641b08067015a08ac03b858508c636e203bc06700d207c40f6844700ee028c49040bf80ce00ac3d9882103d607b4016858703320d8405583ff07e232e4656858f19aa2c5c411838704da32a410a91ed066d028602e802d0b0e07ac0f6819906c201a40448067005602b40508cbb195a03bc64f816111d21ea458b87f30f9209b41398ca9042a084417f82170b660502050c05d014201a4077802d0b0e029c05b805d03d607b40cc83610112019c01580ad01a201c40b08d1301fe2c5a038c1f103de040c05f807081ff01740168587014e02dc136836703d607b40cc83f907e2048407f838a824301a405188fc81ff00b42c380a700ba02dc136836700d22ac4051c42708410286016858703d607b40cc836100d202240158d9f01a21a243c9826d04e635e41088217007e10c4210405d805a161c053805d193a028c0508cf0814f018422d807281470224033802b0f6620dc4108c8f19c607ac0f6858703320d840f08ced016e163c2c580cb1a0e2c5c1158387052a0f1c6a8824d19ce269c3d882bd06820afa050c069015a07c40f7844f01de02dc66c8161024101760f5805903e20314147805c812b019c0158b171b25017602e89168127161c016407383d607b41fc83f102720662033c043125e07ac0f680430146065c033845d1226096c05b4067814607ac0f68043032e07c4049845d122500de07c80ad02c23482016c03700e6028c4008361014e019c15f81eb03da01cc02180a3032e03ac07b8037015a345c0b0802c80cf00dc03980a303d607b4021819701d614ec03480ad03e220dc8c9802d026e29ec4988067098a327c2178255012a12742c2845f088500b64a181f103de028c48881eb135602840f6899100ce03fc021802d127503fe03481f103da09544a98c9c814f02b40f581ef027e04ec4d54073806e022429d802b00d202b40f681ef014e0024029805f00c202dc216842f093a03fc09b80730196117c20d812902661612039c02b233a01ca07fc53b085e1274053806100be02dc02c805303e207ac0f681ef01fe25fc4d58901132e064c036899f193a32b4039822309e503fe29d842d0862029c01580ad027e03fc09ec7a90f9200f207fc05900c210bc24e842d0862017c05b8053005604f410b82d901fe01cc02087cd10e103fe0f7806901560ffc0f686150c160fc407f898700e20cdc24b841b080a0b2a09ec06100be02dc0fc40ff805601bc03681330db5029e29d80ad01fe04dc09d8c5103220ffc20180a7016e05ea053c0ab0c060ffc0f581ed07f2182c1f8846b066a19041998a7315c604f407c859d1372029a09ec33508d601a405683ff03d60fe40f78dbf027a326c1ce82fd02020a1a0c8cc4f085e02ac1ff83f1034a08540c885a308d619046a941a5893a0a140d240ff8a7603fc62886ed093a245c0c881a58cf2002c01580ad015618441ff81eb07f20fc40f780f701d62a440d287b705fa2ab44388337050e112c38f419181560ffc1f8821505b20a9c005417b843e07e207fc92f0a76313c01640a787fe100c10f81fa805b029c3228ad9034a0a140168932814f11ac05583ff07e212d40538873050a0fcc19b84d10df20eea053c46b015a02ac1ff81eb07e207bc199800b032226ac09f8a1480e7112c65c403780e600dc227806903da07c412a80ad12a602244a680ff014e05840bd870b01d607420bdc1c5043103fe227806903da07c412a802b07fe0fe420183f1083e1f4a053c44f12a601a40f8808903da09544a6844501a2029c03481ed03e209544a9894d03de0224227802b1222166c0bd841f089e03fc1b081ed03de07c447f806904aa254c4a680890056367c2e9890304a201dc705847f1211029e03481ed03e209544a9894d03de0224227802b015a0adc20f870b1b3e33c465d8d2101a2) (q (ReplayFast.packedGroup 6 0x10920f8c5ff0c7e07c2253c383059d017602e8d7309ba1082163c32715020b1c0394343895a129c0bb8343014e10922bbc7cf231e01fc20c81a1136115ce236839e8ab315647c1902d0a1241022acc5591efa143481345598a16141c7bc415b81e2056a29fc1a1033112ce1bc874a83e312cc15441ef83e207bc86c45399f663ee42838fae8a63187c8a7452f81ee00aa290c47b0111146658384f3154d143e25388b689ff0bec8e588571b0a1b4227ec70f151a29e2279c3a315ba2a0427944fb835a049a252c0ed05de129227ac47d08f612b405387d7011113ce44c807289df186436844ed88720222275c753236a468431e869f0f061d243a5858706c2168427444e58bd6030c59644db88f605da26cd20d01d20c9c17782a689a3015c0524223896e088a08ec0610239133e3db8a2e898b170429744bf867e1fb225ac2ef16d912be17782d3094b032c1684499950201ca24bc2ef1619120604c800a88c748342314471879a0f5c0ca446f81da00aa235c28d07960f6410a446382660bdc0394003800611761b4898088ab026439140dd80a203721efc011001e003472c43dd866e0fac17e43718022003c7e0427d94660f741ef827d06e201ca227c61d219911167a28f4900fa3cfa1efc3dd146609f403982ed0e9a0f74519827d00e60bb44f183dd146609f403982ed0d460f7c3c885df088a083c225c0f7059d1116519827d00e60bb40fb83b1033100ce17580328887011400c80d117221ea2213c555080f13fc202c4fb080710bc4e285dd0b6a201404443cf8c32349a1afc5830afe1834302835e816f0f3c05b4139874604e21ffc5dd099a02221e9c25700e60f4c1ee824487f31b8c35d41458fe646840a243f785760fc441885010f92108c21885ac87e30aec5d48ca0878f3a0430e8e86877f07f433582d711090eee0a39186873b07f40fc82d7042e32842d6850114c50ad6152829307da087a14ec4bb053a0ad43ea438b80be090631d825d12ae090c120838583fa18c415282b286fb10ac217843b0aba02221b3c35b043d0d46068846d04950d0e2108423099a05da1a0c42b066b10b426680be866721ec0fe431585ca1d6a187c77f065a0f6c0ab427780be090c120837d06ea09dc03942558aaa155c81d4093885e271404941cd897e073443c84a4846f08dc12a8f7285eb145c212402b80561c3a02ec4d900b90ba6378872085b30e4c39286970da50b2e393821f0556472a163c21507b622640ab815d0af20bbc0ba42b387460f3c03942a783fa07ec1678ad7016d0a7e8d091b50b5e0af427486b50e690a7625d8384852b1f5410a41858422084c0fd81f907aa0612141c05f02510a060448553187509e618a89cf012a13aa052c63f09020292130c737045a1ddc136811684bf1604267808884ab0c445dc424d8ab610ba11dc1d502ad08de186830f1f0908be2f185e50d09089e4a89080844712a404442198aa602220f8cc552182142c7cf41ef972e43120f6cfc517463f6a0f5c3f707fa0bf20f0c357243d07463dd82da838b177421741c3885e27142ee8088834b013c0238e7c82fb04840be41938d3e18f43a8419181da002a0c7c18f09f5032600480c8805700ac651418f805631f20c2c02b19ad05fe015827882f700ac3044177805636320b9c02b0b5505460158572827f00ac6c8413b8056324a09cc02b15a504de0158700826b00ac6bb413380562b1a094c02b04bd04860158650823f00ac113411d80562b2a08ac02b0a41042e01587d8821300ac26d41038056098207fc02b108503be015828081c700ac3f040d3805605da065c02b0a1d02fe0158172816f00ac27640b18056193a056c02b068502ae0158712814f00ac28c40a580561c42019c02b0065028e015818e814300ac0bf409580560542049c02b0229023e015811e811300ac07140738056034a038c7590a0e27c2034c7590a0e47ca033c58f0a81017604782ac80b7098c15981f8806f01640ed8a7e805b05641a88174805701a40f681f1144a0174038802b005a0224033806900b603bc3db8871110e00dc00481ef03da04a420d850100be117c24e842d15ca14ec2738d9e80bb01a401b802d001207bc0f6805b00ba04a2038c02b005a0224033806100d2016c07787b7110e00240f781ed025200dc20d85011bde22ec273405b805a016404480610c1600dc30a849700b6019c01580ad00e233b42c280d10f521f2401d8217023901c6016805f0056022403387b710e201a430580370c2a018424b800908be02ac30886030892111c2c3849d0c6a10ac217841b0c3614c446284fd0ac100b6044802d006e18543058071092e00ac03381eb03da161c3db88710f6620dc0cc836108be01cc0498389016e22ac015806703d607b40cb87b710e203ac07b819906c202b40f88db91b26345c04a8ae504da0584062829d19cd024e0f581ed0b0e065c07b806701260b1c6dc409383d607b42c3819906c202b44ce80931bfa163c719409381ee03e46f080eb17aa0612039c1eb03da065c07b80f903320d840568dbd1a42267470982cd1bc2115411782bc80e300b42c380930f8201ca02dc05b00e232e4030802d0b0e01cc049c4af11b101c60388cbb00b610fc0498059011202fc64e409380b632b421f80ad00e232ec033802b03e207ac0f6802d0b0e06641b0801b162e) (ReplayFast.packedGroup 6 0x1884825474ba3da45822dcc7830d3e18f40c9874b0b721dd247fc621180123f630f86212221168e25085a28ed718843b548f78c42303247ac49d0a8923be26082d2917b187c45e48ed886200fa475c6b52185239e30f911e91b3398c55a8e60866b14242838fd2814f116c46c84ad014e0cd246bc50b0225232e3108f2a918b188474c48bd8c4245da45dc3530cea186a45cc01b114122ce2a38aea9157163c8e448a780320134450489397ee30e444948a58b1e151c00d841e913f0da40278c8914de2c5a1a2c64113de0fcc1428c39068a19fa44ec311003e14f244acb111681177e2ef83528783013c1e081f4911f051c421435986b20ffa442c69d163d173632b85cd039910162ab8aaf01ea101243cc4691435100631a840083370b5c0cd427d842a1a8c13e85f486830d04210487785f62ae48fb83988f3f0bec8e5852d0f3d0516280814490e70c7c0398b310429218e351832905a121662808c148f771f144ab825d0f751fde34b852d09fd129635184a50969154e21689b70ab605ea195c55f0655153e3da8aa08a370bbc42443ff8fee248c39683ff085d0d662aa85530a9e146c1ac85510111213607d86a90aae101455744078aaa101a424cb0701962652421c6a1084d20fe1b48b3a819b076406647798ef241da416c61f2225203604c814703a6441a401c449100347c40fa470784ba06a21a9c6ff06a61c1a016c55701ea00b228ac5170a291ffe31c866a87530ea454544078d5203ec20345b78bf617f429945158d42131220ec51508761072016c02d02b913e621682c181f216dc26a841b08760b0427c45b78b6e16f427c47fd86261dcc1d781fc875707ac1d5826a8fef146c34d84f68b4b0b7c1f8c30d07e1152e2a5886287430e842d2872f0ffa053a3f6c2ab10910d6634d83590b86248a3f0d155229e1d548a84487890e10823ecc517101512fe20984bf0b591f4e4db817a8f9b181c30685330aa310e420e84cd116d14862ad855081a71094069842288fb11f429047c781a23d323e2c25d03f91f0e0078ee48f8346fc20947bb9a86231a316c01504a218b23bdc01508e61dea316c4730c591e760258b548c5b18b420a479b8f36187c63a479b9a2a42422d5c3690b551e6630f8fc28f2f44c430e913a8f27187472f47918c3a449a0f6c1ed0f2244a428591388f2314245ba477b95860462317c015003218ba3b5c61f22691cfe30f9126871f00641c746e7801201cc59781328dcb086c10e80728b2b086c10e85950265131e2c783690dca0da42c788750dce131a150c2a115751c663cd87970f32321a12fc8cf085a10bc61e869706921cfc33a831f0dfe0be438c825f0eb61dac29386d2800707e40fd824705ae000a3bcd0830b1e41e21cdcb050af602221a5c34b07351dde3108ec88ebf3a6430e8e928eb31874757434b8c3a0d2a3a8c61d1d7d1d26283854711911c5638a8eae8e2f049432547158c3a3ad22f9c61d1dad131604986fe825704ac093880509890d161a28717085d118668080f9154e26540ce8d571aa90f9628588c887373a043108ed0868f1d2423087c70f8a2a7c2f9839b0e2a0f941a3875f0d790e6e35d86b707361d7a3a4c7970f321ada30ac7ab0f6e21ac4308a46806b151c01a42d18c2a0b42159c3550565152602a825b0a911d1e0298baa8e8b012c5ce4741886a184a39fcadb042910a6218849d0851029600480a488af1bb4004842b049a029c04482e708ad1cde236825115a91cb621d854f08591c9636e921e8e43013c38fc58f07ce208441b87138b2e191a388c7e919411c2e88687018c3a445237cc61d21751bde00d8019003a3bd2377c01f1ff91bb621d87d68dc7006c78046dd86b61de236dd00b0b1e40522a5c8b30a951b26078902a8d8f03c481746c1808a004c32d46bf8c3a40ba35ac61d218d1a2e4658c068d1300743db467d8c3a43da33dc8a5166519e600f804b0822196c29e88870fce304a328c8e90fce3282327c61f2185191e0278be083c3048c0f082f323ee108a31fc099177d18be2398b928afb1b3c369857d1519185627982d48c2329440ae460b866205722ffc3690eaa0f3a2f2c2d301963622292c04908d231ba0f4c52503d104f600d813c8a7300542f243dd8d5a14e21a6c34d07b9110e006844287a709641e942cb86ba0b2a01bc5ff006d06a60d481fc8c13005c5bb460386f632da25ac0ed096913ee07584fa894f03dc25345f781ee2d3a2f8c63d10ed0ffe2db83fe8bdf000462045ed81e2056226ec4dd01c906a621281a9052d04f600b8161027917960238bac8bc741dc85f85d9801204a22e9d1ed140d15a623680490b1e467a226c5b70bba11342b445d188e6092a2d5c30d0b5515462a880888a7314e4285850d21dd17063c18cbc8b6b200c447434b8c3e3a1a0b5c34b02d516ce7a88f4508d239222d5c04b1891168e5e587c28927181430684928b2b0be403945718b2a02220b5ca3d0ae21ffc0b545a184a20e7a2c9c55508510f3e45e82bc86df03b428e86a9031d0b062c98088848b19041a682c106de05fc122432b86561a8c1e7861a832301640c8431f865e0c7c039459b90be46dc684405780ae060400540b18d1602c457c4455802a39a4029801708aa2fac0054455802a1154734459988ce01a22c8c61d200501c6234807086ff0dfc0394585822a)))) (q (q (ReplayFast.packedGroup 6 0x146e0068e788a2f003474e45158c422fea27cc00d00223ada27bc621083b00340088eb485030034744403f876a00fc3ec83410e5a10e4140403f807e072420e8429801a003c732441d801a003c3c943b5876a00fc006801105363ad21dac29b007e0044118c00d0eb1024e87b861d21e100fe20e86a1080a024c1188909007d0d6624e843116550b0659e8ef08127024c07d88430839024e20e82c9076a00fc118841d00461384049804318e6002a049c6a1163e0b041ac8092876b00fc20e8077061a008c11883b4872710b41c986fe858308c479782c11e6d107601f823115f50fce0fd8d8303f908c6514823101f6210c118803f109a1dd430f86210a361aa407d804d07e6063c7f2841d10910fce35491eb0042079440a8621163e03ec02683f304e6287c58b824706c207e416a821718d908c6118803f08521a84202891308521a842028231007e13e41ac91eb09ee40c45e1900889f310a411884f7009a00fc010809309c22fb442144f78d422c7c421840b028e18fa096c243025910a6118803f0852188430f8775005a44d2214c04d00421edc0ff87750aae247c21444618c3e18848b9423185ea08c2121c1fb150a07f2118c03f11fa08c401081e5102a01345ce82d7061a112447f4231809a2e7416b87c5004201345ce82d70c8218845f2836103961edc43881ff08c2090c0fd81fd055608c43df834b11ea2752121c021009a19045f2836103961eac3e881ff0486091c2b9834a88c3187c8b944498042318a1f9d0c70582439219dc84d02120cea1dac61f1e4e32247b343198706017c0848a99194e20d2122c049009a013c71e403f807e1aa412280fb05a2210c42680fe85a701340278f2081ff0c6419188cf01fe01cc17682d2848b00fc426803f01f6210c122433b8d520e0c2fb83f306760f546b24245807e03ec12287230769107628082d70ca10ed61da8d4b0f661edc3d587d1104221c420e803f0d521874580834b20c602a458f87fe883b3c54740905d015200fc354841c848b091401f43b5876a1bbc78a441d963e426a1f9c6a9070614dc02f833b08c20bb42dd8602876b22ec5804219851a1b920e4c51d136607244c78551043213e201fca29007d02a62a2846d023202a4458434587e60ed44f7403f85ea107401f834508922c52130c49d04c111265ae861d05063cac44f801b1e0e2d34184802d086212747a48b2b08d2276c7264345807e107479a8345169a0c24141802d086212747938f431656276c2348e46868b3d9c371889f05063c9a01fc019007d06ee30e9052807f013420e8007067e06ec1a2803f08920d6433e44498892187488d4449809a001c19f81e5115a0a0c224861d21ee06141a08401042e10c43098ea688931c0430e911721761d543f7829b1d4d00fe87881850682085c218803f01a218921a2c1bb083a0d141418449009a001c19f861d228606141a08217086200fc14d80d11db511260268007067e227c30e90c7030a0d0410b8431007e03442c94345837610740268007067e0a0c1a29137030a0d0410b8431007e0a6c0688ed2868b0134003833f113e430c28a81850682034410b88ec8377013420e81bb0d360b041a284f7164244321a2c04d0d360b04224804d0d360b0459083448377013428b87bb03762d2438041bb92e6117c234861d1d4e2c7c31a886914ae09a4318887b0cd61b9417e8d6f051a1dfc0dd47bb8a2e01344b984690c4b0a6c7504517809a145c4b984690c3a189414d8eda8c4b227c141859385363a6228bc04d12e611a428b829b1da5145e44f82830a2b0a6c7494345a2ea227c1a290dc89ef1a6c30e8b1f2229112630e869b0892227c58f917e88932c841a290e4883b0bd458082f50c49024e3508555083a161c27b88050a2e024c1a9441d8f6e21c42aa91c90892127422f8593084a10746c085148c4b28a463280190c49147e24e84310a3d189e1aa887b05f9147e28f84148c4b248448e862506b218748404625809a001c19f81e5115a187485690a90652418c320811f078e034431286270f761ffa313c75508da194a312c6250c4e00fa194c83710420ca248ec921213e41ec48e90a1124600b47fe492383ca20dc0268311113a322416d82d720ba3e4c0fe81fb0a3a095c1b381a2924301344b9891f88d20a6c1a5491d86b2427245dc01f0b21214621786ed11751ffe30e90a4885321c4430844708521052194c36910a109f6194827c8e8300543a042c781e60b1a153ca33054d1ff6024896c839318140e447c380a62b822f2c6a30bc912be07684ae8e8f03ac5a5471780221f0a364c5c30ff918fe31f86c8838b176c0e2467b88fe1ffa30ac0eb0e8d17ae1d6871685670a941594577802a15da16cc35d05b100b62ab842f005a10b2213cf27003e403a17ac6a101f2109a160c1470c290916354805f0a6e09142fb408f84da468433d402d8aae1cb416089b3005a17ac04741c981f206c40e4408f85ea023a477c01900363be22e0c63d0e621a1411785c0916f1a9c47744ab895622da48dc61d202524668f690e0922f013c0248e92922b035465e49138c3e40723bac61f0ee9244631090e0921f07fc1a5490ba3da43da13fc27f00e5242630f8f00920f01340228eaa8b73187c7d244658c7a1a7c3c18c290b710d1e232834692072b948c8841892033c0430e8f068eeb) (q (ReplayFast.packedGroup 6 0x7ec12382170c3e1884114881b1026083417f82cf06c245dc3cd85150b1e22521a8c00d06a10e1e07b83868a9f00442a7434588160d120c7c049031d09f6519827c8f9b00b43e6474180321d02303c02d11b9170600689428b5303c449f42f58c0e247a0c8c0f103210b4617a82d08acb00b42e0431981ee0c6222bc50f08ad1286025894c87330bec1cc449f805a20320e9c02d03a5103e3e9842c85b3160416c43c98b1e306c8cd81f515d6128424f85a90aca103c1e4493181d248d245bc50b12610e1e1c388b693070dcc4438c06912b2254411497f891614a4212497d84e6191a26dc0ab09b6108a0f8c78d03e125b607682ce92d719cc3d149699c9a187472349679ece1b8c4eb8f4e92cb17842ce486381ee218a4b1c4731c8525861bc819289671e0c259495f8096013485f495d809601348654959a166141c85c49578f9e01ea4aac0491c81254e2bb886692a3011474747b58b1e45e229fc7b5161d1106376808880f3161c00c80070f9e1ea48e080d103c602cc22081c10a7e01e22d1c49f0b4508d6247823509ba0c124a7c04b011d20fe025883e929b013c6464943803201144a1494b809600340ed437d84460df2259c6370965153e00c854e92870344466447f88fe116a33cc2df0a1619e24a0cf3301323cba49fc1d5032924f6235854289671da425940dd9332037249dc4690092019a49cc369124d24d62c790c8811f1eac40e808e82e3006c0b081709267033c46646698c0e1834299419f85f21b4a0cbc0e30cd105360cf814d032d24c616f8650925f142c5bd492d803a2282405c58f11711b068da86c083c700640f144ed8846263c40584b909d924ae5bc8b3291a718142fe859c83c701140f144779342234c384419183220c9c0ea847719d629420f1c00d03c524a623680131b39249e0238923001a470a047c369045a023c32d4923808e2f12490c0470026248236cc50b0db124868e1811884f3002413c491f80a612345d2455f81e20cc42fc431581e228ec2af83310629247672382e31dd50fe6026801903ca14f446488c107f1244e024804f1ca923d628388f0917712ec063489b8b1e229a447c04d136921362c780191141079600c81e486b30d6451d4849992e1e6a421cab522c520d67638ab51d951ffe61e813e8fb300b48228ab520811e9e5ff8f4086b30d6416147938622151c00f865b028a23223bfc50916a504b617d812c8eaf14244784751859a4572379d1ed20c91ba61f38cf88d5301242c7846901ea27cc03346a5863e2cd22b1c58f07cd076e00f8c110ac6001c43888210f9e02a2063c059005a1d5c21780c703b632f2350c04d00923912105c20b04121e9a31cc83522ad189e3a88eba8b8312ec2e045979faa18747e74573802a1ba22abcea70c3a3a8228cc61d2209126e30f8f66889f443c30e9116888700540384407992a4412202d03d0c3a410a1dac79122590dbe1b48bc8868b283c5f7433b80461ff2184c61f1fc90bd602780491ced0b460d290588593013c0248e8c8537047485f40f5802a03d2016c30100590956809861d201d0726123839c831f005466641598c721bca07dc573204103d6234919718fd01de2f58242807f1b748fa402d823a00b401f807705ea3d5203bc49b005b03d403b802d007e03ec1da903a81f703d403b802d007e1dfa07ac077007e03d435480fb06de21240c782d705da14041688159076a0cec7ea90d3009619420acc0f501f61aa442482ed05a223d207ac077007e0ed407a81590506308a0acc03f00ee28a41da80f52206456c01690d300960ca40e48a3f1fa903d601f80f5050622ea07ac03f16b601dc514802d007e072430e844f001e3f3a03bc03f00ee03d40ac86a1080a32020acc91d01e901de01f80f502b201dc47b415981ea0564203891c82b3056407a803f186634a42d587fe82b303d401f82c911ed041e434862714ad03fe00b80151cb503d601f829b01ea41dc84686a1163e0c2207ac2f501ea1aa407d884d01fd03d651482f5007e0a6c14190d322b6448c0838255207610b421780f5093a1d6c2c1815913b607042218ebe820f440c008801f00960da40838b17106e165a184c88f21110a6e01f829b11361aa442680fb0dae03fe07f8518853700fc14d889b068a00fc3bf855701ea0c2421689c5093a10f42c1815913b6070430e84431d750d1601f8b5b050600fc3ec80110689113e8aa89bd21990d1642189bd089d0a6e489803f14561a9490c863d0dae11ac1a2877f003e1f644b2829b0a021e4c30e8ebb0a72453a48ec03f11ed244e01f889a9213187c89b48f5807e22ee30e8621210d227e3bf903a893700fc24d485189363d52421c61d22a920d630e91508fff187c8aa47efa2461f6630e911e8f7739dc1718f888f2742fc7478d3f219d1dfe30e903485a30b440c283230dc9154600785508eb31c0400983c6890f10e424345178022145a396c00f001a395a380c00d1ca5107675780131f8505560ef815507d604d2118c231083900fe17a803e8dff00440078fae8ddf00440078fca8d3700440078f788aab00440078f9e87ff00440078f8c876b1a842aa83ff10a100fe01f802d076918fe0068e8c8c4b00440068e7a8c07187477845bb8022003472045938c3a3d0a2b9c61d2039115622a8ff68aa300347284537801a39a228ec00d1d41) (ReplayFast.packedGroup 6 0x314c2c78517125901d64e48225000601d48a090c51d661ae47a34075848a089400185d700ea3aac7568eb703e2390203ac225000607fc03a912f223a24dc7a08647004216ac310881b204e44b48e082c301a21274415407580061c341b487270b1e0a7c436881f08fa08ac03a801d0cb51c9e35c8f3e8e1b000c11289088baf000c3274573886a1d042eb85728daf15dc40c465984da1dea32bd1ed227d0aae155826b07ea087a112ca29044a05ac0be45c9823a447a23bc11d21d9089611281ff23da1e6a112c22508ee074c3d644f7809a01247234477811a195219cc43f120e2552112c5230b92089419c91ed002211dc55a804f003a188430f84cf22ed11de19c91ed00220074310847718e2212c8be4477809e1ecc41087b7110e141c4bd84e908be161c23b433983a6461c00e91ed06722ad43108f2b21ce0044283804d187d0ce68f681d3230e0ce402688ca867347b400e80110f6e218431090e510960ce44e94347809a2f72112c9c923da148c2e481d318a6000c32b84f7044a007432487290f6e1ecc30f862110e2208455a83471eda3b5c139882318fe10661b08078868f1edc4618861110e141c587884710f2106427485cb0ace333c1a3422583a6314c27b801d10961edc430888712e6342423382248caf00740e98c530c423a64425833910f11956001876a8b93000c298d1ed0ed5148e8f680b888930b5c224451d8a3a012c0238e408a3b3a340228f208a23040c0fc44c38c42047489144c1802a15dc00344a1803a1c320e6c1cd0cad091625082448957004450f44658c7a1e2439c80e30ccd0ad63c1869f0c7a130423281fc84933d342838f3e82fb47b447e400383fe000c0be82b50c8a047c05c834b03122c0405e838b048e092423043518a46263a15ac9c9000607fc15a8487027e123c31e84b705531e1c15442b5800605f40ff84ab16020d2c05c863d04e6078c68e8351093a091c23081f90c620ad410f805b0d0112ae0be88fe891f123c1348a570c6248b402d821e82fb47b4001416b8d4e12ba031c74703c22022001c02d02d60624001816b03fe0e2c61a8003188e05ac5c6806300060084298804d183a187c26d8ecc80c705ac21f817d00c602e2220c9f701710f4e3768c3d136e0222189c4ab097211020b5c00302d50b6629691cb1572215c28882fb0f3e0c4c16c416b823a0f4c0b58401098619640ff817f0a3a25fc2e4451d8a3a31ec0ff86f70c3e091432a451d8a3a187c882903d0b563d5a28ec61f094207fc37b86d70a3a0da42d58be50e070034723451da1fa14744eb46d7a03a39cc78086b9801a2f0a32cc1ff01da0bbc0fd83f3069e0d6c932898d12d919568668e9309b700344eb44c38802130c4e484da8b931cc458f89b70a421aaa26dcbaf03fe1bdc250882d0936187c8268ed3061a003468e884f0a79130e252851487371884875416b83fe05fc0b58c1d13920e6a122c24512a23c8a23ec58f23350f4e1e9897f08f726dc1be8805131d11d6769917b077a078a1e9c1ff02fe05ac60e80d5073707fc61a861f21ba44348a791711ec207c61b4858f053e207c4be4003800607fc0bf811d03e10c1e1b4892283e307c40c48c5903e206240ff849b0c3e2c045798307003a08347234367a32646dc8cd888303e90b3e00e820c83e319240ff81f102d6311462b8c590c3e1e6c25590d509720da400e813f124e3b0a0f8c1f10c9207fc0b582cf139207fc30f8af31e6a3c9c7b18f010b1e0da4186892b16810b3e4e4849a83e307fc0f8884918b107c606a81f0855f188430f8c9721c107c60ff80fd0936187c579801d041a247206fc2071665000e06f800303fe187c31090e123d605fc08486aa82ff472c42b839905560d9a0b5c2ef03fa07ec1f982ab06b60fd427d826a815b1cac39340638c821fd40558063015a07c423d84db08fa0e6c157858303460bcc0bf83d30cfd037e0ff87f7094a1b5c32482cf0cb21fd4183876f0c3e04748a887e10042027c07e90fd1d76003406880450cb61eac3d487fb0fa21fe43e4816b048e095c03d865501be117c2618475084210942188d81087205dc01e89790b9227a232cc0030b1b187c251c11d21990f2608e90b0859f08cc1674353841a3b3a183c4a51396121c498811f1a0a04fc46386190bfa156c54382cb0e050b3e0018baf18f6008432481ff0fee187c10682cf1d2505ae0fe81f905ae085c5ce86b902d600ea106c00d0ad1000e10680030173047447b4003841a07fc25287f7039e1b5c1a9861f000604748a24003809609cc1b4822d103e46842d582210c9207fc15e8bc30f3a0b5c001830703fa0fcc12382ab07ea02e413584d122a10d4e30f811d21f9073e30f811d22a902e60258273045a207c2d788191152206c8e080210eaa225439986590caa16348ed84c311f223ec40788110946073c05c420d84e6012c0ff80fd041a0d4c47e86210a2a191c5e183690652207c8c991b70b5e187c3cd87951c42163c44a83c88f1b163c1b4889486a70834139878d06a6187c88285ab06a228221a9c78d03fe1fdc13983530b1e306c1b485ab093a22541618be68f1b09cc3c6861f06a23b4a3c6c1ff0fee1924167435383fe1fdc02580210c9220b44eb861f0a3a0b3e243813f0bfa12dc2ad878d06a61864154420d84e6012c01081ff01da1294177802b03fa))) (q (ReplayFast.packedGroup 6 0x4134351800f0a1607243288361107900be027840100ea188430f84c91fca3f847bf8fe3003a1d544eb86a3080201d407b8d6905ea17dc2f28eeb0eda0bac139802f0d12040c03981f9054a0ac44a342d581ee17920e6c1cd02e2007403a802d03b6187c05c8ebb1f9e454481a8163002607244c186d70c9a0d842c382d483b703dc62941cd82e2013c03a86210c3e07347f3801d086d0736264801d009e45ec8bc8ed3209a058c0078373130645d4457858b08da0944490892903b60732264c01d0e8d10de26d8e5e82e305c4016861f228a013c016803b8c3e01d481e8fd9001e00ea100c1630f3505c601681ff06561e6a01dc01d0c3e18842058161147e23a43d488210fce1f241ce824704520804103804100761b2c0b88567099217542a58436839323a43d48a430fce1f240e44747809e003c1b983c110e214044f3847c8e23142c1e047098b1e260a378c1fd0fda07ea36bc243075a192a2cec2e70b390b5635180f705aa06740cc832500b2077a326c5b702f21092325c64b0c9a1092366c0490ca117de17689e287ab014c1c18ca70c2e17dc6b2823d07aa01ca247c48f08011b268128a3f1f7d1a26192878f0be91a0e1bd82d48cab1c4446046478a1a1af230ac6151d66005c7314615802a004c7e345fd974e3a3400b8e548bbf2cec4278a428b57231c0fc456f801e003472e440f801e0034733436f80ea00b400e87b3106e0dbc20788a100ea00b400e87b3106e0dbc3db8887081e163c7e591410c662342295d1ed1ed9149e8f6915689ff091c31844c1859242fa25dc58f180d09863d988210f6e23941b4858f04c222aa207d121224a3efc1b48bf286df44bc895836f1f8109fe1a48697062612e42938291081e109421986c909761cc4366819f13261bc413f42918916149c212427f8d060a4413f44bd801e003472a44aba09a03547b3444988d20f46284880108f90eee8f68ef087373fbc7e9846908f90dd61b4804f16750b2e491804704a211cc36b4075805a01d214fc04f008e3aaa03ac0eb0f5a01d214bc04d0092393211ec25703f20a9411e422580be09641ba856e841317f42ed85de80eb047403a41e985f6215c8e5869703d213fc1658a94840b196c3d58369170101d603a846f052e187c8828003044a01d414b861f224e0a7c8e5820904d2079c12381ff186a45148b1846706d2074c1028af4853f31ec14bc0752396082413481e7048e0bec11280030c3e18841cd829f21fa444c878910d142e0d8414b429f8c3e18841cd8225239609a412383d1053e1d1c30f9175077612ac7b3429f844a215c8e582fb000607fc14f876a87a30bec42b81ff01721a5c27f84fb13b6481a1cdd1cb04d20bec42b822503fe438414fc69707e613fc1ae8a94852f03ac40481f10c2a14ac4b2420980ea215c8e5820903fe1e6c34b8b1f0555082614b80752396091c17d80030736013c30f82090b1e0f4404c829f0e8e3a821e8c61f0ed643c4757869706d2270458f91308413187c11280031da644dc00a820887370a5c03a91cb048e0bec11280030c3e430c74990e3013201242c7829f98fe11a44a94209943e0a7c04c804f08d213042bb820910322a7214fc225000627247a542979a5201d48e58247044a000c30f911f1d7643f48aa801506d22724122801d148509be22f8753052d08162c381f1835a014c1e8870883cf0bdc13281fc80eb0b8c03a40ed8b1e013c1b482bd130220dc4199193103a237c23e82050c8e1cd425e826f1359037e30f8ece80eb01d425280df03ce0a7c0f88777009e0bbc0fe8247094a03b4234857710321d9431089c91eb90a7e14f8075094a243a14fc1e703e2013c06f807505de07f412380ed08d20a7c25282250a290a7e4a9847c83e301d425280b883cf01d42528c2103ce037c03a84a5118a0bbc0fe824701da11a402481f10b1e254c63f41f1894a08941cd41e780ea129469240df80ea129432a4075844a01d406f81e72232442488090b91d4a163c027801518fe1a2443841e7844a037c03a81e703e23a7c00e90fb08d2005466d41f1844a000c2838c3303e23aa428b801d078107c602788f483cf42f4858895921663a2c0c7c58f031d037e03a822503e2037c0f3916d22923b1c00a820a83cf089414f804f08923b642c781e68893089400a84691392013c3a78f6f0b562e541868b9d102a11223a7c04f08fa128443845ab9ede414401086211b3a0ef48c0429f844a456475e8015178627247a940df80ea07c411280df053e16ac76587478022082a2d5c07503e2037c14f84f9809e13e2105c04f06d2082c1b4804f1912081c58b44f988d20054677429f844a453475c836903a6314c00a8be5206618845e18d192295037e112800303fe141c2d5804f11ea037c14f89c91cea13e437b8e4f061a1d3a14fc50701be188476d8c97009e141c06f8e4f00421ce206fc3690b1e07d414f8887103e209406f86468e7313e461f45ab813208942d58ec118a60da4008862117ca2f0c75f8e6f192e390a2d5c01d008e005426741f1844a16ac00e81f08b5716ac74890cb002a11a40248cee8e6701242348a368b57089404c85ab0d723a6c393cc530e1b004424146b98a0e175e02488f08b570264747801518a6128451741f1a1d243648688e9708d201242c78015233d01d60758225000601d487c90ed21de) (q (ReplayFast.packedGroup 6 0x89400e80170c3e0e9c003865b22e21fc427582df0c8d0dbe03a912706e200748b0915f0a1a1d843a8436da2160b34883403b805a013c30f807506020db47e1801d1fce3f6401d801104c10db630f804f0602003c10591371ece45e40e69162860300bc03a8fb522264414384910e804301c4010802d0a46187c03a8fcf005e100487e914522a21f848aa82df0a160da41e74021804601c403a802d00420c041aad1ed06110c06027802f00ea07fc03c801d001e1ecc41081cf13ba1d920e7d1ed160100860ff802f091e187c03a80211f6a00ee7758fd91fc63f9c3c68fe08043187c0e7804f0602008401d800f0992001c8bc87e313b60b7c2858ca1209900ee01d916286033d5c2648f66839f00bc0c9c387220900ee007820a804701c401780750076008c016918700a209cc8908fbf223a130c16f850b192e0fc48124051a1da026487d40238076187c310807100ea008c016827300a2195c893819323da3f220c9c273230e188439891ed0a7624943634051804609cc03a80511f823f2c39881cf0a760c3443a4051809e003c1b74023809e014430f802f00ea008c4348a5704d20d5417e83ad01361bfc22f801d12e643c2011c02d0c4200bc03a91870dfe127c4858faf21ea43bc01190f8807701c40ff848f0c3e00bc03a803b21fa00b405c914f228a45447e791ed0a160b7c2ff9154807701c418080750736013c30f862100ca00ec06a81931efe0db4398830d15da3f9a0c9c0d5013e0ea416f81928753187c45e84c923da45e20c9c04f0816187c07683a9003a003c45085df173a161c1b081930ee90ea61d484aa8077187c3109161192e00ea1d4c00f17390e6e016861f005e01d40be84de870f1324889427383a6461a0f5d1ed1e0d073e4ed8f7880f30ff40f583f280e301c430f90cd00e20e1c310861f00f20b34870407980ea01c4016861f1d2601247d290d521c61c2486f4071870e01c430f862100f20b348a9407980ea187c03c8ebb1f9e011c00781cf003a081203cc02f21f901c61c38071059a076431080750852187c016804f03fe3b4445e879b1fca0b7c4c1801d173a2cec29e904b06c2081c06a807916010766017817c80e300b4027807500e207641ef83ab04160e6c1398fef11ea3f2a139c20b009e1d5c027914106de0b7c4c1801d1e962cec1398418873701d47338eb71db2142c00e873883b301c430f802d009e01d40ec839b1fce3f6400e84da8737187c0278013083a458c8bc8983003a0b7c2ef8b9d0a7a0d8425384aa83b3397c76984c91d8501c630f802f005a013c03a872d09f20e6c0ec8fbd1f723ebc0388fb283b301d4017802d0e5a013c1cd83a92212076487744f9805e00b403a84dfa2263ed42649104894f081c03c441d8026082a1c3c02f00ea07fc1c343dd808e2484103853c8783013c30f801d094221c4457804f0026001c3e7846d04a2248449485a10b9a466a1d5c3ab041613e489743ab84163b2a1d4c075005e0e6c1d4911921f20f7447843a9805e112420e90f487373a7c7548ea509063a721c3c35f03d60eac2d5419780e61a4c0cb43838d4e2c7a1afc1fd03f60fcc1fa8a30863700440078fbe85731e0c1c3402fa3ca00ba151c7850be9095e17889fd0e1e1a742be83a90ee6181427e422583fe2c042308905061100be017835f00ea0a8c18c8225033a1904019c2b9139a095c1ed8b2d00e600cc18d84a6833b17ec2f081a703390d7e017838309bd01c62c7807085730e0c35742a3823e18641ea4123824605d41af8424833b0e0c07b805f033903fe21092330849037e3958b46805f0ae406f8d29073600bc15183c0805f0e6c06f8075078200bc7d48fad0b1e16647d3862102c63eaa017c54b07360f0404c80df00ea00b401781ef0baa43a48c38f2d009a03fa2eac0170acf026400580431589152e017802d01be01d42fe83c103de0e6c2a58e9b009211a443c8c2d0042405479680592311152e2c781f5081222044358c7f1d2a18840b18e988783037c0b8439b81be00bc327433b80ea3132151c0990055037e29780de839b005c1518a2e81ff005c04c91870906187c28a8f670d4600846188b1f22e9037e44b80de8047142c1e0802317661c8a06fc0df01fe187c8a840ff8c3e073403a80df067603fc1cd8047145e02e43db832b004640d21cdc61f01be3aea19dc0df005e239a06fc1cd005e01d4027833b01be152c30a8e631fde0e6c438807512760a8c29d87311ddd152e28388f11cce163c2cc86211cc2058c73240df809e152c2b3844901bd159e027854b0a1223c476c454b802e142430f848311e23b4a19dc1cd005e01d43cc833b0c3e44ca19dc2b70676187c89b841d8c3e142c1e0802100462ecc00580591e850cee03a861f0839073644b81cd005a2e3a0e6c02d18b600bc0e641d9803a1ff20e6c075005a0734626802d03fe187c3cd8ec306560cec81e41cd805a1cfa062c1d9018900be0178d29039a00bc03a85b9175e35a41a3c347003a10de00789d6839b00bc0b8c02d18f500be2978171005e0cac05c4171805e05c41958075039a0c263108308854b122c0d441cd8656132428a402f82e200bc03a8d2d03fe187c05c9151206a07340258d6915e5073628582b70ca20b5c40b85e4805f05c40e6802f00ea0a9430f8fe6854b05c40e6802f003a013c30f851522f2) (ReplayFast.packedGroup 6 0x79c0f843c1843a22640fb43538a160b7c1fc423f957a0d4c11f43b7801e0f9208bc341087610e40c2821d12fe0d1c044878b051a088c08b43ab83f607f413386e486af07ec0fe8215043a0a3407142858a12300a11fc285047d0cce0b68174839b0ea458f82670665055e0ab815d149a0d5c0e643a9919e34dc039831d075100c600c80d100610d3e18e834e875334dc37282128743416c04c90568737012c6a59058870f19bc3c0438587e601e417e821f0c010dfe3b4826705ee06bc1db423b81e208ea1bbc00f0e010c2e22984d306150dce1d0811286df3a642e08f2a86cf0b842ca851086bb09fc7fa4355802e2fca077c0ef06a70ddc1bf434f865a038a1a3c6e501c6171a19dc2df002e14f2186cd37030a11ec10e848b0ece038c33541538e62183c1478565053a054c8c343018022305a167c29105c218d41a089b70876233c0448c3b045e0a340718cc300e506360c6838503f10ae602783290b1e0d9a157ccf503f909fe13f90051ffa47b42c8427f855e09fc7f942af823a3fe40168ffb009e163c1f3832884ff3ff40168ffb023a3fe411a861d200227dc8014235855e0b3c11a827f1cd108d67fe8d391a7a0ae477a9187046a013c0c48ff2846b163c11a8fff07ce238c0c48b411fe60da437e42b980320ae2167c27f1cd211547fe89b70c3a003c80187ff1ee50ae6026858f154a472420f861d0a0614142d142af88aa3fdc241804f009a3fcc0c48ef484ff163c13f84431fed09fe02480650a6e08d47ff846d00ce083429d87310ded08d67fe861d2006163c0b18ff513ae1bdc1e9818912fe3fcc7b983690a162e1a112c00f0e21082e025804d20b106ae7cd90ab1d12401428586cc8327006478d40ed80323c7205cc04f00963d3203acb9f035500ee31e82b8805f43cc04c910680270474017803b002601d45a28308805f00ec03a8d2d01da02e4017803b171a01d430f8355003a3f0c7d28fe7002205f6027820481db02e45c680b9005e00ec03a835500ea16e40be840b00ca004c03a81ff0c3e0c247f380ed004105f6016833a817300ec03a8c79005a01d405c861f06aa3f641678fe6817301d4659402f805e01d463b803b817200ec2208012817302e430f8075005e00ec18d81930b1a148c87e911f04e6089205cc013109605f430f803b0026163405c827f001e08920c9c17d0076007430f800f0b1a3aec2919155008e08120bec02f186600ee01d838b032605f430f86210026003c1058b4521c1064e0098ab5168a14520bec013005e2d1447e403b8326187c0be803b171a08d20c9c17d171a05f401d89db0c3e18840c990e1055e403a0c9c61f0c42004c007820b03263394157c00f002607fc18686cb173a14ec16b81fb07e600841ae834f12e903b616b80ec846b013402780131e4e09cc86184871222081e25c82348327212c826417d802607fc0be80490c3e0d2c4fb891682fb00b40ff86210c3e05f4180820682fb187c1b98871001e00740c9802d00260b0c4fb849d02fa22ac1578545109645d2157c84b1da5064e01d802d03260abc180c01303fe188430f834b08c21e6c662801d041a45ea157c03b002627dc0c9c61f122e064a103c34b08c20f048704193801e00740ff819305ae0d7a0c9c61f173a411c73983dd201d05f630f81ff21aa30d41e08ec28077081c01d802f11f900ee009802f02fa013c0268b8d007505f65c6802d005e007462b861f02fa443485a83a7032643c201dcf1f007612e48578487046b04542764207805e23f4103823513ee004a11ac02f186d081e017861f1d420f0488640218d2e07f401083f28407013c22e40218e3633d2009c11d00422e3400941d980aa0762009c20700ea004c017802103fe080c63c4207840e004c03a861f06aa3f3c7f382cf1cbd081e03a8013005a3132101c25d0f8a0e1c0fc4013823a004a0e6c35b03ed004e0108b8d039a187c8a881cd0042080c017861f003a142c0ff90fd1d7606242d28af3008a004a101c02d039a316a0eccd050c2e2f8a0e7c58f088507360e6861f005a073c8af802103b2023445e41d980420e2c30f917922e200741a941cf80420e2c0ec82df0406142c1038621004201d40ff808d08520d2c00e818900922cec29e8aa5039e0d84253420783b2080c16f850b0c3e008410384bb130a221c76680490941081e16f861f0c423b4c0078189009200742d2849b0a7a4134103847483b300b40ec861f00420c040c484f68407187c016802f220a0b7c310861f0e9600bc30f91050042190430f802f00ea186c35581890ade1a8400e8f571d862e74003853d01a240f419f820311da28ea009c50b00260b7c32d8b3b0c422a943f391b50ff62dec46886bd0ad6172c39785b50a9907365c6802080e3186408f4021823a008201dc49f230d0086010861f219a187c03a80211f4a0084310861f12320084016802f0c3e42d401d90d5068e438a01dc61f0e620abc86a90df0a762494807402394ae09a411a402180e201d4310861f0046008401d8fcf06de149c03a831b039a0b7c4ed8f4f0e8a40d21b7c075005e0c6c1b78fb11dce2f0c7eb436f80ea0c6c0e682259e9e2f0c8aa41cd805a00bc88090ed1e62073487d403b8042008c038802d0076089403a8354844b0764017804f0c3e188403a81ff06de14c4112886914ae0e1e03c88c6844b))))) (q (q (q (ReplayFast.packedGroup 6 0x35c11981c31eae1b8c1a38d05026613447938add06463d3c4b681d8868f02c47b087031c8e15a408e8f4e846707f412380b123ca0abc06b8863038628cc1198323064e040c2dd834716ae141c1ab8e39031e0d8e08e8efc86af0d5c2cd8e4d1ed622b44fc43578a0e00d42a384e710fa04748c785b313a6258a1a3c11d033508ce05891e5055e0adc1538233028e02647ac42338b2608ca19cc75b14da181a157c86314661a7417882af060f0ee42d3842c838747945af40d3838604ec069427784ba18ec1e0827684fb0b4c79f42499ade07cc33641cd8e0607320eec1dd033108fe09a8610820b151c08241dba41a038c1a381f883b30894775419b805a066c7a041cd805a259c7ab416799be10aa058c11d005a02c431a81671eae3d345ab8f5f239a3ccc0e68f41062a004477f801b0a4a39142a48cbf040a3c920e6c02d0c6a473479980b11ebe008c0e683d31c8a3bfc24583e70e0e3c920b3c11d0162059c7b38f4f047e0a0c7b28f27098e013c0ec80d70e1a076c7a1423f823a3d3c0588f670c6a47341a48f3501ae076c7a181d30e4d076e08e8f4f01623d9c01181cd1c8e13dc37184da82cf233c31a861b005a02c430e816700460b3c0c2821d039a076c0f5c6ab07a6122c0d4826701c60c7c09a8add0f1e0a341f041db823a02c431a91cd03b63dc47aa8e4d001a202c78341cd88f6122c0e641678c3a0474058816703b208cc04c872303d508ce7a4827d1e5d07ae0f5827d1e7a3cc43548e3e83d73dc40f58f5483b318d41a488851629059e08e80b10c6a059c0ec83491ee23d547a481eb8d5239320ecc5bb056e18d430d811d005a02c406b86ab062a066c2838c150b36209446081d906ae0cbc1d541d98c6a186c15b802d0d5630f418a811d05ae0aec15e8a2105fe0d843a98213042a07cc1468b2d07f619ac37286910a260eb40cc419b8b763d2c79f8efb0b1e0ce445c4167823a00b405886350a9221a416b8167042a0bfc15d8837104a066c0ec80d70a0e09247a582d30ac507661a482fb1e92320c778419b90d20b5c0588167042a0bfc15d8837236e0adc08e88b50a7613a40cd825f1ee2163c7aa419b90d2226446786350c3600b405886ab065e1b9c391416794ae09a443486350c360a34372859510f60fec244896a816328a48f2811d059a2c545ab8167033618747a48f5503a602c42eb81d78e4639320cdd1e5059a2c545148b5702ce04747a18f4f03a602c42eb87231c8d059e5148635059a2d5c8f28b15156a035c08e83410046045c0c2830d0862085c10e823f048a066c0b388310fca393477881eb1e56142c2f78d4683371f240b38ef10b5a07aa0b3c61d1dd609c478040b18a0e2ad406b405584663c3c02a811d02ce3c4202ac0b11e3a2ad402a40b184663c3c08e80b11e2101561198f0f1e2e047478884671e2a004445f8055231e2c047858d4b000e0d6437b405584663c3c0cd805503ad066e71d82331e1e0474788819b03b22c02119c11d1e2200b4789823306c63c741f28f17077a38ec679846d07aa2c0422c89f710e23c2c3dc8306877b08cc1de802d1e260d8c78e811d1e220ae45c68f0a87cb08cc5a28b0087ab08cc1dec52f1e190d8e42582338466035c76f8b01005a3c4c285811d1e220d8c351832b1dea03dc2f282d70ca233cc1ea8d4a84670ef478683f104660f921f8c17f01ad0f9608e8f10877b129458042338d5a0adc0b38f0f005a3c4c1b1850b16023b7c0168f1323da3c7415c82331e150d8e35681671e1e3c3458083631c760034679802d1e2647b478e89d70d8a0ef437b4363960200b478991ed171a3c7415c8f0a82cf2c0406b816703b347b478e41d7805a1204789419b805a1aa478940b182ce035c0168f130132163c0588e3b19e600542348c7f10ce21b43e791b5108a3b7c17d91cb048e01fc0d089b109d102c60b380d7005a3c4c04c802b1e1a00440588edf05f6472c3ae8869048e3c2c78b8369142d02c60168f130b1e14244228409110e3c5c41280b110d2066c7854167805a3c4c2c785070b3201a40c78f1708be38ec05882691a96268476f8017090505962c381f081d30bdc1d440d9864e1c3a06bcf6301ae0fc40098f1901b2013c794825b00e22af41ea87c303b1036606b80131e3200b47ad83f101b23dbc30e8f6d0ac62e3413e8821106e3ca43898f3881b3004c78c818501ae0f9401180131e32135c06c8a27026503660098f19043a035c0f980d91dde003c1fc82fd00a62cba06cc0131e32086c3e140d79c9600341f8804907f23ce406b8f0500263c641f2802d07e206141a080d91506157c59f40d987ca004c78c8f5b04663ca415c8f6f01b23da403e852a81b303a41a0843b030a087421c834712fe075c19680890aba057206bc0131e320f9400683f1009200b47ad8cff19f6006c3d487c9030a0d044508217086216242c585ad00822334777816702ca036406b823311463ca42ef836506c60fa21fcc3e5005a3d6c1f883f91e0a006c3d4865b0f921f9c20e81fb042e0d044eb84311ede16b40b58eee883b004c78c83e505de3bbc1ce841983e606121fcc0131e3228cc19380f3054e0bb416343f1823a3d4a082c31102090f9e023800d003608121f2caf707bb0f745938f6c87bb3d1c0168f5b01320c5478287231c963d8c4c485251ea50f3e07b868283e3) (q (ReplayFast.packedGroup 6 0x7a47c5802b199223c20f4c04900263e342338f91087e23c4664884b13ee3e6c0ce858f06d2094457a41d9a3da428206ac2ef01aa49920ebc63d0d010676613804508d20674032869703ae3e2458f91cb0556215a0ebc04500ca0b443ab41cb8a12175a0d6c361141506760318c27023a0114034858f0de505161738570821f1b0c13f8d691fe9018e05e907f02ca0044016909500c64184027909d086a043c7cb80830c3a0674854410fa13a272402a80190c3a42a405e907f021e0594008907100c6418402782050bbe42ac1b082cd0569043e634802d212a059408790ab00c6418405e907f01321a8c58f90a308ce0f447cb84b505de0d8416587231d09043e3538b1f213a00ec633409183420244432810e817b00b40a290ab212a02f4851806320c20474022804f057241c46b48055003208344eb8e85001e06b47cb4145817a428c031906123da42a408e807d008903560b691f4817b02f400c801b00aa035480040bd817a42a42478e85001a018c830811d008a013c58f802d212a275c3db865b2156221c353907103ae11ec80081cb0a8e29241888f9704ea05120ebc48f1d0a00340319061023a0114027802d212a275c855863509160b9c3b384250cca19ac280824703ad02f62478e85001a018c830811d008a013c0169095059a067405e41d780c6418408e8045009e00b484a89d71192290c855853b06c20e1c21741cb80c6418408e8045009e00b484a801b13ae42ac353869f20e209c4854419d8032006c02a8c972001059608e8044821300b45088288817b275c855406380c6190408e80450312015408480bd113642aa05ec18900aa04740228389017a072c123825d1d0a2b5423690a2821300345c68e8481eb11a407a89f30a81030e2c7880280c700b484a404586aa00ce843810920d2011483b861d211a030c8f6908b211e00cc82c83211f1e2724075805506ae0064102800d1cfa276c243813f03e23fe40318208806700cc8f54109808a41dc84380c321160afc7c7850b0c3a07648464045813201142838109211501168438aa110ba46d4273853b0e6201542a7839b171a0112084c02b210e026430e908d10960d245a281e9159208ec7c740c3805a421408480c31cfa00340bf80451f1e059414883250a5e41a4189908d04e211420b2c1650a5e41a20b2c109210e42240b2801b08a105960618e7d0c3a212c846908f13ee24e482c4109818639f4006802b20d20ba4129827281872d844db820705ea0f4a05dc00d040901c600c8054806700b484280710c32059483481090d46329c18c89cd033a00cc05d80c3018d05960b284510f590596031908b0d2e2d82031c06300be05949208f8e82cb018c28582df06b61942031c37320b2018c0eb88b71f1d018e82c8373026205942808063210e39f41a383e7211d05960b28347210d0596075905906c60adc847832907ce46dc73e816509d10dce83b837b1f1e272402a837306b60e6a1b9d07706f63e3c4e483732116004400d84ce86f70adc11d850920b20d6c1388651211a0b7c34b908a86e7015400880990d2e0b8c84680450f25075e1b18f8f008a012c4ed80551ff2461c6459087068e075c84743478d3e1df20ebc02d210a0d1c0eb908a86c70d6c82c804b139201521adc07100890d5601690848107142404142bf894a2d8211dd069005a4214110801704760b7c845827308160d54844809906ae142407e8ab5182a423c3dc88250f6e0da415f801b04560bfc7fc824703aa055a11dc02d210a02641ab90690a12005c32880291ff220dc15d8c1505fe1fac3db81110032057c11d805486ab41dc324809906ae0d548c38d0d0c661a321aac5090022088402a82730032104484580070a722a9444388c311a20b7c1aa8a210fc6172c1b9435784420b44025918700a90c8684386ad01fa41a41c2861d02da42341a38ff908a20c842fc434785be142c3288ca1008a1fa424788c10db242220ecc2b71a660762192c52f20d20e2c13942e9a10e18744fb908c84e701541cd827320b10abe32d87e70a7a0f14088427380321ecc194884b211d0426084906884671a8c19283ce835b03dc02981ad05de07ec27d81fd06b6040c1bd847112d90766834832b1ff2322c6b485e500aa0b5c1cd865083af421c0ec907704e6004402a80190c3a42348f68349171a423c0eb8ac883b3276c7fc801b02fe3e3c0078487210e1874846884b06922e34103908f159201540ebc39b0409011673e804500aa062416841cda10a119c84940398072212c01c825f187a07341b382e115ba1e3c146832f02aa0f820e6c0b123d600e412f8245033607340ec850103ad076636986d10dea084c61781fc83af08cc6ac81d6807302c446787bf0072186c31e82af050607ec10e82e9041e1f5425481d90cea02fc1c941d981e602c40ec849f03350ba610a86770be90abe09981fb07d60fb41f7832f10e617d41748c6a83b3035c005804302561c5c0ec8f2f1e823bec45b8ee483b3010c06b8acd03b10a0e36e803f23ee1f5a0ecc233099e076400d8f0284673d5c6ac8efe83b3133c612801b06c5075e7818c251df903ce07982ed030a1b940e1c323166903ce0e180f3064e0a9a0e1c0b123ca0abc06b886303860adc48081d90c3a3d747b5801b023a0a0c7aa8f2b044a083416e81d683b3479443180b1055e) (ReplayFast.packedGroup 6 0x47444f8237047e06ec11b82b91235095e07b91ed06ba087c08e80f70682061421c8431042e095c80c901b2046163c61e88931df217044538e6d001e04fc7bb4257843e061410b8341086210e411b825d04ae4034822804f187a224c1948eff03ca17040078e71027e3df212ec21f030a085c1a08431023a0f4c4498efd0b820bd47374257830a085c1a08431087208dc10f82570572163c61e88931dee17044538e6b001e04fc7ba4257830a085c1a08431043e0f4c4498f0905ea170473a423fa01e40f415c904c847703ac37386d70c9a303a01fc3991572160c01f423781ee004c2ec835c81a70d0421c843b05ce034a10fc05b0012090410f81eb963e061410e88cf01ee00b416781ea843f004c08e80f7008a3fd47f990050572087a118c28f0c1e054c200829c843f03e47fd41f3805a406a0cbc217001e006c65587a9225a1f242d684310681057e82d90d510c6317a083cc9700a902f621a862e80a3047435c8044806300c41c18013059a041c6324035a0d602648334031823a0e0c01a80bd170618dc91280eb01f2016c3248ab5006201440af8bb305923ebc87790f721ea006c2a383b682bf02645c5861d06d900d60af803508b5057e55a8383032e099c166815f017a016c3248031043e01cc62981f2843f08740c241a787be1eda0cbc1a707060b3405e8b8303fe016c31b8649020e00d45ff824503e60f040cb41f397fe00b428b8d3711de07cc87b836d222e3a9c47a910283e700b430e9105221e40743a490f0834f18dc3b480350cd5057e131821b03f102f61c182e300a609a452b88690c62086c05080bd05fa0fac0d98b2f0b52183c19b869f096502f631b80bc82b309a41df4107859a041a01bc02d006e24542174107823a041c018805b156a01140318227005a1e6c35c834a820f1c8c6258031008a2ce4171802d00b6074c07883a120f23e347fb804f04e20b348404031805a016c1c18ab504ee0b340188035001203ac078818506720874083886905fa2ffc597410783a600b424981590a3a069a01ac72300b618dc0b384cd006a099c3b483790cce19bc08e85130f0100d602d82cd0e4604740b384cd092610f41d48606806300b41668277156a016c22d803501d60b8c92081db008601640c280b1042e041c12381f30256057c0378031043e187400c802d046245145ef8ec2846300641c787ab0f6e133c3e88c151d9e10341cf421f805a04ac0af8019043e43848b0830122ed087e21a838e806301bc10f861d00623ad210fc0311d5d041e05882cd03fa0b5c146821505fe006429e806f802208c201ad219156a016c1c18637020e0f7c01a83c10cd61da41b5873d0e7606640f48196806b03fc0169219156a0e0c08382cd04ee016c03780350592069e09391351f86449c138902881ff03c407f4127981618747e4913f116e40ba01ac02d04ce0b3413b8ab500b6074c07f83390c1a1e8c093849d05fe00d40d382bb106e20948c9821f0c3a1dfc86d8ec908d22b9210fc02d122e111c2348ec3145e3b3a01ac02d1226077410f8e5f1fca3dfc7ec84690069087e016821f005a39442ac85d71ef9087e6ac852500e907767f18e630a4a3e0a0d3c02d05be069c76390410a4a457a0d3c509034e41248bb891714b1069e2eb85f280df116c1668ab50b2e01bc16f863880df0b3422d859708b60b3402d87ef005a099c90c8ab50706041c02d853508b60b340e9828501fe0ce431386050c1a069c1568127069a2a4c5e0806f1291049e3d18213042a1b943398a2681ff099c1a78213043a08fa073c21304320852063c69f065e0a8a05ec6990ec631741b340819096018a02dc8e1010201e44bf811f06a2022405e837900b602f403c80eb05e605b44cc8126817b01e44bf811f06a202240a280bd0c62031c32f85f0818f1e1c3c040bd80f2047c1a8837f010225fc044805b80e6016c2f8408180f225fc08f835101120514171811707da0fbc1c0878b03ba0fcc10f87810bd602040fc40798706045c42587cd070a18c403c8425131e122c33085f1011101e642587cd0b6e01e40bd842c80f3212c2808117059a0e0c23f838507da01e41c5848f0f9a039c45d82930c6203fc123816d0996004c3ac80bd078e2c7c16886370af6106c0a28665018e0d843a18685017e056c37b8a431f12416c7f9905504e2418a063c7810cde031c02a842f0a76006411b8f99212e1b0446842378c3a2324848420992e21ac44b74117870618dc166884b163e08dc1a08117030a0c3421d89b7119e48cc10e8145014216fc1048780846f10942458485030a087410d80a1131e051404485f10f0e19743c0420988ca1e24338854283e30064006861283d30fac1eb8134818b016414580c481ff1d9c33180fe828f038c37281f8823f10e46ae410f828e119c2058649021e0ffc0f4410f821e00543918e52821f00b47c88f991ee6151c01a8063021e3e2c11b801b03e2186434c8f9b12763224729811f1f1107c60168f910c3619044258f89098e3e6a087c84105e21a744f1825681eb04c40f48f99005a3e440a3846718a625cc00c8055230e394c07a85870b1e3e6c087807d07123e220f4c013005a3e44233840b03d2015402681f11ee6006c3d5897b10d6332422c884b1f3507c6161851f147507a60098f910132102c8c38e5300263e340248f910132))) (q (ReplayFast.packedGroup 6 0xfc89a834101d610c41ca8fe4807f028400d804f00b6026401f80eb1f86003c4eb91ed226d00fe02d802f0156013c03f80c9030a086c10e8217014200241a082b9007e1bb424384311b020e54525869f018e087c4398103091a06f404d40c98156061410b805b01320284757834101d610c41ca8e5e80ff088421f80ab00b600bc04c80a107ce01fc1668121226d01fe02780a1003600343d5886b0fa21ecc410805b005e177c1b080ab1142161c0c28217013203ac03f91311fc208dc1a0407f809e0284098846d04a204642a288b100fe09b424e80cf0342085412680c9047d02ae04b801300b600bc04c907b213e02ac02280ef20ba0ae40ec40ef802602ac02280a100b6025c84f801b00120904046909b214208347408d0504b6272c463823d056226645b440ab8026016c04c907b012e427c01780a10f42029422b90a11d0213d41f380ab20b9025e04b80a1005e0c44009805b013203bc83d90a1014e011407580311f26426c52c807d0092417411c8e8081df02840778185042e00bc188805b0a8e026408e911f068210c425f8bda81df025c07c8105030a08740048a4b01de2f32082c09701f2292c03e803117ad03e6050801b030a085c017831100b6151c04c84bf14b20584218804f009204141a08eaf05ae34148614097812e00bc02d80a10622151c00980eb1f26047402287c11165025e017805b01420c442a3809710ea2ccc418924d023a03ac2098fce812f025c08e85d92199025e017805b01420c442a388b310fe49342ec8413179900d6017805b01420b7c28586550db100ce02d802f06d2013c374402f802600d4019802f014203dc83690b5030a0d0410b8431012e0e54027804721fa02947504097805e190a01ac02f00b602642b640338bb200bc07b801320d900be01a802f0c3e016c07c811d031200cc02a804d012d03e62ec802e806b00bc30f805b09c203dc0048129006900be02d809901ee03e423b80a101ee016c27080f90132187c01a801b030a086c857804f005e05545ff811a82ab016c04c80f713ae00c487c411b81ee002437f851704d221a408d824e805f016c04c80f701f242bc270861f006a061410d821d014200bc5ff894112963a74373828d042a0cbc33e40f982aa10fc07b80f90c3e415409086f882ab03dc1e480f98c3e03e40b280f90c3a03dc08e8121220503e607c804f014206141a08217086218740aa839505b9055621f812180b613848f6815481f3013c04bc0a10c3e03dc00d805b0c3a41cc61e89b723da41d44eb851b001e04fc7c5405b81f203ac02d80f7012e004c8354097832e016c0c080f7014204c40e9801320f242442a986ed02de006c0b0800f012e424c2198121011a42640dd80631b020e143aa83f50ede29943118a688377065c4fb81218302016c0e98013032e41e42a984310142416c12a8395042e07ec16b81bb0241095682d804f02c906ee02d81810026028400d800f040a212c84c41218302016c0e9801320b603dc05090790036003c04b838501e20294022804f06ea14f40dd9098812f016c090809720b5065e02d879a8303016c0098f90812f03dc02d801320d600c484c8205009e011c02281811cfd016e04b805b23da095204bc11d0142065c00d80f7001243bc882825721f6127c0088435009e14944b981851d3e117c10b82691266025a12ac19703a644bc0cb811d03a64474050801b00b61764860836907ce013c7568a41040a086c1b88b3708c5065e2ec8255023a065a12ad1ed00b5087e29084c4832f016c0aac03f030a086c050813105060f4c0f5889302aa14a40d182f7031b1a943724155830a086c10e80d3014204c417a86d7017e06640f4823a817f061410d86f1027213ca01fc185043608741a0843901a60284098803f0d2a176416783d3187a224c12f82f5017e055436b8295031a066202dc0a1026203dc12a910b22c2074c896818500b600fc7ee85d9032e436c10f8047014a3b2212ac2550f2203dc0e9851884bb47dc592425781ee002487790b30482127a12ac05b014204c401f83410862061410b85d904aa034c0a0861d1fb1050605083110036058400785ad07ee1f2c16b87e70fe646840fe8141133a02440e088f284ab03dc0508fb321660e5407b804f008e43ec0528bb480b703dc20381850142016c18882550bb2047410f42558142016c1888c4280b7061410b805b22be095405082df07ed09565e7805b801204a40c2861d0142436c02d916f07ce3b24052821f1885016e30e8c43014e061410b83410862016c26b80a1072a25745fb8b56847f23540cc423788620e5210fc0a121b645848a5804f032d06ee05083110262016c8f689e50bb206ec0c2916121b63d740258196820f006408340fb9eae170476140f187fa0fd4135863081df2af432280ee814303c407b801306ba03ec05081d320521afc05080fb03a60474812802d204e087c2c791ed2061087e08e80a101f6074c81280eb0d3600b481388a717fe3bea07dc0f70142405c04c81f2814303e40098257023a227c12b821f0142413c30e8bd0818b0d0421c80d3030a03ac07b86d71ae600dc0cc80c509ca150a050c257046e095407d8257046e087c08e807d200608fc31e884b119e0614069846b043a028411d423f843e06ee07b863d051e24f207dc25701ee03ec12b840504ae) (q (ReplayFast.packedGroup 6 0x3a24234804900b6018c02a91cb048e2b5204bc009135d012601680350091020e00b808281230164185401d803a064a01dc0310075023600a85d081170c244bb408187da07a203fcab505b101e6009804480a300b40794049a1320144744402b8012016c005805501da010c02f805300c241947448281008a42843db87ab00f221c43e8881d005605fc05490751f36012485340798012018c744802d21321edc3d5861d110e21c43e8881d215a02a41e990a7091625fc0b184251f3641d428088d105be14ec15781aa80170024005405b8012094a024c291005a426423d8b45200a09c4856403f8bae3a2201ac0090e4500ce004918680473e5407a810e803f00243d69056801303ac00f801302ca016c27080a10132007c0098023001210fc1ff801b00661de445388a100aa013c02483a11cf6272c682825b118e037411e40338026016c04c8023003e00fc017d1ed2101008e01a8013003e00bc02d8033008a008c15c807901fa174a01ac0a10026007c017805b00660114011801b0572013c03f8a07001e00d42c388a080ff47b403c403580f2154c218805b0142004c00f8033008a008c00d804f001e23a40e48161072a22843f387f306c2085c0fc81fb01220b5c0cc86510382138c0a140238026007c019804500f2008c01a86f2806701fc03c8023003e03dc22b80a50a1e0d0c0788033070900d605080790026007c011801b00fe417c02d820d1cee121c0408d4b0f76081c01a80628103008c009801f00fe417c03c805b0142006c1068e77090e275c00787ff1f1101fe03c8023003e004c02d80a1059a123c13c82d1008a01fc8328e770036136a03fc013003e016c13c80450046123c1688079059a00bc05082b90036281c744828111d205846a385530fce1f24218892f007a018c06882910626015203cc03f0026008c00f906300b600bc050811d008a0ae402790ad01d63e6400788e902c21f9c49780808067115c27a84ad0b09008e019808d003e004c011806300b600bc0508131023a06245c68045003633cc075837713ae281c16f81aa8067008c01f801f0026002412090a500b6138407b811d031247ac5c68045078e0154355846d19322b52011c03f003e004c02d80a102fe212c4fb801b215a3e64007811d03122e34022829713ad007e08e80eb00f20d04218801f030a085c05085d90116008c01f83951fa9008e01f805b030a086c03c80f7014204c400f80330a860fac10a83cd07ae034c0cc864b00fe008c3df81b5068210ec2188217005e0e545f482b91fe2088c0eb408b80fe01e4045804f009a025a045c07f0bb2007c01f90d300963d5203fc07901ee0284098801f0066150c1f58215079a0f5c06981990c9606d4004810b019900fe30e803e80f32ffc050813100b6138400f8339100a026408e85d900f201fc075808b12be09f2045c01f00b6138401f802f01320284098812680ff07f407b80a10262007c0198543042a0f640c2821d060e13bc36a83cb0cbe19fa03cc5d9023a016c27080a10262007c19c860d030a03943d1849d0c0a03dc0198543042a0f341eb82ff005e026416b8419057601fc41b919300f20e5c42588d3033206fc182845f09222b94058895f0d9101e60508131030a087400f80f70066150c1f580eb05f900ce00f805b09c2061410d821d007e00bc04c80a1026200cc0458079013604742ec828d0dca1b9c17c8245024d026e5ff807980f2224c02d84e1014204c42ec80d300f2061401982b30436087408e828d0dca0be411d4097868210c42ec80d3003e061410b802f1dc20504795408b8066061417b821880f30284098805b09c201e400f83390c1a1e8c27286730c0a061401982b3043a00c404b808b049211340cc4097830a025c019407f80b6007c01f80990d6901e602d84e10066027c17b807903d500ce0c28219030a08740fe80b707d609641328267076200cc069801f014204c40628b29033100ce02d84e103fa0ec41d9826504b2061410e801f060e00fc0178099014204c419c860d100a09743d186d5025e049c164851d09620a7c85f401f80b6004c04c80a10bb201fc00f801b013607f401982650c7e04748f685e30192130445040338066039a04fc2190309025e17c8218806700cc0c2821b063e0be4055401f803e01fc02d809901d604748f68096803f01fc04d81fd048e02ac10a801f17fe00cc34b807f00b613840508131023a00e200fc26d01fa061410d821d0142027c00f804b045220843d983df051a1b9a055c1fd00661a5c03f818504360c7c1d9819f0d9e201437a875a813700cc0c2821b05f20632019c11d23da026c07e807f00b61764017809901422ffc01980c90156163c8a086ef0cf23d2a064c01300b6026449a85e2806701fc5ff809b01fa016c2ec8013013200cc2aa85e3018f229c790403381fa016c04c80a10156013c01991410dde006c5b740ab81fa00bc02d809901424484053c31b0cf23cfa04dc07f00b6176404c811d23da03ac7cf80979f7e3f2c2c7803280ff1764063403f813600fc04b805b005e0264050807f226a454c05380a522f60f9c768407f807e016c04c85c900fe02ac063c11d0241026e03f803f094501fe2ec80aa807f02ac04b803f00fe1764870407f807e10fc055805b0132176409090c2807f013c02d80ab030a085c04b80990142) (ReplayFast.packedGroup 6 0x2ffc467806b1d923afc72688a700320c042c3858f1dae3b6c17080a281ab0b8c037801500063abc30e8eb500d70c5403540cf91de0c5400c8f3a817f01bc02f80bf01aa000c00a806f0c3a00b400892410086017c5ff80cf062a34dc74c90db1e560d9c21a80190a7e439a067c05f00d60b8c74c406b919e0a0c06483eb019e01aa06ac06f002a017c00188eb1d1a0c5414180cf0193233c18f80e680df005402f800300ca01bc06d88eb062a2ffc4678f2100d60cbc075406f80ca005400188cf00de0c5459b806a80df01bc00a9241023a000c0648043012603541d48d3705ee06bc07b81db24ca2014385875b04a211cc4e380e5042a20645d840d5805a000c00a80c90126019428b89c92482010c4778339100a03f422784cf01a903260168a3308de136417780f480d7076c02f80c900d503ae1098217042a09b40f188890b8101ce19e822c80df00b415b8015000603ac0378b1f0062076c1468215065e0ce4355880501f901be07580db023a019400a805f2482000c5ff88cf00861efc064807307d60a34513826b042a066c17f832f03fa0b5c03782510f2d01be032806f1536450c44e90308193017c1fa826b078101ce03982f7035e0322083c01b11b503ae01680db002a000c18a83a91a6e0bdc0d780f703b6499428088050eb614ec4e3821504da1e5c08c8821236e139c1da40db823a0054920800317fe010c00880d501d60ea469b80f703b6140440285d7182a1d6c3db853b0032036c2398f5081d703540089241008603ac2eb8c150f6e006400d8efc81d7035400a80112482010c280850701fa035c00c873301a200648a8843501d6233207ec2e105f62bc40d140f785ee06bc35940d5802200b400a9241008603540038733067e45147a6874101d7085c0c240d5805a0054001801900363bfc18a8b56802b004c00a40bf85c63a4a00ac02d017e017c00a905b023a06741718e76802b059405f804f0022005402d89b500a9005606a804f002a02fc07e82e3021e016c73c803101d6015200ac02d01aa02fc00a8047023a0114234897300360d741ac879b005a1ae4354806301e7212c01540eb803204ba074c6a70d3a00fc0e7806281ab129406a82e3069503560b2802d0a5e018c17780bf02d60b5401f81cf0f3502fe0018013044e000c00980bf20ce047400f802d0d4603f4085804505de12d458f874d06c241f43bc89c0817f000c009811d008a0adc04d801f009e0b8c73d8625017e41f4018803f098e098409f9080817f11b41288ad50167016c02a409b805a004c83c406b80d601ca03fc05f0a5a01fc07b4087803203440f885cf016501ae17b806a8007000c00ed20d030a086c00e80870ab6093459185e90bba03ac43b80ad0e0a032c51a831e810f0d0421c835100ed007600e8003068210e41a884b700ef02240bb81b101e603a4359401d805a000c1a0843906a20b8c02f842f003a1584044817712fe0b9c21280bf0b8a1f7c0a5819880d7090c064401d805a000c906842f0aba21dc2ed8b23023a0d0421c835105c6017c00e806b0d562c7c05f8179033201dc212406b805a045c043405d8b822c5200ec18105de05c406a4003823a000c02282e300be0b4404d840b02fe0d44031801d02de12940b582ef095e0d2c38e803f03f607f41af83f30c32163c123805d04c625fc08f826707da132c0b688bb052611ec3b880890896499411a86f7045e13c41b08187050e290c57a806b041100760168003008a0b8c02f82d10136041c1a58c2718ca0ae401581830c3a003402d803100aa007485280d1000e094423689568307016c01880550e6e426a083c003008a0b8c02f82d10136041c28d91ed007e055e4eb813f8032006c02a8c9706b9041e02f813f1cee00348f6803f020e275a09fc02d057204968f6802a820f006400d8055192e3fca04dc02d00060b8c73f800d00be03f40ab80470f3612948f6906b007e0f9c10281071ff5021e31e82a8810b079c0c284870dca04fc04080850aba0cb404d4085806606141a084dd06a2490490680850832021c079921d0139021e0928087084902160fe808501910606177812682df03f40b7800305c612941778c2714661364064812702e3076c121416f887e193c0b78f9f20ae125c475416f82de05c40ae8f8882e30b8c177874d0a5e060424b84d902e2004430e90e3201e245c4524181833a39da0b8d0eb1d32073c873416f805a3e8c0b8905b092e2eea0aecfa50c3a218c7d54157805a3e8c001905a82ab014c10e821b0dca040c0d9824e829b010c00541438af20cca0a0c6e50a2104e6006800f1cbd04c613d828b00e504be102803e825b004c833412b86363e8485f900b19564332065c139019504a620c86d4824f0c8c0694121863a0cb4039411b80321cca07acaf101e9043e233834505c63e52085cf8d05c639ea082c2e31d01017e02f800a801300240ab40f980120d5a07bc0090259036600480d881eb002409540f38012071a077c009029903b6004861081d7002430540e5801215da06ec009061d034e00482a6819f00240dc40cd801217e2064c009159d031600485b0816f002417240ab80120c0a052c009030502860048b6c813f00240ca409b8012057204cc05500c60064602403f805a00ae0159083213202647cd8509023a011401a803e8133420c08e8045006a)))) (q (q (ReplayFast.packedGroup 6 0x434a065c003018e187408e804d0816002c4678043030a00c410b80fd042a032c58e87a3096e04540fe83ab01fe0cbc809812b0a4a1d7a08ac02d00622c7c08e8bff119e000c08a83a9063e0ce446a88d3037e066208ac02d058a21ec17c84930df61aaa07ec185043a18d458f8807051a00541d580e310f60be45de80e78ce6059a06ec75f10c63a2a063c085009a3e9474985090bae128a042c02d21aa00b4042802d018d0136016804d21aa00b402680dd010b021485940dd805a0134063c01302bd021600b8c5e80ff06141a0807f1506087421c80e501ba35ec37282f903fa05cc0948115164615742f6407f810a01fa05fc185043a086c56e80cb09e604da040cb230102077a035c32705da112a026c01300060474063861d01fa013403c8fa121a60394073404d805a000c02680211f1201ac6139055065647b40078ff3101600aa026c185068202fc00582170862010c0a0804d002e00d41b741418006218c02891e502ba006421b90ea809b02fc0018f9d2176039402640fd8026415c4758863002e42ba063c11d219a004c00180c701fa3e9487181531096003c8f291ed1e4e437c85a835321c1031e00980030b1e050482b855517fe031a0a0c58f01fa02fc7d28f27001e229a087c019021d04fe00f906e825f000c7c6411f803e41aa08dc0031f21028e20888870145045e519813305da0502051c8710145043e007841082170bb406940fd80be417207bc0d1003210b42178431093a07c4429882a807b058436589f3007903d607182cd0549005e001802101ca005c05f8bfe81cb28ec5be8a830abd005e01680170046008402f80e701ca40348608cbf01e706141a08217046d039e08e805f0536402c0c283410016085c218804307290396011800f002e0084064805f009a0b4c7908107114e275c2c3896121910136007805f030a0d0400591ed042e10c40218395202a213477b4017823a00842058315009a00b4011801700be433479390d5084e1f72026c02d0042102c18a80c907d60474011805f0006013428481ef201a432c1b385251d210136016802108160c5408e805f01ca40348658f25009a3562072c02d0046005c21a841710ba46d4010840b062a0a0c08e805f00062114273853b085a097c3ad85350b020f8c36d816116ca18ac52740a5874604da051c1f51106116204dc02d00be3d047908f3f0e3e11147a54023805a008402f8003023a008c0518fa31f4202947cf8bff1dc2013400c803501350296016805f00063e8c0c28341001602fc5418029008603548f689d71f59028e01080a3017e002c021818500060d045418431042e008c08e80d5011e036c2e080a501ca187401a8e5e814b00b405f818506822a0c21d89b70192157c61e91ed07d616740ef80a51ccd039601a8e6481b7000c7758ef30c3a0eea06ac0030036006476e8eeb0abe180a05fc2311125028e0168023004204740018bff01463f347df8ee7009600642678fd31096023c7eb40a3805a000c05180bf006a397205fc02d0006028c0108bff1dd200643998fc08147013c0108bff0046000c01a80a31dca3964453801903ca163c3db800710423f2c43887cf015200c47e240a3809e2ffc001809b003600640588edd1c6e3bb418a86a91de201f4779409b80061ccc4eb8973099e399c23388d88047000c011803507bd008e001802323da026c30e80350271026e01a84288053000c41340238006017c01180350979008e001811d0046003401a8e5a804700b40018023006a15ba011c2b9006a103a010c013003f0adc0018021005200fc011809b003e047402284c707fe420409f817c80e300641024023805a00a401f805f0046005c038905b0a1204742b3804480e305940518029007e0da40118017009e00cc03885de814700b40118029007e047402281a516fe39fc02d811b00a900be016805f20b639dc08e819c8047000c008802f00460592017c165005a000c7c88029007e017c7c484c7009e3e642418b4500c500a60108003023a01141ff802f005200c40114029823a011401480a3005e175c05f804f051200c4741803300aa153c84d40bf80be39dc01980551a9600641d3803120bd00be010802f0042256a051c02d0042000c4258cc8805300b4010800320f200a44258a10805300b400182b7023a017c82d80f9004241e41ff8029212e0b340e6813f12f500a601680031f22047402f905b01f2008483c884b00c60b7c014883711820742010c02100c6028c16f82b70006047402280bf23da00fc06a820309fe0e1206ac02d23da00fc02f806f20b502fe016806b0042018c05182df00be0adc0018c270f360e1415c850b005600c432880f113b60d72051c02d0006017c7c48f91023a011415c802b23da022a010c02d00be000c0108f891f2204744258045057200fa010c02d004203ca037c11d008a01ac007815680430adc03780a3168a0474022872900420b5c007813f06e9028e016811d008a0ae43cd406f801e212c01f8165005a017c035905b13ae04fc613406b887e017c16880331a9500561468498800700b40378015000602fc17180d5002201ac76180a317fe0ea472380f70032104442c40a3805a01bc171801500d63b0c06a80112482010c739801b0f6e133c60a8ecf0a0203f2035c02d0c3a005406a801105c602fc001806f023a) (q (ReplayFast.packedGroup 6 0x2c540118c830a121ee44b480170bae04647a84027805200ac02b8213000601c410b8059042a09b4019808d0122024c01385090045009e00b802d00223d5c7748f591dfe009c6558e45012e02e2049c02d01263d5c7748b651dfd024e04880931ec23bac01380351c8d024e30e8aa110ba008c8da8b6509ce3c1c29d825e812300b47718f331e6a34bc77c408d802e00b4014802b00ae084c0018071042e0164008804b011a23bc20887a910c21f2404880eb012614248828bd303e5024e7db8e571f6a025c45f8fb08123005c015802900221044430888700ae01c45a88092811b084c001821701d6023400b804b012200640d34091805a21840088099012210d473886091ca102660168e5f19063b0a048ccab0045023610a8033051a0d9a019c02d002e000c02c808d012200cc0f68251006a01d2019c0170096026400c80eb060200d401940998022005c016804b0032153c2088c1522bd024e00b802d0096153c8824091805a0234001807100b20f74566814d01223cd46ac8ef88123008c00b82df0126094401a80908127194478140918ca238e2046c02d000608541368011011a2b340a6801700d208a4371882110be2a82046c0170022012c00c806880e3084c008821d00e10216176801480e3005c10a826d00a2012c00a82ed08960d8400c8b1680d3288c00b40599afa2c7c1098619166a038c37283ab10f60ebc33380e70429009e00b877b011a009c490405797fe00a2022c0231cad00de19a85070a120772019c02d1ce23564761402b800600aa017c737002d00ae0168029005e00ac3d38017005a015c8948371009e00640f284110f56208443887d1015200d4756402b805200bc022802b00463eba015c029005e00cc00b807100ae013c21f802b062a024c01b807d006a021475a4037802e01c402b802b01260c54007804f087e00d4758803701360794075883705fe0b6c4259138806f005c02b8035062a013c3d7805903aa00dc04880c501da127410780ef00d2161c34591388127005c18a8057009e10fc89e80351d6e0216128846d15aa2ffc04d4071808a0262019c029005e011402b803321e6405c005807100b23cba038c017129600d474e4033805200bc02b8071006640bc8158017005601f48184033802e003c0148057009e0584474803304e21f9c8a1892f109644fa038c017001e015c027802b17fe032408388a10b0e01c400b803512c23d2c89e894b1d6d01c64b09030808b005c022807110c6015c0428fc51f923de403e801b1f96083401a8e58810b01140388bff002e003c4318057009e0144083810f0f52221c3e491c113ae0214468853b01ee00d438a4085805a218c5198307067220148f28a79228101c60168863076a005c06c886300ae01c48989133226a3f0c03e9137044a00640c8805080e3005c43180d900ae187489f8fc900e2221c0878bff00a101c643184bb10aa450a02bc057023a024c0388085204a006c00b80030636212c5ff9125129e3cfa049c07121da1bac049407180e211da04cc315012501c608e8071010b447c30e8315224501c60168017023a447489090250006008c5ff80a680d304c40ea8a8907620e9404f4049858e0bf2017c029005e012402bc11d10c61fba024c00b023a000c18d90ed002e010c018805b224a01c479f4045805a218c1da402f805e00a201dca3307560bb40a34033802e013c405402f805e00cc09383aa806700bc51982ed0386051a017c0350062016c058802f03b60eac16b801707be013c01990f91d6e006429e82ff01d500ce00c8017005a013c4eb883f21dd00be00b802d006a016c0588031009e000c1ef8033005e21348774033a26e3adc075861d065e450a017c02d002e013c0158ead003202ea015c721002d00a6009802900560124009803300ae21a416b803b057a20cc0188017005a011402790830ef200ba019c0130066004c01d8049825a41ec30e8163210100ee00b83690062420a019c033003e419a019c02d002e004c08e80451cf6011c83c852f00c600c48418779005e220425d812e805f00b400b9079103a21ac46f822b08fa1cd4123826e805700bc0148021025a225c00b802d002641f4507804f20f214bc0018cc9018647948414029805e00b40098029005600c4014803b0066000c00b8013009200847c5804d8a120a22024c013027d00ee001802d002e00ec01980130056210403186b9006a0424741403b805a004c1c1802a806700b4009802b023a00b400b801100260114027800300423e4483580ab0d4e48640e68033092a210400b805f005a424c73f82510006284429a890318562dcc24e868710de075a019c0130a5e00cc04c4029805200be08e8078805300b40098029005e000c01d8e5300423e2c29780631992163c034845f007616647ca863502b100ee00b804f16fd00be00b858f0006004c22481cf031e31fc0118f8b00c6140443680e905e226942d781ad107500a60168013023e00b400980030a5e332401680130a5e018c100802d0006004c7c8843f212607343aa89ff10b621743fc87fb0ca61adc3119090802f017c0018085009a004c00b8021005e3e2482a80330a5e0154031811d008a082c5bf80490076309a00bc03500060474026840b17fe031c30e80cb0052218c00b90b71e3e02f406e4029810a0134014875f0396) (ReplayFast.packedGroup 6 0xda406d802d002e0b7c002800116ae2344285888d110221f440e87e30fe208a408881130d761af401286e1072239341258f6a8017005c002807305be0352004c00b00a60022008ca8313c2108a004c00f0c1e003c1098215043a002404280d2801300240078213068210c410b814d01e600442e08036802300240a680f3008900260a680090aa204e430e80e50851002602f802d001e0044005800901e2008c2108425086214044f0882902b6084c10a855f0a76085c060865b236a139c5ab808d0c3a03ea011c02d0022008c21186690b7a009a011c05f002e004400480f1015a1b5c005800f03fe10c405b84d5086605d44148213042a02fc2af8b23026a085c13680c101120e34035859f0b861c64034824703fa0b5c32d87a9162e1f9c3e480290a7a0d94011810d005e2334020829902d20fa43d287b108f21a3c3ed814f062e187437082a0805f005c016821504da1ecc41081190cb61f9c1098217119a03ac03680d711ae3d62014c05d0aad002607f8008804f00b400785b7246614cc0bd857f02b500260fe863100120ebc02440098c62003c00481fd0cf6048c0ad85e7006206a42458485011215d40bd4011805207f4318802707d602941d68010804f18c40fe800f004e0bf2014c00f048e222c0344027810a0852008c05b06821f34040843b005200aa007c05b030a083c0078323064e045c01d8010801f00d40138031001e02040c2820f043600ac017832f063e0eb41d5402f810200c4015854307d6000c3254027830a083c00780118102009a007c18504360d0426e832d0242003c0c2821d00660d02007c01700fe0044198802f0016010c0c28217068210c417f80470072003c16b81fd048e1ef40308369007a170476b403d802e170476c8ed500fa3af2007c023001e00f2023c02d066201fc01886ab163d00f600c853c8073000c0088331005e002c0218185042e0d0421882ff00c200e430e8139003214f416f8022807300e42e08ebe807310a42e08e6505b6079441b402f80be00440c2820f043602fc17f80b10f7e00bc03f8331065a048406b8039007a0bdc12192650d66271c0a48403033100f6160802d01620b6c16f8b57106e20bc08e82950a1622348c987f110a2127435d86df1c9a15147b54039830a08741a084dd006710e421d813302060eb404e848d06f900be01a8081016206141078026805700b400580bf00c206640e2859c805305140cc402780be061410d87bf068210e421d80bf052a025425b819900ee1b5a008c185041e086c1a080bf002202c479a87bf0c3a3cec14a83d30662032404a81b701020662008c035004e0044013805f030a086c3df800b0086083c10b8341087210ec21880bf052a127404a84b700ee1b5c0cc81c1003203440f885cf0169009e0168185043a00c458f82cf0d560f4c19780f48023017c0c2821b0f7e083c1a08439087602fc14a8095096e01dc36b819901020cc42ab4007802e00b4014802b00ae009c003802f00060044519886300a20c9c183804b0672201453c8033005a3b0c73880751ab10046014802b00ae009c003802f000600e40588019002e00b402582ff002200f472e8fb3112221a201ec2ff005a005c0258011007a00d474f403d802e00b43d9883705b614f404782d710d220d201cc02d005200ac02b8027000e00e401780351d89001e00b802d007200bc0018047000e3d647ed80d122ba10d409e903f06623022003c02d000e000c0178fd9007a218c630403d805a008c7d94007802e00b4001802f0162034400c804700ca0bfc00386ad0a1a14d419d803d005a218c193872506721834070890d02c21012003c017005a00bc05880d1008e001c193852f2082457c21a813c800f005c008802f0162001c0688047007b00b48828435027a07cc1988c94800f005c01680d10032011c17f808f0a7a001c16b833f007a1f641a781f7042e1d04421915e8073005c017803900b20134128847315a9016601684351ead013600b802f0072016404b80110096013423389b480b300b421a8ec2807300bc008803900b204740264059805e004401c805908ce223a02cc02d006a3912026c02f005a00d475c4039802e00b4023877b00720944239826d0d0e105442d87d110d601ec08e87d5093a0f0c3e3402f823a00ba01cc62d002d00be00b8003005e02c401c8f611dd601347a7403980be000c0178035048a014430e8037002e00b4017805105fe00445ec80cf1906209415d82db16660b5c06b805906621a5c01c405990963dc201bc0231dc500be0178037064600ea01bc02f006e14240088c15021e005a01bc0030022008c00b801900623ef402589d7023a3ec2017c035005d00ce1918116805f047400b802d0096000c008802f1466218c1938307067220148f28a79006600645d084cf154a1ed48a84033802e012c01b854e805f00cc0088017009600643db80070f56221c19f91e90132005c07b853b09ce14247e7802f1fc100ce00b804b003210d40198083042e008c1088e570cb23eda019c0170096006421a80830046395c2b98fb0804f017c02b802b0052000c02c8213042e08740388027042a03b418a826d03820f6c0aa811d048a00cc0488093003210d404380830089024e008801901d61edc6418e5e812300b4046861d01d63b0a046c02d01d63b22019c02d16ae))) (q (ReplayFast.packedGroup 4 0x1ea41b0906b0f920284175823301c60e72004c017005a004c0038001000a424408e8079009e424c8f6803f000600847c8906b05aa14bc19582ed03c2018c06f8ffb0ede1d540b08a690c52062a002c11d000e004c00080050a5e31940098001003d001600b802d000e000403c8013000a1084212843b00160024007818300b60f1c08282f50a65003e30e91e50026000400f9072801700b400980011289002600b8001002600fc2128501084210e421d80f900f2002c24781a9048e1b140fa8881110e207400482290f6e02bc059400b8002004c01f8017005a004c03c858f0a02018c07c86c5093a000c0458839085e16dc6b08755130a050c09d815114be040455b40098002000c1bb4005802e00b422f8013000e000403180f900f2001424e844710da46d4001802118ca022c3cd91e5097600fa002c007002e00b4217853b08be000400980f900f20084632879b23ca019c01f40018002003c00281fd05f20b8400a8214800b003c307805f000201fc002801d01020b3c42586d700550016007800105c22cd408140018006003c0008215001e042c51980148003003c30780090032047402f802d00120d04218800f042a09b401a80b101e2084c008821708761f3405f86d701ae193404482e703320204066815b0a7600a400b80b10016) (q (ReplayFast.packedGroup 2 0x84005805b005a005c002832b002600d4003800100060ddc004811d00f2013c02a86f701460492005cf8b23da01bc01f4009805a004c0038001000a00247fd832b023d002601680070002004c0028009059a00fc08d8017005a006c00980070002123c73f800d023a01e40278005147e23a40e483290fce) (ReplayFast.packedGroup 0 0x70002001400980090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41869 : (runProg 6 (evenMask 217) (s41869,get4 s41869 0) p41869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h4 h9 h50 h51 h57 h66 h67 h68 h77 h82 h99 h114 h116 h119
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41869 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7329,(R u1 Z3 1)⟩,⟨(R u51 Z943 51),Z4982,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1654 96),Z5697,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),Z6626,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z276,Z3701,Z7595,Z276⟩,⟨Z1185,Z5078,Z1185,Z1185⟩,⟨Z1957,Z5866,Z1957,Z1957⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6965 u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z471,Z4734,Z7709,Z471⟩,⟨Z1363,Z5282,Z1363,Z1363⟩,⟨Z2136,Z6160,Z2136,Z2136⟩,⟨(R Z3047 u115 115),(R Z7062 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u77 Z651 77),Z4905,Z7852,(R u77 Z651 77)⟩,⟨(R u77 Z1508 77),Z5487,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2285 112),(R Z6427 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),Z7183,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,Z7351,(R u1 Z100 1)⟩,⟨Z1042,Z5004,Z1042,Z1042⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5743,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6665 u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z302,Z3761,(R Z7622 u116 116),Z302⟩,⟨(R u32 Z1221 32),Z5139,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1992,Z6035,Z1992,Z1992⟩,⟨(R u113 Z2933 113),(R Z6986 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z498,Z4762,Z7745,Z498⟩,⟨Z1396,Z5345,Z1396,Z1396⟩,⟨Z2176,Z6204,Z2176,Z2176⟩,⟨Z3101,Z7108,Z3101,Z3101⟩⟩,⟨⟨Z671,Z4927,Z671,Z671⟩,⟨(R u32 Z1535 32),Z5545,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6468,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7230,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3575,Z7380,(R u4 Z165 4)⟩,⟨(R Z1091 u81 81),Z5029,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1873,Z5788,Z1873,Z1873⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6891,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z340,Z3848,Z7645,Z340⟩,⟨Z1281,Z5192,Z1281,Z1281⟩,⟨(R u48 Z2039 48),(R Z6078 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2979,Z7015,Z2979,Z2979⟩⟩,⟨⟨(R Z533 u9 9),Z4806,Z7767,(R Z533 u9 9)⟩,⟨(R u32 Z1414 32),Z5379,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2199,Z6246,Z2199,Z2199⟩,⟨Z3143,Z7130,Z3143,Z3143⟩⟩,⟨⟨Z724,Z4943,Z724,Z724⟩,⟨(R u32 Z1577 32),Z5618,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R Z6509 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,Z7250,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3641,Z7575,(R u77 (R u65 Z238 65) 77)⟩,⟨(R u82 Z1133 82),Z5050,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1925,Z5834,Z1925,Z1925⟩,⟨Z2776,Z6912,Z2776,Z2776⟩⟩,⟨⟨(R Z401 u68 68),Z3870,(R Z7676 u116 116),(R Z401 u68 68)⟩,⟨Z1326,Z5250,Z1326,Z1326⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨(R u51 Z3008 51),Z7041,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u4 Z567 4),Z4870,(R Z7821 u116 116),(R u4 Z567 4)⟩,⟨Z1466,Z5454,Z1466,Z1466⟩,⟨Z2238,Z6284,Z2238,Z2238⟩,⟨Z3184,(R Z7158 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z777,Z4962,Z777,Z777⟩,⟨Z1624,Z5666,Z1624,Z1624⟩,⟨(R u112 Z2431 112),Z6552,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,(R Z7278 u116 116),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,Z7333,(R u65 Z28 65)⟩,⟨(R u51 Z955 51),Z4991,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u96 Z1658 96),Z5704,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R Z6632 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z283,Z3708,Z7607,Z283⟩,⟨(R u119 Z1190 119),Z5092,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1966,Z5870,Z1966,Z1966⟩,⟨Z2856,Z6970,Z2856,Z2856⟩⟩,⟨⟨Z475,Z4742,Z7715,Z475⟩,⟨Z1372,Z5298,Z1372,Z1372⟩,⟨Z2145,Z6168,Z2145,Z2145⟩,⟨Z3052,Z7067,Z3052,Z3052⟩⟩,⟨⟨(R u77 Z656 77),Z4911,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u77 Z1512 77),Z5499,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2300,Z6440,Z2300,Z2300⟩,⟨(R u119 Z3252 119),Z7215,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3530,(R Z7356 u116 116),(R u4 Z150 4)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5014,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5748,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u51 Z2636 51),Z6680,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z310,Z3810,Z7630,Z310⟩,⟨(R u96 Z1236 96),Z5157,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z6050,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u113 Z2939 113),Z6991,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z507 u66 66),Z4772,Z7749,(R Z507 u66 66)⟩,⟨Z1401,Z5356,Z1401,Z1401⟩,⟨Z2180,(R Z6212 u116 116),Z2180,Z2180⟩,⟨Z3105,Z7115,Z3105,Z3105⟩⟩,⟨⟨(R Z695 u13 13),Z4931,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1549 96),Z5581,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),Z6476,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3319,Z7235,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3614,(R Z7385 u116 116),(R u1 Z201 1)⟩,⟨Z1098,Z5034,Z1098,Z1098⟩,⟨(R (R Z1896 u33 33) u53 53),Z5804,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2734,Z6896,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u67 67),Z3853,Z7651,(R Z349 u67 67)⟩,⟨Z1292,Z5197,Z1292,Z1292⟩,⟨(R u48 Z2048 48),Z6084,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2988,Z7020,Z2988,Z2988⟩⟩,⟨⟨Z544,Z4831,Z7800,Z544⟩,⟨(R u32 Z1431 32),Z5402,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,Z6254,Z2208,Z2208⟩,⟨Z3152,Z7135,Z3152,Z3152⟩⟩,⟨⟨Z744,Z4947,Z744,Z744⟩,⟨(R u32 Z1581 32),Z5644,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z6516,Z2401,Z2401⟩,⟨Z3352,Z7255,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z258,Z3663,Z7580,Z258⟩,⟨(R u82 Z1140 82),Z5054,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1931,Z5847,Z1931,Z1931⟩,⟨(R Z2783 u114 114),Z6919,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,Z7686,(R u65 Z434 65)⟩,⟨(R Z1333 u18 18),Z5256,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6130,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩,⟨⟨(R u4 Z579 4),Z4888,Z7826,(R u4 Z579 4)⟩,⟨Z1484,Z5466,Z1484,Z1484⟩,⟨(R u48 Z2248 48),Z6292,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3193,Z7164,Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4968,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z5674,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),Z6564,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3418,Z7284,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3465,Z7338,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4995,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5711,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z6644,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z293,Z3719,(R Z7612 u116 116),Z293⟩,⟨(R u119 Z1194 119),Z5107,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1971,Z5923,Z1971,Z1971⟩,⟨(R u119 Z2869 119),Z6975,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z483 u9 9),Z4746,(R Z7721 u116 116),(R Z483 u9 9)⟩,⟨Z1376,Z5309,Z1376,Z1376⟩,⟨Z2159,Z6184,Z2159,Z2159⟩,⟨Z3068,Z7099,Z3068,Z3068⟩⟩,⟨⟨(R u77 Z663 77),Z4916,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u32 Z1521 32),Z5505,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2319 u13 13),Z6448,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3260,Z7220,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3555,Z7361,(R u4 Z155 4)⟩,⟨Z1071,Z5018,Z1071,Z1071⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨Z2646,Z6708,Z2646,Z2646⟩⟩,⟨⟨Z320,Z3823,Z7635,Z320⟩,⟨(R u96 Z1244 96),Z5177,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u99 Z2016 99),Z6058,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2959,Z6996,Z2959,Z2959⟩⟩,⟨⟨Z512,Z4779,(R Z7754 u116 116),Z512⟩,⟨Z1406,Z5363,Z1406,Z1406⟩,⟨Z2184,Z6226,Z2184,Z2184⟩,⟨Z3121,Z7120,Z3121,Z3121⟩⟩,⟨⟨(R u77 Z704 77),Z4935,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1559 96),Z5588,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),Z6488,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,Z7240,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3618,Z7396,(R u65 Z221 65)⟩,⟨Z1105,Z5041,Z1105,Z1105⟩,⟨Z1905,Z5810,Z1905,Z1905⟩,⟨Z2754,Z6901,Z2754,Z2754⟩⟩,⟨⟨(R u4 Z354 4),Z3857,Z7664,(R u4 Z354 4)⟩,⟨(R Z1304 u81 81),Z5213,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2064 112),Z6094,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2996 u114 114),(R Z7025 u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z551,Z4846,(R Z7805 u116 116),Z551⟩,⟨(R u96 Z1445 96),Z5412,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 Z2223 99),Z6268,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3157,Z7147,Z3157,Z3157⟩⟩,⟨⟨(R Z748 u13 13),Z4951,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1601 96),Z5649,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),Z6528,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,Z7267,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z263,Z3670,Z7585,Z263⟩,⟨Z1151,Z5058,Z1151,Z1151⟩,⟨Z1942,Z5857,Z1942,Z1942⟩,⟨(R u119 Z2822 119),Z6925,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3880,(R Z7691 u116 116),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u82 Z1342 82),Z5269,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2113,Z6142,Z2113,Z2113⟩,⟨Z3031,Z7051,Z3031,Z3031⟩⟩,⟨⟨Z614,Z4896,(R Z7834 u116 116),Z614⟩,⟨(R u77 Z1498 77),Z5473,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2261 48),Z6410,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3207,Z7172,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4972,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z5684,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),Z6604,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3425,Z7292,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3517,Z7345,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z999 4),Z4999,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5716,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2515 113),Z6652,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z297,Z3756,Z7617,Z297⟩,⟨(R u32 Z1215 32),Z5132,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1975,Z5946,Z1975,Z1975⟩,⟨(R u113 Z2924 113),Z6980,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z489,Z4756,Z7731,Z489⟩,⟨Z1388,Z5330,Z1388,Z1388⟩,⟨Z2169,Z6192,Z2169,Z2169⟩,⟨Z3081,Z7104,Z3081,Z3081⟩⟩,⟨⟨(R u77 Z667 77),Z4923,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u32 Z1531 32),Z5536,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2340 77),Z6456,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7225,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3561,Z7374,(R u4 Z161 4)⟩,⟨Z1082,Z5022,Z1082,Z1082⟩,⟨(R u99 Z1845 99),Z5781,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2713 113),Z6885,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z326,Z3829,Z7640,Z326⟩,⟨Z1255,Z5186,Z1255,Z1255⟩,⟨(R u99 Z2021 99),Z6070,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7009,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z520,Z4799,Z7760,Z520⟩,⟨Z1410,Z5371,Z1410,Z1410⟩,⟨Z2188,Z6241,Z2188,Z2188⟩,⟨Z3132,Z7125,Z3132,Z3132⟩⟩,⟨⟨Z714,Z4939,Z714,Z714⟩,⟨Z1572,Z5610,Z1572,Z1572⟩,⟨(R u112 Z2377 112),Z6502,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,Z7245,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3633,Z7570,(R u77 (R u65 Z231 65) 77)⟩,⟨(R u82 Z1126 82),Z5046,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R Z1920 u97 97),Z5814,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6907,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u4 Z366 4),Z3863,Z7670,(R u4 Z366 4)⟩,⟨Z1310,Z5237,Z1310,Z1310⟩,⟨(R u112 Z2071 112),Z6102,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z3004 51),Z7035,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z560 u67 67),Z4859,Z7816,(R Z560 u67 67)⟩,⟨(R u96 Z1452 96),Z5422,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,(R Z6272 u116 116),Z2231,Z2231⟩,⟨Z3175,Z7153,Z3175,Z3175⟩⟩,⟨⟨(R u77 Z764 77),Z4957,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1605 96),Z5658,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z6542,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,(R Z7272 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z269,Z3680,Z7590,Z269⟩,⟨(R u119 Z1178 119),Z5067,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1950,Z5862,Z1950,Z1950⟩,⟨(R u119 Z2829 119),Z6960,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3884,Z7696,(R u77 (R u65 Z450 65) 77)⟩,⟨(R u82 Z1351 82),Z5274,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2131 u97 97),Z6152,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3038,Z7057,Z3038,Z3038⟩⟩,⟨⟨(R u77 Z646 77),Z4901,(R Z7841 u116 116),(R u77 Z646 77)⟩,⟨(R u77 Z1502 77),Z5477,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2275 112),Z6422,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3232 u55 55),Z7178,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4977,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1650 96),Z5693,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),Z6618,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3432,Z7324,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,Z7330,(R u1 Z4 1)⟩,⟨(R u51 Z945 51),Z4983,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1655 96),Z5700,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z6628,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z277,Z3703,Z7596,Z277⟩,⟨Z1186,Z5080,Z1186,Z1186⟩,⟨Z1960,Z5867,Z1960,Z1960⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6966,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z472,Z4736,Z7710,Z472⟩,⟨Z1364,Z5284,Z1364,Z1364⟩,⟨Z2139,Z6162,Z2139,Z2139⟩,⟨(R Z3049 u115 115),Z7063,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u77 Z652 77),Z4906,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u77 Z1509 77),Z5493,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u112 Z2286 112),(R Z6428 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),Z7185,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,Z7352,(R u1 Z102 1)⟩,⟨Z1044,Z5006,Z1044,Z1044⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5744,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u51 Z2633 51),(R Z6666 u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z304,Z3762,Z7624,Z304⟩,⟨(R u96 Z1229 96),Z5148,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1998 u35 35) u55 55),Z6036,(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨(R u113 Z2934 113),Z6987,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,Z4765,Z7746,Z501⟩,⟨Z1397,Z5346,Z1397,Z1397⟩,⟨Z2177,Z6206,Z2177,Z2177⟩,⟨(R Z3102 u116 116),Z7110,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R Z692 u13 13),Z4928,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1546 96),Z5546,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R Z6470 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7231,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z194,Z3589,Z7381,Z194⟩,⟨(R Z1093 u81 81),Z5030,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5798,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z6893,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z346,Z3849,(R Z7646 u116 116),Z346⟩,⟨Z1283,Z5194,Z1283,Z1283⟩,⟨(R u48 Z2044 48),(R Z6079 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2982,(R Z7016 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R Z534 u9 9),Z4812,Z7768,(R Z534 u9 9)⟩,⟨(R u32 Z1419 32),Z5380,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2201,Z6248,Z2201,Z2201⟩,⟨Z3144,(R Z7131 u116 116),Z3144,Z3144⟩⟩,⟨⟨Z741,Z4944,Z741,Z741⟩,⟨(R u32 Z1578 32),Z5624,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R Z6510 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R Z7251 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3652,Z7576,(R u65 Z239 65)⟩,⟨(R u82 Z1134 82),Z5051,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1927,Z5835,Z1927,Z1927⟩,⟨Z2780,Z6914,Z2780,Z2780⟩⟩,⟨⟨Z403,Z3871,(R Z7677 u116 116),Z403⟩,⟨(R Z1328 u18 18),Z5253,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2084,Z6122,Z2084,Z2084⟩,⟨Z3009,Z7042,Z3009,Z3009⟩⟩,⟨⟨Z568,Z4874,(R Z7822 u116 116),Z568⟩,⟨Z1471,Z5455,Z1471,Z1471⟩,⟨Z2242,Z6286,Z2242,Z2242⟩,⟨Z3189,(R Z7160 u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4965,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5667,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2432 112),Z6558,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3412,(R Z7280 u116 116),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3458,Z7335,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u51 Z956 51),Z4992,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1712,Z5706,Z1712,Z1712⟩,⟨(R u112 Z2480 112),Z6634,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z287,Z3710,Z7609,Z287⟩,⟨Z1191,Z5101,Z1191,Z1191⟩,⟨Z1967,Z5871,Z1967,Z1967⟩,⟨(R Z2864 u55 55),Z6971,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z478,Z4743,Z7716,Z478⟩,⟨Z1373,Z5300,Z1373,Z1373⟩,⟨Z2146,Z6170,Z2146,Z2146⟩,⟨Z3054,Z7095,Z3054,Z3054⟩⟩,⟨⟨(R u77 Z657 77),Z4912,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1514,Z5501,Z1514,Z1514⟩,⟨Z2306,Z6442,Z2306,Z2306⟩,⟨Z3253,Z7216,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,Z7357,(R u4 Z152 4)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5015,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5749,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u51 Z2637 51),Z6684,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z315,Z3813,Z7631,Z315⟩,⟨(R u96 Z1238 96),Z5158,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u99 Z2010 99),Z6052,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2942,Z6993,Z2942,Z2942⟩⟩,⟨⟨(R Z509 u66 66),Z4775,Z7751,(R Z509 u66 66)⟩,⟨Z1402,Z5357,Z1402,Z1402⟩,⟨Z2181,Z6214,Z2181,Z2181⟩,⟨Z3108,Z7116,Z3108,Z3108⟩⟩,⟨⟨Z697,Z4932,Z697,Z697⟩,⟨(R u96 Z1556 96),Z5583,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),Z6482,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,Z7236,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3615,(R Z7386 u116 116),(R u1 Z206 1)⟩,⟨Z1099,Z5035,Z1099,Z1099⟩,⟨(R (R Z1897 u33 33) u53 53),Z5807,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2748,Z6898,Z2748,Z2748⟩⟩,⟨⟨(R Z351 u67 67),Z3854,Z7660,(R Z351 u67 67)⟩,⟨Z1293,Z5198,Z1293,Z1293⟩,⟨(R u48 Z2050 48),Z6090,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,Z7021,Z2991,Z2991⟩⟩,⟨⟨Z545,Z4840,Z7801,Z545⟩,⟨(R u32 Z1432 32),Z5407,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2210 u35 35),Z6256,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3153,Z7136,Z3153,Z3153⟩⟩,⟨⟨(R Z745 u13 13),Z4948,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1582 32),Z5645,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6522,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3355,Z7256,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z260,Z3665,Z7581,Z260⟩,⟨Z1145,Z5055,Z1145,Z1145⟩,⟨Z1932,Z5849,Z1932,Z1932⟩,⟨(R Z2785 u114 114),Z6920,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3875,Z7687,(R u77 (R u65 Z437 65) 77)⟩,⟨(R u82 Z1335 82),Z5257,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6132,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3019 51),(R Z7047 u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z588,Z4889,Z7830,Z588⟩,⟨(R Z1489 u13 13),Z5467,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2249 48),Z6402,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3203,Z7165,Z3203,Z3203⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4969,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z5677,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),Z6566,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3420,Z7286,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3500,Z7341,(R u1 Z40 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4996,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1734 u33 33),Z5712,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2484 112),Z6646,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3722,Z7613,(R Z294 u66 66)⟩,⟨Z1195,Z5120,Z1195,Z1195⟩,⟨Z1972,Z5926,Z1972,Z1972⟩,⟨(R u119 Z2870 119),(R Z6976 u116 116),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z484 u9 9),Z4750,(R Z7722 u116 116),(R Z484 u9 9)⟩,⟨Z1379,Z5312,Z1379,Z1379⟩,⟨Z2162,Z6186,Z2162,Z2162⟩,⟨Z3075,Z7100,Z3075,Z3075⟩⟩,⟨⟨(R u77 Z664 77),Z4920,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1522 32),Z5507,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u77 Z2334 77),Z6450,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3264,(R Z7221 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3557,Z7370,(R u4 Z158 4)⟩,⟨Z1072,Z5019,Z1072,Z1072⟩,⟨(R u4 Z1831 4),Z5771,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,Z6710,Z2648,Z2648⟩⟩,⟨⟨Z321,Z3826,Z7636,Z321⟩,⟨(R u96 Z1245 96),Z5178,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2017 119),Z6060,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2962,Z6998,Z2962,Z2962⟩⟩,⟨⟨Z517,Z4783,(R Z7756 u116 116),Z517⟩,⟨Z1407,Z5366,Z1407,Z1407⟩,⟨Z2185,Z6228,Z2185,Z2185⟩,⟨(R (R Z3127 u53 53) u57 57),Z7121,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z705 77),Z4936,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1560 96),Z5592,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6490,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,Z7241,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3619,Z7397,(R u77 (R u65 Z225 65) 77)⟩,⟨(R Z1116 u18 18),Z5042,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1911,Z5811,Z1911,Z1911⟩,⟨(R (R Z2755 u50 50) u53 53),Z6904,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u4 Z359 4),Z3859,Z7665,(R u4 Z359 4)⟩,⟨(R Z1305 u81 81),Z5221,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2065 112),Z6096,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2997 u114 114),(R Z7026 u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z554,Z4848,(R Z7806 u116 116),Z554⟩,⟨(R u96 Z1446 96),Z5414,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2226 99),(R Z6269 u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3158,Z7149,Z3158,Z3158⟩⟩,⟨⟨Z749,Z4952,Z749,Z749⟩,⟨(R u96 Z1602 96),Z5651,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),Z6530,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3378,Z7269,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z265,Z3672,Z7586,Z265⟩,⟨Z1160,Z5061,Z1160,Z1160⟩,⟨Z1943,Z5859,Z1943,Z1943⟩,⟨(R u119 Z2823 119),(R Z6926 u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7692,(R u65 Z446 65)⟩,⟨(R u82 Z1347 82),Z5270,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2115,(R Z6146 u116 116),Z2115,Z2115⟩,⟨Z3032,Z7052,Z3032,Z3032⟩⟩,⟨⟨(R Z616 u68 68),Z4897,(R Z7835 u116 116),(R Z616 u68 68)⟩,⟨Z1499,Z5474,Z1499,Z1499⟩,⟨(R u112 Z2269 112),Z6412,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3208,Z7175,Z3208,Z3208⟩⟩,⟨⟨(R u82 Z920 82),Z4973,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u96 Z1647 96),Z5686,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R Z6606 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3427,Z7320,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3519,Z7346,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u82 Z1016 82),Z5000,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1749,Z5720,Z1749,Z1749⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z6656 u116 116),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩⟩,⟨⟨(R Z298 u66 66),Z3758,(R Z7618 u116 116),(R Z298 u66 66)⟩,⟨(R u32 Z1216 32),Z5135,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1976,Z5950,Z1976,Z1976⟩,⟨(R u113 Z2927 113),Z6981,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4758,Z7732,Z491⟩,⟨Z1389,Z5337,Z1389,Z1389⟩,⟨Z2170,Z6194,Z2170,Z2170⟩,⟨Z3082,Z7105,Z3082,Z3082⟩⟩,⟨⟨(R u77 Z668 77),Z4924,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u32 Z1532 32),Z5542,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2341 77),Z6462,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7226,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3564,Z7375,(R u4 Z162 4)⟩,⟨Z1083,Z5025,Z1083,Z1083⟩,⟨(R u99 Z1846 99),Z5782,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2714 113),Z6888,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,Z3830,Z7641,Z334⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5187,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 (R u99 Z2022 99) 119),Z6074,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7010 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z4803,Z7761,Z522⟩,⟨Z1411,Z5372,Z1411,Z1411⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨Z3137,Z7126,Z3137,Z3137⟩⟩,⟨⟨Z715,Z4940,Z715,Z715⟩,⟨(R u32 Z1573 32),Z5611,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6504,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,Z7246,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3635,Z7571,(R u65 Z232 65)⟩,⟨(R u82 Z1127 82),Z5047,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R Z1922 u97 97),Z5815,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2770,Z6909,Z2770,Z2770⟩⟩,⟨⟨Z377,Z3866,Z7671,Z377⟩,⟨Z1311,Z5240,Z1311,Z1311⟩,⟨(R u112 Z2073 112),Z6104,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,Z7036,Z3005,Z3005⟩⟩,⟨⟨(R Z562 u67 67),Z4867,Z7817,(R Z562 u67 67)⟩,⟨(R u96 Z1456 96),Z5436,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u99 Z2232 99),Z6274,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3176,Z7155,Z3176,Z3176⟩⟩,⟨⟨(R u77 Z765 77),Z4958,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1606 96),Z5661,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R Z6546 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3393,Z7273,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z270,Z3684,(R Z7591 u116 116),Z270⟩,⟨Z1180,Z5068,Z1180,Z1180⟩,⟨Z1951,Z5863,Z1951,Z1951⟩,⟨(R u119 Z2833 119),Z6961,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,Z7705,(R u65 Z452 65)⟩,⟨(R u82 Z1353 82),Z5276,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2133 u97 97),Z6157,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3041,Z7058,Z3041,Z3041⟩⟩,⟨⟨(R u77 Z647 77),Z4902,(R Z7842 u116 116),(R u77 Z647 77)⟩,⟨(R u77 Z1504 77),Z5478,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2279 112),Z6424,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u55 55),Z7180,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4978,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1651 96),Z5694,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),Z6620,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3433,Z7325,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z7331,(R u1 Z8 1)⟩,⟨Z953,Z4984,Z953,Z953⟩,⟨(R u96 Z1656 96),Z5701,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R Z6629 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z281,Z3704,Z7605,Z281⟩,⟨(R u119 Z1187 119),Z5087,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1962,Z5868,Z1962,Z1962⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6968,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z473,Z4739,(R Z7712 u116 116),Z473⟩,⟨Z1370,Z5286,Z1370,Z1370⟩,⟨Z2142,Z6164,Z2142,Z2142⟩,⟨(R Z3050 u115 115),Z7065,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u77 Z653 77),Z4907,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1510,Z5494,Z1510,Z1510⟩,⟨(R u112 Z2287 112),Z6432,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3250,Z7186,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3527,Z7354,(R u4 Z146 4)⟩,⟨Z1056,Z5012,Z1056,Z1056⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5745,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u51 Z2634 51),(R Z6668 u116 116),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z308,Z3763,Z7625,Z308⟩,⟨(R u96 Z1232 96),Z5154,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6038,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u113 Z2936 113),Z6989,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z504,Z4767,Z7747,Z504⟩,⟨Z1399,Z5347,Z1399,Z1399⟩,⟨Z2178,Z6208,Z2178,Z2178⟩,⟨(R Z3103 u116 116),Z7111,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z693 u13 13),Z4929,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1547 96),Z5548,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z6472 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,(R Z7232 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3595,Z7382,(R u1 Z195 1)⟩,⟨(R Z1094 u81 81),Z5031,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1893 u33 33),Z5799,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2725 113),Z6894,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3850,Z7649,(R Z347 u67 67)⟩,⟨Z1284,Z5195,Z1284,Z1284⟩,⟨(R u48 Z2045 48),(R Z6080 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,Z7017,Z2984,Z2984⟩⟩,⟨⟨(R Z536 u9 9),Z4817,(R Z7797 u116 116),(R Z536 u9 9)⟩,⟨(R u32 Z1420 32),Z5381,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2202,Z6250,Z2202,Z2202⟩,⟨Z3150,Z7132,Z3150,Z3150⟩⟩,⟨⟨Z742,Z4945,Z742,Z742⟩,⟨(R u32 Z1579 32),Z5636,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),(R Z6512 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z7252,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z247,Z3653,Z7577,Z247⟩,⟨(R u82 Z1138 82),Z5052,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1929,Z5837,Z1929,Z1929⟩,⟨(R Z2781 u114 114),Z6915,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z404 u68 68),Z3872,Z7680,(R Z404 u68 68)⟩,⟨(R Z1329 u18 18),Z5254,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6124,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u51 Z3016 51),Z7043,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u4 Z573 4),Z4875,Z7824,(R u4 Z573 4)⟩,⟨Z1477,Z5459,Z1477,Z1477⟩,⟨(R u48 Z2243 48),Z6288,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R Z7161 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4966,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z5669,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),Z6560,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3413,(R Z7281 u116 116),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3460,Z7336,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z957 u17 17),Z4993,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1723,Z5707,Z1723,Z1723⟩,⟨(R u112 Z2481 112),Z6636,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z288,Z3716,Z7610,Z288⟩,⟨(R u119 Z1192 119),Z5105,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1968,Z5872,Z1968,Z1968⟩,⟨(R Z2865 u55 55),Z6972,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z480 u9 9),Z4744,(R Z7718 u116 116),(R Z480 u9 9)⟩,⟨Z1374,Z5301,Z1374,Z1374⟩,⟨Z2156,Z6172,Z2156,Z2156⟩,⟨Z3055,Z7096,Z3055,Z3055⟩⟩,⟨⟨(R u77 Z658 77),Z4913,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1519,Z5502,Z1519,Z1519⟩,⟨Z2307,Z6444,Z2307,Z2307⟩,⟨(R u119 Z3254 119),Z7217,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3533,Z7359,(R u4 Z153 4)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5016,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5750,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u51 Z2638 51),Z6688,(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z318,Z3816,Z7632,Z318⟩,⟨(R u96 Z1241 96),Z5162,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u99 Z2014 99),Z6054,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2946,Z6994,Z2946,Z2946⟩⟩,⟨⟨(R Z510 u66 66),Z4777,Z7752,(R Z510 u66 66)⟩,⟨Z1403,Z5358,Z1403,Z1403⟩,⟨Z2182,Z6216,Z2182,Z2182⟩,⟨Z3109,Z7117,Z3109,Z3109⟩⟩,⟨⟨(R u77 Z702 77),Z4933,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1557 96),Z5584,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),Z6484,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z7237,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3616,(R Z7387 u116 116),(R u1 Z207 1)⟩,⟨Z1103,Z5036,Z1103,Z1103⟩,⟨Z1899,Z5808,Z1899,Z1899⟩,⟨Z2749,Z6899,Z2749,Z2749⟩⟩,⟨⟨(R Z352 u67 67),Z3855,(R Z7661 u116 116),(R Z352 u67 67)⟩,⟨Z1296,Z5205,Z1296,Z1296⟩,⟨(R u112 Z2058 112),Z6092,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2993 u114 114),(R Z7022 u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z548,Z4841,Z7802,Z548⟩,⟨(R u96 Z1440 96),Z5410,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2214 u35 35),Z6262,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3155,Z7145,Z3155,Z3155⟩⟩,⟨⟨(R Z746 u13 13),Z4949,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1599 96),Z5646,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z6524,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3359,Z7265,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z261,Z3666,(R Z7582 u116 116),Z261⟩,⟨Z1148,Z5056,Z1148,Z1148⟩,⟨Z1934,Z5851,Z1934,Z1934⟩,⟨(R Z2786 u114 114),Z6921,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u65 Z440 65),Z3877,Z7689,(R u65 Z440 65)⟩,⟨(R u82 Z1338 82),Z5258,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2110,Z6138,Z2110,Z2110⟩,⟨(R Z3022 u57 57),Z7048,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R Z612 u68 68),Z4893,Z7831,(R Z612 u68 68)⟩,⟨(R Z1490 u13 13),Z5470,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2254 48),Z6406,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3205,Z7170,Z3205,Z3205⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4970,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z5679,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),Z6568,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3422,Z7290,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3505,Z7342,(R u1 Z42 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4997,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5714,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z6648,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3733,Z7615,(R Z295 u66 66)⟩,⟨(R u32 Z1203 32),Z5128,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1973,(R Z5930 u116 116),Z1973,Z1973⟩,⟨(R Z2892 u116 116),Z6977,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z486,Z4751,Z7725,Z486⟩,⟨Z1380,Z5327,Z1380,Z1380⟩,⟨Z2164,Z6188,Z2164,Z2164⟩,⟨Z3077,(R Z7101 u116 116),Z3077,Z3077⟩⟩,⟨⟨(R u77 Z665 77),Z4921,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u32 Z1523 32),Z5508,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2337 77),Z6452,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7222,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3559,(R Z7371 u116 116),(R u4 Z159 4)⟩,⟨Z1076,Z5020,Z1076,Z1076⟩,⟨(R u4 Z1834 4),Z5776,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6712,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z322,Z3827,(R Z7637 u116 116),Z322⟩,⟨(R u96 Z1247 96),Z5182,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2019 119),Z6062,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2965,Z6999,Z2965,Z2965⟩⟩,⟨⟨Z518,Z4787,(R Z7757 u116 116),Z518⟩,⟨Z1408,Z5367,Z1408,Z1408⟩,⟨Z2186,Z6230,Z2186,Z2186⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7122 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z706 77),Z4937,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1561 96),Z5597,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6492,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,(R Z7242 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3620,Z7567,(R u65 Z226 65)⟩,⟨(R Z1121 u18 18),Z5044,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1912,Z5812,Z1912,Z1912⟩,⟨(R (R Z2756 u50 50) u53 53),Z6905,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u4 Z360 4),Z3860,(R Z7667 u116 116),(R u4 Z360 4)⟩,⟨(R Z1306 u81 81),Z5225,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2067 112),Z6098,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2998 u114 114),Z7028,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z557,Z4850,(R Z7807 u116 116),Z557⟩,⟨(R u96 Z1450 96),Z5416,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 Z2229 99),(R Z6270 u116 116),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3163,Z7150,Z3163,Z3163⟩⟩,⟨⟨(R u77 Z761 77),Z4953,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1603 96),Z5652,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),Z6532,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3382,Z7270,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z266,Z3675,Z7587,Z266⟩,⟨Z1162,Z5064,Z1162,Z1162⟩,⟨Z1944,Z5860,Z1944,Z1944⟩,⟨(R u119 Z2827 119),Z6931,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,Z7694,(R u65 Z447 65)⟩,⟨(R u82 Z1348 82),Z5271,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2121,(R Z6148 u116 116),Z2121,Z2121⟩,⟨Z3035,Z7055,Z3035,Z3035⟩⟩,⟨⟨(R Z617 u68 68),Z4898,(R Z7836 u116 116),(R Z617 u68 68)⟩,⟨(R u77 Z1500 77),Z5475,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2273 112),Z6418,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3210,Z7176,Z3210,Z3210⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4974,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u96 Z1648 96),Z5688,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2463 48),(R Z6608 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3428,Z7321,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3521,(R Z7347 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u82 Z1017 82),Z5001,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5723,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6661 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R Z299 u66 66),Z3759,(R Z7620 u116 116),(R Z299 u66 66)⟩,⟨(R u32 Z1218 32),Z5137,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u113 Z2928 113),Z6982,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,Z4760,Z7741,Z495⟩,⟨Z1394,Z5342,Z1394,Z1394⟩,⟨Z2171,Z6196,Z2171,Z2171⟩,⟨(R Z3099 u116 116),Z7106,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u77 Z669 77),Z4925,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u32 Z1533 32),Z5543,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7227,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 Z163 4),Z3566,(R Z7377 u116 116),(R u4 Z163 4)⟩,⟨(R Z1089 u81 81),Z5026,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1870 u68 68) u116 116),Z5785,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6889,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z335,Z3842,Z7642,Z335⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5189,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z6076,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7013,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z529,Z4804,Z7762,Z529⟩,⟨Z1412,Z5375,Z1412,Z1412⟩,⟨Z2192,Z6243,Z2192,Z2192⟩,⟨Z3138,Z7127,Z3138,Z3138⟩⟩,⟨⟨Z717,Z4941,Z717,Z717⟩,⟨(R u32 Z1574 32),Z5612,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z6506,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,Z7247,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3637,(R Z7572 u116 116),(R u65 Z233 65)⟩,⟨(R u82 Z1128 82),Z5048,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R Z1923 u97 97),Z5816,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2774,Z6910,Z2774,Z2774⟩⟩,⟨⟨Z382,Z3868,(R Z7673 u116 116),Z382⟩,⟨Z1313,Z5241,Z1313,Z1313⟩,⟨(R u112 Z2074 112),Z6106,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,Z7037,Z3006,Z3006⟩⟩,⟨⟨(R Z564 u67 67),Z4868,(R Z7818 u116 116),(R Z564 u67 67)⟩,⟨(R u96 Z1457 96),Z5442,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u99 Z2233 99),Z6276,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3181,Z7156,Z3181,Z3181⟩⟩,⟨⟨(R u77 Z766 77),Z4960,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1607 96),Z5662,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R Z6548 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3394,Z7276,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z271,Z3697,Z7592,Z271⟩,⟨(R u119 Z1181 119),Z5072,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1955,Z5864,Z1955,Z1955⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6963,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z459,Z3886,(R Z7706 u116 116),Z459⟩,⟨Z1356,Z5277,Z1356,Z1356⟩,⟨(R Z2134 u97 97),Z6158,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3044,Z7060,Z3044,Z3044⟩⟩,⟨⟨(R u77 Z648 77),Z4903,Z7846,(R u77 Z648 77)⟩,⟨(R u77 Z1506 77),Z5479,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2280 112),(R Z6425 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,Z7181,Z3234,Z3234⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4979,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1652 96),Z5695,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),Z6622,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3434,(R Z7326 u116 116),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3455,Z7332,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u51 Z954 51),Z4985,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1657 96),Z5702,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R Z6630 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z282,Z3706,(R Z7606 u116 116),Z282⟩,⟨(R u119 Z1189 119),Z5089,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1963,Z5869,Z1963,Z1963⟩,⟨Z2840,Z6969,Z2840,Z2840⟩⟩,⟨⟨Z474,Z4740,Z7713,Z474⟩,⟨Z1371,Z5297,Z1371,Z1371⟩,⟨Z2144,Z6166,Z2144,Z2144⟩,⟨(R Z3051 u115 115),Z7066,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u77 Z654 77),Z4909,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u77 Z1511 77),Z5498,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2295,Z6438,Z2295,Z2295⟩,⟨(R u119 Z3251 119),Z7187,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3528,Z7355,(R u4 Z148 4)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5013,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u99 Z1796 99),Z5747,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u51 Z2635 51),(R Z6672 u116 116),(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z309,Z3764,Z7626,Z309⟩,⟨(R u96 Z1235 96),Z5156,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u99 Z2004 99),Z6040,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u113 Z2937 113),Z6990,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z506 u66 66),Z4769,(R Z7748 u116 116),(R Z506 u66 66)⟩,⟨Z1400,Z5353,Z1400,Z1400⟩,⟨Z2179,(R Z6210 u116 116),Z2179,Z2179⟩,⟨(R Z3104 u116 116),(R Z7112 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z694 u13 13),Z4930,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1548 96),Z5549,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z6474,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,Z7233,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3613,(R Z7383 u116 116),(R u1 Z200 1)⟩,⟨Z1095,Z5033,Z1095,Z1095⟩,⟨(R (R Z1894 u33 33) u53 53),Z5801,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2726 113),(R Z6895 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3852,Z7650,(R Z348 u67 67)⟩,⟨Z1287,Z5196,Z1287,Z1287⟩,⟨(R u48 Z2047 48),Z6082,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,Z7019,Z2985,Z2985⟩⟩,⟨⟨(R Z538 u9 9),Z4824,Z7798,(R Z538 u9 9)⟩,⟨(R u32 Z1426 32),Z5389,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,Z6252,Z2205,Z2205⟩,⟨Z3151,Z7134,Z3151,Z3151⟩⟩,⟨⟨Z743,Z4946,Z743,Z743⟩,⟨(R u32 Z1580 32),Z5638,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z6514,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,Z7254,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z249,Z3661,Z7578,Z249⟩,⟨(R u82 Z1139 82),Z5053,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1930,Z5842,Z1930,Z1930⟩,⟨(R Z2782 u114 114),Z6916,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z405 u68 68),Z3873,Z7685,(R Z405 u68 68)⟩,⟨(R Z1332 u18 18),Z5255,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6126,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3017 51),Z7045,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u4 Z574 4),Z4876,Z7825,(R u4 Z574 4)⟩,⟨Z1479,Z5464,Z1479,Z1479⟩,⟨(R u48 Z2247 48),Z6290,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3192,(R Z7162 u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4967,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z5671,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),Z6562,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3417,(R Z7282 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3462,(R Z7337 u116 116),(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,Z4994,Z967,Z967⟩,⟨Z1730,Z5710,Z1730,Z1730⟩,⟨(R u112 Z2482 112),Z6642,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z289,Z3718,Z7611,Z289⟩,⟨(R u119 Z1193 119),Z5106,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1969,Z5883,Z1969,Z1969⟩,⟨Z2866,Z6974,Z2866,Z2866⟩⟩,⟨⟨(R Z481 u9 9),Z4745,(R Z7720 u116 116),(R Z481 u9 9)⟩,⟨Z1375,Z5307,Z1375,Z1375⟩,⟨Z2158,Z6182,Z2158,Z2158⟩,⟨Z3056,Z7097,Z3056,Z3056⟩⟩,⟨⟨(R u77 Z659 77),Z4915,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1520 32),Z5503,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,Z6446,Z2312,Z2312⟩,⟨(R u119 Z3255 119),Z7219,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3553,Z7360,(R u4 Z154 4)⟩,⟨Z1070,Z5017,Z1070,Z1070⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5751,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z2645,Z6704,Z2645,Z2645⟩⟩,⟨⟨Z319,Z3817,Z7633,Z319⟩,⟨(R u96 Z1242 96),Z5164,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z6056,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨Z2958,(R Z6995 u116 116),Z2958,Z2958⟩⟩,⟨⟨(R Z511 u66 66),Z4778,Z7753,(R Z511 u66 66)⟩,⟨Z1404,Z5362,Z1404,Z1404⟩,⟨Z2183,Z6224,Z2183,Z2183⟩,⟨Z3115,Z7118,Z3115,Z3115⟩⟩,⟨⟨(R u77 Z703 77),Z4934,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1558 96),Z5586,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),Z6486,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,Z7238,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3617,Z7390,(R u1 Z213 1)⟩,⟨Z1104,Z5039,Z1104,Z1104⟩,⟨Z1900,Z5809,Z1900,Z1900⟩,⟨Z2750,Z6900,Z2750,Z2750⟩⟩,⟨⟨Z353,Z3856,Z7662,Z353⟩,⟨(R Z1301 u81 81),Z5212,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2061 112),Z6093,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2994 u114 114),(R Z7024 u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z550,Z4844,(R Z7803 u116 116),Z550⟩,⟨(R u96 Z1444 96),Z5411,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2217 99),Z6266,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3156,(R Z7146 u116 116),Z3156,Z3156⟩⟩,⟨⟨(R Z747 u13 13),Z4950,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1600 96),Z5647,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z6526,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,(R Z7266 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z262,Z3668,Z7583,Z262⟩,⟨Z1149,Z5057,Z1149,Z1149⟩,⟨Z1937,Z5852,Z1937,Z1937⟩,⟨(R u119 Z2821 119),Z6924,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7690,(R u65 Z441 65)⟩,⟨(R u82 Z1341 82),Z5262,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2112,Z6140,Z2112,Z2112⟩,⟨Z3028,Z7050,Z3028,Z3028⟩⟩,⟨⟨(R Z613 u68 68),Z4895,Z7832,(R Z613 u68 68)⟩,⟨Z1497,Z5472,Z1497,Z1497⟩,⟨(R u48 Z2259 48),Z6408,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3206,Z7171,Z3206,Z3206⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4971,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z5680,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),Z6602,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3424,Z7291,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3506,Z7343,(R u1 Z44 1)⟩,⟨Z989,Z4998,Z989,Z989⟩,⟨(R (R Z1736 u33 33) u50 50),Z5715,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z6650,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3735,Z7616,(R Z296 u66 66)⟩,⟨(R u32 Z1210 32),Z5129,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1974,Z5934,Z1974,Z1974⟩,⟨(R u113 Z2921 113),Z6979,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4754,Z7730,Z488⟩,⟨Z1385,Z5328,Z1385,Z1385⟩,⟨Z2167,Z6190,Z2167,Z2167⟩,⟨Z3078,Z7102,Z3078,Z3078⟩⟩,⟨⟨(R u77 Z666 77),Z4922,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u32 Z1530 32),Z5511,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u77 Z2339 77),Z6454,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7224,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3560,Z7372,(R u4 Z160 4)⟩,⟨Z1077,Z5021,Z1077,Z1077⟩,⟨(R Z1839 u35 35),Z5778,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2712 113),Z6884,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z323,Z3828,Z7638,Z323⟩,⟨Z1254,Z5185,Z1254,Z1254⟩,⟨(R u119 (R u99 Z2020 99) 119),Z6064,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7000,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z4798,(R Z7758 u116 116),Z519⟩,⟨Z1409,Z5368,Z1409,Z1409⟩,⟨Z2187,Z6232,Z2187,Z2187⟩,⟨(R (R Z3131 u53 53) u57 57),Z7123,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z707 77),Z4938,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1570,Z5601,Z1570,Z1570⟩,⟨(R u112 Z2376 112),Z6494,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,Z7243,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3632,Z7568,(R u65 Z227 65)⟩,⟨(R u82 Z1122 82),Z5045,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R Z1919 u97 97),Z5813,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6906,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u4 Z365 4),Z3861,Z7668,(R u4 Z365 4)⟩,⟨Z1307,Z5235,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z6100,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,Z7034,Z2999,Z2999⟩⟩,⟨⟨(R Z559 u67 67),Z4853,Z7815,(R Z559 u67 67)⟩,⟨(R u96 Z1451 96),Z5417,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u99 Z2230 99),(R Z6271 u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3167,(R Z7152 u116 116),Z3167,Z3167⟩⟩,⟨⟨(R u77 Z762 77),Z4956,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1604 96),Z5653,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z6538,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,Z7271,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z267,Z3677,Z7589,Z267⟩,⟨Z1175,Z5065,Z1175,Z1175⟩,⟨Z1946,Z5861,Z1946,Z1946⟩,⟨(R u119 Z2828 119),Z6959,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z3883,Z7695,(R u77 (R u65 Z449 65) 77)⟩,⟨(R u82 Z1350 82),Z5272,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2130 u97 97),Z6150,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3037,Z7056,Z3037,Z3037⟩⟩,⟨⟨(R u77 Z645 77),Z4900,(R Z7840 u116 116),(R u77 Z645 77)⟩,⟨Z1501,Z5476,Z1501,Z1501⟩,⟨(R u112 Z2274 112),Z6420,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,Z7177,Z3211,Z3211⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4976,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u96 Z1649 96),Z5692,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),Z6610,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3430,Z7322,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3522,Z7348,(R u1 Z99 1)⟩,⟨(R (R Z1040 u68 68) u116 116),Z5002,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5724,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6664 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z300,Z3760,(R Z7621 u116 116),Z300⟩,⟨(R u32 Z1219 32),Z5138,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1981,Z6034,Z1981,Z1981⟩,⟨(R u113 Z2930 113),Z6985,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z497,Z4761,(R Z7742 u116 116),Z497⟩,⟨Z1395,Z5344,Z1395,Z1395⟩,⟨Z2172,Z6202,Z2172,Z2172⟩,⟨(R Z3100 u116 116),Z7107,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u77 Z670 77),Z4926,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u32 Z1534 32),Z5544,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,Z6466,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7228,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3572,Z7378,(R u4 Z164 4)⟩,⟨(R Z1090 u81 81),Z5028,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1871,Z5787,Z1871,Z1871⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6890,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z336,Z3847,Z7644,Z336⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5191,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R Z6077 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2976,Z7014,Z2976,Z2976⟩⟩,⟨⟨Z531,Z4805,Z7766,Z531⟩,⟨Z1413,Z5376,Z1413,Z1413⟩,⟨Z2193,Z6244,Z2193,Z2193⟩,⟨Z3141,Z7129,Z3141,Z3141⟩⟩,⟨⟨Z723,Z4942,Z723,Z723⟩,⟨(R u32 Z1575 32),Z5616,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z6508,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,Z7249,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3639,Z7573,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1131,Z5049,Z1131,Z1131⟩,⟨Z1924,Z5832,Z1924,Z1924⟩,⟨Z2775,(R Z6911 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R Z400 u68 68),Z3869,(R Z7675 u116 116),(R Z400 u68 68)⟩,⟨Z1317,Z5249,Z1317,Z1317⟩,⟨(R u112 Z2076 112),Z6108,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u51 Z3007 51),Z7040,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z565,Z4869,(R Z7820 u116 116),Z565⟩,⟨(R u96 Z1458 96),Z5453,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u99 Z2235 99),Z6282,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3182,Z7157,Z3182,Z3182⟩⟩,⟨⟨Z775,Z4961,Z775,Z775⟩,⟨(R u96 Z1608 96),Z5665,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),Z6550,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3395,Z7277,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z272,Z3699,Z7594,Z272⟩,⟨(R u119 Z1184 119),Z5074,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1956,Z5865,Z1956,Z1956⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6964,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z470,Z4733,Z7707,Z470⟩,⟨Z1360,Z5279,Z1360,Z1360⟩,⟨(R Z2135 u97 97),Z6159,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3046 u115 115),Z7061,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u77 Z650 77),Z4904,Z7848,(R u77 Z650 77)⟩,⟨Z1507,Z5480,Z1507,Z1507⟩,⟨(R u112 Z2281 112),(R Z6426 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),(R Z7182 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z936,Z4981,Z936,Z936⟩,⟨(R u96 Z1653 96),Z5696,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),Z6624,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3437,Z7327,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41869 ok41869)
