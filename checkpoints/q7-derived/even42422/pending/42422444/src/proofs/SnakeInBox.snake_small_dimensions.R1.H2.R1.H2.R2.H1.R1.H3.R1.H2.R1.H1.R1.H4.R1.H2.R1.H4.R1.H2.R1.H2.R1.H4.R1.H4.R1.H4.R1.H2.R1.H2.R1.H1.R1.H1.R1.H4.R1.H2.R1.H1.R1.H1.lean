import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s31922 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3228021) (lf 945863681135755332) (lf 1138823)) (node (lf 97318524477583) (lf 8043618180232095678508) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 111061479538730) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896979) (lf 1044913185855029262) (lf 7986896979) (lf 7986896979))) (node (node (lf 43433863667727) (lf 9297843639466133225488) (lf 9076843034835289964626) (lf 43433863667727)) (node (lf 12416639129) (lf 8855419040162426601526) (lf 12416639129) (lf 12416639129)) (node (lf 16443416773) (lf 15570575464) (lf 16443416773) (lf 16443416773)) (node (lf 68727731871803) (lf 1098956382189486094) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14698143901) (lf 8855193843688383250456) (lf 14698143901) (lf 14698143901)) (node (lf 1564833) (lf 9372026973210245202010) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 891787497708011528) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 1126034055449444374) (lf 3178765) (lf 3178765))) (node (node (lf 100616656707719) (lf 7379481342685233922078) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614661) (lf 1157559254048997388) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 1098955282677153804) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 9224317884044176670758) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989886728896521) (lf 3277179) (lf 7748542346939895201862) (lf 1188989886728896521)) (node (lf 11879702701) (lf 9298276000423524368428) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 1157536168062566468) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 7453232281387094294542) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7600842271574581174406) (lf 7895918111459421437968) (lf 9224471042715391262824) (lf 7600842271574581174406)) (node (lf 16845889723) (lf 9298077857433082495048) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061571270) (lf 17249026170) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 91266713174038) (lf 2072701) (lf 2072701))) (node (node (lf 1279072875734892573) (lf 7600896311467144855576) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1728707) (lf 630578723279699976) (lf 1728707) (lf 1728707)) (node (lf 6376087631) (lf 891787500258377736) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 11006197796) (lf 3424537) (lf 3424537))) (node (node (lf 57727649128485) (lf 7379472340983537303592) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 88520216379406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 945832893065019404) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490121) (lf 13153894442) (lf 3490121) (lf 3490121)))) (node (node (node (lf 900812294652559497) (lf 878287699444989976) (lf 1098987168515063878) (lf 900812294652559497)) (node (lf 64325255864357) (lf 8855401021365870575662) (lf 64325255864357) (lf 64325255864357)) (node (lf 63227757764691) (lf 141300532609094) (lf 63227757764691) (lf 63227757764691)) (node (lf 13798732086666477846614) (lf 7305793436785970806798) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 7674638256168252850316) (lf 9150485859658302554128) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091067) (lf 9371900864724097204300) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 6051171642093026263048) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 107759387836438) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270367) (lf 7600770212876601507868) (lf 270367) (lf 270367)) (node (lf 1026937276964839618) (lf 945830694041690120) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 778273) (lf 1044909887589253128) (lf 778273) (lf 778273)) (node (lf 3326245) (lf 9002920925262728740900) (lf 3326245) (lf 3326245))) (node (node (lf 6789194545579406164104) (lf 8043618178033072422952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058123378647646346) (lf 1318934) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255283307) (lf 108861046964236) (lf 8255283307) (lf 8255283307)) (node (lf 3359067) (lf 1098989367538040874) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112709673787531) (lf 1144021519950659638) (lf 127556905664586) (lf 112709673787531)) (node (lf 65425170161703) (lf 9298086853637220974644) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544200349672429731908) (lf 1126010968322555978) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528440295481) (lf 8560199055398266290190) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 30238650343447) (lf 6346391613663047041048) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 9298276019115222040654) (lf 17114325179) (lf 17114325179)) (node (lf 14832853195) (lf 945830694041600008) (lf 14832853195) (lf 14832853195)) (node (lf 2105585) (lf 13556596758) (lf 2105585) (lf 2105585))) (node (node (lf 125905692598437) (lf 7896044218846057807900) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093634) (lf 738678858970333196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777873) (lf 7453124193896525578252) (lf 1777873) (lf 1777873)) (node (lf 3359023) (lf 1044926379994726438) (lf 3359023) (lf 3359023))) (node (node (lf 59926403915789) (lf 9150512894450206359592) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 141298250907684) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314407980) (lf 1044912086612508684) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178857) (lf 137447141638186) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 9597689991) (lf 3162487) (lf 9224317900536851087428) (lf 9597689991)) (node (lf 104465417232526) (lf 9150503889449974857772) (lf 104465417232526) (lf 104465417232526)) (node (lf 122609439694991) (lf 115457378631722) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528306159701) (lf 1125977980355657742) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 87420906365067) (lf 6862891436130552741904) (lf 1108000964973789266) (lf 87420906365067)) (node (lf 16711622837) (lf 9372080996614564446262) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 884769) (lf 47834326425623) (lf 47834326425623)) (node (lf 114248139091603013227069530) (lf 137448483930126) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 12550660235) (lf 7822194189957278826520) (lf 12550660235) (lf 12550660235)) (node (lf 1548449) (lf 9298276037806919712880) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 74774038790152) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535))) (node (node (lf 819750800968704134) (lf 7527091324072197799966) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107132035271) (lf 738678859104550926) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 7305649320498383061004) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 1098969576329019430) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 9002920943954426413126) (lf 110510650499207)) (node (lf 11879686313) (lf 7896026214343152943150) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 141300398391364) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 9076545759876487626766) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 82209907429036952849072140) (lf 8855193839290336739344) (lf 16778215532) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 8043744296414825070664) (lf 4094124085) (lf 4094124085)) (node (lf 1108007568621101254) (lf 1157562559563251828) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727329366109) (lf 108856349114390) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1548445) (lf 9371864807339775852568) (lf 1548445) (lf 1548445)) (node (lf 1459212463857270853) (lf 88519813021704) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 7748542312855034740744) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 7748515306650433257508) (lf 3391773) (lf 3391773))) (node (node (lf 89464347826477860678565896) (lf 9371720700947792756776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50033081294923) (lf 9530515470) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551554600) (lf 1098955282677317644) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3244363) (lf 909835981346619434) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1171595) (lf 878304192119652376) (lf 135253218738246) (lf 1171595)) (node (lf 12416622757) (lf 9298140893534214635566) (lf 12416622757) (lf 12416622757)) (node (lf 7718232147) (lf 1157559257941311558) (lf 7718232147) (lf 7718232147)) (node (lf 136905775308983) (lf 882783599538503694) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147990681) (lf 9372026932528314974224) (lf 12147990681) (lf 12147990681)) (node (lf 12684992669) (lf 9150566957436944203852) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 7453124191697502322696) (lf 14564270233) (lf 14564270233)) (node (lf 1153061709118619838) (lf 1126007667169984534) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1319071) (lf 9297870667660967264284) (lf 1319071) (lf 1319071)) (node (lf 1468220762757857351) (lf 1044923633363648520) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729121) (lf 9127690248) (lf 729121) (lf 729121)) (node (lf 3309863) (lf 9076743930354720194596) (lf 3309863) (lf 3309863))) (node (node (lf 32438747504683) (lf 9371783751342576058408) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688581) (lf 141303753916438) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255266859) (lf 8560199054298754662412) (lf 8255266859) (lf 8255266859)) (node (lf 3408225) (lf 115455969345578) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479126669) (lf 1135043458626453624) (lf 1098989367538319434) (lf 112710479126669)) (node (lf 16577405111) (lf 8855337975369133785142) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771155) (lf 115459526328402) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955257345633878072) (lf 9224281842053018107918) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5838725143) (lf 6862900447727854010392) (lf 5838725143) (lf 5838725143)) (node (lf 17114325167) (lf 9372026969911710318676) (lf 17114325167) (lf 17114325167)) (node (lf 14967070931) (lf 1098953083653898248) (lf 14967070931) (lf 14967070931)) (node (lf 3318163) (lf 14093533206) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682631073957) (lf 9371864809538799108124) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489704943750) (lf 882782497342234636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1712289) (lf 9002650696090946486284) (lf 1712289) (lf 1712289)) (node (lf 3506485) (lf 1125991174495354918) (lf 3506485) (lf 3506485))) (node (node (lf 103915460010125) (lf 9298122875837170237480) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769924) (lf 17248321572) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722695761) (lf 1098955282677858316) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244397) (lf 1108019656671526954) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 13355835527) (lf 3408249) (lf 9224416979728653418564) (lf 13355835527)) (node (lf 3288719405) (lf 8855364991469339918380) (lf 3288719405) (lf 3288719405)) (node (lf 936862535504150670) (lf 2105386) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867093) (lf 7453223274187839537166) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198713999) (lf 7895909104260166680592) (lf 137453047332946) (lf 113811198713999)) (node (lf 1531963) (lf 9150548933142830039098) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215052822) (lf 141303753916524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067163835) (lf 747687700647411734) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 102265185861770) (lf 7379481339386699038744) (lf 102265185861770) (lf 102265185861770)) (node (lf 2105529) (lf 17247322145) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 1125974681820938248) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 9002758795676143108132) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981531652230) (lf 7822257243650597011486) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035269) (lf 1157532865903755278) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 7231871351402665394188) (lf 15638257831) (lf 15638257831)) (node (lf 3162439) (lf 137450094542886) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 115462009143366) (lf 92919001391241)) (node (lf 16174686377) (lf 8855337970971087274030) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 1157560357318737988) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 909805195020812302) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015053) (lf 7527046280379342618640) (lf 135256305746036) (lf 97316511015053)) (node (lf 4094074909) (lf 9371909869724328706120) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 630578717441228808) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 7248101398) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14832345229) (lf 9372080980121890029592) (lf 14832345229) (lf 14832345229)) (node (lf 117111747322053) (lf 747686057956655112) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 9002920909869565952008) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 7748524313849688014884) (lf 3522845) (lf 3522845))) (node (node (lf 128104447402149) (lf 8855220874082240544808) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246157188972619) (lf 2818842646) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 128108474212521) (lf 7748515293456293724172) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359055) (lf 13288128554) (lf 3359055) (lf 3359055)))) (node (node (node (lf 24740957921293) (lf 963877533110681628) (lf 9224480031222948347974) (lf 24740957921293)) (node (lf 1548469) (lf 9298276001523035996206) (lf 1548469) (lf 1548469)) (node (lf 981902380739748034) (lf 1157540566511796298) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1144050661371723958) (lf 9224254820455253835790) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12080873624) (lf 6346382606463792283672) (lf 12080873624) (lf 12080873624)) (node (lf 8523341883) (lf 9298276018015710412876) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978123) (lf 78074452492296) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105473) (lf 108858899480598) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 17248092168) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 135249057988616) (lf 1827033) (lf 1827033)) (node (lf 3506473) (lf 1098968476817391652) (lf 3506473) (lf 3506473))) (node (node (lf 1342130966965370923) (lf 8043681228427855724584) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 59928551710733) (lf 141298250367012) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 9076707888363561631756) (lf 68726792478797) (lf 68726792478797)) (node (lf 3514795) (lf 1126015363751493674) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918820095555379338) (lf 6198790635077291409424) (lf 135253487173706) (lf 918820095555379338)) (node (lf 1107989974287311014) (lf 7896134305132256542774) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832804051) (lf 14093918290) (lf 14832804051) (lf 14832804051)) (node (lf 9445854497302006923448) (lf 9002956941965119864846) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330573028833030774806) (lf 7822131139562495524888) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 499745) (lf 9150566962934502342742) (lf 499745) (lf 499745)) (node (lf 14698569931) (lf 8560027915313891016712) (lf 14698569931) (lf 14698569931)) (node (lf 3482023) (lf 127550597431318) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 9372080982320913285148) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 909815644810723340) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 747674506507763724) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 9076680881059448520742) (lf 3473723) (lf 3473723))) (node (node (lf 103365905588364) (lf 9372026945722454507560) (lf 103365905588364) (lf 103365905588364)) (node (lf 990904631520952460) (lf 1157552658723962918) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161131920359472) (lf 137448349712396) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3375473) (lf 891820485607211076) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 22541666230281) (lf 3506553) (lf 135253084520516) (lf 22541666230281)) (node (lf 7583703085) (lf 9298140892434703007788) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 137447141097505) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250681396) (lf 9002749776382260445198) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6420178585566483398790) (lf 6346391609265000529936) (lf 15570141288) (lf 6420178585566483398790)) (node (lf 1548475) (lf 9298276008120105762874) (lf 1548475) (lf 1548475)) (node (lf 122609976631495) (lf 17248977012) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663447738) (lf 1107975676205760534) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 119859250970762) (lf 8855220865286147522584) (lf 119859250970762) (lf 119859250970762)) (node (lf 9445588753034933305504) (lf 17247862817) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 9224254817156718952456) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 909817289648717860) (lf 3522833) (lf 3522833))) (node (node (lf 22542605918217) (lf 8043744273325080887326) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 945844441963970574) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108013067185733798) (lf 91268860657676) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3293511) (lf 891820483057057834) (lf 3293511) (lf 3293511)))) (node (node (node (lf 756688309946753158) (lf 3506559) (lf 127556637229126) (lf 756688309946753158)) (node (lf 1491124) (lf 8855364992568851546158) (lf 1491124) (lf 1491124)) (node (lf 14027399313) (lf 945864784204152902) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 9529802766) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697043081) (lf 7527055287578597376016) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107741) (lf 9298276015816687157320) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 630578721870413832) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609204125884) (lf 137447141097494) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10551960982613844549646) (lf 6641539521041959993372) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8412670172896167502018) (lf 891787497707937800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038111) (lf 115457848393736) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 9002902910864219226148) (lf 3195173) (lf 3195173))) (node (node (lf 128105521160359) (lf 8855256902879259574312) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314784459) (lf 141301337702422) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150634525732254580904) (lf 7453376395475658784780) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424597) (lf 945866977925742634) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1207006484530069517) (lf 878296495940796446) (lf 9002956974950468698186) (lf 1207006484530069517)) (node (lf 2007221) (lf 7527172400960118521908) (lf 2007221) (lf 2007221)) (node (lf 1744981) (lf 13557309514) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 108861181181966) (lf 2039929) (lf 2039929))) (node (node (lf 14228553884) (lf 7600761203478323494936) (lf 14228553884) (lf 14228553884)) (node (lf 8523341871) (lf 9371909873022863589454) (lf 8523341871) (lf 8523341871)) (node (lf 12765696389844770185298) (lf 74769609441288) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056881) (lf 1126008766681628694) (lf 1056881) (lf 1056881))) (node (node (lf 160532187643941) (lf 7895990175650529263644) (lf 160532187643941) (lf 160532187643941)) (node (lf 118210990497927) (lf 639588115115261964) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810649) (lf 9224479997138087886856) (lf 1810649) (lf 1810649)) (node (lf 3244331) (lf 9224471005331995918372) (lf 3244331) (lf 3244331))) (node (node (lf 59926403964965) (lf 9150503887250951602216) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 1157536165915082788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 115458116829196) (lf 68727060930605) (lf 68727060930605)) (node (lf 3228003) (lf 1108013059601661994) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1171471) (lf 7526956208386795044880) (lf 9224480033421971603530) (lf 1171471)) (node (lf 8120639529) (lf 8043744286519220420662) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 1157560358258262098) (lf 14564368581) (lf 14564368581)) (node (lf 69827377979483) (lf 9003056021156922195982) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14563877001) (lf 9297870665461944008728) (lf 14563877001) (lf 14563877001)) (node (lf 96718788214909369626001440) (lf 9372062999808240975958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 7748380183268449107976) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 16375513110) (lf 3178761) (lf 3178761))) (node (node (lf 161631833489447) (lf 7379472335485979164702) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259970569) (lf 141296640294924) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 945832893064855564) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 9076707902657212792870) (lf 3375425) (lf 3375425))) (node (node (lf 26941189349415) (lf 7527055302971760164908) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104534087) (lf 1157562554328760358) (lf 52232104534087) (lf 52232104534087)) (node (lf 7986913395) (lf 78068144324622) (lf 7986913395) (lf 7986913395)) (node (lf 3482023) (lf 7748542345840383574084) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1597575) (lf 3277173) (lf 115461874925636) (lf 1597575)) (node (lf 855780697969049742) (lf 7527172396562072010796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 141300800765994) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332435) (lf 78072573509646) (lf 8255332435) (lf 8255332435))) (node (node (lf 1216014782356914191) (lf 9371630615761105649680) (lf 9224416987425234813010) (lf 1216014782356914191)) (node (lf 16711622839) (lf 9150666024534118629430) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 17248878696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243696219) (lf 1125977980356362254) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 12550643851) (lf 6420241640352802766872) (lf 12550643851) (lf 12550643851)) (node (lf 2105535) (lf 9298276025712291807322) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 909801896485928968) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 1126035154961088534) (lf 3244301) (lf 3244301))) (node (node (lf 127005875314855) (lf 7527055295275178770462) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125765) (lf 78067540344846) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 1107962482066112524) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 1044926380263669798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728962057) (lf 3342715) (lf 8560199086184591867974) (lf 1188989886728962057)) (node (lf 11879702697) (lf 9372062976718496792620) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 945863684692525124) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 747675610717143054) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7600842271574514024582) (lf 9297870661063897497616) (lf 9224480049914646020200) (lf 7600842271574514024582)) (node (lf 16845889723) (lf 9371864833728054919240) (lf 16845889723) (lf 16845889723)) (node (lf 999917878962176198) (lf 1157560360539963508) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727732084845) (lf 11140382742) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164998020239958028) (lf 7896044216647034552344) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 1157502079175065608) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 108860778528776) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 1098968476816850980) (lf 3473689) (lf 3473689))) (node (node (lf 31338833158153) (lf 8855211866882985787432) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 141296774512654) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 1044912086343565324) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539273) (lf 1098986069003108394) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9597722763) (lf 878288798956634136) (lf 1107994367904022598) (lf 9597722763)) (node (lf 64325524299813) (lf 9150548926545760272430) (lf 64325524299813) (lf 64325524299813)) (node (lf 6107603027) (lf 13288128545) (lf 6107603027) (lf 6107603027)) (node (lf 13798705064518622036022) (lf 7453367389375915655182) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 7674638256168252850312) (lf 7600977371862391160848) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 8855401037858544992332) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 639585916695986184) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893577273406) (lf 13153894422) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270365) (lf 7895918118056491204636) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 945844441561317384) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 127552476479496) (lf 761937) (lf 761937)) (node (lf 3162407) (lf 945846088949710884) (lf 3162407) (lf 3162407))) (node (node (lf 8560118009301034123428) (lf 8855274917277769089064) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058124478159274122) (lf 2105366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 9002902897670079692812) (lf 7315742795) (lf 7315742795)) (node (lf 3490139) (lf 1107996566926999594) (lf 3490139) (lf 3490139)))) (node (node (node (lf 112710479093899) (lf 1144026468625399884) (lf 9003056054142271029322) (lf 112710479093899)) (node (lf 65424633159703) (lf 8855419039062914973748) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 1157562556744679498) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528306077785) (lf 909805197302775822) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 47830836387863) (lf 6420178589958019465240) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 9372062995410194464846) (lf 12819292335) (lf 12819292335)) (node (lf 16846135515) (lf 1044909887320145928) (lf 16846135515) (lf 16846135515)) (node (lf 3187075) (lf 1107996566926999574) (lf 3187075) (lf 3187075))) (node (node (lf 125906229469349) (lf 7527172387765978988572) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 1157515273583230988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105561) (lf 7748272099076415275020) (lf 2105561) (lf 2105561)) (node (lf 3457327) (lf 91266713206822) (lf 3457327) (lf 3457327))) (node (node (lf 59927477723149) (lf 9298086847040151207976) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793849485) (lf 11006148641) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429734148749316948012) (lf 127552744914956) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3211625) (lf 16375513130) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 11208302727) (lf 3211639) (lf 127556503011396) (lf 11208302727)) (node (lf 855780697969049742) (lf 9298077842039919706156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439662223) (lf 10805411882) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528306159669) (lf 738668407033200654) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 87420906365063) (lf 7379400270195359711248) (lf 1126015363751706706) (lf 87420906365063)) (node (lf 12416524441) (lf 7896134307331279798330) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 1319020) (lf 65426781003799) (lf 65426781003799)) (node (lf 114248065300118170422165562) (lf 9076897040647423164430) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14698143883) (lf 7895981166252251250712) (lf 14698143883) (lf 14698143883)) (node (lf 2105533) (lf 9372063014101892137072) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 9127149576) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981531660455) (lf 7896026205547059920926) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614601) (lf 1157515273717448718) (lf 114912455614601) (lf 114912455614601)) (node (lf 1099005867796758692) (lf 7453223273088327909388) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260741) (lf 1107976775717978150) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92919001325703) (lf 3441021) (lf 9224281872839343685702) (lf 92919001325703)) (node (lf 11879686289) (lf 9150404811357684154414) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 13154656324) (lf 14027448521) (lf 14027448521)) (node (lf 1117027413064843444) (lf 9224119712466432475150) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 82209907429036952849072136) (lf 6420241635954756255760) (lf 1108019656671527020) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 8855401035659521736776) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568553951430) (lf 1157562559697469558) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 111055640805398) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1810589) (lf 8043744270026546003992) (lf 1810589) (lf 1810589)) (node (lf 178125984563269) (lf 141296371154952) (lf 178125984563269) (lf 178125984563269)) (node (lf 6375989279) (lf 8560199052099731406856) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 8560172045895129923620) (lf 3440925) (lf 3440925))) (node (node (lf 97318121824421) (lf 7379481348182792060968) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979623499) (lf 17248141326) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598065704) (lf 1125976880844193804) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293515) (lf 945864778902454314) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624270987) (lf 878288799225069596) (lf 137452242026566) (lf 13624270987)) (node (lf 1515701) (lf 9150666020136072118318) (lf 1515701) (lf 1515701)) (node (lf 7718264915) (lf 1157560357452955718) (lf 7718264915) (lf 7718264915)) (node (lf 140204310192311) (lf 107761669537806) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295474329) (lf 9372080975723843518480) (lf 14295474329) (lf 14295474329)) (node (lf 16980091053) (lf 9150666036628746534988) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 7748272096877392019464) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 909835981346619414) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319069) (lf 9371657643955939688476) (lf 1319069) (lf 1319069)) (node (lf 179225630408775) (lf 1157552656710696968) (lf 179225630408775) (lf 179225630408775)) (node (lf 663585) (lf 1098953083654602760) (lf 663585) (lf 663585)) (node (lf 3326247) (lf 127554355527716) (lf 3326247) (lf 3326247))) (node (node (lf 10994736881380318609451) (lf 7527172394363048755240) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 59928551710789) (lf 747687700647411745) (lf 59928551710789) (lf 59928551710789)) (node (lf 7181262891) (lf 909804097791148044) (lf 7181262891) (lf 7181262891)) (node (lf 3440993) (lf 14093533226) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552868493) (lf 1144052856904466556) (lf 1107996566927278154) (lf 112711552868493)) (node (lf 12819292327) (lf 9150485880549023481910) (lf 12819292327) (lf 12819292327)) (node (lf 14564368595) (lf 141301337915474) (lf 14564368595) (lf 14564368595)) (node (lf 136905775554793) (lf 8560235084195285319694) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 7379409281792660979736) (lf 5838921751) (lf 5838921751)) (node (lf 17114325151) (lf 9298276022413756923988) (lf 17114325151) (lf 17114325151)) (node (lf 14967070923) (lf 1125974681820774408) (lf 14967070923) (lf 14967070923)) (node (lf 3350935) (lf 1098993765584617494) (lf 3350935) (lf 3350935))) (node (node (lf 125355869667493) (lf 8855401011470265925660) (lf 125355869667493) (lf 125355869667493)) (node (lf 1646665) (lf 882794047046451212) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 9076437672385918910476) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359031) (lf 7748515307749944885286) (lf 3359031) (lf 3359031))) (node (node (lf 846773498580074636) (lf 9298140890235679752232) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8117504253868195217548) (lf 1157560355171254308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695729) (lf 1125976880844734476) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309933) (lf 1126034055449444394) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 13356032135) (lf 3424633) (lf 13154222148) (lf 13356032135)) (node (lf 3288719401) (lf 9298086849239174463532) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728590) (lf 134148203560993) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727597867061) (lf 7748371179367729233934) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198697611) (lf 8043483056850111528976) (lf 9076897078030818508882) (lf 113811198697611)) (node (lf 67624059232299) (lf 8855419042361449857082) (lf 67624059232299) (lf 67624059232299)) (node (lf 119311441748167) (lf 141304022384748) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 891802890870751254) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119857371906186) (lf 7600842268271616311320) (lf 119857371906186) (lf 119857371906186)) (node (lf 1450145) (lf 141300398063649) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 107761266884616) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 9224119724561060380708) (lf 3440913) (lf 3440913))) (node (node (lf 1384489) (lf 7600977379558972555294) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 891790796242821134) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 7748380185467472363532) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 9076897053841562697766) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187435657) (lf 3408255) (lf 9002956972751445442630) (lf 110511187435657)) (node (lf 16174686353) (lf 9150485876150976970798) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 1157562556342026308) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511283) (lf 945833992576647182) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 114908697059469) (lf 7600833256674315042832) (lf 137455329034356) (lf 114908697059469)) (node (lf 8389107765) (lf 9150666034429723279432) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 7453115184498247565320) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975676) (lf 344086) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1302559) (lf 6198817663272125448220) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1157516372826439688) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 9224281838754483224584) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 8560181053094384680996) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824393) (lf 9150368779262130241576) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410416455883) (lf 8657387542) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063176) (lf 107761535320076) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277139) (lf 1098987168514752554) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42333143965709) (lf 981891931620196380) (lf 8560235117180634153034) (lf 42333143965709)) (node (lf 16443220149) (lf 9372062977818008420398) (lf 16443220149) (lf 16443220149)) (node (lf 117661972979906) (lf 1157552661139882058) (lf 117661972979906) (lf 117661972979906)) (node (lf 1144050661371592886) (lf 7748524301755060109326) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14228357272) (lf 6420169582758764707864) (lf 14228357272) (lf 14228357272)) (node (lf 4228309039) (lf 9372062994310682837068) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905995) (lf 9002650693891923230728) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056895) (lf 13288128534) (lf 1056895) (lf 1056895))) (node (node (lf 29140078370853) (lf 7379481341585722294300) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 1157559253780561928) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827025) (lf 137448081276936) (lf 1827025) (lf 1827025)) (node (lf 3522857) (lf 134151425392676) (lf 3522857) (lf 3522857))) (node (node (lf 1417261) (lf 9298059825442386935848) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 882795691481792545) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 9224281840953506480140) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539297) (lf 127550597431338) (lf 3539297) (lf 3539297)))) (node (node (node (lf 918828891648401546) (lf 6346364587667236257808) (lf 137452510462026) (lf 918828891648401546)) (node (lf 8120639543) (lf 9150512902146787754038) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 17248698450) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854496202495295672) (lf 9076743918260092289038) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054252200188107210760) (lf 8043492068447412797464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466993) (lf 9150666042126304673878) (lf 466993) (lf 466993)) (node (lf 16846119123) (lf 90169080578056) (lf 16846119123) (lf 16846119123)) (node (lf 3514795) (lf 15570108438) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 6346436652957855711262) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 1157536164304470028) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 76968632696844) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 9224254833649393369126) (lf 3506491) (lf 3506491))) (node (node (lf 103365704188044) (lf 9298275998224501112872) (lf 103365704188044) (lf 103365704188044)) (node (lf 990906280989720716) (lf 141298385125414) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 111225898279994892218925104) (lf 9224470992137856385036) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3408241) (lf 108864805060676) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 40133852274697) (lf 3187075) (lf 137452107808836) (lf 40133852274697)) (node (lf 3288670225) (lf 9371927868729675431980) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 137449758998570) (lf 5436465229) (lf 5436465229)) (node (lf 13724918087124272185396) (lf 9224110705267177717774) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7600770206283894702214) (lf 6641539514444890226704) (lf 1108013059601694824) (lf 7600770206283894702214)) (node (lf 16845873339) (lf 9372062984415078187066) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068499) (lf 16510099574) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144052860663316666) (lf 1125990074983677974) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1286173) (lf 7527091320773662916632) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 2105377) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 7453376393276635529224) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 945846087204552740) (lf 3277079) (lf 3277079))) (node (node (lf 57727112241189) (lf 9372026940224896368670) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 1157540562485264398) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 882782497342308364) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 909834881834975274) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900803498022609030) (lf 3539327) (lf 9003056051943247773766) (lf 900803498022609030)) (node (lf 1523892) (lf 9150512897748741242926) (lf 1523892) (lf 1523892)) (node (lf 16174948497) (lf 945864782056669254) (lf 16174948497) (lf 16174948497)) (node (lf 69826975260759) (lf 1098956382188945422) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 114910844559501) (lf 7895990169053459496976) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685107381) (lf 9372062992111659581512) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 76974940848136) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 891820483057057814) (lf 2089087) (lf 2089087))) (node (node (lf 14966579343) (lf 6862900449926877265948) (lf 14966579343) (lf 14966579343)) (node (lf 954875284611965122) (lf 891787501667663880) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587343) (lf 9002956938666584981512) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 7748542328248197529636) (lf 3227941) (lf 3227941))) (node (node (lf 128104447402121) (lf 9150404808059149271080) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226456770) (lf 141302814277654) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9150666052579047833768) (lf 7748524300655548481548) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490133) (lf 1044946171204288554) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1207006484530167821) (lf 900827138461597726) (lf 9076743951245441122378) (lf 1207006484530167821)) (node (lf 16443154597) (lf 8855355988668131672116) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158341) (lf 17248632906) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 9002902898769591320590) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2080579607) (lf 7895909108658213191704) (lf 2080579607) (lf 2080579607)) (node (lf 12819325111) (lf 9150666037728258162766) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 882780298318888968) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105599) (lf 945866977925742614) (lf 2105599) (lf 2105599))) (node (node (lf 160532187676709) (lf 9371765730346996776988) (lf 160532187676709) (lf 160532187676709)) (node (lf 127007083520135) (lf 725157614727577612) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810641) (lf 639588114377064460) (lf 1810641) (lf 1810641)) (node (lf 3309867) (lf 882796790993469478) (lf 3309867) (lf 3309867))) (node (node (lf 59927477723179) (lf 9298077839840896450600) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912724082885) (lf 945846092506480676) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 9002956940865608237068) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260771) (lf 1126027458379579434) (lf 3260771) (lf 3260771)))) (node (node (node (lf 25840603766799) (lf 7895891089861657165840) (lf 1044950569519480914) (lf 25840603766799)) (node (lf 8120639513) (lf 8855401025763917086774) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 1126015366369067090) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979451) (lf 9076842997451894620174) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972878685320454280) (lf 6346436649659320827928) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564861) (lf 9372081014206750490710) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 747672312182259720) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 16509747222) (lf 3211529) (lf 3211529))) (node (node (lf 161631833538599) (lf 7527046288075924013086) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729796874249) (lf 9395511308) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 1044912086343401484) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 945847188461338662) (lf 3408193) (lf 3408193))) (node (node (lf 34637770743847) (lf 8855220876281263800364) (lf 34637770743847) (lf 34637770743847)) (node (lf 43435743043599) (lf 107762944606250) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 882783596853772302) (lf 8255348851) (lf 8255348851)) (node (lf 3506545) (lf 909834884116725828) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 1597579) (lf 3309941) (lf 9002956971651933814852) (lf 1597579)) (node (lf 104465417232550) (lf 9150485875051465343020) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609439695047) (lf 115454224187425) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 9529638926) (lf 2007157) (lf 2007157))) (node (node (lf 1216014783430656015) (lf 5829873768000938803216) (lf 14093746258) (lf 1216014783430656015)) (node (lf 12416622761) (lf 9372026953419035902006) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 1157559260223012968) (lf 1761367) (lf 1761367)) (node (lf 69827243696187) (lf 134149948997646) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 14698127499) (lf 6862963498122637312024) (lf 14698127499) (lf 14698127499)) (node (lf 1548473) (lf 9372063002007264231514) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 945830694041763848) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 747687700915863588) (lf 3293453) (lf 3293453))) (node (node (lf 127004935774343) (lf 7822203200455068467230) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 141296773808142) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1125976880844029964) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 127554489745446) (lf 3178821) (lf 3178821)))) (node (node (node (lf 84122371432583) (lf 3375485) (lf 909835983628353606) (lf 84122371432583)) (node (lf 11879702673) (lf 9372080991117006307372) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 1157540566109143108) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982748884) (lf 91268994875406) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1187857) (lf 6346436645261274316816) (lf 16375513196) (lf 1187857)) (node (lf 2056379) (lf 8855365006862502707272) (lf 2056379) (lf 2056379)) (node (lf 1108007568621101266) (lf 1126034055449444385) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727732019293) (lf 1125991174495322134) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478164998020239958028) (lf 8855274908481676066840) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 46734412161093) (lf 639585916092006408) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 9002902895471056437256) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 1125990074983727140) (lf 3490073) (lf 3490073))) (node (node (lf 57727112224777) (lf 9150359772062875484200) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 9529729038) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098120) (lf 76973062045708) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3162443) (lf 1107993268392067114) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155211) (lf 878296495538143256) (lf 1126008766681940038) (lf 1155211)) (node (lf 1387172460931514421) (lf 9298122879135705120814) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7718215763) (lf 13288874054) (lf 7718215763) (lf 7718215763)) (node (lf 13798732086116386258998) (lf 7748515294555805351950) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058205) (lf 9150548943038434689100) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 7231763262812585050120) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893308837950) (lf 1098986069003108374) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 270361) (lf 8855148809891132719132) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 945830697196208136) (lf 47834058006599) (lf 47834058006599)) (node (lf 761889) (lf 9003056017858387312648) (lf 761889) (lf 761889)) (node (lf 3211559) (lf 115459727441956) (lf 3211559) (lf 3211559))) (node (node (lf 8560118009301034123400) (lf 9150422822457658785832) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 134148203487254) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 9224263826554996965388) (lf 7315742763) (lf 7315742763)) (node (lf 3318163) (lf 1126010965704917034) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552835723) (lf 1135039060579942512) (lf 9224416983027188301898) (lf 112711552835723)) (node (lf 11437512784544570728470) (lf 9372026952319524274228) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 12544308438262711230532) (lf 1044950569250865185) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955258445950812216) (lf 111060204470286) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47832447000599) (lf 6641539518842936737816) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 9372081009808703979598) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 74774038626312) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 1126010965704917014) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 9150485866255372320796) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 88520081621004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1777825) (lf 639588120148426764) (lf 1777825) (lf 1777825)) (node (lf 3391797) (lf 11140415526) (lf 3391797) (lf 3391797))) (node (node (lf 90673421238059478307602444) (lf 8855401018067335692328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 11007172644) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845393964) (lf 9224416948942327840780) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3309929) (lf 16509747242) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 13355786375) (lf 3252619) (lf 9003056050843736145988) (lf 13355786375)) (node (lf 104465350049934) (lf 9371864818334892130348) (lf 104465350049934) (lf 104465350049934)) (node (lf 999913480378728646) (lf 17247862826) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 68727329415253) (lf 7231862345302922264590) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 113809185431687) (lf 7600761199080276983824) (lf 134154512400466) (lf 113809185431687)) (node (lf 16711622825) (lf 8855392020763685584954) (lf 16711622825) (lf 16711622825)) (node (lf 52232641372183) (lf 2105452) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204713140443) (lf 9224470993237368012814) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14698373279) (lf 8043555118842196099096) (lf 14698373279) (lf 14698373279)) (node (lf 1515697) (lf 9372081028500401651824) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 1098953083654062088) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 747687705345048612) (lf 3293455) (lf 3293455))) (node (node (lf 1035923583082487942) (lf 7379535385880762466334) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906183) (lf 141296773971982) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 7748371178268217606156) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 134151559610406) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110511187370119) (lf 3506557) (lf 8560235114981610897478) (lf 110511187370119)) (node (lf 16174686381) (lf 7600959373956556062766) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 17248583748) (lf 16174948559) (lf 16174948559)) (node (lf 1135041811574325428) (lf 882783596853936142) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 82209907429036952849055752) (lf 6715389541134645952528) (lf 1126034055449444460) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 9150548940839411433544) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 5239505895649074839560) (lf 5973401685) (lf 5973401685)) (node (lf 68727329235005) (lf 115454224187414) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12684861581) (lf 9372026936926361485336) (lf 12684861581) (lf 12684861581)) (node (lf 178126521434181) (lf 738678858701897736) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070935) (lf 909801898767892488) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 882795694166409252) (lf 3473693) (lf 3473693))) (node (node (lf 101716168335525) (lf 7600842277067709333544) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486246156383649867) (lf 1157559254183215118) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136904835915977) (lf 7305793435686459179020) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342667) (lf 1044943972181000234) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1663115) (lf 900827138327379996) (lf 9076897071433748742214) (lf 1663115)) (node (lf 16443187381) (lf 9298239972726016966702) (lf 16443187381) (lf 16443187381)) (node (lf 12470512453668972429395) (lf 1126008766681628705) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 135805189939383) (lf 9002893891570336563214) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14295670937) (lf 5829873772398985314328) (lf 14295670937) (lf 14295670937)) (node (lf 16980091037) (lf 9298239989218691383372) (lf 16980091037) (lf 16980091037)) (node (lf 1794139) (lf 8559928836122088685576) (lf 1794139) (lf 1794139)) (node (lf 1153061709118423230) (lf 945864778902454294) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1319065) (lf 7379472334386467536924) (lf 1319065) (lf 1319065)) (node (lf 179226167279687) (lf 141296371859464) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 1125974681821478920) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424553) (lf 9003056033251550101540) (lf 3424553) (lf 3424553))) (node (node (lf 1342130966160048171) (lf 7600959370658021179432) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 42336231399437) (lf 747687708901818404) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 111060070252556) (lf 16846250187) (lf 16846250187)) (node (lf 3473761) (lf 1098993765584617514) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112711552966797) (lf 5756068777307456864272) (lf 1126010965705195594) (lf 112711552966797)) (node (lf 16577454263) (lf 9371846809433940754486) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 14093533217) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641238713) (lf 945833994321805326) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10256777044239291973655) (lf 7526983234382605828120) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 516157) (lf 9372081013107238862932) (lf 516157) (lf 516157)) (node (lf 16846151899) (lf 738665108498317320) (lf 16846151899) (lf 16846151899)) (node (lf 3416479) (lf 1108000964973576214) (lf 3416479) (lf 3416479))) (node (node (lf 125356406538405) (lf 8855419025868775440412) (lf 125356406538405) (lf 125356406538405)) (node (lf 44535120453701) (lf 1157532865769537548) (lf 44535120453701) (lf 44535120453701)) (node (lf 942187) (lf 9224011624975863758860) (lf 942187) (lf 942187)) (node (lf 3359035) (lf 882796793678037030) (lf 3359035) (lf 3359035))) (node (node (lf 103365905588388) (lf 9371927866530652176424) (lf 103365905588388) (lf 103365905588388)) (node (lf 936861435992506508) (lf 891803990382395425) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577380161132188991568) (lf 134149814779916) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3342701) (lf 1126035154961088554) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 891803995215036551) (lf 3449251) (lf 1098986069003436100) (lf 891803995215036551)) (node (lf 3288719377) (lf 9298122878036193493036) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378695822) (lf 141303619682346) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727329169461) (lf 738668411462385678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911367) (lf 9371648630159615164432) (lf 9224471030620763357266) (lf 96217938911367)) (node (lf 67624193450027) (lf 9150566947541339553850) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804250415315) (lf 16375513121) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 945846087204503574) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119859250970780) (lf 7895990173451506008088) (lf 119859250970780) (lf 119859250970780)) (node (lf 2105521) (lf 141300800765985) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 9002893888271801679880) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 882795691481841700) (lf 3457297) (lf 3457297))) (node (node (lf 26940786663461) (lf 7896125284738862252062) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 909815644944941070) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 8560036924712169029644) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 9224471006431507546150) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110512261177481) (lf 3441023) (lf 9076743949046417866822) (lf 110512261177481)) (node (lf 12550856885) (lf 9298077843139431333934) (lf 12550856885) (lf 12550856885)) (node (lf 14027432081) (lf 1157536168196784198) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 1044913185855193102) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 97316511015049) (lf 8043555114444149587984) (lf 137455463252086) (lf 97316511015049)) (node (lf 4094009373) (lf 9298239987019668127816) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 7748263089678137262088) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 134148203560982) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636696838159) (lf 6346391615862070296604) (lf 34636696838159) (lf 34636696838159)) (node (lf 125908377215173) (lf 141296371318792) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038159) (lf 8560235080896750436360) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 891802893421166628) (lf 3490079) (lf 3490079))) (node (node (lf 128104984289447) (lf 9371756729744811786280) (lf 128104984289447) (lf 128104984289447)) (node (lf 129206509478091) (lf 108856349040662) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150666052579048063144) (lf 9002893890470824935436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293523) (lf 1107994367903711274) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42334217707533) (lf 1135014318951071772) (lf 945866979670638666) (lf 42334217707533)) (node (lf 1482917) (lf 9372080992216517935150) (lf 1482917) (lf 1482917)) (node (lf 119860996235458) (lf 111061479817290) (lf 119860996235458) (lf 119860996235458)) (node (lf 1117028512710705334) (lf 8560181040999756775438) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 116560313417880) (lf 7379400274593406222360) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228309023) (lf 9372081008709192351820) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 9076437670186895654920) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 1098987168514752534) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681447624741) (lf 7527055294175667142684) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113812943986823) (lf 1157560353292206088) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 9076897037348888281096) (lf 2105567) (lf 2105567)) (node (lf 3162411) (lf 135250937036836) (lf 3162411) (lf 3162411))) (node (node (lf 59926672416811) (lf 9371846801737359360040) (lf 59926672416811) (lf 59926672416811)) (node (lf 59929625468997) (lf 882795697723179044) (lf 59929625468997) (lf 59929625468997)) (node (lf 59930564993069) (lf 8560235083095773691916) (lf 59930564993069) (lf 59930564993069)) (node (lf 3162467) (lf 15570108458) (lf 3162467) (lf 3162467)))) (node (node (node (lf 918828892453707914) (lf 6420151563962208682000) (lf 9076897073632771997770) (lf 918828892453707914)) (node (lf 3825639465) (lf 9371873831031705026614) (lf 3825639465) (lf 3825639465)) (node (lf 14295916741) (lf 1098993768604794962) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 9224317870850037137422) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774792) (lf 8855148807692109463576) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 466977) (lf 9372026971011221946454) (lf 466977) (lf 466977)) (node (lf 16846119115) (lf 747672307753074696) (lf 16846119115) (lf 16846119115)) (node (lf 3547567) (lf 884758) (lf 3547567) (lf 3547567))) (node (node (lf 1324087980348211239) (lf 7379454321087469649950) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259986953) (lf 945844441829752844) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 882782497342144524) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 108862791794726) (lf 3522875) (lf 3522875))) (node (node (lf 846773498580074636) (lf 9372062974519473537064) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 11141390374) (lf 1695823) (lf 1695823)) (node (lf 140753663295664) (lf 9224479999337111142412) (lf 140753663295664) (lf 140753663295664)) (node (lf 3441009) (lf 9002902928456405270596) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 40134926016521) (lf 3219847) (lf 9224471022924181962820) (lf 40134926016521)) (node (lf 7583703081) (lf 9150666019036560490540) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 1157533969039278148) (lf 5436465225) (lf 5436465225)) (node (lf 13724936101522781667380) (lf 747675606287958030) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7600842263877932630150) (lf 7526983229984559317008) (lf 1126027458379612264) (lf 7600842263877932630150)) (node (lf 16845873339) (lf 8855355999663247949896) (lf 16845873339) (lf 16845873339)) (node (lf 135804116164807) (lf 17248993398) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135045110511911098) (lf 91262283989014) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1279055281669775372) (lf 9371765728147973521432) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1630403) (lf 141304022384673) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 7748524298456525225992) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 1044925280483098660) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241161) (lf 9372080983420424912926) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 1044913185855119374) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 891789696731267084) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424585) (lf 945863679390810154) (lf 3424585) (lf 3424585)))) (node (node (node (lf 900812294115631238) (lf 878287698908119056) (lf 9224416980828165046342) (lf 900812294115631238)) (node (lf 1523894) (lf 9298086850338686091310) (lf 1523894) (lf 1523894)) (node (lf 1728595) (lf 1157540566243360838) (lf 1728595) (lf 1728595)) (node (lf 69826975260727) (lf 1107963581577904142) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 114910844559497) (lf 9371765723749927010320) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685107373) (lf 9372081006510169096264) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 9002641686692668473352) (lf 16711885015) (lf 16711885015)) (node (lf 69827243728991) (lf 909834881834975254) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 999903581619609742) (lf 7379409283991684235292) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1026932878649893058) (lf 1157533965012746248) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14966972575) (lf 9076743914961557405704) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 909817291930681380) (lf 3260709) (lf 3260709))) (node (node (lf 97318121808009) (lf 9371765736944066543656) (lf 97318121808009) (lf 97318121808009)) (node (lf 8043708269824413548682) (lf 17247862806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150666052578913616040) (lf 8560181039900245147660) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3539285) (lf 111057922768938) (lf 3539285) (lf 3539285)))) (node (node (node (lf 86321394720907) (lf 918841536971112478) (lf 9224317903835385970762) (lf 86321394720907)) (node (lf 1499191) (lf 9150503893848021368884) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 1157559258209747018) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393785) (lf 9224263827654508593166) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691192343) (lf 8043483061248158040088) (lf 3691192343) (lf 3691192343)) (node (lf 12819325103) (lf 9298239990318203011150) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 891787497707847688) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 1044946171204288534) (lf 2105597) (lf 2105597))) (node (node (lf 1315079681447624741) (lf 7379535384781250838556) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393151111) (lf 1157503178955145228) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105565) (lf 6051171644292049518604) (lf 2105565) (lf 2105565)) (node (lf 3326251) (lf 891803990382428198) (lf 3326251) (lf 3326251))) (node (node (lf 59926403964941) (lf 9371864816135868874792) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 1044925284308811812) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 9076743917160580661260) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309923) (lf 884778) (lf 3309923) (lf 3309923)))) (node (node (node (lf 43432789811215) (lf 8043465042451602014224) (lf 127557442535506) (lf 43432789811215)) (node (lf 12416639157) (lf 9298122883533751631926) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 1157562557281550418) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732068443) (lf 9224416950041839468558) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 10671595659) (lf 6420223625954293252120) (lf 10671595659) (lf 10671595659)) (node (lf 1564857) (lf 9150666044325327929434) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 91268592222216) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 16778215446) (lf 3227913) (lf 3227913))) (node (node (lf 100617059377319) (lf 7822194193255813709854) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877768) (lf 10805673996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128658297356482) (lf 76973061881868) (lf 128658297356482) (lf 128658297356482)) (node (lf 3473729) (lf 115459861659686) (lf 3473729) (lf 3473729))) (node (node (lf 25841409253391) (lf 9297942734051098345516) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423588720623630) (lf 141300398063658) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 7852679251) (lf 909805195020648462) (lf 7852679251) (lf 7852679251)) (node (lf 3539313) (lf 111063828348996) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 13020250246) (lf 3342709) (lf 9076743947946906239044) (lf 13020250246)) (node (lf 96768768655502) (lf 7600977387255553949740) (lf 96768768655502) (lf 96768768655502)) (node (lf 113813078204559) (lf 115459526115370) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 1098956382188781582) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1216014783430770703) (lf 6420169578360718196752) (lf 1098993765584830546) (lf 1216014783430770703)) (node (lf 12416622745) (lf 9372062982216054931510) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 1157562558757945448) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 135249460641806) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14698373277) (lf 7527046284777389129752) (lf 14698373277) (lf 14698373277)) (node (lf 1548465) (lf 9372081016405773746266) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 1044909887320309768) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 7231871364596804927524) (lf 3326221) (lf 3326221))) (node (node (lf 127005875364007) (lf 7895990176750040891422) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 738668406630522894) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 7231862344203410636812) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 11140956198) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 111063962566726) (lf 92918464454791)) (node (lf 16174686383) (lf 7600878309163263246382) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 1157552660737228868) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982748852) (lf 9002758783581515202574) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9346855575561) (lf 6420223621556246741008) (lf 16509747308) (lf 9346855575561)) (node (lf 1548349) (lf 9150512912042392404040) (lf 1548349) (lf 1548349)) (node (lf 1108004270019068102) (lf 1126034055919255668) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732019261) (lf 107756703268886) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286285) (lf 7896125281440327368728) (lf 1286285) (lf 1286285)) (node (lf 1459212463857270853) (lf 1157503178686709768) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 9224263824355973709832) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 7305793448880598712356) (lf 3375389) (lf 3375389))) (node (node (lf 89464347826477860678582280) (lf 9297933724652820332584) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1663051) (lf 10805690382) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098088) (lf 9395585036) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195211) (lf 1126007667169984554) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624254603) (lf 878297595049787416) (lf 134153707094086) (lf 13624254603)) (node (lf 11363716799950966136868) (lf 9371909855430677545006) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6107619411) (lf 17248600134) (lf 6107619411) (lf 6107619411)) (node (lf 136905775440055) (lf 8560172033800502018062) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 679959) (lf 9298239956233342550032) (lf 679959) (lf 679959)) (node (lf 16980091061) (lf 8855419052257054507084) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 7305550239107557474312) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889951) (lf 1107993268392067094) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270353) (lf 9150296715071022415900) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 1157540562082611208) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 9224416946743304585224) (lf 729169) (lf 729169)) (node (lf 3260711) (lf 9002956954059747770404) (lf 3260711) (lf 3260711))) (node (node (lf 8560118009301034107016) (lf 9297996775047603634216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162635) (lf 141303619682326) (lf 59928820162635) (lf 59928820162635)) (node (lf 8255266891) (lf 7748542315054057996300) (lf 8255266891) (lf 8255266891)) (node (lf 3375457) (lf 1044950569250865194) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95118293082253) (lf 1144046259834699888) (lf 13556875338) (lf 95118293082253)) (node (lf 12416639143) (lf 9372080995515052818484) (lf 12416639143) (lf 12416639143)) (node (lf 119311307530437) (lf 1044950570928767058) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445145505848) (lf 9002920913168100835342) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3691241495) (lf 6715326495137909162008) (lf 3691241495) (lf 3691241495)) (node (lf 17114325175) (lf 9298239993616737894484) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 9126985736) (lf 138003676356819) (lf 138003676356819)) (node (lf 3252619) (lf 1044950569250865174) (lf 3252619) (lf 3252619))) (node (node (lf 98967590600869) (lf 7600977378459460927516) (lf 98967590600869) (lf 98967590600869)) (node (lf 8486466154191170060422) (lf 141296639754252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105553) (lf 78074720927756) (lf 2105553) (lf 2105553)) (node (lf 3424565) (lf 1107976775717437478) (lf 3424565) (lf 3424565))) (node (node (lf 97318390243469) (lf 9150548923247225389096) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 11006910500) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 9396125708) (lf 1974385) (lf 1974385)) (node (lf 3178861) (lf 16778215466) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 11208351879) (lf 3277175) (lf 9076843027138708570180) (lf 11208351879)) (node (lf 1450033) (lf 7896134299634698403884) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 344097) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 64329148440629) (lf 7305649321597894688782) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 113810124972175) (lf 7822122127965194256400) (lf 135254024044626) (lf 113810124972175)) (node (lf 16711622809) (lf 8855401027962940342330) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 141303619682412) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067163867) (lf 9224480000436622770190) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 14698373259) (lf 9371720692151699734552) (lf 14698373259) (lf 14698373259)) (node (lf 1515681) (lf 9372081032898448162936) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 1107960283043020808) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 91270471270436) (lf 3375377) (lf 3375377))) (node (node (lf 1035927981128999046) (lf 7527109338470707314718) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147913) (lf 882794047180668942) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 90169349013516) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 135251071254566) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110512261111943) (lf 3359103) (lf 945864780647383110) (lf 110512261111943)) (node (lf 11879653521) (lf 7896107279136445759534) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 1157559257807093828) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040562678857908) (lf 891790796242894862) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 79724190736521) (lf 7379472327789397770256) (lf 1126035154961088620) (lf 79724190736521)) (node (lf 4094074925) (lf 9298122893429356281928) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 630578716099051528) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658288700) (lf 127550328487958) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 9372062965723380514840) (lf 14832345229) (lf 14832345229)) (node (lf 178126521466949) (lf 1157515273314795528) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070927) (lf 111059801817096) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 107763145932836) (lf 3490077) (lf 3490077))) (node (node (lf 92919941079177) (lf 7895990182247599030312) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246157188956235) (lf 1157562552718147598) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 128108608430249) (lf 7453367388276404027404) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490125) (lf 108858899480618) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155085) (lf 927848736091652124) (lf 9224471024023693590598) (lf 1155085)) (node (lf 12685058213) (lf 9372026949020989390894) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 1157562556476244038) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371723990) (lf 9076680867865308987406) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14295670941) (lf 6198808653873847435288) (lf 14295670941) (lf 14295670941)) (node (lf 4228341807) (lf 9372026965513663807564) (lf 4228341807) (lf 4228341807)) (node (lf 51133398278219) (lf 639585921125171208) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153061708849987774) (lf 1044943972181000214) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1319057) (lf 7600833263271384809500) (lf 1319057) (lf 1319057)) (node (lf 179226167328839) (lf 10805641224) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 134149546344456) (lf 1827037) (lf 1827037)) (node (lf 3457321) (lf 11006738468) (lf 3457321) (lf 3457321))) (node (node (lf 1342130966965354539) (lf 7896107275837910876200) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 59929625469003) (lf 1157516374705487908) (lf 59929625469003) (lf 59929625469003)) (node (lf 16779141322) (lf 9002920912068589207564) (lf 16779141322) (lf 16779141322)) (node (lf 3490145) (lf 1108000964973576234) (lf 3490145) (lf 3490145)))) (node (node (node (lf 774704907479523466) (lf 5829855753602429288464) (lf 134153975529546) (lf 774704907479523466)) (node (lf 16577388711) (lf 9371864823832450269238) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206611) (lf 14094180434) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302812229816) (lf 115458251046926) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253401) (lf 7600770210677578252312) (lf 1253401) (lf 1253401)) (node (lf 516129) (lf 8855419057754612645974) (lf 516129) (lf 516129)) (node (lf 138003407855819) (lf 7748371176069194350600) (lf 138003407855819) (lf 138003407855819)) (node (lf 3449251) (lf 1126015363751493654) (lf 3449251) (lf 3449251))) (node (node (lf 125356406571173) (lf 9372026939125384740892) (lf 125356406571173) (lf 125356406571173)) (node (lf 48933166964805) (lf 1157533965281181708) (lf 48933166964805) (lf 48933166964805)) (node (lf 23757471850) (lf 738667307118805004) (lf 23757471850) (lf 23757471850)) (node (lf 3391803) (lf 107763280150566) (lf 3391803) (lf 3391803))) (node (node (lf 96768634421388) (lf 9298239969427482083368) (lf 96768634421388) (lf 96768634421388)) (node (lf 990906280989769868) (lf 1044926383820439590) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577380161132188794928) (lf 135249326424076) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3285391) (lf 7748524331441874059332) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1122313) (lf 3473785) (lf 134153572876356) (lf 1122313)) (node (lf 7583703087) (lf 9150566939844758159404) (lf 7583703087) (lf 7583703087)) (node (lf 999912930287337614) (lf 141303753916458) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681428) (lf 90169483231246) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 113810124955783) (lf 6198817656675055681552) (lf 9224480037820018114642) (lf 113810124955783)) (node (lf 1414197357364871227) (lf 9298239979323086733370) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135804250415303) (lf 16375881844) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663447770) (lf 11006148630) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 119859250954378) (lf 8043564126041450856472) (lf 119859250954378) (lf 119859250954378)) (node (lf 2105505) (lf 141302814277665) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 9076680864566774104072) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 891802890870800420) (lf 3490065) (lf 3490065))) (node (node (lf 31338833174565) (lf 9371864810638310735902) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 1157536164438687758) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 747674511205515276) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 9224480013630762303526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110512261243017) (lf 3473791) (lf 9224317901636362715206) (lf 110512261243017)) (node (lf 12483739828) (lf 7896134300734210031662) (lf 12483739828) (lf 12483739828)) (node (lf 16174948553) (lf 945864778902454305) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 78072573673486) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316510998665) (lf 7379481334988652527632) (lf 9224480056511715786868) (lf 97316510998665)) (node (lf 8389107757) (lf 9372026963314640552008) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 8559919828922833928200) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 135247849406486) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 52228882882575) (lf 6420178592157042720796) (lf 52228882882575) (lf 52228882882575)) (node (lf 125908377247941) (lf 1157532865501102088) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 945830695786921992) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 108862657576996) (lf 3178789) (lf 3178789))) (node (node (lf 101716168335497) (lf 7379517376979811090472) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813212455051) (lf 141300532297750) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855486620552901755048) (lf 9224254819355742208012) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391829) (lf 1126008766681628714) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217805837) (lf 1144021518205829148) (lf 115462277578826) (lf 42334217805837)) (node (lf 16443154597) (lf 9371765743541136310324) (lf 16443154597) (lf 16443154597)) (node (lf 119861130453186) (lf 141300801044554) (lf 119861130453186) (lf 119861130453186)) (node (lf 1144050110474928310) (lf 891790798793261070) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14228553880) (lf 7526974227183351070744) (lf 14228553880) (lf 14228553880)) (node (lf 8523341879) (lf 9150548944137946316878) (lf 8523341879) (lf 8523341879)) (node (lf 12765570287955625001034) (lf 9224011622776840503304) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1056889) (lf 1107994367903711254) (lf 1056889) (lf 1056889))) (node (node (lf 160531650773029) (lf 7600842270470639566876) (lf 160531650773029) (lf 160531650773029)) (node (lf 127008023060679) (lf 1157562552315494408) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826977) (lf 9224470989938833129480) (lf 1826977) (lf 1826977)) (node (lf 3195179) (lf 137449960325156) (lf 3195179) (lf 3195179))) (node (node (lf 24741897609229) (lf 8855355982071061905448) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 909817295487451172) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 945832894810177548) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195235) (lf 1099005860212703274) (lf 3195235) (lf 3195235)))) (node (node (node (lf 918828892453732493) (lf 6862873421732043227152) (lf 9224471026222716846154) (lf 918828892453732493)) (node (lf 8120639541) (lf 9371900852629469298742) (lf 8120639541) (lf 8120639541)) (node (lf 16443416787) (lf 1157559258746617938) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979507) (lf 127552879132686) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 12416393353) (lf 9150296712871999160344) (lf 12416393353) (lf 12416393353)) (node (lf 401441) (lf 9298276023513268551766) (lf 401441) (lf 401441)) (node (lf 9224371956933029675210) (lf 7231871349203642138632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 135247849947158) (lf 3383707) (lf 3383707))) (node (node (lf 161631296618535) (lf 9150341752166807830558) (lf 161631296618535) (lf 161631296618535)) (node (lf 57730333745221) (lf 1157552656979132428) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925351) (lf 891789696731103244) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 111061815083046) (lf 3350935) (lf 3350935))) (node (node (lf 1433647) (lf 9372080988917983051816) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 17248337958) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011328954544) (lf 738668406630432782) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3457393) (lf 9224263857341322543172) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 40134926082057) (lf 3244411) (lf 9224480030123436720196) (lf 40134926082057)) (node (lf 7583703057) (lf 9372026947921477763116) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 909834887673495620) (lf 7583965263) (lf 7583965263)) (node (lf 136905641205941) (lf 7231871352502177021966) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842271574581174410) (lf 7822131135164449013776) (lf 137454523727976) (lf 7600842271574581174410)) (node (lf 1564859) (lf 9150503904843137646664) (lf 1564859) (lf 1564859)) (node (lf 135804653068487) (lf 16778535034) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052309766652090) (lf 882796790993436694) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1279072873855819788) (lf 7379535382582227583000) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1663171) (lf 630578716837249032) (lf 1663171) (lf 1663171)) (node (lf 6376087639) (lf 8560181037701221892104) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 90167201579044) (lf 3408153) (lf 3408153))) (node (node (lf 26940786647049) (lf 6420241649148895789096) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 1157552657113350158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 909804095509184524) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457353) (lf 107759387836458) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900812294652502150) (lf 878288798419763216) (lf 13288439878) (lf 900812294652502150)) (node (lf 1482805) (lf 9371873826633658515502) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 1157552660871446598) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 1125977980355821582) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674566190327676371080) (lf 7527172381168909221904) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685107357) (lf 8855392030659290234956) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 639585915353808904) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893577470046) (lf 1044942872669356054) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1318945) (lf 7526983236581629083676) (lf 1318945) (lf 1318945)) (node (lf 1026937276696404162) (lf 1157536164036034568) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114587295) (lf 9224317867551502254088) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 111061680865316) (lf 3309861) (lf 3309861))) (node (node (lf 128104447385737) (lf 7379535391378320605224) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 270358) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 891789699281633292) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 13556596778) (lf 3359063) (lf 3359063)))) (node (node (node (lf 95117487743115) (lf 954870333990141982) (lf 1044946171472969802) (lf 95117487743115)) (node (lf 65424767508519) (lf 9371864822732938641460) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045637) (lf 1157560357721391178) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295513) (lf 7748542316153569624078) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838675991) (lf 6198817661073102192664) (lf 5838675991) (lf 5838675991)) (node (lf 12819325087) (lf 9372026966613175435342) (lf 12819325087) (lf 12819325087)) (node (lf 14832853203) (lf 909801896485765128) (lf 14832853203) (lf 14832853203)) (node (lf 2105593) (lf 111057922768918) (lf 2105593) (lf 2105593))) (node (node (lf 99517413531813) (lf 7600896313666168111132) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 738667307118895116) (lf 127008023044231) (lf 127008023044231)) (node (lf 1810593) (lf 639588115719241740) (lf 1810593) (lf 1810593)) (node (lf 3391789) (lf 945847186716180518) (lf 3391789) (lf 3391789))) (node (node (lf 59927477723173) (lf 8855364989270316662824) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793849541) (lf 1157552658589745188) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314408012) (lf 9224317869750525509644) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342691) (lf 134148204101674) (lf 3342691) (lf 3342691)))) (node (node (node (lf 43433863553039) (lf 8855121781696298680336) (lf 9003056058540317540434) (lf 43433863553039)) (node (lf 12416639145) (lf 9371909859828724056118) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 141302814310504) (lf 14832804037) (lf 14832804037)) (node (lf 68727732068411) (lf 9530343438) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 12550660253) (lf 6862945483724127797272) (lf 12550660253) (lf 12550660253)) (node (lf 1564849) (lf 9298239996915272777818) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 882780298319052808) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 1108019656671526934) (lf 3293449) (lf 3293449))) (node (node (lf 96218610196615) (lf 8855211861385427648542) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 17248124940) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 9395421196) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 9002956955159259398182) (lf 3506497) (lf 3506497))) (node (node (lf 11142112670088899641358) (lf 9371765739143089799212) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858300615) (lf 141300532297770) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255365235) (lf 945833992576483342) (lf 8255365235) (lf 8255365235)) (node (lf 3178869) (lf 8560235113882099269700) (lf 3178869) (lf 3178869)))))))
set_option maxRecDepth 524288 in
private def p31922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8454286dd1512159c2ae80f30bb2175c4ff8a6f2416484490483f3009e01ac03688bd12b6051c10f85090572481c38886ed0e52048a905c6db0dbe2a1c2b1831104f6482c90cd1671239484636d86df150e29dc36e8a890c2248445a58b530afe1892908c6db0dbe2a1c53b84b30dba2a2430886d10cd2205c378874f10261bbc38986e1150a03cc2eb8a6f0bb227fc2b3855d062a0c2c907920707e607d4199839902a232140d4862f02be26f2903c04f00d622f40a3920681e71b6c36f8a870dc22a1436e8a890da22d3463f838f0732483c90887f50dde204c90580f314ee1844259866881e71b6c36f8a87169a482c63f838f073230a4620836b08b203cc2589217869a48561969213a1ea1e42905c27904f626f401b891c81e72d3463f838f07321b6c3708a85241e48443fa86ef10261c8458c86df150e1b7454486d10cd2199c309920b14ae03cc8fe52118db61b8454286d10ace15742aa85f30846107c2138a6f14ea22f41f980af0829483e10e821f137a00d445e520d8ac60c448b3520b8c621b6c2b1855518fe0e3c62084a9091e29fa904c6db0dc22a1436e8a89066229bc2eb8b4d073231fa903c4270159481607a871f0dda1ca409052038572142433486b1102248064148826a3ff43340e751fd819a24728fdc567062e0c5403580c4a323118c8c88810a3f347d419751f78dc61cdc0ad51f58f1e47ce899815aa3e344dc0bc51ef8e7e45163e2878c8e832f7c61381550e82451419751ed8c2632628f5c5970af947a63b38815105520263c2881b1011479e0178006a3cb14248f1c2b9024544362b9910ca3c309540b751df8a1204928eec669024a457c40851db8ade1e148ecc81b0fa9475e6068b7903ae2f828eac2a50479474e2ff856ea3a3161c8864ac98dc21b7c56485d715f9473e0248118a39b31ac8e5c0c7177947261528110a38f01140035109879a44228e2c3cd03ae029c45846f990361be28e1c6dd0db644ee27986968e971d2c89d834ca3830c5418180130022080a8dfcc73237b031c5e151bb8092001a8dcc22902be070228fc6d70962147c2a64369863a0da28d3c431234d12b62568124a36f155420a51b58206001a8d9c04500e546c63b28246a35f052c15f82db063146b62c1816ca35701fc03e88e2a35308840f851a786620e828cdc31b085614bc8d1919b0ad60ecc260834096db2dac5b68318a34b15542ab8318a347142c286834091df23bc03d89128ef71dec17c50cb8ade432c0e6519b8856466c2b551a1809a104a8cfc31b067d463e8c782f8a33b1cbc14b86f30ee5466e1c1840ea3330c741aa8006a32f173c2be5195808a01ba8c9c6f50fa512b62a6872910521f22230c4f90a3e12b421f854d08c21f248c8c8290f6d1f3e37987cf0a991ebe3e887aea31f1de4417c831105d46360e280130745462e2638670a313160419f5187854209ac11e518591f2184c47b518384520b0c0af81eaa30305348b38563063145fe09282470e5645f640a8766a2f70b0c1148318a2f316241f451778292053446f5175850203428b9c013000d456618d9158a2e313148b3516f84aa03428b6c3ad220f441c0e7516b84d60c628b4c14d099203ea8b3c14d01f51c26384881d0f4d44862b7912102ed458615c91608e172034385476d90621db28b2c58f1e950d8618e83608d8b1b4c29486c4a2c71b4c36251618daa142417c81250ef6457e4148728a2bb1b642f882f90fee1fe43be515b8daa1b642f0515988ea11528abc8290fe54556406881e8f8f15343e088310f8d454e18d838506c145462c3857ca29f1d543f3c81b0fcd28d688383ae93f7096c0b7471b8fde1c6a4e2c6dd13f628d24e1c315060608124dfc6e10dbe27144df859d13851e663e28798a1b71f64373c6e721b545360fe81d0a29705dc8a4c159226f446c3a1475d8dc21b7c89b46eb8dd61d728a3c75d06564516375878ea2870ec48a0d10703a144fe87e834aa27b1bac3a5513b8dd61e6a89cc81d0e1144d61fd913495071b8436f85a10b462a0a89bc5a10b462bca89ac5c313fb27f42b747a9901a1ea2899c6eb0e8144c618f83e1068144be0ec912d82b644ae88d8754a2531f143da512780aa2de2892c56f0fb61ece3f787b2a24715bc890c745103a1f5a88fc3d1223144762398624a237206c39b470190361c0288cc5c3222f1ba41d750c9a1921ea288ac0290185444e05780092223010c04e4a538c7e294a887c63915c5443636f86dd2217095c31349fd8fba1eac1d849fb8dc21b744fe89faa2130ebc87b832aa20f1d6c3d5c7c50f551ba63d5856f0dd21f72882c043220700440035101876243fe1a790fd8f261e9a87dc3cb21f30ebc19790f78f4a43d640d8784a1e71b7c36d849d0c9d43c602180af013929360c9817693fb1b8436e85db0bba29324fdc9fd0bae27ea877c7570dca1d140bb50ed8af643ae02190e98012001a873c1d917d143960218006a1c70f2c19750e183b2056a0b4c16917d1437e2b7834f21bb1f5c3c9c81d0f25436e3ac81cea1b315bc86581d0a1af20343ac50d58dce434e3ec856ea1a31b943a2817aa19f128c32750cd8ade432e3ac90c9901a1f62863c17b218b1d5c861c81d0e89430636f86dd0db6194c32782350ae2189a85fc26f217b165432850bb884a08742d085f0a1730c54188817d0385) (ReplayFast.packedGroup 6 0x26f636f86dd047e26f42c186270dbe1b6c56986dd23da2b524dec30b062a1b6c3708acf0dba2b5463f85d903e228324adc56f21920eb248ec32b117b47bc0ab48618dbe1b6c56986dd15aa184c3088a5f1582033c06689691252050c28482b9024a12dc13d80f5104f1ca4414871e8f471bc43fb4785862a0c2c003874102be00f402f81f08e830c5418581ec8dcb046c0e985d900a201dc5bc45bd8b1a16445aa8b3304c62caa2ddc5bd0ae216ea371cb3d166e0dc45a544b18f3a20543fa4123862a0c4487481c481e71b8436f86dd0db61b445448a85150e03cc5368425096a1674372891d028a09ec3a089ff043217642f987f50dde1c8407a8123009e1b6c372891d01e629b42b38317062a005c00d80c51179048e36d86e1150a03cc53684250dbe2a1c2ce86dd15121d044ff85d90da208642f987f30dda1ca43718c8f0c26295c372891d028a12c4067812312b51d0636d86e1150a1b7c54380f314da167436e8a89062a0c2c3a0861314ae1e1453785d718fe07b437086df02ca057c2de47858db61b9448e81450dc22a143c287a3009e01b4035895b117a087c90387110dda1ca409147a38f0a1b6c36f8a870dba2a243a0861314ae1b9448e827b0dc22a140798a6d0b3a12d421285670aba0c5418583f303ea0c8c0a8815f06fe26f43d1821d0352205e37a87528e831b6c36f8a870dca247413d86e30dc22a140798a6d0b3a12d421286dd15121b442b3855d191e19a42eb881714de1bc43cf878506fe1d0419183f28f0b1b6c372891d01e629b400b801b23f622f2372c4b10db61b8454286df150e03cc536859d096a1b7454486d1062a0c2c4138785019a032c52b895b056609dc33486e5102207d4376815123611e1625886db0dbe2a1c36e87851511209e37184b10db61b8454286df150e1b7454489ff0bb2323c3c2c613019a295a3a1c1bf02d51b8e25886db0dc22a1436f8a8701e629b42ce84250dba2a2436886050dc615fc313874313fe08642ec82b70be61fcc37688270d621424067895a8e871b8c2bf86df0dba1b8407985b30c4e16442de860509621b6c18a8311061646e40af801703ea47f43a0c04f0db61b8454286df150e03cc536859d096a1094368827b0cd2204c37786e5028a1c4c4ad8067117a087c05646e5809e1b6c3708a850dbe2a1c0798a6d0b3a12d436e8a890da2480c8ee85d7117a01ac53746e38c0a12c422c86db0dc22a1436f8a8701e629b42ce84b50dba2a242b3855d18fe17642eb89ff14de1b8c1f9804f00d601b445e895b23ba09e413b89bd14ae057c3a046e3890212c636d86e1150a1b7c54380f314da167436e8a8910c229dc30884b10c5f0cfc8c48585190912c636e86db15121b7c5438a770c221b8454280f314da167443085670ac6157418884b114de0fa41f98047009e18bc1948c8f0bb227fc035806d117a256c907827904f626f448e80070056459a317c55d0ace1b6c36e8a890dc22a140798a6d096229bc1f9804f07d2011c36f8a870b3a218418a831118fe17644ff806b00da22f44ad920f04f209ec13b89bd123a295c0af81c70056001a258c5d7064a30a20bac6df0dba161431240f38db61b8454286dd151203cc53785d7191903ce07980170db621842b385630aba0c5c18a831106160c0c0ba89bd09620cc48d383e907e6011c00380110186460445e8019123912c636d86e1150a05d44de80f3002e1b745448563062212c42ec89ff23f622f400c921889631b7436d8a890dbe2a1c53b86110dc22a140ba89bd0b3e31fc64783298afe0ca20bac0f3002e1b7c36e85670ac60c5418884b114fe323c0ba859b074a071c198833304b618ba0bac4b114fe323c2b3855d18fe16c4194833102ea0fca194c6df0dba18920bac4b103260f14079801706d6159c2b1855d08b20cc48d38c2907d20ca402387850f0e1b8c37287430df605d436d8861000d05d6079836b0db60044009835500422e8c5f98a7500fe05d253fc0f3002e1b6c36f8a870dba2a2443085670ac6157418b8315062218443098a7714ae0cc48d380cf07d20fcc02380070022004c06191b900dd12c607980170db61b7c54386e1150a1b7454488610ace158c2ae83110bb2482c4ff91fb117a47941f483f3074a0e84023804f00da166c4ad84b123ba184c52b9173237112c636d86df150e21842588a7f06b2001a8eec6dd0db62a2415c8509028e1b7c54386d123b9483e36e86db15120ae428481470dbe2a1c3688611096647728f2c6db0dba2a2490586df150e1b44191833114ee1844259850123ca166c33488110dda1edc23251e58dba1b6c544833114ee1b7c543861106661b8454280f3002e17644ff83150622071c0af862f193103ce36d86df150e1b8454286dd1512159c2b18315062203cc2cd859f137a47945a683a5038e17642eb858913fe29bc0af833114ae18bc3098b52a3cb1b6c3708a850dbe2a1c079859f137a1b7454486d1241e00dc01a891d117a051421391e514de175c90d804f015a1c5c37987fb0bdd486e36d86e1150a1b7454485d7062a0c2c5bc805503e227fa8f2c6db0dc22a1436f8a8701e6167c4de8035117a00dc48e802f241e21842b3855d23ca48461f79209809a001a8f2c6db0dc22a14213814510c2013c05687110dda1ca4091895b00c6001a091c6dd0db6479454440f38db6)) (q (ReplayFast.packedGroup 6 0x244f885bb136a266c4648279162e2eec5cf821b026a45845dec12712dd2cde8b3892c9013159c2ae880895f3159c2ae872923c6013c1f94ae398922f1c37086db0ac6155463b84a3159f122457a4ac184f61994558c0f510321f443924aa386e230c42438c2494bf311c1b88c8293ab168456748c58dbe1b6c55d8ae315f20d14623441b8dc21b6c211841b15bd1b8e46286e3183a0dd4613402f8b6600bc2da49bd84aa035a4dac6e10db626d42ce89d4936b1b8436d8b37156d26a62cf8a5e904f116406946f18de21c52405c5630aaa0c5c188830322ce002409e4809809a0faa3afc6f70e6604e20bac1750dba1b7c12c86288a0b03d44138124855f2074405424584ba19120bac1750aea29ba0bac75f048a165c23b845902ea218c0f285630aaa474412c82390e82097413784a5102632441b38c2918d62ef4300836b09161914404832c848b18140f286df0dba1b6c36883150622474412c8a6f0e8215fc40981c318fe2fcc5f0819b13ea27dc4da89a90a0a0abc13b86b123d209123afc1750ace158c3af839f0afe29ba3afc6df0dba096455181e502ea096423b86df0db6158c2aa875f0ae215fc3a088131852310463f8371219e26f2551c5870c4d23163718379118926f62aa856309421b6c4de8ab1188231ac2438c908d5b158c2b383a10dc21b7c36e857f0b76442c35649bd8dc21b7436d8abd0bae2ada409c6e10dba1b6c40989bd161929be36f86dd14dd2836023800693ab168c4f8492f8b0e05b2431c1e50db6159c2b18315062205d44978a0d15462b041d28ad310c6004c0e288610bae31fc6148b4d17e606741bc89d490c7000c0ba8a0d158224bc5698aa303ca0c541888863038e07140c2910d22a124a661883cb18bd218e2b38563074a1b6c43088630bae24a463f8b378b3e2752569c6df0dba032c0648628959f00745a54ac1865224ba551c6dd0db6159c2b18317062a0c4455180110186459c465893106521b7436d86df161e1b8458685670ac60e9455e859d00362d2a551c6dd0db61b7c58786e1161a159c2b183a1065224a455e4a0d801600345068571150b1b7c36e86db0ac61554188830304b208e4314827108ee433a506ca0d125d29d636f86dd0db62c3c31c8afa941b1b7c36e8627019e18924dec5db144924be497825901b124be36f86db0ac61554188830308ee0964068892f241a0034251875f0ae2193c4cbc2710471204e37086db102524be18a831106160c0c0059180925316743718c27118b0dcc61f48638dc21b7c2b18567074216ec36d8abb125e27d400f86e290c31b8436f85bb0db62c2c49689f1156e168c00f8b4a9027175c2ee8a1e865315fc36f86dd0652033c31346ad8dc21b7c2b38563062a0c440e083a10b2216ca0bac48102e907960f286db0dc22b3c36e8ad50d5a17643a08a0c8fef0e6419e47cd865e1df68f781588d5b277435686db10c6471a38cc6e10dbe16440dd85b48d5b218438c800f0d591c665a681e517c21b6c18a83110e311ab64de859b0dc21b6c5678567062a0c5c06188c5043e1b4421385f30fee1bc43e6877d0fea1bbc4098ba316321b7c56986dd15aa1554188830b06062ef48c0813d1252265c25b827b026e04d4334854d0d5a0be2430c9dd009e26f436f86dd002e2184647857f14df096431349dd83ca1b6c36e8ad50dc22b3c18a830b03ea28342ec91d68e3307045f9819913b91bd637a8718937b07943a089bc94bf00645a54a578016001a4dec1e50db61b7c56986dd15aa1b845678315062228342ec8c7f0b3a167c55189dd038e00d48d991d692d343742b747658d321b962b7829121b5079612a86df0db62b4c3708acf03ca27742cf86dd15aa297c0b686130b0e160c64241e58dca013c0a886db0dbe2b4c36e8ad50dc22b3c3688765154612d4212859d03ca28340af8a5f0c260acc13b8669137a20423afc6df0dba189a0f2c2190bb20adc0f285f322ae1d7a3b2c6e5009e054436d86dd15aa1b845678969002e00d44628147043e109c05687110dda1d7c3b28a5f02be28342ec82b703c91d9636d8969006e24a436f8ad30dba2b54309876492d31b9436d86df15a61b7456a89690c26184452f8ac102be033c2b38317062a01dc03a8043018525a6372804f02a21b7c36d8ad30dba2b542b38317062a295c46280c3008629bc4b480750a120ae40af8a5f04ee050c8bf4a6f8dca1b6c36e8ad50dc22b3c0338a6e94af1b940528a5702be46ca52bc6db028e1b9402781510dbe2b4c36e8ad514be0acc13b82470ece1bbc395812723be25a23b2c6df0db62b4c13b86dd15aa0acc3728151096e01143b289bd8dda46c23b2c6df0db62b4c13b88630da22044334859b14fe001a372c1510dbe1b6c56986e1159e26f42ce859f1546277452b88c50dca051c53a815f02c2297c36f86db15a609dc36e8ad505661b84567859f13ba16745518863048e1d94376871f150a005c01b8929150f12dc07a4a858b36159c2b183a50682120464c4a7f8ace158c18a8311005e463253bc013038929d637286db0dc22b3c36e8ad514df28342ec8c8f14db161c4fd46e58db61b7c56986e1159e26f42ce8aa30b3e277452b88c50dba2b54309861114be2b040af8a0d0dca033c4b44a578ace0c5c18a8035018926f636d89bd04aa297a4ffc5830dc21b7c2c881b10b69) (ReplayFast.packedGroup 6 0x3144648b53014e2eb42d784ac8def1b6c370812112de1b7458686df161618443098b968de7012488145af84360c2c36d86e1009205d45c081e510ce0c5464781f507ae05846178007068211d40088ae2895b079410d86e10db6287c40991268243086c36e86db0dc22c3436f8b0b0ace0c5c18a831106160c0c09080c52302232449684ad03ca014c591801913e205d45c0861314ca460c259c81316f112b62b3821b095a15741f741218dba1b6c3708b0d0572142436f8b0b002e12cc5748121125a12dc2d746ef801246ea090c4ad0dba1b6c3708b0d057214240a1821b0dbe2c2c36885670aba0c541858be1019a2994090872b0e5e1bbc3798767105a4634358815103ea46c2259c6db0dbe1b8458584b30dba2c3430884ad057214240a1821b0da2159c2ae81210e561cbc37786f30f7220b423286b106460fac0f2817507ae2e022d7c14304f64812256c6db0dbe1b8458585af15d212cc36e8b0d0c2212b402682b90a12050c08d88670da2048400380d30e5200ac01686ed13e226d440882790cd116be25686e10db61bdc58084f1009a447410d85670ac615742d7848307e605d22d7c6e10db6219c2b18555062e0c0c0038009001a04f4251899b15ea038c4968be109022b8a256c6e10db616bc2568ae88b5f1b6c36f86e116160c54181830b06224604496827b096e159c18b821b018a232436e8b0d057214240a186d10ac618448b081210dda1cac38f88110dde03d433487b90036166c2328ab706460e92256c6db0dc20c54181830b062244748c0892d0ace0c5c10d80c511921bdc58084f1009a219c2b18555000e2b3c4ee801913e229fc57c85af094612b457a80e31335277636d86e10ace0c5418b821b018a23242b18b2310c6014c8d389dc959f1b6c370831506060c2c1889181125a159c18b821b018a23242b18555156e218400d8af9168e128c5678b3c8def013436d86e110ce155418b83030dee14842928adf1336477409e46f7899a013408d8113074e447436e86db0dc22c3415c85090286219c09087270dee1f0426b843d23be15dc00384ad8aaa0c0c18b813d0dc21b7c36d856310160044007892d0946193c25651df8aaa0c0c18b804d0236044c09e86e10db6219c1e191dd812e001a8dcc589067d46de2b3855d062a0c2c02681f123630fbc40981e4a323012c003518d8c2609dc123511da23a1bb439486db0dc21b7458682b90a1245fe0a18120a2c31b6c3708567062a0c5c10d80c511921edc39486dd161a14240a186df1616157430884b323c61194029832307e6277288ec6db0dc2050c36f8b0b0e3e447449684b704f603c288ec6db0dc244745328be104b22f1a8abcaf50c7203ca88ec6dd0db61b8458686df1616184c11f821b0ace15745e3862902ea443624083f284371b6c370821b10ce471a85fc6df0db642fa885c26f0ca11d3e39187f90e9d14160a28504a1b71b7436d86e1161a1424280896f019e2ba2613c6df0db61942612c6df0dba44725f9c5810b652ef603f8baa82ff05fc1054af980021b8436d86df0aaa0c5c18a831106060044009813d038a07044cd858f0b06436c2d98af52332038c56f807d1709218e00086e10db6155418b83032332004456f8b27027a01f44cd421b8db61b8436e8b0d04360ae45de421b8db61b8436e8b0d043614245de441b828a03d40568721102a1c4a194c6dd0db61b8458686df1616033c5328613125a158c0088009001e469c4318ab70652006c5a9421b8db61b7c3708b0b043624b413d84b70da2106c0088009001e218c2cd8af90cce19a43188605095a309a57cc6db0dc2086c4968145009e1b745868af910212e5e57480cf14c9218e2b38563062a0c440e283a310c112b637086db0ac615541888303095209c457a80e501e5106e36d86df0dc22c2c10d892d096e051402786d10ace158c2ae8555062e0c0c09e899b17e6218c61280e315ea436c20784a315be442c227847516020fa40f283a90836315c5cb84ad102601f44b780671191442e10d90dd824e034a612c6db0dbe1b84585821b125a09ec25b8145009e1b7458680f10e3e2be6376872923c62ef2431c6db0dc215541818317027a266c36f8b0b043624b413d84b7028a1b74586886307c2309457a80e301e21c7c3768af91779309636d86e10aaa0c0c18b813d13361b7c585821b125a09ec25b86d10ac6436c25184a9087a18c4612860508ee19948c88ae88f771bcc3dd4c258aaa1b6c370821b125a0c0c18b813d1336436c0008567184a46dc36e86db0dc22c34433831506062b7c1e185cd0412293c0408bad17461a8c5d750db8dc21b6c2b38317062a0d74006835915be030c55b88c9003601f459348638db61b842aa8303062e04f44cd8001043624b443386df062a0c444318c2701c62bd486d83bd077e30942b98577001a004c1ac88610b66071286dc567219315541ae8414984f1b6c36f86e11616086c496827b096e051402786dd161a2f1c07886110c261c7c5748a650dda033c39491e312dd30962aa856309e2128a5f9c6db0dc215541818317027a266c2b385630a4a14ac2938b0115be2bd41ae84a309e2103a5f0c6dd0db61b8458686df161618443098ae9019a29923b5c8310ed5086e18a831106160c0c8c0804f0dc21b6c36e8b0d10ce1b7c5858045000e00ac016880b004a))) (q (q (ReplayFast.packedGroup 6 0x3d439287d10ff617bc030d1b7000d017e09086db0dba1b7c587805d0b3a2af42cf89f7006a232c2138037126212dc13d81450ace158c2cd839f0b5e005c0bf886b0aaa03d439088150e2602ac02f800701a6482420780fd0ece2b9202fc04f0dba1b6c18a830b06622b5402a81eb1449017636e86db0dbe2c3c030817500c216bc03486db0dba01744658147002e017c3e884d70ffa1e0c3a987250dbe2c3c1aa89f7006e2a1c49844d782421b442f84355834e05c4232405f8db61b7402e88cb00c20d542d780170dbe2c3c3a8846502e206ec4fb8279034d0176030801702fe1b7436d86df161e0c5c2b38315018200d401989f7126209e436d86dd09ae2b5436f8b0f096e013c435800700ba017c4b88a250a0e141226bc6dd0db621ac26b4069802e1b7436d86df161e048418b8567062a151c2a184270846232c56a80c1006a00cc0358069009e27dc4988a2512e209e4282c2b50a0916be09086dd0db6087410f89f7006a232a232c5670aaa0c54181871680c31b6c36e85af02fe21ac01d80070ace0c5418b80c10dba1b6c030805f08ca2b522d7c6dd0db615541818317027a267437086df06aa16ec0dd81bf0062232c2d78b8b0dba1b6c3a08a25174607645c645af8dba1b6c18a83030b5d0d5636e86db0aaa05fc4358567173e30fc003804d0e2905fe36e86db0dbe2c3c09083170ace15541818355157a16740bf8017001a04f44ce8727173e2eec3958931004a232c03e841515c91cae0a086dd0db61b7c58784b50242167436885630aaa09ec0718afb095218c455886668e4f1b7436d8555060605fc005800d0ace0c5429588cb0e2f1054105870e82ff1b7436d8355157a0c5c2b385630aaa0c5418883030186232c0bf801301f604f4498899d00362c9c2d7c07b041629520bfc1210dba1b6c36f8b0f06aa2af42ce85670aaa05fc5cf8c3f0b5e1c56629840f07f62b920bfc6db0dba159c18a83170186232c1aa86e10dbe155418185bb082a05fc38745af8db61b742b38315062e030c46581210dbe2c3c1aa8abd0b3a21ac5cf8b4b0e5e1b8c0538589067a0f845bb435586aa16ba387c6dd0db62b945de8a548b5f1b7436d8ae50b5e232c18b8555060604f44ce807d175519a63fd87d10e2d16be18b8567062a44521aac5670aaa0d5420a452b8dc21b7c18b8567062a030c01480270b75149610f84270151147e36f86db0b1a193a26bc061000d0ff646589a913ed05d613c827b13ee00dc49840658dba1b6c43585670aba05d40328a6f0ae215cc2c285af141a0fa2032c0650dba1b6c18b8567062a0c4453683fd0026004400681c10186232c395857f0cd10ff636e86db0ace158c53785710b0a15fc1cf8abd0dc6002c54241f59512047632980e480cb01940fa8a6e80cb05d436e86db10d6019408e800685db15fc08fc58d0af904760ba811d0db61b7403588cb00da25c4027831506160bb41d38121084e051c36e86db0dbe2c3c2b18555101626741fe8ae507662c1c27e8525023e1c9c39888310f061f043e984d70a3e10f457d835d09450ff60908427043e051c03e852b01521c3c41887b107f90bb6068825b03d9047609086db0dba05d403588cb084e087c036897100ca013c43583170aaa0c0c3dc800710120bb43568ae5023a04f44ce46ad8ace155420942ed862e158c1888009002203ec356848101a504760a3807d0a5602a4387871510621fe4399872d02720bb408e48098dba1b6c36f8b0f02420c5c2b38555062a0c44181872b0e5e002c00481c3081e04f44fb8ae5133a167c03e8b9e8f731b7c36e85670aba096c1f484810c511ede3e887fb0be11d9e03e899c8e5f048436e86db0ace158c18a8311038e0e8c4fb89d515791cae36e86db0dbe2c3c09083170ac60c541888013001a070c07d89f7135224c2394c1d917bd12ce25981e48e3f0c741c3833c8def161461240e58dba1b6c53a80e515f51bb63e8872e8cd31b8436f858f0b6903960728bc88b5f159c2ae857d0b0a0fca0fac3150616161c0fa44ad8dba1b6c34d44659026323219fc38700790ca609086df0db62a6c2cf89c8843716142be41218dc21b6c2b38317062a219c10d812112de0ca419f8ad302ea119400680070092202406083870075119610d855d0db61b8419f817510ce159c90886db0dbe1b84585812112de1bdc19f8ad3125a051419480170da212dc56086310ac615541888303001609c42549156867f0ca437b821b062e1b6c37085670aaa0c54181833f0012002c0608bad027a23244cd807b0406293a19fc21b0db61b8437b8867000e46dc64743298dee086c19f832917010cfe256821b0aba1b7436f8567067e4434314433f8db61b84090896f0436157456984ad10ce159c19f92110db61b844968567062a0c5c10d80c511922be44f888610032218a19fc6e10db6086c2ae812112de033c57490db0dbe2c2c569892d04f612dc25686f710ce1b442b3856307e60c8c2c28465067e1edc1d186ed0b36204433443298db61b842b38315062e086c06288c90dee2d4c0538bad0db61b842b38315062e086c06288c90dee2d4c090896f00924834496801913e212b44338311000e003c19489bd038112b636d86e10ace0c5418b821b018a232437b8563062205d45a984ad13e2006459b44ad84360c5c36d86e102ea1bdc5c08567062a) (ReplayFast.packedGroup 6 0x1b7c36e85dd0bb61c4e58489ef0b462ad2387c4b30af2159c2b190e907451ab63438681006d16f618883030b791a16342867f006d19761e291168be715e42b8833c8b7b09c411e45438b9645b2259c4b3009a316a259cc110a8601142598045062a0c2c0f844b38966147c2d7c567074e15741f78505140d12ce0228567074e15741f78315096601e41818209182216bc282851f03fa27e22d7c3fb17ee165c62345478ace15542cb840c8a870e9c02486ac8a4f0dc4195451f96fe0774646450596fe0f4464644b7940219ec50c44b380922eaa248ca35039d119645c88c30102227210ec6d9043a16842f943fd845603021ecc5310d9d0d565158a5314850bce190811908ae14e409e40fb805603ea166c2cd0d6d0b56218850d0ad507d636c85f083c7053409e41df887203020bfc22b03e105d62c087f6826f153c2a983ee826b12ec29a842b0ad50476192842107b103d62af854f05be04f408490e881e30c242af83170d261ada072c32108ee1152031c047077900de03180370dc21b7c36e86db0ace158c18a8311060603940048011001e0e8455e86e30b7607042c185b3185a311c2c6837304e216f454440e588ca00dc07280090dba1b6c43591ba81cb1b7436d83170ace0c5418580c5119603940f886db0dba2b545128055096503962b380630aba0fca031c0370092018a071c1fb22b9018e36e86db10d6018c00340698e9605e2031c317062200dc2b1800901f6003c03180610b021b8436f8555062a0c0c03482710b1a16d428f81c10946095423a80d680d31b6c36e8317062200dc2b1800901f624c403180610dbe2a2408e86df0db6158c2aa84a90b1a1942031c6dd0db61b7c587886b0242159c2b1806300d2038c2ce859f157a27dc8f383a281c701a403186dd0db621ac00380370dba1b6c18b85670ac60c541888009001e2d2c1d181c501f62af44fb801f126101a6024803680cb0fbc19d4063806e1b7436d886b0de5018637086df0b1e01761c28bf2806f1b7436d886b02fe471c01b817f16ba01845d1403780ba0c5c2b1831100c600dc1c780fb0dba1b6c49886db0dba159c18a831700ba018c01b838f0186232c2aa8311060604f44ce807b00fa2954572835115f6147c07180e516562a2400c827102fa27da01bc06301e2017436e86db0dbe2c3c09083170aaa0c54188830300ca167c4fb81c7006a00dc4658931027a267403d807d14aa2b9485c835103e9019603186dd0db60c5c2b1831100ca24c403480fa80cb1b7436d86df161e12dc032406980c6017436e86db062e15541818033119604f44ce807d15ca466402291b718fd019607a801700d2019207ac0f10dba1b6c36f8b0f02420c5c2b383150622030c0e383fc80cb1b7436d86df161e09ec58b81210da22d2c07a85af0f6e1c92031c05d06861b7436d86df161e048455e84250b3a12d40ba837d0f3e1fe43918063162e0194498827b01e9019636d86dd00ca299c09086df161e2af42ce817500c62c5c21284b500ba0d0c1be879d102a1f2c36883170aaa0c0c06680c9027a2eec5768971133a04dc281854c80cb05d409086dd0db61b7c5878abd0b3a018c0788b1700ca32145ef8425096a01741a1837d0f421f443bf817f10d61b4418b85670aaa0c5418182770486001c09e8bbb008a267409a80c105f2087c46540638dbe1b8402e858f02fe1b7436d886b06ca0d9c2dd8121157a109458784b5068616741be879f0ff21c8c3d087d10ff61dfc40c8065062e158c2aa8311060604f44ce814105e612740318b5301f62d54498865d01e9018e36e86db0aaa0c0c18b813d133a0504078817f0dbe2c3c43581210da20c440dd80070e8209c45128a89043209cc16a85f305f2204c0f182b503be2b544b8806316c50bce078817f0dba1b6c36f8b0f10d6048436885670ac6155425286310cce0bcc2f980070e82204c56a83b7082505d636e86db157a0c5c2b38563062a0c4400b80c31196006c07d893081e305d436d86dd0ace0c5418b83550186232c0a3805d0686158c2aa8311060603ec09e8931133a006c00c8abd13ee03c41a88ae50e1e01f45c280e11512106e0be820281e31b7436d86df161e12dc13d806506220c0c57d80e30a4e2f1c078871d10621efc24886310cb629d45dd8a8913fe09c20bac3550dba1b6c36f8b0f062e158c18880fb126212dc13d81210db61b742b38315062e0d5406188cb084e087c0bf80ef02ea106a1aac1510dba1b6c36f8b0f0242005c1aa85af0a0a00d401989f71262167c13c8543028a12dc3a780f48a0b0d5403485af002e05fc36e86db0dbe2c3c09086d11196051c282859f13ee00dc498827b096e03d420d87250fa21fec2f78061809e1b7436d886b00c1150e13c81a88a0b01741aa838f19050d5600b805d06861b7436d86df161e04843688abd084a167425a837d0f421f443fd83551196087c2f84355862e159c18a80c10dba1b6c0bf835489af164c879405d862a0c0c36d86dd0ace0c5c02e80c31196155420a82090e1d119636e86db06ab21ac8e3405f87c2011c038405d8dba1b6c36f8b0f0242005c02e859d0b3e2af44fb85af006e00d449888cb04f612dc213841b0db61b7409086df161e01742ce8abd0b3e27dc01a88cb00be06bc2324175809e048421386dd0db61b7c5878931096e09ec0a2886b0da2)) (q (ReplayFast.packedGroup 6 0x1554867470d88b60cb231fc371064d12ce3e2870c86b71f143c6832e8417123c1a741858a0a316a0b4d0e7182104e61ad84b30af204e40c2800682730d6c2598579062a0c4409c858f0fed04e6393813900f212cc2bc85770ace155420a881f02721f642aa856700f21054181831504161c9c1ad84b30af215dc18888130c7e05a42cd870f0e9d18fe2bb85998dba1b6c38940f38dbe1b6c2cc910f01e5166631a863f14e50d6e1ad859119060d6c39387db0b2e15542b3813900f2105425985790aee219a1adc35b0b32163c641459986b61c9c09c8079096615e42bb86dd0db6159c2aa8415102644ec0b4c5550ace04e403c8415062a0c0c10187d90ebe320c2c6859918be32ac0b48c168b3315542b3813900f2105418883030c6209c4408435b86b621843938315060604e403c8203096615e42bb85670aaa10543ec881f10110d6e318859b062a0c0c09c8079040612cc2bc87d90b321d4c1ad800690cf207c36247db8b2e164425985790ace158c3ed48638cb6190a362c6e10d8a218c2d1859f1549218e37086df15b6168455348618b263272410c19d02f1207e3af881389e20f0a408ca270dbe1b6c51f86371475203e3f7880e90171fbc41048098dc21b7c4d68a3b0b3e28e2393c7271012164c64e8c7309162f0a404c7270b2e0c542c784b30af20c443fb81390e4e165c3ec85930ac61554252813900f2165c18183150416163c3978c828fef0714395c00d000d1c9e39585950e8a1cac2aa85630b2a12843fb81850e4d1fde25985790ace164464185630e461f6e52b83a28ecf1d9c56c47538dbe1d4a362c6e10dbe1b123dcc4f50d2d1ed60c991208e57158c2aa84a302721cac3ec807906060c5410585550ace10542c68317027a1ed403c86e10dbe0c5c2b38315146e2904521898700fa320c45d872f0b3a030c01a8a2e8f6b1ee4623475f8fb6311a3a9c7530ebe26cc2ce89aa8e5732742b18555094204e403c83150606080c3ec872b06aa09742aa8567027201e420a84b30af215dc2b886df0dba1b6c51b8a47148a290c3198bf7188e31cc0bd83fb0e92316c3e283c30f6a133422684590c221f7e3128c988fb32fdc0fe8c108e471b7c39187d88ebb07640e7473587964462395c735188d1c8e36f872b0eba1c8a3edc3fb18b51f663958aad0b3e273a3ebc15b0e6f15bc8ec87368f971b7c36d8121160a167c4f647bf8dc21b740908aff0cf62a4a3cec81b0f391ee6639848917851ede8ed832e8f63064c2dd479fa1aa207a3a9c6e10dbe1d4a0aec19b02b91e7639b819b02ad1d6664e848f17851d163a2875918951d1639a87448ecf29c431b8ad68eb330f42458bb68e6b121c2478bb88e571b8439541398db615dc36e81390e270a9434c464d8dc21b7c36e8712827304e42b185550c9a165c2ca84a90e691d1663c848917911cce3cc834e8e5727943ae8aaa8e4b1b7c36d8121136a1cac2d08aba8c9b04e418a8303040a19345d58593096615e42bb840700221c941e1464d82721ccc3a287590c9a1cd639a91be8e5f1b8436f872e8eb315e425985770dbe1b6c2b185550ca608e425184f107861d6422a475f8b3e168451947598af212cc0038097019e044a3a9ca4b1362168c5184745896615e42bb85670aaa10541e184f11736031c5c2473386060c4413881390e66328239ac57909e2115a399c5550ac612a436e8c4717ee32745e1848f04c603cc53e867914f213c40638c728e5f290c4d7859f14811c3e8f381c48be31f6c2b745bd8dc21b7c2de8a8314d2167c53545bd8dc21b7c4dc89bb0b3a26da2a3d12302f104e66088c5b0ace15542e585470b1a164c2068bab0272328464185930b2a311c5fb85f1052207443ab881d0e8a05ec0bb825d0b7a08e20b4c5cb0dba1b6c51f8a3d0cf619e48a141398b262eac6238ca10af2163425985950246320c2e5857117ee07ec2f88291027209743268235218232642fd856f0fae1f6440e880d0e8a1d640bc81cf0336074c0b44139896617c42ca8bf70b1a164c3878579024618c437086df047216f409c86c593be27842ce89cc82731cac58d86dd07f21b1441c87d10e6a04e4393800916a20dd44e989750cf204344e8472b8dbe1b6c4da89f48be316545fb858d0b261c3c2bc84b302461b7411d823d0c9a17c42de89bf0cf6278c395834513a516f60cd825517d1151e2e58bab0b7a151c3998c9d0e5e061c11e829103a21d6440687d923a63282397c00f0a8e165c2c884b30ac6155405184a90e1e1cbc65043558dbe1b6c1aa474f8dc21b7c51d8a390b3a28b2399c00f0b2e164425985630aaa07dc05184a919423274387872f8b2e16442bc86e10dbe320c6238bc3091e1cbc086845718e613545548aef0b3a2bc2397c5970dc21b7c11e81830be21cac33d8a8f1522167c4df472b8dba27a43ae8aae8be326d446245bd97561b7c36d85670ac6155418a831106060814650872b0b36163c20684a904e216f464e835586aa17c431b8635145117c636d86df06aa03cc31c8a468b7b0c4418182710aaa158c2548c9d188e16f437086dd0da22c6c5fb8bc303f207ec131848f01e629ec53e8a710d7a19e41fb8a790be204343f8875f13151cae2cc80110e4f15e425980068e4b12cc051810d0b791c8e2ce89e68e43328c63c86f718611c763ef856e8e2f1f5c2b747158dc2) (ReplayFast.packedGroup 6 0x196c8238d4f13f70dd41a648c5a1a61f8486b87170fba073c2f185e5147a0ab42ce82d68edf434c3f0858921ae19d43b7857713f620ce0e785e5052223123b7c58914690b5e86990d70e2e0abc321864104ba0b5c3618191106607dc3b7829703a112b618d8a3314750b462b787ab0b2e12b451b831d21a61f8486b8717055e1f7452083af075a134c26783f506ca0dac51c85970ade1eac33a84ad146e29041d683f506ca0da421e863105a2074c2c384bb02d606bc1d285530949290618e83d1079628fe8e38db2946f1214245836907ea0eb41e58ec2895b28dc2568597063a1d9c3e990d30fc2435c2b787ab0e2e0abc3ee8a3b075e0eb426984cf07ea0d941b58a39947a07742d3865b147128f62f5915b039a073c2f185e503ee0b3c2f482ad031a064c2d5865b0cbe198464a878094770f442d28a39a38e37b251bc4ad0cea28cc2c48597146b0b444fdc1d313f50b4686987e10bd6435c38b82af039a073c0fb819104ba179415682d094670f1424088ba895b165c3b387d321a6435c2b787ab0e2e1f74242848b06d20fd41d685a51df2122c2cb848506d20fd41d68a29039a0d9c0fb818d03560f1445d8383070211f42564a298b12074c519819302d512b61fa83b1099a073c14884ad14522f042b54a2987ea0ec42668291095a155c5144a33878a176c19e836b0b5116962c483c511760cf422c836b0b4928c60d78166945f196c30d4a2d87f643fc1d642a385c60c6214dc29b04750a7614e82a294570fd44ad4a29a3aa2034133826b049e0c62513c43501850a8e1518318944b132c06b4a198522073a4f7c2e5027927a605380588313062400780130016277438b87670f26446c4f789f51c2e3cdc4f487c293eb07644f349ef99a2339c69183fb041506264fa818913c3031c74b41898ece446c86987e121ae1c5c15781d9039e073414881f713de27dc4f08577143209740c4819302aa287e11f82369433191432186bb0d32055c350859f0bc127de243848b1da527d67a589f183b21d9c88d815b047e20324f7c59713c127b612c880c93d3121c2458e9291df19d416845a78c8609740c781930b56169c1b585db0da723bc1b242d18c8a190c36982d10cc20a5c3b6876f10d620cc2a086c2848b1aec12249e7834a055a4f2c3cb065e10fc1d749e1831a277e0c9815693bb031c77949d5839e056c3e2c2910f8926de86b911b136d27461b2836b065527360c8818f03ee064c4e649cf87ea0d924e6c1cd139344ac0ab49bd8e7e1d6c4db49bb8f121f842f249b98dd626de0ab81cd136b064c0fb818c936701144d7c31b000d086e18d821a935b196c4d4c717055e190a3f7c8130fdd267612e899b84aa08e22f5c5eb03aa178a4c5c7cf1071261e35085e70bbd22ee2c48340903707741e885e48b4b196c30b85d70b491fbe40d8717055e1fbc8ea880d04ba22ec321865b04b23c42477c3f50759206e3f7881a90630d1c414c3ad06d620761e2833c90373c2c409c255101b0a9411d4803808a049c08b47ff870e003401d47f987a20eb23f7c7e91f061c5c15787ef054a475411d825d0c86196c12c8f888fdf122c75047e983b21f4686990d7039e0a4411d823f0fad1f1611f823a8f870fec1a74783824e0362032c31b00c918be18d862e8db301248d044ffa35623ba145c04d102503ee14580fa823b13fc08e46d78286478a36ac28522f5199e36b8666824b050c09246c18da61b02361c6d30d851afe36986be8ccb1b5c33240ad828e02b2054c147015117b636c85ec8d5f1b5435746b18daa1ac22f7c6d90bdd1dd63c187748e631e0c39847a18fa21f0a3bbc7d10f411c1e3bb87068e0b1f1438246ff8f8a1bfa3b1c7f90ec51dbe414876e8f8320c43e047e38fde200a3f0c80d0fd11c0e40687028fbb20743f146fb903a1bea3e9c81b0ffd1f2640d87e08adf1f742b7454d8fa615323bfc7c90a990be63bf82f892eb0c6c87240ab828e02aa389c5cd0e250876212821c83c714e40f143d98db60f624b8c6df23150b3636e82cc87fb053c1fe41df829e077a031c31f00c525be15e91a88a4b051c29249318636468a496c31b231103160a780c4817f053c05f40c3829e030a19ec31b067903060a780c0877f0c7c1df413d829204f22fbc6e10bed17d637085f486770c6c19d434186360d02229c32108a5114619084509197172c1d748c98db242ea19cc31b06710d9e18e836686c70c741b14365863a0d9222ac32108a90eee18f83ba87870c7c1e143bd863e0ef21e0c31f07811ae636e86b88ce71b7c33946cf8db61b3a338c6df0ce119be36f866e8d9b1b6c36646cb8db61b2a364c6db0d911ade36e86b68d6b1b7435a46b38dba1aca0bac31b02e9205609c8c268e9b20543a648c58d421a723c0c2f90a9a464c3c048bb89163a4245cc1d90fa91de617c82970eda1de2435c77905f1219e0cd817890c3171c20bc5c90b823ef2208c5c7090e1354880420d882e154c2084207840e0bfc106481f87960caa079c4a90aaa159c20a8c9d17561d7c0794811846a03423b0c8310ec120263c987388fab1cdc0ab47678faa15ba374c6e90762133440484578642115a079c0f30dbe1b6c3b34809890a437a3fbd0fd07611f6e8e18ca08f7348541a5478da4260caa3a7c25d04711c9e1ba80688e271b7436d87b88e1f04e436f86db0ac6)))) (q (q (q (ReplayFast.packedGroup 6 0xda41b584850b560914322866103b60b648c786c2854f16243b387d30e2e1f7486990d718e631c46368c6f078a0f3c1e385a5145222ec19e908d039e130423e836b07020b3c2b585ab0b521474330865f042e1e04153826b234928ce16887ef15ae28ca5c6c379103d2e060b7823b03a628625aed11121e202c40e9816b02de0a140e242d183420b444ee4ad783fa15dc18e91bb21a6435c3d487e113ca2b5a5aac257047128ce0fe8a3309ba0c748dd8e4a946707f40fb81a114662d1e31890d30e2e1ea486183ad07ea0d941b4838707062d1c5a9c049014614e42524b479cee33440ce8179167b09748ea4a3383fa0c7438b87670fba1f4c51991bb165739dc2d28e8495af471c6b34a9b8236016a4e7c1dd00b11a4611d86910c590d4e54d87ac867315c41b2425f8b1e0d920d0c25f0fd2068400780131c2e3cdc74b83fb15ad06863f483391e6e06841a98f2f139e15dc59543538796434c2b787a9228a0d4c4654b3788b2438a4e8c3991259273e3f483391e6e068412f90d30ade1ea43cc8b071c2e25d46c781dd07a2091457288ca86731fa40d0825f0b2e137419c8f2e89bb0f2c4e843398b2e2fa45f2863106723d2c86987170ece1ea415787d309ba1164236846708e62cdc7a983810cb60d9c30d8485047e1d3c32144dd88aa13742668381139e0ec2553c5150d710ce62c08aa7070a124c1b2833908da11cc59b842d0b6e16cc0dc866e86731374214833889bb1154229849309b92cde26e856b0932115a591c5370d9d2c3634e869905ce0f62542c69f0d2e0b0435c49f1858e1ae24dbc2830cdd20a61d88761899a1152369c46f08a9068612f89f103423d12159c373103d0aa61b8881e834319d40ec81a10566400a0d0c1d921a615bc3d48799034241f42c086d3055106860ec87672236434c86b81cd03ee073c14881a113ea15c469c800b031a064c11d823f02a91b4e00780131cde190481842a98b2226da0d0cc6d18e207640b890d30ade1d9c86b87a90f32446c0e781cd13ea0b3c69c86d320621f5c0ab827505520684435876103fe19061fd86408da7002c2cb871f070e0f1436946e78dce1cea320c82906950d4e26683cb1509097e59190d30f52097c1e583af099a15bc8a28a8484bf1fa45918f2f161a1c5c861856f0f320d4c3f4825f1e6e2c1c70b80091d2e33cc131848f02f20d340ce836b08ea24b47a5425f961a1fa41a98f3717c62f9c38b82af0ade1e6486987e10f52435c5838e1712ea363c0ee83d11036073c0e683ad075e1a8427d82ad052207e41fb83f9099a1a6c22b86bb090a19041a68645096a097a595c56f0f322c1c70b90d30fc21ea486b89e512ea363a591c7e916452c9e869856f0f524514543c3af14771334542481d890a0d321a9c7e913e22c341a983cb14ca434c2b7871707ea1ea48a290c3055e0ebc266881d06560dac1b2836322ca121474b826314752076008881d150b115422c832e903b384c5388e9486a71fa4586835300221c5c8618a8686a72c8c869871721ae1ea43f090c3055e3cbc5f28be9103a15c42bb89e51b1e0d4c54285f3233e0d8c1f383e508ce12642b54a8597d22f941c1838106ae137422b43538ae20fd41a98a84903b20741b28385070e3a5c7a58b2719e520761fa83ad07621334595881d06ce16042c284851e963d4c74b865b04c6190a595c35108ad2c9e1318820964727c47a24b178b020e1419e4b0d8fd23c3a4e8ca650ade0fd48a289d0961713cc22a4b0988e211523e0c1f50fe21f0426c47f388c61eec3fd44f986d61b4a159c3cb21a615bc3b387a90fc2451488d83af0bca178c195832f02b6055c27c82b30c2a1fca583c3fb226a2b941a74b05890a115a572c48515c90a36146866e960328dc3224afb86d60cf2273c53708ad137626e84e70ad52be625d845295eb1a7435c82fb0d9d2bc6236845495db11d42294ae988e6114a572c4cd08ad27de869856f0f5245144fb4ae388860cba56fc0b100dd2b661b5836495af25a41054ad58ade0fec3994ad3886617d2567c2a510052b0621685f48b4f004c2cb865b0b4d27c64f889e0957b1e641a64abb818e37da55bc0c71d25091638b856f21a60abc3d590d70fc20ebc0e681cf0bca13340fb82910d420644122869a9563031c75d4aaf836a0632556c29110052aae089814b025e15aa554c57f0af912ce259875a936f434c4db8766954f004c5354aa58e0e1e3a54dc6eb03992a4e1c3919e95230e041b24a898b1e0e141b24a879c2e29c474b4a85903a0eb2541c76d052d29fe0638ed294fb06640ab4a7b818e381253ac0c71d4529ce214833c94d7163c5354a7183fa29b6131817a84c307f40bd425f84c2097c3c04a6b870a0d9a534c9690699299e22c834094cb0f2c4ad4a558b6e16cc1468a53897a19ba527d12b03991fce46486af24021fca523c31b0b0215f2522c1d913a9290e86981fd147b435c0e64a3b8c86168c0bc4a39852228de12e823c946b0a4411b49f7865e110c1d749e583ba0f4441988c5899a0eba3b7c1fd0399134e8238527202d12b60638ec285af121c4f28ff283130f141d488bb08b211320c1c18913ba15bc2c482d10ece1f4c86987e121ae1eac38b87dd0cea27dc25683af099a134c267876f05ae15dc41981d302d6060c8ea42d78b121c5c3c988c503a6076c0b581af05ae) (ReplayFast.packedGroup 6 0x190c0e781d302de08fc34682a1875e133415384d30bd6115c2d382a116451a363b387d30e2e1f7486990d7079628a42ee84d3147e405a321c2450342060c86990d70aee1c5c15782910bd718c4269823b047a062412e8b0d0d761a3458286448b4b15dc2d285770642434c2b790d70f521f843cc89e51bc6001c0218e77229a2c1c7c285972071169614890d321ae0a9c269823b047a062458682e70bd61ae2122c5a50489190612a823a8b4b434c3d483cb075e15bc8a28a3b0305091686990d703060c840d0864303a2073c0fb81d303ba09146158c2d1b6619040038f6f008607f4725424583ee09143b387d30e2e0abc86987a9030606842c485a502de0ebc11f84cd0ee6064411a87a08ee7115422c8473145e3e346f681fd12ea3a12321c2450ece1f4c38b82af21a6435c0c181a105221dcc269823b047a405c11f825d0cb6190c30d881f890a1fbe22c84528ee7169486987a9075e13340d0858905221c5c15790d703061dcc0e681d302de1e8622a845708da11cc24289f10d361aec5804773a1a61ea41d683af0a421f840c1843d0cea072416785e509f60ab426cc29709b21e843b945a5848a1d9c3e987170fba434c86b818303420f141e88a290b4a22ec0e6847303ee37b464c8c970c8225d47c681fd16551ed60fe8f6e8cc30acc6cc42458306091480583cb164d17ae2a786ce848b091486681a10b12320464181cd03a2074c148816b02de0a1411e85eb106a3e12122c1a10b12320464181f721a6435c12281cf03a607740b5816f1bc60a144ba8e7703fa3e143308190848b072412246618bd60632122c18309e607e415984571cee378c24281fd07a209147c24641831a06440d685eb83560a9c8b545a78d2e2a9c22a44d38b0e17aa168c3cb150d0ace19091c683f30c848dd4183834207e40c182b320fa160c16888351ef90b5e161822106310b462c181b1103d0ace0c181f90342434c3b390d70f521f4c0e681d103a60a441598f7d05ae400c1e588cb099a1ed416842d78b1220d2159c1a1030607e486990d7039a074414881d30ece1f4c2b791450f520acc80183cb171a232c69c84cd035e0b460b581670ae6161c11f869d211a1a8451f42b383ba37642b7879921a61ea42c482b3206219044ba8e6e8567434c3d487170fba28a41d683f503a616240b782af0b2e0da424285a704ae42320c4c69f0d32143c4f8418383f22cf40d081830b06062416890d30ade435c8a281cd03a605ac0d881bf1ede0acc67e42d18342060c151831d05a206c486681cd03ba471c6cc42d18b06207a0edc2c318563dbc23e818f0442076a0c4c5830cc20a8c24390d30ade435c3d48799225207340e8883103a60774148818902d6232c0d884cd10063662151c583188a311c7ba8591036211f40b5816d031e088416181db84fa0a8a0c1c7ef0306277416890d321ae1ea40e681d103a607540ee81db05222d1c16b89dd03060684168856f228a1c5c3ee816b02de064c0d788ef09a6405c689865b06ea16aa477c25b03410b5e14890d30f5206842b7914505ae1c5c157857111de09740c78163046d134e1e5837109a62d7632d85aa968f3fcc6e083cb100613344654b3da1a61c5c86b90c303a228e40bd4aad88b6187251fc65b0c3120d63da881f82d6074c86542a987a20f2c6c842a7849e0a6a0fcc1a103ee0a9c154858308fa07e48188f7d03fa39bc41a90030ade451440f836b06e634e40df803d015e2d7241ac1a103f20a9c15481f708fa3df481885830ade1c5c3cc90c3055e3ba42478263069a190c0bc836b0cb2064c19e85bb02d610cc28ec22d0be909e6869856f0f521e6432041f9834207dc154847d054e29fc2438b470a3a07ec0fc859b0342160c28e8aad090e054433a90d30ade1c5c86b87a90fc21e6486182af069a0d3c1b583f9167a05e43228643032609e43618659106a16e43a685770af206a44f28373147d1d1e40787468a3b11f471288331ede0f2c869856f0f52451428e4b5d82d605b4161817e968f07f41fd8a2d14ca0f447b789b31b3111f62c8847c8bd7095c5c042a9854e17ac5a3856f228a41f481882a920051f1e3e384d896a7074c0e74b478342162418d82a70bd607dc1d3907d206215bc3cc8ee9091e082c1a683f507f60dac1ba8e6f23720cf469c8049013a144c21a90f107dd2b5e1fd83ac8bd72b5c2b78799168e17ac1a680c71d860dc477945eb8ade451486987a90bd63fca5a3c56f228a434c3d482d715af060c3f781fd155b0c6c063800700923812520c4cd155928ce243834c90670c6c8dd42a7834207dc153858f08fa198441981fd0cc2163c31890d30ade1ea48a28a41075a0fd41b2836906d60e3440f8b531c9520ce2c784dd1edd19862c1831d074e2a2453583850a6a46e419e85130cbf10a41f78975082517ae1e5851d95c6232a23ec1b103190a9e0fb8a3320fa434c2b790d70f521f848a282a71efa07f4737847d200629941fa881f06d60de41b28d390aee43c44f28dd888fb28cc1538f7d03fa39bc86987e10f52435c0fb81a10b1211f446583ad099a0fd45a3857713ca20cc5ae8dd888fb0f444ba8dd8854f28cc638907d18da07dc0d08597031a06440c981ab035a11f41e582a7200511f62cb81f7032209740c681930e2e0abc3ee90d30fc21ea433a88cb075a17ac29083f506ca)) (q (ReplayFast.packedGroup 6 0x467c240911718b909de37086df0ace15742aa8afd159613dc1f48475233d09ce64683c90d4604741b586e10dbe0f142ee8273143a0cf418a830b03da4744390427386d604741e283c9191a0cf42e0812104e614a413b81211176308213bcc8d0b360dac1e2833d06f20f2c1eb883516e62cfc18e8b2a84e732341b583c507920cf433284b508421a94368877f04e6457c13b466596260f2c58a42778cea0dac08e8c8d02420f2433c86a50d4e09dc351859b02721b7c36e866506f20f2c41a8c5d167e18940068a9706cd199609081390dc21b7c36e86db184230bc1e88625024a2a5c327896b0c6a24a213bc3c50dc225b419e812507ae0f446104273991a0f2435284b50da210843e783c50d46047409086790cea0dac37085630aba1554139827709ee0cf44948635094a2bba13bc3c9191a0f1408e81210cf20dac37085630aaa0c44181832104ee040c083833d125218dc31a8a8115de09c48b984a884ef0f1464683c90d46047409086790cf619d41b586e10dbe1b743df833d125218d45478a970c4a2a341928c2e84e7206433a81390aba1554318866504e609dc3d784f70642465a3d7c6e10f7e2a043c2c23514c51c8662e83cb185d0f2636e86e1023a219409c857d0cea173a08ec11d0792323235ec36b06e22f821e4c59d0bb21a8c2eb83c90cf2326433a86df0ace15742aa8315061647440f68a1714120fa437b84f687931b7c36d83150616288c0f68377a3a2326210cc4d7239904763c2859d0cea0dac2cd86df0dba159c2ae8555175a2eec0e9811d0bb62b441f4919f043213dc58184d518e5086622c85670aba1b7436f8ad107d20c8c2e386f704321c843b387d30c2e326210cc67502721b7c36e86db062a0c443278651152e2c0c3568a99046a42fc0b781c2823b1b7c36e859d10d21e142e3836b02721b6c5e48b79023a324426b8c410afa193c1b88375090a30a45a6833d21da0f145168ba2823b0dac2ce878516f2013c5e48bbb04321b7c36e86db161e171c21285670aba17fc35e85f10bde1f8c3fd811d15a20fa48cf86f708b2185c647411d8f5e2c64368811d0c2e323c37b8c2906ee0f243e74b798dbe1b742b3855d07de2de456883cd17c30cf46144bbb977632325e4c6750dbe1b742ae855518d613dc26a8b0297771b7c36e85c70cea04e436d85670aba2eec56885e507d21f84191919f21a61a0c3908b03152e193a5ddc3c507962bae19e8c2c95931f4c3b349c182be07b23c2c59d0b4219d41b5859b02721b7c36e85670aba315c2e089c1106a30841f4831d06f22cfc00683670f0a2b442ed832515d62a5c58186830e3a17c489987e302ae185c5ec91d118b91e1662b86750dbe1b742ec86a30bae282462e81e50cf22b2454b87850c51270662b836b1776270462b85c10b3a0dac2f887e3233e116430b8bc7890231724e0c6030bf627025ddc6a318ba2ee6240919e972f17ec5cb4bb7833605da5d6c36b0dbe1b7432685a10b3a27ca5cfc1af02d52a5e2ae8555089e13da1a9c5cb06a52a5689b817693d709744e3c23f04710d4e1a983ac9383314437b8c5c8f97196c62e432993820ca435687ca93831b8436f86dd13821ab433c8a971532167c4e349c18dba1efc54a859f13d619ec4e04a958dbe1b74581867b15291c862fd85ff0c061c8240ec81d0c9d2e6e8fa832a972f04e436f86db0bfe442c6514b9198ee031c5e348638bf2218a5c6c5630aba113c2414b818bfa116c2264b77801a0d9a5b7d0ed175d2d2e8768412968f2d2c65584d718fa17f45a34b4b8bf22d1e8e88ca8939327240e74b3780222c8a599c31d0ace0c5406080c3165701143954b23863a46ea583c7a30e592c168ed832c9603135c8df4aa7876613da543c013038128be2e5895a945347c40ab49f18e2e1f742d5409d80920272079c1810ca203ca4f2d13f075927760078974906f1e8c41b48ef835e1e3245dc6770cf227f241acc53186a0dc461047d5989e30cc1b88c868d0719f434180368f83172c36e86db06561e248a287a90ade232c2fd84cd0d2e32823d0c31506220c2c1818b7716de0dc45b6478d801606323bdc1d70fa9048e00781228ec30dc43b04773a4260d2a3b0c78d06951a365a88c83033a2fda330c6611696066c5994661833206945f8465f801200f2321c2830ce117ae00080c1017e08bc01f45a7859207c22d2c5730aee0e341b384bd0b65134e0098190855f130425c8360854f1f8486942a3971e2e442b540a38146026c11280c4854315d40034245a4021dea0edc4590ec1060e12281db0b1e16442bb81a10b06060c31890d30e2e435c3d487e1055e279415184d3054e169415042a38ade1e6419082a31b32001c58380431c49169619083d1079636cc8728e4a83b70a9c0d082450b06166c0c1843d0cea076c86985a509a607e41598d6689a707f441a41db89a6166c21e867503b619842d284f308aa1e2459b44d38b0606c423e818f09a605aa153c1a1048a166c0c183a7054e15bc3cc90d3087a19d42d281f90566169a2d2c7e10f52435c0ee83d1075a16941d745a79ace2c1c6e045a58a4207342f285e309f6085c20f87c089a70b8c11081f90411076e2c18c2d1ede06c40b581db02d90a9e2c18321151229ac1c2853523720cf4236865e848b091431881a10306169486990d70aee1ea438b82af0ae2) (ReplayFast.packedGroup 6 0x1ea43c9864f090a20c219fcc47002e170c15b82d987f60a8a15bc1390dbe1b6c4ad83ad0bf21e9c64e87930c9e12141a3427794de3262056cc5b191a29bc0498c990ace15741f485630b360e7c3b286e10dbe1b7418a830b153a2a8454f811d0c26167c50180ad14b1047637086dd153a176455040ad9382272a049c11d0dba1b6c1e48093015a1b8436f86dd0ac6155438784a10e8a2bcc57b8c8d18b6175c2aa80930ac61c3c25080ad0dbe159c2ae827707d22b145518c4684ef024c38781390ace157418d857d0b7e2bec1f78c4706ea1d141e7411d823a3282049c11d012632820eac01306cd024e8df8c8d0d4a3234056836b0b361b7c2b38555062a0c44181809304ee304462d81830022003400991c1027a104c5d581c50d1a07544bb80810d89024e26b8c8d015a1b8436f86dd0ace157418a830b0126300c60b85f9182a1bdc8e883e917fa07b41e58a0915a217645654093812609de26b8c9c8127323405686e10dbe1b742b3855d062a0c2c2fc809318ba474437b81ed17b20fa40ec8a09143a175c5104093991a02b41b5859b062a0c4404981d504ee09ec15b844d06d602b4646809303aa09dc13d85670aaa07e420942b789ae04e418883030e4a18f431d85bd0e460d740c6827084f7166c2bd86c484ef04e41fa83650022004c10cc7d9175507562cd86e10dbe1b745288a4b0ea6175c2ec857b07ea0d4a049c139063a47041b28093000d02b608e86dd0db602b426681d504ee324a0eac27b043207542ce8121015a148c08e836b0b361b4418a83110d4a0cfc58e8b4717f20b640e28b57175a13ec15b42d998c604e400682d914560d9219fc4cd0dba1b6c13b42d9878a1c7c39042b78e3a44f425a85a306f61f3c890817910720b64304427b8432166c18a8311038607542d1859d06d604e4370856704f60d943628011001a470406189b1177a22a213dc59d0432166c18a83110386168c370830b03da268c5d682b70a9a0754090836b0ace15742aa83030826081400889b117d2323416c821103b21c544eb827b07d202bc19f427b962202b45d684fb0b3a048429185a3096a1b843688b3506f61e04906827b1201182631b86c08a9b475c2a68bd103ba2d8a2a6c1d903c22d9a10cc36b03aa004c09c8365063a004c2b38555000e012420940938ace1554049841283ab311c10c86db0dba02b426681d50d2e04e436f864f090a16fc1b5837106ea316c57585670aba0f141f783e9079f28b4151cbab0a522d4210cc1d50b3604741b581390dbe1b6c2b3855d1926318c3ea8c4f0d4a0c6c1ba8b57067a0f141f7857d0c9e12145168b6e83ab04741b5859b03aa1f54655919f0cb6120465441d58dba02b426686db0b3a048434b85bf193a196c31981d5188231245ff8c3523a206820eacc9d0b7e30441ba83710b3a048431986350ace155420686dd015a133436d869b05220dac2cd85630aba1c7438b86eb0f26075435e82190f86073c0e8833d03ba07dc37182a322261e8210cc36b067a20d20eac5670aba0fbc62d87c303a207dc5d5911316a102b62ce8121015a18cc64e81d5015a15b42cd859d023a0dac09c86df0db6159c2ae864f090a08641e787d5189e0dd45ab833d078a0fbc5168baf0a5300244ba43cf8db6075436e870f079313cc13bc2a50d35086609c86db0dbe193c328836b18c620d48cf870f0dc21b7437b844f079231743098afe83ab167409080ad0c66168c1b581390dbe1b7436d81d518be194426b8c0318a217f462e82190c4d075660880ad0b3a048431981d5193909ce22784a483ab02b42ce86e10dbe1b740ea86251932181c3048ae683ab02b426b859d024218cc0ea856d06d6158c2ae8a6f09060cf41e288cb0f4a1f9c2ef86071721086685f859b0dc20c54188830b060608148e8823503da070c4df89a3039226c20eac1390dbe1b6c648864f04320dac2b1855518820dc4614919f08ea128a056c0ad18ae168c2ce836b0b3604e43708c0d0b9607542b787ab07620fd42bd83650022004c8e08ba30fb226c20eacc41181a1af42e5865c815b167409084b506d6166c37086dd0da2159c2b1855d0aaa0c54188830b06061a9413b864d0be21d9c2b787b30fce1eac2ef85e1078a108419e86650d4e07540ee827307960f3c5b683b107ea14a42a686f50af61b8c60e8017226a02b415180af118d15ee09c8315062219da139c59b06d60f1419e86e10dba2bfc09c883518420de41928b3f15ce00341b38485089e09cc6284277823a1a941b5859b0272159c2aa8277078a177419e87210d4e15ec3bf876518420de41eb8b3f16e600341b28b4b0af91dfe41a8765879630b22bdc6dd0db615ec3b2472198c60f2c61946a798060f2c5fe46a58b8617146014277a22e09da33bc365089b003453b4277823a318c2ce836b0ace157413b83e9233e2f1c22c81390dbe1b6c32d861318be1944327848507923144892844c87931b8436e86db089e1e1434d42778b3a0dac2cd81390dc21b7c36e8ac70be20cf43d9883518420de459f800d06ce12141398c5109ae113c31287cb18bd09ce36f86dd089a2e0422c8720823b0dac36f86dd0cea04740908c8d0b820f2433c86770d4609cc13b86a50d4e445c390c62518b91a9e37085670aba0fa43b390f5158e048409c86df0db6116454b864f158618d41978c308d4b))) (q (q (ReplayFast.packedGroup 6 0x5840b581230b660dac007819302c5059637581ce82c7311c5fb8bc302c601a412e8263102a32720b1c48500da1d620afc03502c205ac0008c5b0ace157418a831102be004c8e0800d0186071403083e900e62eac3ec850513f1058601a81390dc21b7c0b0816302be2e2c00991c1001a0fe45e78b2f0b6a07f45ef819d133d058e01a81390dc21b7c18a8311001e0044004806b038216d45ef416198b6172c01a81390dc21b7c36e85670ac60c541888163001e0044004806b038216d41d186611342269c4d286e302c218bc2408c8482c700d409c86e10dbe159c2b18555062a0c44181815f0026470400683f922ce04f406185b50cc223ec4b988a5133e01ec06d8b8482bf159c2aa840f006a01ac0008c5b17563234641875f0a5616bc13b8072823b17fc2b7406d82721b7c36d864e806b158c2b3811d02ca16c401a8589074a06bc18181630622265c2b18567023a05942d880350b122c041cf4035823a05942d8830b062a07b418881c7006a0ca48d985630ace04740b285b102be0e7c2c2828b06520dac62d8c8d190601b464c415f862a04740b283110b62071c1b5819305160e1c62d8c8d17d230b460881d90796247208ec28b18b605940c9828b0ace157408e85810afe160c1f48c8d06160c540f686df0dba32645f48c2d18220f2c0ec8a0b02be2822226c3ad0f561cfa0b0c6070c2611320afc6130c221f3208ecc8d023a1614616811d0b0e1b7c36e81610c5208fc19981650326057c5f4844d8e6e05620b0c165023a161c0c9845917d230440ec88bd21c504766418165089a058c2b3828b0aba45e40b085891932323461683cb092212cc2ce811c89671b7c36e8ad10bb22822250c3cd12b5124637086df0dba2b34565861314b511360af8be9089a30440ec8c8c889b0ccc3b3911b13be0592199c5c319190ca614585670aba0ccc1f442a38026063a0b2c28b0ae604e436f86dd0db6159c2ae8c5b191a170c2508c8302ca327432782a30b12161c8bc8c2d19320f2c19486a319421a5c34c84cd171a0a442268c110bb21242226c6e10dbe2b2c3088abe86531b8436f86dd159a276c2cf8ad0864f01140938074854732345f48c1103b212840b28c9d17d20c9c650815f190632341458c5b0b8615742aa8c110dca0ca426684f709ae311c89a84b30ece445c88d850513ea0a8a193c6db02be32341458c5b0b8615cc36e8699052230440ec91fe82cb12846418c8d0dc21b7c18a830b02ca16242c28c990cb60c9c22685dd0bae07b450e444d82ca0a2c62d84a102be32342e18c830b122fa43b387d30b0a326432d86df0dba27cc51f81530e822882193c4a119060a2c62d8c8d0b86057c0b290d30f52161464c865b0dbe1b741938333089a32843518bad15711136646828b18b6170c2b986dd0db6231434b43278942320c0b285851932196c2c48c8d0dc21b7c36e8315061611320b2c4a11906057c646828b18b6170c37086df0dba159c2ae8c2d07d20f2c25985871932196c56889d915961d9c2ec85a121ea282419381650c2a2972259c28b18b6323461683cb0ace15741f484a102be320c2e186e10dbe1b745f4858b0ece446c87a90e3065611645d68629047e1f5c0ac85d90b462b2a0afcc8d0516316c2b986e10dbe1b742b3855d062a0c2c2598c990b0a161c61683e90796079425a815f0c661136568844d1595057e2b9815f0c06166465044b5985a32342b38563062a0c2c1cf8a5f03da047608e8a02896717f42fd87db18e512861458c5b191a15cc37086df0b0215fc2dd8c2d19320dac1e587c1182111362ec81ed14110fe618a8311001a2a1a1e7c5a102ad0a2e8de828a87671b742b1855509421d1450a437b8e5231fa1a3cc9103b22faa145c28b18e50cde3f085e285e704842eb803683f300240fc428b8ae60a2c02684f107810a2e14585750ace15741d983b708aa0cdc1f982f3068e025c8e343478ace157419b83f3062f049c08942f38ace0a2c1d98457076e15d418b8555060604f41798113219246d219fc1d10966021a145c5730aea0a2a13dc04707c20efa13bc5670aba0fa41e285c302721b8436f8c1117560d4c2a183ad0fb20a443d2911b04ee320c2c089ff0b6a277c5f442778ace15741f483c50b86155420986dd0db609dc03585730b0a256c34c8b97194109de1e285c304f60cc4199895b0dbe1b7413b87de85b30c5418581f10b5e2dfc0ee8c10856f0c5418581f11822147c458807f13f109de2fc85fd02bf327426b8c72815b0fec4f240938d46282a035c277191a316c04985670aba01ac1f7806d988e0c5418581f10b861b7c36e86d116fe14146088b1b056e07740f283f707f2282c16c8a0880d7159c2aa840d04ee02b462d8c8d0b86024c2cd86df0dba158c027815f07460cf41e28c4716360adc1fb83fb07f20cfc1a38ab90bb21aa4502806d00d6259446085250e22457c36b43478b36159c2b183a31636170c19e83c5056e0fdc1fc833f07f62eac021831b0dba196c2cf8c9d068e274c0918974868f170c09c86df0db6181c38b879310390cfe37086df0dba1b440908ab515660b6635186a90cb6198c4c586be82bf0cfc623801705b2170c36f86dd062a0c2c1a385db0bae284c57081ed0b3e278c0af8a610696182c4b443478b8604e437086df0dba1b6c56d8add0cb6181c64e90d30e2e) (ReplayFast.packedGroup 6 0x1bb624e84568bdf087c2f746e588e61152371c5570ad2104a370c57f0cd616ca36fc4d5222d18d62e086348dbb2c1c8bf46db8292052c08a46d7847a192c22b46d5a1d637da368c29904751b2e0eb81568d8b15e437746c18286051c0a08885006624f235fc52d09451af61b88a688c430a2431086728d5b131424146a98b8a1d72353c36708560da2352c56d02c9174e2e9861c869348541a44699878210a41e1468d870e2dda342c45901b11a0e27884568cef08ec13e823c8ccb0f841de44b78b9a2a121bdc2db02de12dc49742b788520adc22b837b08a9198e2c68a468cc3163c1c285810b6d19760f081568c9b095c497409b829e05240088407013518f60cc8a9514f918ee89b81568c730dcc0cc891c8c6f19ac31346358d4617ec03946339196172c883462f85721aba305c66b0b7118260e9815a8c0f052c08945f380f62d6a048c42f01210a16142827d031d028612a91ac813f027c00080a08bb70a6401a41f3871e00341b241ef83de0c1c0f945d7861a0c1413e81f102cd16f601f8039097610e409c44ab843e109c0fa44a789561544253439f86360c742a98551073d14fe29f813c8b630f842f945af898212e41b341e983ce07a401a45a38096101c1df459f8b2216da2cec5950af911f60d7800b0b06164423e816d173e063c171827d005d166635986b90a9e143c367869e8af7143c35b456b85ce1b32048c2250122030227dc52d09f5159e1e6832a8ac70de4195455d88ae115425c84a8874b004c1d2455b835e15322aac513027115360b582c302d914ae0d8816a8a4b004c1b443f18852104a1f6c3f10ab60fb2291c53b0d99147e1b9832a89a7165c269450589de115a27dc4bb0431135e1ef8383027112de13f83f8896b0b9429c813c89670b9429e813c89231c24043444d85be04f21fcc229057a00d21f7c1b10b2216e21e4c14f029a002c0d780388773052c0a6916e87670f1419743ad8f321f921d2c59706c90dee25c83778a6a04e21acc4ef07810d561e583ac868f430c3c9834d0c7205e2199c649136d0ca625e867084e712e4139431988ee129218ac2c306230af411d430b8a6e0b9c32586ca860717140e642f385e6014c02b88ae85e7253402a888a85b3132c33942d789de115216ac51708a90ade286851308a9030e03a80710456030a153c471053b0364069828722cd00be01782d6851700bc5554277805e0a7210cc02f05a904d6017813483cb00bc8cd4185805e1b520b4c02f235d04e6017856a806b0c64017c02f0e2600d201bc3c507ea0efa01acc8d194200d436f86dd0b82304401b81390d46326431391d1047e05a45f481658dce056a09cc037182232842e08185062a0c2c09c81ed02d205941e2807282cb00bc0268ca10b8206140f283bd099a1a2c0b2882283cb1b74505802f009a0c7c01a800703ca46cc5bf83d7185a0d0419e919908ea1c3c1d941e58ace15540468b33082904e601b8c11194217040c2813903a647fa09cc03523c104861979145100901ce15385e480c308fc30e4037805e00d418f81390afa3044650831506160a4411d8073006e09540f64037852200bc01a831f027215f411e804d19421ab436e803702d207240b580070302270c52483b9138900de01b823b005e00d418f81390afa061465086dd096e0ee42788c7304aa08fc5f48061193204840e3c61d23e6201a090c03508b2116c1a08c2c80e71ab401786db062a0c2c351867b1932048403991d103da17641dc8a1a830b328436f81390db60614328864f0d0a180c2fd8683191a0ddc185831503da05a401a86df0dba31cc64c86250c4e113c11a8a00830b17fc64e41778efa0cb20b1c3f5069501ae1f0817480c300d4537402f805e018402280491666061418a85670aaa0c0c20982091756159c2ae83ef00d6316c15b82d882c301f403d835282bf02bc01d4125905a048e376917e81e7049429280a58de21cb2035c06b1926472c63586dd0db60f22039c2f303c901b60ce8176805f018418e802f000d01ae33a806102720c7401a919680c301840b8806a80c3159c2aa840d00c22fdc036875f18b6323401a86e102721b7c2d9836b0e3227fc60883330b6a064c0178b5117d22eac0ec8157139a1ce40be86fb0042029404e406d806a1b8409c86df13fe304462d833306160c540f685b503261b746468be903b2284450981570bae1132017c02f182101a6247826300d100be0368073002208640368bf7005e01cc006806d06160c540f68035062203cc0e2825502d903ce62d802f03a6172c0e68757218600d409c86e10dbe29342da407380da01ae01a806b02721b8436f8c830b6a16cc0c9836b02c501b61858315005e07b400989ff00c300d40358c82805f00d4017801300d601844ff8c8280c300d4017801300d6058409181390dc21b7c36d85630aaa0dec07985b4805f0584091831506220c0c101802f090a01840368271068e08641aa402f80c20584091803502721b8436f807300d6057c017837a80e70c541818203001a0fe40af82190ea60d64397406182c20c540918001006a159c2ae831102d6071c00680c3038a01841f480730a3d071e01a816b00d6071c0df8c82838f00540b0c123006a003c008800900d647840afc03502721b8436f831506220dec0e085b48247057c00880350dc204e436f80030002)) (q (ReplayFast.packedGroup 6 0x27962e58fdc93c713d41e049df866e0cba0c1c6010305276e0578070884310843ed49d98b8a3efa4ebc2e30405274e799857f1e71148e32a82e70a45273614186728fef0fec3fb87c293973fec2c48f3c938b154409e49c39e7a161c83449c19e3e161c7ef49bfa0be160c79e49bd818e3b7a4d8cf1d0afe3c8a4d3c7050e7d058e0b19112934b3cb42c28f509347077445749a193423d1c2c490049343161c2c28f28933f2a9402d499783c247ca4c5c19b0d9518ee0cd863b176d206e40d87668f3f1e7c345477f8efe3d3249ec8170ff923061eb8526915f17140e74835838a059a40dd0f50a4d206627a83c28ccf0dcc33347e38d4224023e5c1d913791dfe2c4900c8ee702bc03747238d461c8a36ac23f02b1199e3b9851e879f15bc8698767228a1f8488d83cf0655185e23c839706750cde19b87888bbb089401a43cf879e178a2eac26f0ca91746244834e8b33166458645a981760fa2257c54f0ab2128a0e3c5d11032071a210c01303e606ec3c6818f0666206a1eac36b090a07520e3c5d1038e0f52054c0a90b510d660cd81991999071e02284af038e1164229898b1279071e11f81c71c2e12342ea41c7895e08fc0238e171316071c3bf83c506b210843b3911b02b206646678cd3115e335a0e3ce27038e388a257c23f095e177433344af8c2e08fc25787cb1182071c36a8ccf0332056488d848d0ecd1b5600687e28c2f185c41a45dd8daa116c2ee4835932e20d4023823f0ae61dfc1e283bf07fe049c0614997808e262e2ba872a92ef02e420948a9878a0c9a3bfc32f0efe1e3c71188a91c3925b60378a2700e90b0e16181ec92d70a243394965850e24a249ec24b024e034c494c4bf22cd24768ed8720917b052c0a7806e8ecb09bc8ea45dd917a1d942ee8e32918b09bc0c5473d8fbe39b22e8c3d50ba21cf472c88c5091a116470b8455099a114c242823f0ece15bc88d87990f56056c1a68325123a07644658e62923b445c718468b8d461a2a480c15b0bca1f8439d48c7833639da462c45909e21152454c1d923e51cf62e883d51c2e08fc45445d58f6e1d9c1e2911b0baa056a2e8c6170ba11b5645e8e3b0eca17762e287d68ba30f542ee87cb0ba223122eec3d50daa39bc2e8c0c7047e380c70385dd0e7a17423e6c3c50f991b5602385750ae6384c7078e15018e1b546608373065a1ee48a283f50ade0f0c2e084f51c35231673687bf1cbd230671187bf1c4104c609880748ecb22f43b281d908b638ea45ece6d08b63a023bec2db00690f761ee877c91770dcc1a6448d891a39921bbc3c30d320dda458c00b056522be2e085dc915339fc74287bf0bba108473248a5829a052c068481b86a2206c1a88ac10b750e36249838d03a921a611282089073074c8f9481b844e16ea40cc0130fc715d48e347cf8ae2195432884bf0a6e128a3acc3330b751d06137823887ab206c1ea46679c32116c70946179d0a116c737448d8b9638e21eac3d5091912be73387bf1d01123673287bf1cfd0f5641c8e1707aa10865d380470ae639fc2e088051d110f561ea80470ae62e9c3db83c50dea0efc26d84e507fe04e4249846b08a50f561ea875d008e15cc3ac84ef07861a6429d841487ab011c5d48ba51d0a39642f8856f0f6e1f8c3cc91450e820f1419684af068a0d6421083711d12381473f820b091a17741ea86a30f9e090430b88190ccd15ae2b5865490cb0dcc196483994f639ba41acabb1c2520c62858513078120b60cd87469047172c1d8481d865a43dc1d8474784c605e43a38862903711643c142b7856e0f0240ac3710699201e1b99216900b13bc1ac82b7856e0f0a3a0c5730f3245143a047e58986114a3efc0c71c051f6e006838f06cd1e2e0638e0685a3170c16845d583a60c9a2e9ca190475071e2ee81c70ba30cbc3c7878b22661f8c2e9815a838f17542e881c68bbb17c438e87b70fc644cc30e85dd02b51f661e5845908aa133488c47d5a28a438a3e5ce110f7e38523e0c0c71c011cf62ea85d102b61c8c3f1873c8f7f170c3d7c3cb0f6d1e861b88b048f0b1e142e385c11cc51e1673485c31d051e0626a85c721f51dfe19787cd0f1e06648998ccf21c2330a3b2c7651c651aa60ec912d0d5105de1b9819902ed1df61f181388ecb0764736475f89f60f0a3aec75d0b9217147414759808e1d623aece3f0b8238da3acc4ef06b20f8c25b4753a2ce45a425f83608e8b03448b880d88e830d3c01b832e8e5f09a411c472d818e3822394c5c51399176e16d85da863312fc18c41838b86060a392c5c314c90a2e022828a813b004404e437b8b0e0dea26bc38109ad1c8e2fe8aac8343170c0d047098b86206a054c21f0151175e13f85d686ab170c1aa46e18b1a1b82317c5090c5d19962c28bb88c43011c33242738a5a09ca1acc5cd06b114ae2c1852a8b57077418143ef8b060fba07dc14d01f514fe17087088a4b130c310409b8096026a28dc5970a4907ce2c781f285d70bac29f41d58b2e075223ec3c908f90b6614782d8866712f419942cd8a360b321a3c3470b551c861bc832c8e3310bc06047158a2a1ada2f7c31d23d502a621380a90cd217ba389c48f06991c4628786b48e1f085c0fa441b84460b8c20d442b8aee15c41ed833d08560efa384c6950a6314c436646f78ece1f4c30e46f5808e0f02378c1f7013d) (q (ReplayFast.packedGroup 6 0x51c0a08145005621bc08188e1059205fa081c14702820514015886f1086042c0818027236a23a40a986b48207074c081810b0bae051c0a08145005621bc09f8167058a177447181c9046a23a2081c103058a1b420a9c027064a106a081c10b005605040a28103048e238447b814710de210c09f81df02d21df48da827f11ca00a446f8153043a23aa0efc10b005605040a28103048e238447b814710de210c09f88e90392238c2ee827d04fe239446f8153043a23ac01481df064b217c8e7421d8282051446f814710de005c1b5821d007e23d40048610848f0b240f54103828e05040a2802b10de042c1158225045e08cc47088e311be23d447b81c911d2051c0a08145005621bc4218017236a00a44758235043a054c472402b8216049c09581290192032c0158025048e24e4192823b020620ea123c031019205fc0b3402b86fe032c06485490a8a0bd417881470282226c44f88a30c2a184c0a882470ed21eec231802b125e031c5e2402b8282051c41f802a8c2703240a0814711360dfc45180cb113e185441f81270d6200ae01591b50c251ac6085854505ea0bc40a38141112e07bc44c88f702a620ac358437f828e05041bf885b113220fc06481290256049c0f786b9005646d411d46b9925e1ae242dc14702820dfc064889b107e074c30991b50056225c0b3815317c5087617b82f50b42087449e81a886ff032c06481290256049c140810b027e0504018803302fe059c19285dd10b6040c1bf894690b70094085883b90b6001c18f831b12910dfe0a08103009a0dfc49d894911f1177617185dc86ff0cec21a8064864b00cc0188025019604ac093854b0a92050400b883b009a0124308897312f225f44bf85a1064a0dfc3bb87fb11910c96191832512f6252621a83ea927308ac0f548f991f20c9449c48259506209242fc105000d217616d82709077050441d885d0592019c0bf485d828e050441f800690b7074c0a080310066059c19d893b10b6217c192885d000d217e42f800690b7216c0034947931a07244c0493b96d2075c5e94939932207244c248f9930607244c748f783b207745af482b905645f412348598b1205aa41dc859000d1dd652b82028e23054c5c381fd17951ad60e488e28cf71dd441d4613819208ea308c43b158d042e0858bb086170b2401a82290615169e11485a6866708ac1178166861708ac01c410b8216031c602410b8642042c11d86d1101a2bcc072845708aa2c2460983330d6a0c2c08490e909690c2e0a181410616032c49c89490c26251a185c14502824614472410b864205140a0825104b208d46098afd09d213cc3888c1902160c2c06780c908a623c447c83330c2223da185c14502860504466893b1292033433d84530616252a085c2e50216001c004813c95fb08d422b8455019e045408b8049096924a6140892895ef0a048b34af38286051c0a0810f020e043400380d1004a221245ec4450e2d04c602388bd02720f740984069833a0dd4034477d84fa1df2134c269049608e23e5c7cb03992bbe37f914500460cb40778aeb88b2035a573c57f08ee1154229875f0a5a28942544ae18b1e15f256ec19922950dde418837695b709bc2ca865695a3129c25284bb06c92b360888acb85ca08f2563c23301812b1612b823906f608ea561c4530b0a2aca55fc071085e023406142b78aee0ada1bbc4b906ed2aee28584b90a5a04e2559cab3233d2896512862a95730f341d74ab5824e01c2559c34109f611522aad19f067a12e42aa4aad87c20cf2555c1d91b4d06fe0df80a0954b025c08c4aa38b0e160c7eb4a3f8b1a28fa510c045144110862cb84208377165c0dd49e593ca419a50bc31f142d156e005855a900b173440246378afe18da54ac57f152929762e28a5c94c3171453049e58b86279220fc41f0e1d057e004815e9033013440c45ed809a17b23edc58f0fb5197e057865e95430c7c0089190953f049c0884a9d863a4412547c19b1451278e7a085cb1e451cae18e872a8377004c0dd45a38096101c00885a2837707cc1c781bb151d20662e689e28bdb173440c44b186d619642dc4425884a0df425885ec952f10cc54b4a998b722a5e11885f4952b19ac312468b8b821a2a3a3d04b0b923ec2245c48b0e8d182e0c9860a951f0634048803c951b172477e4a878b963aca540c5cb0b8e3ae253bc1fd1cdd29be2e58fca94d33f2c532c5c92121298e5318fb90b8e3f42531c5c90b964172530c5c92151297e83385c7215129762e485cb20d9296e1e681d70c6529662e58ee094a3190c3154a4d942a18047814a4b87ae0caa524c5370d99168e1b285a306d1148e291864e8fc708fc3f14a3f8cd61b842dc8231158117863f385e08ab70f242ad4a2b878a0ef23afc66b0c55168e04d84070ebe168a513c6a10c59288e335864e94430f7409c84e10779156e2ad88ef035e2e7c0c7816d04420b8c1428034943b0b843674a1b8c5a1894144832894330dac1b14a178b9a15f250aceed0bfe3bba4e9c9d30b0e160c81d4a138b8643ea0e3c1c71ab5284670a85871d01282e88d89e6879f0f5c0f083ce94131e9c0fb90d0940b154c1f447cba29e178a3dec5cb0f7a1f2a500c1d9039927fe1e585c309f127662e189d88f7b0f2c27c47318e621ef2205c40b080604e24f9c73f09f345143d584f90655) (ReplayFast.packedGroup 6 0x306c5b28c010b8e0f341d787a521ea0b22361c309062605440eb81eb02b6020439d81f71479106e896876e85eb0a4417a40e78db6155c0a4814b0abe106c27b40dd978205240a680dd1312036c48d40dd978205240a680e701ba23b2360c45921f1152610485488d730a4435246b7927e01444bd46b18292052c35846b38292052c35946b589e20df2359c04902211ac6278804d02251a1e39f8a7c8cf7170c3fc467987ea1bc216fc2df165119c62e18a5e8c970ee45ed463b83320562309c74b02f5152e3a4817886fb05240a5837c84ef152c13b8bee803726ac453801b11f918463cb880f10c5181e0ec80728a9706640ce8bdc803f007c8a6446583ae1a92040c14f0292052c04084650a9627e402889548a9701ec03f89928a93172c26688cb07620fd404045458f4e1eb486185418dd6139e1308a3922990bce0a7814b05e6258c45f8051140513660ef80768967052c0a6847501a510fe2c88a46884b1334089441f870a24b220dc04d02210bc61e881dd0c6902060a7814905e2106c20f805711320204455441f829e05240a588870102221220dc1490296015403e805312690bc61fe805305e10ff60a7814b1166015c446437f89ee044a1bec0490225062e0d8859103150d8e2e581cc86530f143194325854a13cc36d430b988a0fec62c42f78ede007e8628260803b007c00e887485eb05240a5811085e305240a5895700f62502177c5570abe0a9427b42e583fa18ea171c14b029a2294069823f08b247e216fc0c716850b26413832e84fb05243034277834a06745e64247818e2dd2119c0c7173105fe18f817e844b0c4c184821d877207aa0efc3b906120c4c0f641a998de069e0638bc0831f44ac3b7418188f211fc09c417f801246420a9c2490471051e29a84a4828b12042c2862a8283165432a413f879a43e2085c2df159504262ca88c48207115c22a84b90a6a12a207ec18102cd03b633883290fc903260c78223032103160d982010f1902d6359857b0da61ada048c6cf07b2139a047c2870471022685e8adb00cf12f44b54033845e0312018c5830e8500ae17182dd047900a618f9208804f00c4014802b028e009c0a18033107a1bba019c009028600cc0478089000e0c74190884d109e019c1a288510a7212fc2514067976a031c61b4031804e00ac00481430282212c8dd402b8052009c0858143028e050400b80670056221436080310c2224cc4a285a1016a250438c8091045624dc49a80c90e9a1fd446440c985ee0bd40d381a903fa075c5ac40b58b42051c0a08143110a152c2a482f705ea02d44a582e70192107c434893681930b9c14087fb0ffa1ddc40b837d034e0d140b889430c9609c205ac5a10282152c2a482f705ea0bbc2a0814504ba03240fa85c90fe21fec3fe882f0eee205c8b1837d034e17fc1a285f10e3a1c6c89e80ed04c22e0a015c0670052009c085854505e20bbc2a08143028e0b9425a813d05d6154c299802b016903262a582f705de15040fa88370d8500ae01482e5027a12d429e802b0aa6019c013810b028603f401280c107fa089408180c9109e255c4a78007039204244af410390a225444ac8007039204244b040fd85ca04f425a853d0056009c0a1814701fa224205ac0b5107a22444458895112600b4003810911121a1c444823b019a136421f888e816b009401980c107fa2134112894d000e254c0e4810912b9019e03384b30052009c0a18147028222143608031017202dc49980b50b3616842fb8944816b050c01381410052051c4428031016e009436080670216005c05a817113ae24dc0fe8ba4816b050c0a089331096152c2a482f705ea069c3a8877706fa0d0c506820c80cf019c0a18141004e00a40a38103004a02d425a8851238d040e44284b51121019e01480270286051c242802b00ce00b4012888b01fb2234064c3451885019e0338027016b050c0a0884b238d019e242802b00520a040138143027e051c172813d05d614cc40191c710ae20f4429884f006602dc426803504ee0d141608c4d0cf22152015c0290502009c006836306d2146c1b585930d820b941384029828a009c0a18141119a00ac172810b096a236c09e85530a7a019c022814710da02dc46c884100521dd44694029828a050c0a3886d1082001c52b800d005223541a28b9303fa2fb2033c143028a051c43683fd11a22dec0ee8c888057050c0a28027028e21b40a088cd011200244208006804f0324093802705ca042c2a48145027e005c033827d058a00d40808235020608bc11585dd016a08cc25a80fd005600a409e82eb0a7a033c12a815311ee077c0e4891f11fe2484491817f1249077e2a4814511fa24444898915123205fe2d083450849054e2a282f105de15040a2890d120a242c484890f087e1a1c26c41038192009c1628101028a051c43e810b046a0b9409f827d006a0bc417785410206088c01c800b0012081a081c87702a60c2c00482eb11061a1c361867b052d019e0818026805700ac0338225044600e2033c067000d054e43a8873039221da064c0270192040e07f823a80cf21140e488468057212400340278216051409f8147028200ac4378103025a019c05780b711c2054c00589d711c60724474877d004e05040a288e511c2237c0b3871082a7051401581410206011442180068207)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249a02bc0db178101562ab856903be103c185805480a32f04063808100a212cc5ba405181c201ec1a18051099a09f40ef80570aae15a403e841300a9038603d81a7010a2e6203dc14902960124089807b0d660bbc042c4b3010101560a584d307fa0154029894e80f71ad40d44051810a02045e08051018e12cc61c40519782037c24280e70a360fd403d804d03be0124022814f0292052c0a680f3119a23cc43788e1021e01444748b5b16ca03840e4849081cf01ec0ef8081090a00045358049008a05340a787ff061e052c18983010406071442c827703d6026e06f8bc080f72f0406f85570ad2026c03d841301cd07ae467887111f623f48bb80510be5039e0ef814d0102053c3ff848506260c0428d8203043a039c078c58f22a5039e040830f029e05240a58313029a071442c8277119e21c447d84ff051501ee0a4814b0222052c04d814d178205241898301041201ec07380e91199039e18980810296053c02f81490612053407881f101ce03cc470805116f903ce0748bc081cf15a418985f5029e053443f887311021764645407b8102052c0a7805f02920c24189814d10fa23cc46e891703e201ec145890c8137053c0a48011010212145358569062617dc04c8079178203a404d40e196ca208c5b8409b8292053447a814f02920534437814b119a0204189830103be081447081d500a20ad407985030a0e23c419888ec810b2f04042809b018e1b6204dc085009a1ac4040814b029e017c0a687ff013608cc19282df044a029c5e0814f0292052c1848313029a472407381a7180e192c06883b903ae08d40f588ad01c22262192c0810296053c02f8548844b1ac404d8233014e2f0406386b1029605340a7808100be301c112887303ba31a2042c0850292052c192804923910c96042832506fa069c61c437d8102053c0a687ff03be2f040a78149029605348ca81a7180e2e645ba8b43014e192c0eb887301b62262042c08109660212145c05116b502160a68081029e155c2b2808509461ffc2af84f7029215a41be828b03be08cc0d38b75180e2d0c32580a703ae22d2119c233178102162ab855f09ee05344958bc1029226640708a79010a1b6a316c5c10add09de13b8b49165a066c59844d993b227921f5c1e113cd0f26000803a867f25a42e842e38bf61a2a098c1d703c2302a040c1310abe15a41f9808082630b8c0ef85650aae15a4098427d809a09f2171c55f0ad202041f5814b029e0b260ef9194843b053c0a59194810711dc12c862c810302040418bc1064a0b8a041c0811032020c04081df064a053c0a5807701bb091c5e040839782077c02b808301b60372041c3cd07ae315202bc057010503760a5814d11ae053c0a6890700a221e202bc14f0292052c02b893f00a2227202bc14f0292052c02b80551109020606e8081029e052c26c8b6481bb020419f8c01043a0f3406e84cd01020cfc02782c881bb052c0a686db1022037219fc08117821ac40638c0685eb078431a42f391da21bc02988cc843b2fec040c14f0296020410e84d916d5087604081df1782053c0a683b917aa075c04180db043a21ca171c0c71845020e0a78149029625ec49a8053113101f65e0814f0296053403e86f101b60bcc439408185c60bd4041808118b20cfc0ef83cd0d6e1b0c1e484d28d87053c0a483f50d860df404f84cd03ee450436746c383ae1c6235bcbc10292053448380db12f5134e0a7814b1186281c028896687931b8c35980dd010b08d4452408181060cfc0ef82f505c6155c2b48079010a07dc209808082c3075c37386ca810b077c027808507ea05841dc8bd70d6e1b0a0b0c14902960f340b0433f8b96172463040859782052c0a681d1067e1d5c06d9139010a087402a8710843b052c0a688d100a6241a041c2f5009e0b8c5e083130602053418f821d01060f240e8875722721bf41fa84d3067e021411280db014e031c358804d0c962d0c0eb8a570406240a37ec04f06120c4c18086fd041207c45d081dd07ae27e237ec3130602082437e43c98b922f0435880c718f5020e38d81f7043a0bd404183c88dfb013c11280808793013c5e080c7044a02041e446d98d6230e2269c21d1782031c1e4c6b11731020e1fa821d05ea0b8c2ab8569082a07dc64f8ba703fa2fd42cb84d3002606341378193193617fc0418b4f07921dec5f240838aca155c053808300420dac0ea86b10949020e5e0814f0296053437e870b21ae020c0e786f101b60bce02b886c843b0bd402782e30aca053c0a483090ad20c4c025809b0e361b640fb809900120e845a78c4506e60874179471b8b92327a36cc1d10eaa446c5e080c70d62192c0eb815b0d6f08fc45245499782031c3588b7485eb053c0a581df00ee2df2171c2f5008a0b8c2a483b916c1152614886db01ce0bd402286b10d66133416482e30a92077c36c83cd0d6e1c661dc8b888d6f05240a581618de21adc3788bc10296053406d81610e23014446b46f19782053c0a4814d113a036c43c46d987722f5a2a4c3b917a90b8e14886db099a039c17a80450d621acc16481df04760c4c18082e316d62e3c60f81d70a9208fc369d1f70f490b8e022823f16fa1ac426681d702b61cfc3d586cf05c62e52367c3cd11950b8e0eb86b10aae01142b482e3079a31842e486d90d850b260a5814d17f6) (ReplayFast.packedGroup 6 0x20ae0bc882793d6056240ec1fd21de1dba40cc0130b2e063240bc4eb0c4119a60939194868313c402683bd080a0ffc22a84570bba12e428b80808613163c1c285810b66130c20f40ef8df2446c87a802301de0c22070c40507fe060433480e106811a161a587b90f2622f208dc70121ea016c197811b0d090d8e0ec8362902315442ac8aa6900b12f425447ff8e261e6408e47fd8332066c68347fb9b3e372c0ec8d8a8d271a4c2bd47f98aa6158425147f587b602023a5c74b0c811f3e0cd85f68a4b130c292864304711eee30187668f6708e43cfc0c904791e5e0e281e88577013427285530a9e0fcc1de407b87fe01ea142c3710e25064632a865105c22922064c0c903220a1415d477d8b0207a23bbc25105351dd62c180e681a3049c06840d5889e041c06a4231861a294c2bb857305f208c42dc4769809605323abc5fb1a191d4622b845508db126423680808e9b16243a5c2550e87039c11c471b86e2485440a45e986fa18aa15bc593056d0f1e2e185e9078e177a2b4c2630a8d10ce1b885691029051e1b3814706c9077e21981de861f171c18746b3801a1a3435983648e33144c04047118b8e0fec187460b8b1a15fc305470984b208e237dc2590a9b08ec11c829104ba007a15fc6fb02a6095411d82390e8a0b6c07382bf02d215c42a68167031a079c8d446fd84b21d02316c5fb0c590b6616c87ce8df709543a046c9829203f2056c5c30159050613781408bab0dc4519459980862b7a2a6c271035600d21ecc2e9212a17fc84942e98c06180485b42cb859640743019004859717ec2fe900884473e740c3c0c71d4d05ae174816b0b2a061c8ea86c882d70b2c174815302d61b3452486c90aa209bc2ea852b16aa19ca0b5c2a505d2054c165823b049e095c01a8223047a09bc364859902d50b2e1748153044200d4165814912de00bc11b826f02fa0f64364854d0ae61a720a9c26702a516662b985988de300048cf833b0ae20edc1b246a78b2612741b4c45708a60da4353852f0a1616bc04046e98a5e10a404046e7898e19ba0a7c3850b1e160424e8361083e053c22b46e3863a2b8236fc0470299039e16d816f02da09fc07346db8b1a288a36cc5f903411b0e2fc856e8d830f5c0ee85e48d6f0fec1a546b58b8217ec3cf46b38a6a19a2358c45508a6136c24a80808c8f14e434145ad8506191c2d6428f8b0a18ac18d866501ae08ec06c828f06f646d22d6c5ad12e1147e1eb851e8d1717e432d89f08cef075c1b142a38b2e0a8a334c33d233e10a40c0464b9176484c28f461b87ae1eda2fbd1f102b117ce22b8453099a116450945dd8226113408b45db808a049c4018a9d089a044a2ecc1270f0622c418545a38b4615ba2dec3fb0dd1168e3cc9145069a15a624287ef065915962e281dd23fd157e22984cd0d81155e2e183cb103502b61e580ac8aab0f5c0f08b9a806f1e648a2834b006e0caa269c6fb0f260dd4269834a838b13c40e284568a9302cc038450789be2c2227fcac90c35135e1b884d70a4d13ee2b78375157907162b984f1009a071226bd2130699134e03f80208967049c55f4491800218841f083f507820d2c2b98afa881f115c0e2c1c508a9102e1e8863487fb08ec33b802e87f3158425e81d508290ce6006871f070e0ce21eec3bb0ae60d021dfc2db01cd087e2558669043d0ee623b845287570e54496437d851e132c8b3437b805a45a21bbc5130862020210fc427043d0d4e1bb83531f5e07846ce43779e6a36240ee8f1686a707640eb8dbe864b126c22b42bb85760b7401a43138c061b7a187c60309aa27f2185c96501a50c260ac832d047e2baa180c46701010be62b9857714a90bce0ee870905df1a040e742df8c0225a451942c982f643141b141a988e606a215bc49f06d10ad60ec835285170e24040427d89822be2091c12305f1087e10f80aa83d311d40f4427789e6475457e880c848f165c28d86a70a5e02020a7c52f0a16119c0a78081013629ca119c37307f62072112c1d702b506de299853908ad06ce0d981b7006908762148391067908661c7800d0079082652e886114be170c7e241f18bfa1f0c3c887970f2643d43d98717065e0eac5c041eb8b9a168a0f4c1e908a501460288ac483d3014455941e580a217720efc0510aa906060288180838b01441bb41a980a22b0a0d3c051056d06260288aba830b0144510414f80a2102a0a6c0511009052e02883dc829301440f4413980a2176a09ac0510b7904c602884fa81e701441bd40e780a20fe2070c05109ad00be028802e81bb014410c40a380a204d204dc05103c9021602881848103014409c403580a200d203ec1890475015e028807b151203c4000805680f70e041ed83bf067a000419c405795760f0a029c0490276028a028c14b029e0b2404084b31782031c02b80490002014c02883c50102053c0a5814d0c96301c5cc80d101a6075c11f833100762d0c0ad89a713d1015e0298051078a2f040a4814b029a031c8e480850c96301c63d80d10262172411f825918d224043518c7480ab0c6c2c2859c80a7014c5e04051810201ec02884b30465014e042824680a3020425980dd00a201ec2b28557029e05240a580550d62128c02b807d013626544a18053114101f60a78149029605341794057829e053402b80f310f6052c0a688db00a6)) (q (ReplayFast.packedGroup 6 0x13c41a083bc89871c7c2b8868c8707119c1c1833a88db39d43518e7087bf164c261852287bb20dc44e43bb892612641ef846d077615cc1ee446d89260ffc236853087bb126424983df07ba0e0419e43dd8932124c1ef846d09ca0f721ddc07b09ca0eea408c8111bae075c7a1481183ba22246c646e581462ab21a0c407068112ee25d84b91021143e2c28a1b0a1e1b92451c1d9103922861c0919e913f0e040068a93067615c42148a9085bb2a1416e8af48077003401d40c1893e030244ec58f070a16043584393872602020b2c1d902c9226e131801e8feb163c55443df87be1fd244cc49d05b91cc6398917e912f0f1418948698f5a21a22afc49d0abe1bb244ac2eb095d091e2cb8453048e115a449c5950dda127412384528a8344f42a041a7809a13c40d34891818e3362447c0c71d5d223621e86031499222e30180c71d9108be0638e9f19b6067475f40d981b208bc069428787ae0a1a19bc3d7066d22260f081d91b411d4e7e886a31f990cde19b832a8a631154272c4e50a61125e4cf832a850f451c2d5422f850e1d4a0d6c4971abe08bc70541ab835606b401a468b83ae44cc4dc43d58d160f5434247e38bd61f8c54a48879daa116c76645d3865e47e43c4823f21ae174a427c25904751e7e000879e8f1b121c3e143358bf20f62168c19b0bfe20aa0f2d12302f505f62fd8dec807b369c0058885007a216c13585710f1a09440be415583b205520bec23b0522363c6f385c50ae206340c9817c839717140bec1d9139100f644381cb0476002c42d817d04ce15d443a91b503ca036419a803c8397221c11d829103ee379c4428da70b8a072c6c38d6f03a2031c3ad8d8d228a1eac16881c51b15072e6f38da703b236cc0fb888704760a446f3800b10b6369c2e281cb0eb61eac8a2826f109e360c0638ddd05a207146e8484f83ee221c11d82911bce17140e586eb0e3a221c44285f90c0217fc444884f0afe37b2427c84f0b1522264068dde909f213c0764887847e07dc4428da71b1e379c2e281d9149e056a316c62d1fcd22162b888ef04aa19044b78a30848f004c123461184c6123c3088814910344cc89e88809107041c3a248818336209e413886690ff031c6ba487d818e360a417c571001a0e2c1b2842f007920ae3b3871d223644f441548098bfe171c38e430189ca136c18084528a7f066c0fe9120899f20244fd43c98016188a011c0df004502f6227853f15b500fe00083c9007e02f40e14027804e2c7a219c5fb0b921d9a14dc25d145103b622a857f0476133c076428383360a0c417879b08650936126829a90f7031c6be48798b86438c1e589ba85cf115c2c682e690ef076443390c5039d0a3e12c828e90eb0944368441187f610420a6c04d029921ce2ba86ee90e308f457e823a8cef26d433b486f83ee19da436c5cb0c93075c4ea4629879a27cc3654283a27a44cc41540c9801e0322076c453047218a4141864901d921a63c782d090c70f9419d486183c22aaa42dc5710f65210625f884090af009457b48559d0641141fd906c876711641d9478d83661e32047c281011d214e25991c684c3448c1304851808a2a7a194c31f141901be037807103a60ca2427c47508ee162a426c09f01fe01c214dc29b0472212e1338034906320c4260884988120202423c469092a11421b3c38309260d9a422c19b103920462ac84bf02be01923dad0870bf6422a00ec9a50b0e405200dc5b9152e16ca00cc01b003a22dc00c89108cab392c3da8fa086170c2c06c453189b60202173c66b0db6195417385308ff3003468247dd833a0de457747cb8b26004c3a0879f84de1e7a1a3c375033a1f741a345af833217da123c50b0b5e091a3a1c74304750efe2c182550c82028411c83bf02dd18fe1b8863f103e0d3230fc1a502b1019e30f806683e3116c0f847798b8a1f2a3afc47b14491a162fc89ac898f0dc434243f9898e0fe2259c04509650c4e2e3831280a7154c029408984de0222394c57f147d049615c81248dd3171450046b3870e1aca360c5c50d810a3e240828e848f004c12346af853e2b32349caa3136119c6408837685d317f4174421d8b020872079c25b01e519461d38670828b09640a245eb8afe1d7a1dfc27f077d133e160869286ef1434374430389820dda163c1d90e5109d6335857f0c4a0b1c3af403b82fe0c7c003803b008e17aa109c1d90e7e1d6c0ab815b039e0c0c13a821304860b3c3bc42458796076487c90e3099e1e243c790d70fc244cc0e783030bca055c0ad82cf04260ab43578275048906263fc8188895f195c32884af0ff214e425e80809087078453e46b1953216ca24bc6b103ae07646b2422f83ae078471b40bf817e00ea09ac4bb08720202060c497010102fe04084bf018202fc1178134824b18bc284812485bb14dc50e402f85ba00ba420c50d0a5a0202370ca95130e1b8241fc593093a0d8241ecabd02391b5e3a884e901011a6e3d686eb0f4a446c2e28a448c471d0413785950f3d04a6094829902210c2e1858452849b09341298034812313cc585880d054a4754311869b05ce1b5c04840d584b208ec1dc80d501c91ac66ae81dd1c29130e20283ff0102130c358483b806a05240de81668e5f0934397470184b60362053c67b07a2029c3d28701139d20de26183aa905f1e3c89987872186) (ReplayFast.packedGroup 6 0x116411f8176804f009c042c4ad2005009e04284f5004e1ccc33a8d051a522d145a0880d04b234ec1328d36804f1ccc47880271122172c4068259018e12c467485fd07520d12013c8bd11e6012433a880d23aa138c12c82130022163c54e8027164232e465e89ff1141084e2e58b391a4a2cec1098d2091e7340454e880d1a1232c411f825907960784686845b23f123c627a88b9818e337a362c049024e276a27fc04909da04ec08944478e2e27f43c98447069d12c64fb815f888a112c87c4085917a203445c8259010a1b14439815f11e212c443f8db08963475412e880d047e17dc0c98dd90b96031c6c085fd08b613fc2588b0491e33684221c0c71ae5057e024880d04b2057c221900309c7075c15283cd11e5110e2e5880d04b208fc22181d702b6031c88d8ec50bfa1d9a221c1d7079a110a0afcfcb030e0f340638eb50bfa116c54387b6810b20340248acf024e057c05784e309da1abc8ca80710102021447848f391c221b426687051536045a221c8e1088647e2478c4310cbd23be0638eaa90db1d6c39f886c8e2b1c543f7c799228a1fbc45d471583321c52476c23f119d05ce12e823d04720a4411f817321b123ae3ea81db11c123a60088a6a91cb0c6c87441839d82060c76348e3890e122476348e18b962ae43d287ad22361bac32448df99b243ac6b948dd8336151a46dc3590ef632b246cc4f51dc1235627689ee917b22f446a82771cde235453d478d8f1a18044b448d790923f2a46ac80d047e09dc46a8fcb03fa233c84248d5901a08fc42481fd119e234e0638ef491a3031c75848cfa25e0d8a466ca7f206122f613b88b88dd31ba453847b18cb21ec245cc4f51172415a374d0c50dd122e627a882d818e3b823f7c4850fde21922d6c48f105912062fc871883a3172c0e8421b8b860f2c51684850be505160a284810e1219942d6821a8feb1adc3fa421983260862451c601034122662fe9074904f066c39f8749104d21ae2e188bc909707f4425421983e61f6c10c853512ed212e0cd854d176e08fc8a444e783fa139a3fac5cb073910060b8819908011ace2c986b289bb170c26e42dd8b9a0c7c3fa82dc872b16041ca8aac89eb13d429d4849818e3aca418c1990b6120a62a0871c8bdb171438e44f589ea17b4025831f054a2a948dd4733901a1ccc8ea47e3818e3aa234fc2910ac914ee02684f50bda173415287e30a761a7a3f1d1d5054a27bc08c44e795ba08fc2a6403786e600da02bc58100ae107a1cec7490eb6139a0afc39d01f2057a38ac73f0e921c5229bc19b0cb912de29b84b68caf076432b46f99cd6262c6b146b9890a116438d42f785ee1ae452146f587ea174202bc0e100ad1ba60fe86e88d3b0a041384697833616c62e288a28857171445c409b885615c42d883e104f6026c37a442b808e15c42d8913104f610ac4184505801a0ca216ec2d70a0a13bc2e686ed09320b7228ac25d05ed0b7616e85150d3a226434b42e583ae0b9235bc7ab104502a61fa8a19160900862e5856f0f321d9c3e4911b0df206941ba89f500421dec35b80a88fab172c0eb83cd0ba50d2e1b9834a8dff123c34242898cde26dc144823880471bfc3cc8375034a008c4fd44cf899e279a3dcc4a9097a18922c2c00f04022aba1a5c7b90b0a0d2a3e3c3cb03b2150a076c25908ee03b23dec48f0d791ebe1b987fe8f031e64105469180261ef22c2c79508b21ea441444818b0a120412c869082ab446c2a389eb02a91dae2fd87368e670974424463795ca1f0a30fc6eb115d14860c8823c88bb13541a2441d88b61e021d4c56f088e0ea439943458ade4514894870d13fa0d145c0417382e605621aac4450659084e22d87d5042508460ec821085a7170c22d85fd0f5d09961e588a1228a1eac871832b06aa232c22e845f083a14843e342118796170c3f1845910f247e4350823f0c6d01b62fd871d22661c5c861806d0c3e212c53e82d304860904108886b0ed6031c1324897912e05d2330c3c502e90c2633283990a610bbe2e3856f0f560bbc465428d833a151a02ec66100ba0c2414648b384ba22ca464ca8f0d73097435c48c585361ae2461c1990ef511ce2398ae885df07641778072917f455440048bd87962b5a45bc23f15dd149e1e68526916708fc3e748ad879a2c9a455c19b1055229e00089fe914b0f2c0ec869b0ba6076c1d746b9847208f411f86b89143170c109484b8332151a424c23f0b5d20de1ba82de849b461c126461d8c6a1a8c1e28a670c391d363a686408e6f066438e8547226609744e3861e875b0eb4519471f890e0dd44fd83ad875a2d722f5c737108514c60a28259090214c2160c5eb058218da38cc1990e2e1d9c861911b0e2b05e44f5863a823f160c08f46f18472217411d452b84d6212a0c5c18b005e14aa287c25915cd11ce24e849909261614239850f11420202371c57f0dc502b61b880ac872f0e1c378872a87270e5c1c946578b8a290a05ec457017a114a327c4290e3106d601a81b504e114c61be80d68a2335fc6e0848f1bdd130e32789cd0cad1016374912b13e901ee1c0833d00f5100667c8d35033633ba160c2c10e290cf62b9833c8707100442443398672130c202838286af11d4576833b070e0d5a1c1c3ff06a2060419d4357870611d424c833b07020d441ab87510102144406c4341809a))) (q (q (ReplayFast.packedGroup 6 0x9fc38c88ad09ba0034658435d84e642b42fc90ae84e717fc1b040d989320acc2ed8127001a0d7413980d8880311dc3c142f38b8e3d5a0e0c5c71d1104ae0e0805d05e604ac07843dd93521ec42a3412b885a04aa053c65913510066053801911260d7c13b83dc87f308a40c643dd87ba0e9c05380130566173c2f78885057d0f7605383a7002600642cb82470b16124c1a8c3510c510f6e3428e848753393c3428e4c871b17fc74643698bfe3c021b0c5fb2155029e13b8019014e0d5e2c9849d0dda02a6274845304d20ee423586730ad6130a053c0190152029c1bb847306c1029e05480a7099a45647b740a7814e445c1e283571edd02a600c80a906ee0d7e23b83b909260f6a054c0a707521d9c87a80a9099a115422b845906be100419740a986d2029c1d490d30f522ae4054835f07f102a63b390f508a61164054872107190ea61b480a70ece43d41ee84cd08aa115c22c83a9065e0d74200c3cd07f3366418e91c687bb1cd47c343db81da1c2412c8a5087531c84196836b06ca0e360068cfc815302a44fe437786ee3e4c2ff8f9486ef17ec2fc8f9686d300647c243619ee617fc7b8435186ae45641bb8a90866b0f341d44019877e006218cc1d90e7e1d6c0ab89b506c500662cd827700310c56021884c85ab153c16a430582a2100217dc5970d2109fe2e588a4836b09fc0da403b870e00ea179c56107b901762c7805c858b158425d42a78aa20fe2145c88d1429094e2ca879e848b18c419a421d864245420c4c44f0311020e076808280f70f6c03d402782a2009a0efc5c30489050e2e382f28247050c09141c1829e163c0d4805d093206e61c2858103be2c5a095c58f00ba2274560830d0cdd029e2e38f90803300647ea80191eca163c00987b304d6099c1238499071a224c1d3812b074a029c209842d0dc606e42dd8875036904ae1238499071a0e241c7812a814f0e94209842d04a60be200cc0a71f0a029c787858f014e00641fa81c108ae0da43ed84cd10461a6c22b84e9074e104c1f8821d08a61164259828b1ed907060538019093a12641d3858f082610b40e0805d054d070619081c0854f029c00c83a70932104c216835106ba1274249858f06420a242dd8193238e3dbc2e588a50426365a145c7d51b2d00662c783a70032097e2e78a46803306cc1d3858f064200640e0c5cf155106ce2c7845308ae0d8426084e909be0a2a00cc1f30b96124c24c849d0366097c00c8239047e07044528f86838319544678f6c8033000416a80810512172c4f78af7054e09c417d82ff053e07040f685bb10a210ec5698018854f172c186830504fe07b42dd843b15a646cc00cc019114a388c67d91c51b2d00661038cf70caa00620d9c4990926145a053c1b31e960a9c2cb80130f6609ac13382470932124c44983a707ea0d44209842f085a094c2108429014d094e135826704a5029e14485bb036a1b4418a82c500ee385c6c78cf3014e3d3a153c5970026091c24c84930ad106ce1238493054e167c0d9862908520d5a0d9c3a7048e0d44249859700261ecc449864304d61264209842f0b1619d44278299063206cc417431984d608d414c862b03660c64020467595ee03522cfc2a70026165c3d9824709260e9c1b2859f15ee19d406a858a8ceb091c24980130b2e2a44314c6d709be1d422cfc2470932124c1c585070101162e2c585cf0bdd0a9e2cb8013048e126424982a70ad30d940f98517871204aa153c59700261ecc1358267048e12d424c849311260e9c1a88413085a0a9c4db82538afe167c0da82530da10a9e1fa842d0b76064c0da82990da208fc1628159022a1cfc26686b68547471c6c1412b825602020dcc66f136e06e4151412b82560a9a228c08109be114428b85dc85ab137c16a85dc8a53084c86686768a4f1a2c38e412f808a153c09784df0bb9100e0ce8726873f100c54840278ad20e7c13b802689c7366c8758cfe84cb37547ff85291a6900e66d08f9d0a523412013c039004e22f427186291baa010c1328fff11ca1ccc69a4265804e00e4293862918ca319c27a90530cea203412c907f04ca41ea293c039004e18a47e344e38072009c45e84f50a4e18a482985cb09c63ffc18d84b10dde1002271c04909c5149e45e8039004e13d47dc8fc7104e008c8a28d050a4e012400489af1f3915a63148277117a00e401384f5205a414c7e3801100922a744d78dd509c63ffa258c1d7118a1f321cfc27700723ba21aac6010ad103e66d190eb1a0d00e606380390c52009c45e804911ca1ccc67140dd8f0e0d5438b4039896218a401388bd1af620348ea8733047e097467185f7001243ac05781930cbe00e43628acf073e03e406e44b1896218a640688b323a912c631480271d7e12c475746298c5213d4443819b1d563af41b888270f3245141a6832d088210ac76f4887804e13d476e46298c523acc45e84f51dc23b4c00889751afe172c0eb88a10336221a450c0271de5224602488e4910f23243bd47cda1a61d9c86b911b0c9118a676188d90c521ccc45e8b37096210f401388bd101a08fc12c8d7719ba3b3c44386c503361f32314c8bd166e3aa2258c3cd10da23848a28ae2875313e42b7402784ee22f401383a9009223943998d388753009c45e804911ca20348ea823f04ba16bc1a2c0c719cd084e2e5862882ef) (ReplayFast.packedGroup 6 0x115406780d88033006c1df8277003205c400d812b01b5042e2ff82d08033042c00c8f770032224c838410b8c62006c13b80db0032006c2cb8013048e1ecc242825d0216053c13085ff1352418432d906e829f173c10e410b882e41ca00dc01b034e042c00c8e648217006c0d3810b00323cfa085c01b034e042c013801b0032053c838801902163b8401381f28217006c0d38019021609dc0a78f790b2e004c1b38350834f01ec1dd830108ad042e00c82271eed006e0d38e17038e06cc0d381bb021613c41a0804d0036115c3768119081e39ec24984991c7a0a442df819b029605846b541c78366069c0dd84f1051a1bb471441b3834e385c10c85ff034e06ec0d984f10682013400d8455078a103c22c85bf0f6e071c6fd421985e6069c74441b38376069c17982191c4a38e412385c9092612640d9808109ca2c220d9c59700261ecc133825d048e12141ff82fd074a06cc73b4219851a38aa0d9c38b22d203541ed41a7837608640d384f10dda3d520d3c1bb055e0864085831d059a17fc27881a7009a071400d8455022615f42df80cf0e5608e42a6825d03650b3615781bb09ea086408584f1009a04642078f251d360a442df889a8217042c323813c855f086417c8f0e843306ec166801b8432163c2788341009a0714146845508ae124c24c85dd0606006c0678871051219b442e823884330b742c7849d0dda114c26d83df107e0abc10c42fd87fe0e241d242cd83760bcc17e836906ae0e042788341009a071422a84570dda0f1420784590a4a126419785bf0bba1e3c25d82cd019e1504313842087030da417e82f9037613c41a0804d08aa1bb41e2840f08b23d9c2df8f8b03b2174a1abc36905e606ec1ab84f10dda428c7f68697215d0d5e1b482f905e606ec1ab8f9686d30e041c685ff0b9220a40dd82f305f20bf41b48ea2871b06ec17982f905fa0da41c0909f071a0bcc546884a871b0be41798ea4870306ec17982f905fa3acc1b4c369070217242ff84f1068211541e284590f6d0e067c88a710e9245142788341076611521b4cfe70bfe3d947ea819b105616fc1afc4f1009a103a17ec2f905e606ec17e901b06be17241ab8f711096403a1afcfa506af13c437642fd85f20bcc0dd86551f42406c2ff85c921b20a4411d823d09e22bf217cc28d03750bce27a81ba84c3419434290768377006479f80191cca006413090710d4e0034697827720e606ec7bb8fbf082e139a16ac5fb1a6109860dd801904ee399400c8ee11eee07ce13190730bfe3efc20b82608377091c24c80130b2e1ecc13582670926188c18e81bb0026188c13b81f2844f091c24c80130b2e1ecc135826704ba124c3118019063a0b540ddc875238e141c0da80350376020440c822712520e2406a875885ab09dc839848520c2105c342835f20dd0b462fc9076851b07141a084f1048e17bc22a8499076a0c0c1d2421987121392103c6e70b69045611e84b5022907ce1af858a8383393c70f8e4704c60ea20a7c593093a2ba40a786a70dda114c00084e908ce11442618381107e1b3429182fd0ce506ce78e828d19d904fe1b48e8f0bf63a2a054c58903d1006613b80a9003204ae1df8356803300640b880a901b70954320823905b609c404780d10bad03660b685a702dd02a613b80d90b26127437680a901b603640a7812b1c95036e06c86ed093a164c05480d9029e036c7618651093a114c22c86ed099a1a9c2af813f078a00340d984b31afd036e06c86a7001a1274229814f08d609a48b386510dda133400c81710256081c32a80db07ea06ca06dc3b10f4e44e404380e901b62452095c0d9093a114c32886ed08b21334353800d0abe04fc1e283cb036612cc6f340d981b2385c06c812b03e63a3c0e082190bf60d7c7454219803222ac73d41f3825603640f981c1003238041688e0883e704ac06c81c1003205c40e382f306d1071e13188c70a8d04ae23980d91c2e0e9c09580d9038200640e38e8b1d1e393c2fd88ad0e3220ac6b5821919a9071e1d3812b0b1e03640e08019063a0da438c82d51bf632fc0e387db03e60e3c2be8499082610b417c42d5803203640e083690e2e430c095817104c629b432a81c100320da43b390f50ade1c642c784810796229c871832b05aa11641b58453090a124c24c83dd010210b40f98cd086d317e41c641c79c120da42e388ad038d12061d387851d0212041d38785063a3a0c1398ccf115a00348e38d6481b30364239c019087705c4179c84f0e12035414f869c8107039404188750af50366179847300320364858843b1ea912ee38e854111563f62239c5c721690d860cd8eae85e700641b082f308e617e438e85411e410d8600c80d90ca20d84131865106d220ac38e819b0a823aba1b0c3610bf209842a3819b1fa90d867f18361109617fc8504473874e3d6479189e30a82202221dc43b0e3a17ec851884b1fd910ee2a088811fb10d86130854703363f5a06cc0190256036421d83611d3110ee7aa865104c63d4c2fc82611e41036632880d886c319441b040d98032036477d836186d21c742a08eb281b3006421d84732032163c13f85f301b23fb47f485fb06c111ce3748fa10dd2163c2f980d910c23f8c7f3840b1b4d10ee8538263214a17e41308fdc86d317e41b4442f88423fac2fc8fec884317fc2fd8fe886c3)) (q (ReplayFast.packedGroup 6 0x7ac00d818d00f200cc7d0809d0c023f9204ec4d91faa0f3c6d3407980fa063400d80530272228c17d839080a7014c09c807d0b2e07ac477405380a604e403e859703d603140c684d9153a09341ef86011131014e09c807d0b2e07ac0c68033153a0a2a019c13900fa461c3bb812a803701f43e580531f9601f40298389071606840078079048e04e403e859703d6075469c813900fa165c0f581d513ba003c00d83eb13ea1cec86b836303ee2064019809d07ea071c6ec43eba1021b640a2907e8717014c09c807d0b2e07ac82b41a180a604e403e859703d63c6c79d8f430f960a3c7a486d91e8d014e03e87cb13ba04e403e81a10b2e07ac0ea8389071618047f2813900fa165c0f5828b08ce21f403e8597001e071c1fa8052871704e403e859703d606844ee81d507120a2c26c88490fd206d443d428b89b20a2c300871d22660e2c1efc7e90f9a372a1c5cfbd1b3e3eec1f58d028713165c007838a834301f43e5818d80fa04e42cb81eb1e9e3cfc79088a31ea901f603e8fcb00fa40c4007862300fa423c03e800f0c460c0409c818d071210cc26c842d034211cc2fc908c8343123c1ef856f03421e64800881520f510b6219842d0bf242340a28138885b277426c87cd1bb10e2603e8ee8831b003c0c6813880fb01f453f42019d963b5c4518ed082b3031c768407d82b201f40078623071101f609c842d086613644f6807c82b310b409c847309ea136403e800f0c460564233418da30e16441dc87b304ce12020acc7e90bfa42c203ec4870c021c7489985f1101e003c8c391d5101a0a9412e8267047e19140ac86bb032601f42bb818d040212063bb803488e727b409c4467818e3bda228c5c50fd110fe0ec85e4886713d409c442d855e2ada204c1d71bc10f660ec861f0bd90e260638eb68517031c771413987121024216830114d240c400783f90c4610cc21f828b027234143d78fce8273003c31183f9086610fc1458451082e17fc2fd83d91a7a213c09c8291077205840d2908088a332d43d78ddc8517188c7568d790516105a21fc00f1fa23bbc69f8ddf212e0dcc0eb848f069a133c3cd90830b2229a4345442d88120fe40078049135e188c7ce8f29201236c480385ff082d102618083f9085a1022219c049001e43a42bc80c50f6621d4295442d818e180c7598d7f082f17243e644158b92149a1d6c375034a0eb209cc84f02721c221fcc049001e471c09385790d5e1ecc43a8267006a08041fc8598881f04ec27b4409818e3bf21ffc0c71db10f7e76d8ff920b61ef482943dd818e3b921edd0031dd234e484787af212104e61338138877734fc2ff8d3c848b09141ec85fb212d0ee62c8858481b3298406c8fdc840f081c2db43b58c02180c85a43b39bba17fc6ef43b1818e0e7a1d4d01b0b923e8206cca6101b10e960638efa873f2a347594395818e3ae21c8c0c71d8d06e60098597070a10fc5358a89028e14d40dc85a48717160400d838511d21ac425e814680a7004c2cb851b00a62b421c4c01316450d5e00583288607116c30d42d18b1a16da157c30104ee3c84180830305a23d5c1c58e1707120abc79f83fb06ae0f24787838f8a821fd43cd863686af0e2c70b830306023c841688f5707120abc79f83fb1e5e3d542ff87251e9d0abe1a183a706ae0f2478782af0a821c742fd850f1ea50d5e1a18f550bfe0d5c005832905750e362fd838087170c040fc838986023d5c16883031e5e33cc1c085fb1ea61c241dc892901a90e061b985a286d30cbc1a783c507ea0ef215dc4f108aa115c25c84a90a6a0aea1b3c32502950d460268a56868315442ee430386023c841818f3f06823a5c0d48f530b9607e413b8e171eae0fec2fd835106af20a478743518016188c7aa87810d850d061808f2106063cfc2e59159099a09dc7ab847503520c2c7a98f4f024e17ec88b83d11b1d06260c484a90a72044a19ec4330d461782166c239059a14820c2c58106360f840358395155a017c4298391030a102440b43198cd60642181c797060327847a2405f809a0c7c1f0812710a6017c061827b08720cf217cc0890d2a1b1c1e1869908290b7616e8f3e833b067438f42dd85ba0aba179c4550d72115a16ec4f505a33d5c2e48f20859b08fc32c861881232adc79840838122020a146c37105190b162b78799228a18fa146c28d0d790abe4f08f3f1e1e3d1479b84f108ae121422a8459058a1e5c7a582cd1e5e3c841578814859b1c6c70642c589e2115c242845508b21e5c1628f2b03f2201c67842c58f2e13c422b848508aa116438d8f2e855f1e641ce428d903e2c12143c25901da03543af916684c300646d882fb1bad071e0e38318848f20cc736422787ae07f40ee82870ef2168440e421d879a27da0ddc3cd0b2e172c0dd40bf870e003400c868d017e0d9210cc3d1062502fe29a81470ac202fa109c3cd0b9615bc517914507ea2b642b3420583ae073a0f9c5970a5106d638e877b0dd6064c0da40bf897e156405f41d5870e00640ea83a50a6a0b1425241c78f5619ea0ddc21309f2064c3ad81b590de20620d9ca751ef9069e6bd8caf1ae635bc4fa8d7c829f0c34102412b8b1e00443d98267036a00d4100881880332cdc00c40db95023aaa06cc5c11fcd006e008839e803300643418019038a01341a084f10036124c24c814b0bba) (q (ReplayFast.packedGroup 6 0x15400080190e8e13c4026845508b2021c7da810320860ef40ec80ce810f021c22a40e980aa000400c90270c620c8c00c80df89e2013415d845708aa12e4093818881b709dc00040cf878a174a033c7410b2a09bc29084750efa07a40338452810f1d0419280cf0bb901560008019204e00643cb8ff2804717fc1ec400181b6000473740138bf60082000c13300aa036c000801301d2021c82b8a63211e09bc11e82910e8208fc2ca8521068622541e483fb01be008c35284651a72074c6ec88a90ccd008e7e880230bf606e2074c08701b603a20a0c0b70cd1021e043813381b63ba2043c01301b601540a08799010e298c08e9090810f036c009805502821e54385879122361e641a18631094e123c106880d054a08fc0ad905707f629bc54586c302ca07240438133109e05120b2c84f1f9903a63b2908e8027015406d905701d240c4000801303760c7406d91c71bb103a67e580db94f6000406d819f018e21242e581650b2a09bc1e4876507f6131c2908ce71dfa3bcc33584d503463be206dc0c701b6188c0098ed281b7036c0638ed70002036c0748849018e0c7400981bb0545059606d83a481d3036c02a80c702ca3b2a06dc055000203a4243819f03e21e3406385cb01b60a944278eb4833f015441640e99092067c0638ed300aa000407486010412004c0f9831d238e35fa100d1c71b99067e42480c71da6015452c860100020c740098ee103e6228c8e38d7c82cb004c3118ee281d3015477040bf847a03a411c405580aa000405f819f1f96423c1378741047a08fc1488164837319ac7e6419f864618c47e5853b14ca42441ed85ff06ae105c6ec40bf80aa13d405f90310026188c84740bf9f9640c48488597002617fc19484151bb1029e66a83571ad50156053800109ea212405f826f047208f411f82910762015205fc0c71df6031c2438efd0b9220f41b980c7052a339a053c0a70c46004c53f40a7818e3bec27a80c70c02212453087e91de900060009003095a000605f8001014e39bc1e4800b06360d0c14a820d1dd2415c1fd8343094e471c13081ef141e123c8474141891e1f0c82b40eb9a7e17ec69d40e9847e0a4435440df84de2b5424280eb01be03a40a0837d11cd008e37e8fd11a0a3f347e385fb004615ba0a2c3fb054a123c1058ad50f3217e443688511bb5029e00080bf033e051405341a58bf609e2053c0a71cdd05163b28fcb20ae421484786d9028a42320cfc0011cde02fc00084f5014f3ba4053826f0e8208f411f82911f9605963549084814f29a40b285910b023f2c8429091211e1ffc24785ff014d05967e58d39210a069483e4001800202fc53d83c9052a067c1da84d9018e05920cfc19f0c020e920cfc4d900161c74899880d136608fc0ad80c7013a3b843c68fe4831b07640108449099d029e1b5871d226607641ec842b02b60a440c9823f046e16e412e80a6800302fc0c68a7b0002067a0dac6030bfa3faa0cfc4d90eca031c0b286031df9059677083fb088d0006000826f109208e411e823f0522015606381651de90006137831b068616fc2ce80550cc6216c11c823d01b2000417c418d817e06341d28a7b09b218042438ad5105906361d280bf031a16442c08a1701b2031c30082df06d62ab4332859b01b23bd477e8ef91d662efc673819f1afd0636063828f0319069e0638cbe831b3be467383ad1de5060e72280c71bf5051e299813c817f23340098623017e06e480180bf037212b205fc0130c4602fc0c18085028e423c0a382090026424482b8fcb0bfe06d44d98dd8828f0e9400986010412165c0638eb31366069a05fc0bf028e400c256814785fa004c2cb858115120e143e58147054e1ac205fc183017e400c0c184ad017f004c2cb83290f96063405f82011022423c53082230bfe4242111c71d226641f44f38d388403004c19485970f962984063888d034f02fc04e871d2266339c4f38ef2831b3f2c3e5859700260ca406380d91d7235cc05f8eaf1d621eec0f08a0b19b1060e27a818d034e0d442c882232006004c0638ebd1d82060c13782c6834f069c1ba9031018e1d9410043758fc63eaa0d3c7cb0371063627a8085119a05140c685970f96004c0d39057211a423c36c9084834f136406383750e3a44cc4d987cd017e069a1bac5fd0c023bfa0c6c1451f96223c2cb87cb09b2004c8ea89b304ba02fc0638eb71d6a063466c435195623fba17dc2fb1b4a17046d542fb8b9217146f54295863e0d42095ca130c1e04aa145c3d70c6909d60eb87fa84c322244088fc88347116c119419f83b20f642158635067a0a4c14a81a3033e0f4c8ae424d8cd6189413a80b481df0dcc07742478b8a10fa0d2c1a513ea1014269873880670dd4019409b8aee026a0f5cd4706e640420eac4cd0bb9071e08986470bb9068627881c50d062bc43728620831b06941ea4139809a1caa03ec59100f904ae4cb8868818b0f3408d409d83ae07646be407988ae01e422a407d86422aa203cc48508b2485a029d1db0ac500ce0d28b5c8037003c311801b027201f42cb81eb063a003c019805300f23f2482a900103764394130407980663f2c0298033003604e403e859703d6415c17d900280a73d14019c03311a201f454e807d00a60634007801b006601e40dd8de680f3031c760403380fa2a7403e85970272) (ReplayFast.packedGroup 6 0x9843b38a430fce0384736405f82ea0f140f78209031e082438e805f0dd6398c13a876e831f05d41e280170b36076432b85ed07b2181c3b386eb055a1f9c0e685e303f61c3c10f87f1116a1db4340829683030d4c72b818f0301015e01f8209010e015c13081b52116421c69b8dd70bf6230a0dac1b50377066406041b5996a34ec69f840b1a51015e1048057048a031c672809d8ece446c04e8a7c83030d4c53e8d2080af032c0ec85ed226629f445c85ed0dd6031c67582ef07a232ba01fc2090076021c18d803f21d6015c071c2530391015e0ba83c50b021d9c3f3805701c241548459087205e069473640e18cae11b4123405782ea0f1402b89bd00bf15bc3d5822310aa256a02bc7670fce195c12380571cce1a8c7344057a22e29041ec403f80ae00fc02f80eb03321ed4060c1d90386072a03dd05d0bf6416202fc5810ece1c742b7911b0dd61eac03d81d900be415203dc58114fa017c694403f807e0a5427380ea807f160401f90551cda09e4817405780ae032c03d89bd0ade1eac38e86eb0b02017e4ba8043024e017c14881cf03a60c9c33483c501161094465407b83b21c743758581115e0a4402fc80310a224c4207405780ae180c2fe8e8d1aae20c4856405781c200fe38e86eb0ece1f4c88d85810b36076432b8a7d19a6335c5928cc9067a18d40dd83630846085c121824101c500ee01f8057010e05c4147807b00be00ec3fe80c101ef06d47e540c181b21d9c88d8da70cba3f7202fc05f007d01ee1478171007e2a8406c8057010e017c060803b80f6003419c83970e5600ec1db818101ee033415b86f0818302e4065829b10960a5202fcaa10a0a017a01fc057010e0a3c01f80c104be3f247e88fb905473f346d082610815097e14781b504121d9c88d888f0336110c32e88d082af135411f820c818300fc0438057051e0824060826102ae224412f829b0336207414a429ba0fe17ec841425f8ece290c88d86f882af0c140ab873b21ae073c0e1c291053608f2060c28f0412015c04380c101962244118865714f5030618d86f30181032e2fe8603018e3c0205cc0b901960d643bd8d648197290c29f840881731d9c88d81d90cae29f446d403f807e3f2c424803f953a0a3c1048057010e097c01f8077a11639b483d90870bf614fa01fc25f153a021c02b828f02e20a8c00683870e560a9c0e485930d6609a43468365093e104c1f8803f113e02e441780cb038608a403b42a78cae39ba151c3050b6210ac14ace710bf639d212fc31b16562a74060c08700ae0a3c10480c1046209162fe8603215908c63ef853f01e3031c77840e190521c6466740c1851e082402b808703b203042fe86032142211474640c1810e082432b805d8e32334202bc581070a1994122807b01c2015c06080f100ba08c42fa42538b9e198a122c58f04bd08de7548fb31f5a3eac2458fb4846723447e4422389aa232a105c547041647fa106c5470d6a082e12e8a3484031d3404340c1883e11fc03d80e1018105962e38164821717f418140238216008a0f9c04313b507c600c850e807701ec01d41c985d2091200dc01b000106ee2fd861c8373171443b41a3818e338a0cfc1fd11da15320b2c60308b9021e0438300828b011409380d10e5604ce1408744823347541528acf11aa2142060c0c101e1040e2d5914f0d8103a60c083ab0101037e19285dc819f172c1fd838e814f17ec2b24087803201561578f3680030154043800100323cda043c001055d01560008300801717ec72d40018002021c06f80010016033c13b80a700aa392c74387851d1217fc20b83811ace22c466840a780320d7c27885bf08ae115424284590576040c027835700c60f14725832f0f0e45143c98e59069a0dcc66b811d014d036e74385ff1d11033e06f800b01d2123400080db035204fc869876721ae446c32480cf1acd03a63cb800081bf002c71c40bd80323962033c2d51a65008e83a85fb20f1002e011800104ee002c0438a8d1df63bf477a85ff0fd1008e759800b8002021c05e80550002006401180df04ee08240058485091e114c22b8459099a41c44758511046622c46a8400b801641c41fd88eb1bde22c46a8837306921164033400b8412002c1fd88eb069616f42ff8df11162354a005c209064241cc2ff8381082e34bc005820081bf015400080df090a123c22984752031037e05e8023000209dc02a80e9203241c410480de81d308240748ffd203617fc2de40e98412037c83985ff0fd2419a06fc7f7099a4562011c0010032008c19180de804702f400080190a76013427884550aba06dc23a81190522406480d8023202502f600080e9010f1d0413783c904a608f405e8965010e041c22780d2817b09bc05e823c81d33f9402a80010032123c07487c30f221e6487a82770ca21fdc266845508b204cc1968371023a1b0c7ed850f1fd504ce24786510f861e64099811d1fc104ce3e187990b8604743618fa703523faa074c0e91f7e015400082770646123c00c835f09e20aec2df845502060d5c0318459078a192c3db85ff1a2103a67df800109e2115423a8fa0819f11d4033c5d908a5015602a800100ce00647d8827f207d019e06d80010032033c7f980672091033e06d800100323fcc8258fb10bfe006423a8453082e17646e040558002006481380e901b6))))) (q (q (q (ReplayFast.packedGroup 6 0xc2a030c039002607a403b82090b0211d422a80610616041c080823d0476097411f845509be114c29684cd0032015424280190b5e01b403d806506d6028c09a809f03ee184c1a982c880cb0cec03283c5086a10a41d78a09013d01ee3fe85f680db1f3c6954061807207e40094039802607a42c0847508a6115400c803900da09f40988061074610e40228ab480c3004c23a845508a600e4030806d88ea0cec431884121b90186009847508a6115429684df072500e603b801308ea114c24281e90b02115426681a9003205c4030806d010e082401c8023027e1fdc03d819f030101ee2108fb680db11d4229849500d900e638c80b90ece1ff401c8d0880c301dc009847508a612140f4858108aa14b426681a90032137c1c9833b00ca0f142b084a904d219cc04382090ae2006403d809d00c2232c3d287ad0a8a446c3f386eb035a19240e78de71ada19fc1234061810e08240308275033620747318e670c6a39a204ec20901360ebc3d390c3013a148412e8866813b38d43fb8fac81373f142fd8fc080f7434c3b3871d21ae1ea488d807b0a82232c3248d6080f71d9c88d91171f76367c29b8fbc80ef1e5c009406d88ea006400a829d135e041422a406b9b8a17ec6e14061a0c617ec8324057a06e17ec819403f80f6180c2fe90768077031c6754021813a339a00bd08d0bf64242009c74d002e08cc0108017051e03dc0438013007629a47e382610f3a1d9a01dc013010e005c010828f01ee00ec7ed8dab0336197488d83b10ecd00ee2e087bb018e446c6b983610cb900e688d865d1961004e043803b0026005c0108039051e03dc18d804707c2001c01f8a691fa23f1c3a98fcd0e2e17c40cd88dd0f261cdc405825d0922341426686170d12083475686bf0d7625ac2d686531f9d00fe00b884880730a3c07b8fb71f563eb47d985c10f76066c351911b0fa619746ce809b11ba097416682368043005c14780f7010e004c0108a691fa23f3401c8da104c217ac31a86611a0900e614780f700d604da010c28f030a00840ba83c5072a031c75a82f51ae500861ca85c10f76031c88d8cd9108635ca00bc017002600ec043828f004200e40bf803f14d201da01fc17f048a08c42df85c90eba427482281fd05ca2edc17d874904f61e6437a839e8073021c01d8013002e0a3c010803914d241ec84590870ed634da01cc3b1010e00ec0098017004235241478021048a1c62010c28f004205fc01c803f05361a5c14a403f8b8a195c070819b1cd500e60bf828f0072180c2fe90a10d2e3a3201cc17f0b8a195c070819b0f8100860aa81d9051e008430185fd209e42846ab84cf09123c02010c5c503b217b48998a7d01c2066c0d140178026021c00b9085061216040ec8039073205d44e8817f078a11e401081c9052a07f42d887790326179c1684039861200e40dd80ea807307642f6913314fa34e200bc8d30612160400b839902ea27441e28479019600862e281d90ece1f9c2f180e10bce064c16882890b75005e18480cb0b8a07643b3911b14fa0d12009c013046600fc0098209051e03dc38e913d0ece1f4c3f3911b0646303c01d8087002e3eac7e38fb918121d4c7e6886703360f1c12e865d0e6e00e4719913515aa08e42308060802f004c7df8087007e004c104828f01ee1d9c88d831b0076008400b80570336197438b879300da135407180c7226a22446fc40e39f661ad41488a3711b901b618d8fb71b5643ac71f83fb0ba23ae202bcfad1f763f6c26a911f226a03e471a402184120a3c01080570e6e340a02bc28f00ae1d9c88d87fd0cba303c18d84d501c6031c89a80f111be3ad45d9883700d903c639b8cc280af1cdc68840218ffa1d9c88d8fbb1fb6015c7eb4013851e004c01f82090076021c18d802101e241ec843908b033617ec3bd853f1bae43ac73640f184120a3c043803b007e004c010824501e214fc448873c80430a3c01081570536066c2d888910529055e0ec828f002e0c8c32b80e10336420c83f8e6b02b2102c13240218042180c2fe90a1033616c44488e8c8043076418d871d0cae1bac070819b032a065c010815906c60f640fd815682b32244730415783b2055c187829307ee224473c8b9d22ba0cf20abc8911cf9008681d9023207a395420590eb1b79004e298803f0076021c010815520f634dc817908720aa004c8454155860a0302070c1550ecd0086298820901c209140ac802120be1cdc6964021848a031c67280211de1038607081570c0617f483b8d57031a42820abc1d90ece446c53e871d227a0f641488d4310ce057412e8a1e81c30384074c6030bfa413a070c1d90ece446c53e8d1f1a4e346c692819b02ae057201fc03b010e0c2401f818f01c2082444880e881c303dc10481a501c23f241518fd081c3082407b80c701c23ac20d2cd031f7a17ac6cf418f861200fc104803b0636063c87580e981ee16042b780e90f5606940638eab02ea0f1444b8ad71c7d06967db88971f51063e184803f01ee021c104823301c3038409bc7191a09038647787672236031c66c8eb501c23ae202bc4d500ad03a67e88fab1f723f340d28e3281c71d9c88d8fb71f663404070c4d50332015e36a820c807f015c448803e80bf376c2fd8dde807f015c0ba89d108fe00fc09b80e9086a106427b83c5041200ec04380e300be) (ReplayFast.packedGroup 6 0x64009806500d2004c409800d00ca0ea400e8255005200dc03b854d03f201b672885fb1c9900de0098813001a1d2c03283a9003a190412a823904ba0a4438e85470dd6064c0b381d303f2071403d81cf006d019600e800d04aa204c014801900ca01b42b6809d0a9a07e4005c00b1cb902767db85fb1f6501b6032800d04aa08e42eb801d0c820b6c3a582910032204c0e28299041200d438e81bd0dd6059c0e981cf1f61019600682550472175c00e864105b61d2c2c18291102600a4009815103f2071414c8209006a06f40b381d300ca01b42a681cf0eb6451404e85fb1ada39f44608e82813b284473c88c11ad101b604d806d0bf63f6c7f080ad1c7d01b64e08693015a38ea032c71d0ade1bac8a281cf026216f407c401d811e00343208291102600a400c801300ca0074034cff71fea3fc47cc80a71b5900760328813001a1d2c320825504720b6c0b885830bae01a40e28209006a0ccc12e829100520064190801302a21d148da810701fe005422b848500da01dc00e85fb1a32100c808401d803a1dfc6da8d151346431441040779f4e17ec7d1406d8e3a1c5c89e879302f619e41a74065902600343a5864104aa08e42c185d7038a082412e8291005200640098745020e115422c806d00ee01940ac808d9a4a17ec693406580ca17ec81e4077826e15bc03b835a80db115422c8457090a0824036808d05e6485c1b981eb0bf63512046c71d07021af43758d41134632da036c45508b2115c24282f301c2485a034c307057a20d2014c587005100de2de8e2c80530c8423b825b0c9a0394082875f01ae03ec42f401fa062376469c851f21090036409800d00a2032c006881300a2095411c823b01ce15b412e80f70522007c00982cb0eea0a5414d815910e603aa006c00d006e00a4550801310260ea412a80a2805300dc0099003006e09540068813002600a404681bf02fe01a44718187075201b2046c03700263fcc0068037005201444098013026a023404e85c9203a3464808819d203d027600988e3013a05c438b822f06aa336c1a38ebe813b345c27d900e811b00dc00988130142064c1d4901906aa3b0a036c05102e215340ae40699f323fdc0468e408053204c0098171133609741d4802902fe0272014c06d005100de01b800d00d22a844098a6904aa08ec14880e30a9a3f2a034c03700a20954006881300d206fc0bf810b01e2046c05c9037011a394a05cc0b90286172484b86112105050e38b854d0f2639ac1428e72823737fc0468eee81e33eac7e68ead01e23f1a085c03700d206fc006817f04aa204c11d899b04d20a4412e826d14d21c5c2b790c3228a042c00f8e6e82173eac7e38fc902f223040c98da10292059a034c03700a20954006801302360efc085806d028601a468e9035205a3b34131815880d301a469e8d350c223382034c255102605a40b785c9212e01a4841416f86e61c5c2b787930fba1c4c840416984aa204c7778eed1dce17243ee811c828740cc69d8eeb212601a483f406d84aa08ec134888300d9042e085800c8237095468283bf1f8e26740ac40b980a239c484a808d8b921532032c15113a61d2a01bc8130762003401b813904aa21242a6808d08b62a8403280c7197e2474700408d9542014412a808d0a9a1e2a046c0511fc501b618f804b000e05fc12a87430476266c13485730e8a0f0c34c83c102d2023428c83f303ce19a201bc813076200dc12a823b052202e2032c2550b0601b201bc00d00ca1f8c0bf804b10260ec412a87430ae615bc063803719b10196006806510260ec2032c10b037e1f8c38b879300ca031c75b85d51d5d01962b7914504aa266c134825d04da151c0c981670292031c032410b82e200a2070c3731a0d0036028800d011f095411c823b05b6049c43a80d1011e20ec3a2406d814205bc0c981d30415003640980130e960824070817500da01dc0068de71bb20c4c1698df2801b160c2b88813043a042c869856f222e435c3f091450286159c83d837106f240bc69b800d0425042e8459083044e155c73a90370022084a036c58300da371c6e78dc908b62474659887310523582036c81300da417482c905503ba0a2a036c1510ade1d9c8a2806d138607741eb8255023501b60a8810b0e1a26fc1b8806d166e398c12a854c82eb004c409874b01c205440c28175201226846d882f1200105d64098013031a36d46f38db709aa05d435a418d9026004c80d801306260f44809418582a2004c6d789cb030315940bac2910c81038610485830ae205d40708da11f723f247e383cd0aae15bc7d59145066a158c3fc40e18412038403b81811bce36a420e8daa83030c4c7f5810b1fc105d67cf8f9b1f3a366c10c8fa682bb07046fd415990421f743a4415788521032080d1450f5604020aac4e31c5904de7d48db90aca409209ac0131f4104c67de8fbb1b3e23047cd410588ee1c02080c3cd14761b3a07cce371c6a0f2c16240f18c223f3a071ce3314ee4362070cfbd1f820c0c6cf40b984aa08e412e871d0a8e1bac0c98b5302cd028e11c825d002602760b8871d227a19540bd407b9f361504721407787960f346f3406da05240940858db880cb35cc75788c11d61018601380868027004c01382008073010c1f28548805300540144013802602a40098475063600e403090eb024e)) (q (ReplayFast.packedGroup 6 0x11c09384f1038d007e02384f1024e037a004c069001213d408a801f21a6435c01f86fb04b2213c38c8291040a00ec6b38047065200340b8878308b200543db804d878a019a01dc76722360c7c02590e901aa018c01d403f8ade1d9c04e803f00ca02940938329009a1d9c88d800d105201e403383c50f6e11640698783004a08fc304866880f3049c0268ccb19a6116c3db83c5064e046c0384065807e15bc04e84f5105229ec6b184171ce900fe026876722360c7c874803f00c7049c43a86af00c6092c8ba823880c71d1401a823f0c12166201fc04d063e43a42b7809d09ea1c6401dc023018e03b2011ccb5082e34fa00fc115001201a401f801f00461bec27a8e6f0c063a22011c70904ba0964026831f21d2008c093813301a1008e27a802300da0212011c4f5004645143cc800d033222ec4328a2908822042011c03b1a71007e43a804d007e13d418f81c904d2007c09386af006a018c01181fd0a9a08fc56e841b01d6074c0a04063a1d2166405880eb03a601c41e28638803f00fc27a80c5003e008e14a860301c1007e27a831f21d203ac0cc80230f32451445d88650882007a01fc03f00ca011c27a812709e2027403180df073a04fa032c4f5008e035418f90e9012a13c4032837300f100fe055803e818b13d42a6823f0836075c078403f89ea13c404e80e5007d02ae02580d509ea027403680f08077180c01d4063850613d4278809d00f20e741b580db09e2039c03187291ced02768a28799009a13c422b8455090a11641b440859be2180c6ec406d8eb61cfc32440438bfe37ba01fc73f0eb60e74324808480471cfc36580f0801301a408a800900461d9c88d856f007e02ac0214067824e0c9c03880b7020d010e414816f1a5e03ec732403f80da008e01380230c060f72011c0c50046005c82b4023804e00fc011832104d2019c87580430a9a08fc128841b03a601ec093809c80cf009c01f817300cd0316062808320ad0316013803f018a075c258819900ce07e417b8042818b374c2fd8dce80db009c6e6841720e501666e985ff1ba1010e73385fb1cd1002603480090229005e12c84008013005c384825d109e0a4403681f70df6020c004871900b21fa402180c7088e0fd47018d7d22263392021c027028639b407d8d368013005c041884f05221c2412e86fb004e00240b481d9079606e4319844b02c5002600b870904ba213c148806d03ee096401380c50c06180409880dd01de010c09b80f9001202bc88982a101321d7c29e86c50c9e1e0a07cc60301f235341088d4681df37ac6f282111be903761b880dd10cd031600b80830e120974427829100da07dc12c8027018a010c07781370246002488982a107ea1d7c0ac87c7211617fc8444159a226010c00480af013214f4041884f0e120b6c251907d0d9a1b6a09bc19906e62bbc2a54123877634dc1088d3481df020c384825d109e0a440dc9084818b009c0068811039e2a3c3aa80c502ba0562055c19906e622dc31d40a5833203ba02cc767223615bc3d5870503ae1dec25083cd00b2016c55c8a7d02b606541fb80ab09fa0ac4052917e819f0ac40914017802e04dc06780270fd220a47368e8102ca3a0a067c0cf04fe39fa09bc017026e009c3f4871902be05bc07d8d4b1a9a059469b415f8fd2050c10e8de902ca37aa0a1d08b082e375a09bc00d064223ac13f8381026e010c8758127061611643db83c500ea01c40588106826f07e465c4131879a057a042cd690bf635b200bc027002e180c2fe8245088a329c65281de802f009c00b8085052a1ed41e58166810b009c067827f0109005e0138017004e050c134832111d609fc09890eb026e05ce093830b02ee1d120b7c767223605ca0b4ce6d0c063a0a0b1ce750bfe058a0b3c1fd07f60ad20b1ce73042239aa0aec3b3042237520accdd70c0637aa075c0eb0c0617f46ab4143839209fc1ae41379a9617ec6a640859d0617ec0424115801a0aba036d0c703a101a6034801300da00340438115202501b60c1800d010e05c472481d900da17b4899913d02b6195411f874f02f501b600680871c9207640138e5102e201b42ff8e4f026e391c2bf824d0cd61634173865508de11a4290849b0c7a09740408cc514520e6c3054137801a021c0cd80c0826b40bc3019044826337ac2fd8de8823708ac083411583b2145405f4085a0d2033c740406980d2004c042410b8b1a0c62083c1ed05860c42082c027111503ee38b85470f26430c0c9817b0cbe07dc1b5816281f318043018d5880d301a407d843a8143066466d40698642004c07c8027014100de01b904f0bfe4132032c06500d103b6657841719d50356190847704b203b406a90e90bd10256134832121ca012c278807b10ea049c22b8803064a00d408984950162025404b814b062903e600680f881f709dc0fc80fb0e5e0a1a07dc0130642003407c80a181f643ac050901b082e36ca07dc013001a03e405087191a2503e61578f2681e305f46f840e789e2211c1b340e380861dca06ed0c301b903862fe8e8c81af045405cc113036e1132056c7d90c35029e2fd86a30b821bda051c5c90719028680d85fb202d027601a80b7232901ee136802880d3355c2ff8d5480cb17e42fd8d58806f17e42fd905080530a7c11e401da3b6147a006c08f001a190414888130052) (ReplayFast.packedGroup 6 0x49c02290e9009a115c2748081016646540e98f1f1a12011c7d7404d864201148748459003200242428d09100e3eba01bc03b012a023c00c8f77006e013204ac08f07f2000201dc46b024e011400c84f10076115c04a8188809b11dc22c8277008a006404d8fa91e321c54077804d1a05018e22c808707960c84093804521c61e3c899806301f617cc26680d680c701148748062802311d422c804500323d747ad80111c4a00ec7bb90e321ee21aa064c7230d4620043f080da815f03240004079808a19a401280ae80230044093830b08b2023c00c8f5d19ea3c1443291ef00c5002603c8008806f01e401b406d80f201b200ec0790039014e03c8052815b01e4056413380f216f2098c079040904be03c87fe825b01e4162412380f24422090c0790c35047603c88ac823701e438c411780f20cda08ac0790f75044603c8ab8821f01e408e410980f21b82083c07923fd041603c87a081ff01e44ef40fb80f243e207cc079103503c603c890080e701e403940ef80f21eda076c079222d03ae03c895a81d301e438e40e780f21d9a072c07921a5038e03c87d681c301e42f140df80f20eba06ec0790bbd036e03c85e481b301e40e740d58bfe034e03c83808197000c87540af8006001a04cc117028e0442002c005062d02467ba83fb1eed01861578f08805701e40f24003864202440018f7d0642024453a400380f20024001831f005601847df807900120c741fd8fb080c301e4065402b80f20024001806106420c7418f802b1c6238bc7198e3f0c06111a015c07900120184190831d063e00ac7dc8fa91f8a180c19f8eaa805701e40048321063a0dd403c800900c20c847e587111fcd000e0158003063a001418f80af2226026429e80d30056444c093831b000a0c7c08b81f30a1a10a41f440d381fe055c0f9402b86420244015814f00560c8404880d3040600d414c812d07fa038a069c0b7044219a2052cf5d1ece10447b440918aea15e42ad801a8113093c12b80910112029411e408582a6021411c8a31110a09ac0a440cf80f215ba060c1270f06034426284830a9e13842ee40a18b1a15fc4278259142e0b0202ec079014201740678001012306c4048405d80f2028402e80c1019f3894065c0091c71030623e800080bb030402e8e248183028400c800102a6032c2c881b10b0602f610380bd07de09f421b83a10a3a216205eca530fca19ba02ec07904ee032c09f800d00ba021a050c0bd1c4a004c05040bd80021d34050c0c11c4a00044cd8079017a030471280cb1d0a097413780a11c8e37ec37f8e4e814339dc03c83210182389400c80cb04ee09bc09f87170f2602f41c080a10002295c40a848508ae043c32040c180f2002400c80c11c5d032e03c8019018a38940048e2f03e206a406040c580a20002060c079001a021c0048e2d050638d2055c255010902960b582e103560422050ccbf19aa331c1428ccc8123054c13787410212014411e816b03160222046c079051902160d7816c8097012c7b54061801a0182035c06b1f0101ee1e2812080f3036427a84d880d7031c752406980be3d7a032c14d1f21017e0638e9c80af01447bf404b818e3a7a024c4ef0032115c16b84b90952153c25b40239ef600860638ea080230c84874400b8bf63c8a004c065001600240088021004620a402480230096015c0cc842b1cfd015e28281a680970124011804b02723342025c1990ef6359a024c02310520c740248b2b0046031c38c8cbe8093008c6b380c7043a37f2011c02700461bec06540238c06009c39640218022002400c802114ee2cf2010c02100220194004831d165600640138a771cde153437d823f15ba03aa010c01100ca002400c80270042075c17b8e6e8043017c37d8d628023002454e8065001600240088009063a1bba008c0270022031c01080c70c0636140988aa11dc90046013801900221c6401140118022009c00c804b196a0eec024806d0b26101c8a28d3706ca0dac525404b803206642588dd88093006465a83bb1a520f34036859309f1002e0328009063a002c0248b2b0026041454e80c7014205c432a91208093019400580130092075c08287d08093004c43f400b8012006400990028013002453f800900ca002c02480271b82105c8254037801229fc004800b00ca00dc024c04b206100de034800900160194024802700ae00dc6dc40579b82087420b903680930124025c3210e3220a472c90eb1a4501260138dc1115a00de20b902a803f0c2c22c87be80170024034800b003e009c01b860307fd00de025831f004e00dc37d8e53009243a468e8199018240ba025c02700960ffc81b404b804e00dc42782910e120b6c12e86fb04b217fc30190351ca6408461d872f009221d401a820f009636ec3c181270162116409a806f03b219f443c404b83ae01b41e6846514b60584164870500b613440cb81fb019d00de0748056803f0034048400b801201a40328083004e0c8c006804b006e01ac00581fd0a9a08fc20d8add03a60234022807b10ea04bc00f806704d219a42d4803480d7009c01b8095004e01e413f90450bf64102025c02700d6075c02582f70015012e013806b11d601e40eb804b064613c428382bb08ae115424a8459070628ac2e94079a05617ec8144065801a021a023c7ef0d0d00fe39884628077))) (q (q (ReplayFast.packedGroup 6 0x44c148829f09d6007c043802101823e3411f824b006a035c1e28011004607647af8f691eb60b8c45f872280430ca4093804504b21e0c010847b029601c200fc045024e044c27084f502fe00940688745003e0a04384402590a20a7c0228127022604a4125803501ae16640588671005e027a00fc7830d5a0342003c329024e011400f878301a2131400380c10906022c1f18070800f0ca4093884f004204340039194803f0ca4125825104b2009486e802d0cd20c9c04583e3090615444f7801f005200d200fc329005a19a4045802521ba096419383e3003e120a016c02521ba116404a82591f1a094411f84f5011e074c0f680d7078a00e40434025812a09647c6808f04a2092c11f83290006049c022837b004a074c0f6800705fe08a4116810d01322a740bf837d0b760b740ad913301d217f47be4025824e01143348079011625b48b3801f85fe271200ac127008a1334401811305320a7c00280150cd20c9c00f832907c6022c010824b04b200d405b802521ba0d048b34025899a200c02281270226120c2a8844c80431e0c0688239098a215a00fc0150cd20c9c21a84cd10060a64002829f008a049c08983e90a9e15642898134802b13344018299000a01140938113159e000c04a808f03a607b406b83c5002a3ddc00480631f7a3f147cd8fb9047e09640648fc0802b13344018299011e07b406b83c5061a074c002829f159e02541f18007001200543c180d108b21314241870904ba09c418080a11f420cbc54790f51fb604547e34015899a023c003800903a62b3c11f825901ee038c04340078652200c14c808f03da0c340e9829f008a049c0898acf012a001c54e817f012e04ec3a283c300c21b3411f8259046a15dc0ad84af22360ddc073400790060a6404781ed01ae0f1418681d3000a0a7c1488045024e044c5678095010e001c11f82591f1a0046008912d01b100467af8f691ec603247ad4007812a01143c180d1018208e422c81e305d6051413886db000e3d7c7b48f5b1ec23d743018104800f041c06c875b228a0cbc7b586031ee500160018095011e049c02280131eee0f8403a4003800a000c0688127008a08e443a86af050200d2002c0030f0603442628015074e02540938045000a0acc23a823b0472018c14888570226133403780111ec500161d380030f06035c289880d008a007c4d7800700c602cc002401f800608ec148823901ae0c343c180d1098a005404a8127008a215c8ca874503a601a403784cd0226032c00a80951c4a0e9c001823b052208e40a283c5101a018c147809101d6150c07b4003824e011412582510d5e00d406b82ff078a008400f80cd074e049c02280030ab215842a884c9099600b409e8a9d0b320fa48cf8571004900b62a8855923920dfa012c015011e025401082591f1a018401284cd1efa17f4076402584b208fc4018acf004a08d40c881c8804b20e40744003803e033409380df012a00541258259003e033401083a7004a2b3c02281270226200c11a802d008a049c0898803053a177400180f5140900b61e283a7024e01144d983e707ca0dec040829d233e24b409d872b05b238941bb809101d500961d38021003e033412c8015012a049c02284cd008213b42998851052208d402389b3009a1cac065802d004a2744712919f00de0b640528f5e809b007c06681270539011e1d3801f004201042a9850d07d10106286808109ee0f9407791d48043007c0668251049608fc0478127008a115435784cd006a0c2c02380d6803f09441258045024e0084357803501ae0f1486e847108ea09dc22c8095002a09647c6823f074e023c1f480bb086246540e98229008200e47898f071e1a17ec00f4039a3f23db47b986a301e1008686e825104960e9c0478127008a00e401080030196471c08c804d053e019c01a80c3016e0cc48ca8229008100e6128808f0a26017c1934021a1ba0e9c01080c304a2092c0938045136611e401c808109fe04ec0268113053e14bc01a80b10b32088404f40c384b209441258127008a120c3578561006a0fa406b4021a1ba09640618483004226ca03ac07500bf035c0f64021811e021c00a8095074e08fc08c804d052200847af86a91ef5008601086a900bd030e04a801521ba049c022856108f2030c1e2804b21ba154422c8127008a075407d4015874e049c0228013002a21d435780b90496096401a80d7026e437428984830ac20fa209bc3a7002a02e4066801310ea011409386af049600d406b80ef23aa04e42a785590a1a04da09cc045024e004c35783e90aa6158427b8137822604d606f813c81df0334093823510062144286853307d227bc2b080df81960a7206bc127008a035a05cc045024e1abc43a823901a20a0401a80b901af01c4115832681730114093801300c6044c40687830a1602ce50284f680c708e406882810f06131411d808f008a459c00180cb01ea019c50289ee809b049c022880310a214cc27b85590a16143486e8071004a0a7200ac0130012023c0278321003209dc00b80151f323c5403b811b0266055200ac08f008a005486e878308a6115411f8965099a019c023c079010e0f140e986d301bd00560478127008a11640318047002a02e44014015811e01141598019012a133407d83c500ce0052023c46b0a0e00641908009011e) (ReplayFast.packedGroup 6 0x6400083b904d621d401a4019800e164400c858308fa06c402880bc804b08f411c8023815e09240c5401d80323ec400c80091ee9001e011874d003a00640038055004a1142003c019000e40fa012c01d0012008c0d480070032411c7ba85f9005e4122011c025004600740038019005e40e481f904904ee412c2ff80e7223600fc0008055019627d46914025804600740038019005e3fcc81c903f209237041eb8277209617fc228805300aa004c6914023803a002400380191ee900760038036802709540424007800e004c05482ae8027007400380250062008c07290d701ce446c0098f8513ea33f40308d990342032c7bb81331c490096003874d000e06a4011801d055e017c01780e701ca446c3e490d700c237bc6f681e91bc600cc01e8cba800f008c00e80072026009422882ae804b00ec012803f1b6500960c09012804700740038023004a00bc01dc0091edd0096011801d03520094004802f1f190096011801d0bf6002401782771f21008e01d81a9004600ec0d480248077001c80c85ff04ee406a012c5f90bfe09dc8594023a16217ec13b90b4803b007415780a9000e3e8200ec007003a008c0b880250bf2012a012c0071faa00740a88023000205c407387c9009600cc0fc8d0a80473f8c0d48fa0803b3e840098f64800f00947ea8009004a001c00e8022800f00ec003803b007f054c12a808504720afc13586c88077009400e8de2804b007401280031b4e002401d8043079604b413b803e808700247bb8277005e0164046403b803a000c6d3800900761da4046803f9b3237c401780428077369c0048d99000200ec0628df11bda028c65d803d015500ee0178048804b3f74012803180123e1a012c277005e42641b88ef5214e04bc854401d8646002c00e8025055e00bc018803b20be23ac7e9403b80160dc47ee800b00da23ac3cc906b0e263b7a018c04f005b006415d402580160074017804f0646006413b80251fa6426c84e810f02020aec82f402584ee0144017800b004a09cc0464025805e42bc85685f90119007600e800b1f0d0076005800d00120abc1418fd28017002c00481dd005a0f5c31a8025003a0cbc07f87890e06435c3f089cf00b616ac4d186c1042a0ae416782970ee21d8c3d181ff084e01fc3b0870e803b07741eb860d08be040c36087eb0fda1c14375805b13460aac00e4025801607741eb802d0c6a17b4083812100e61c1c375845f0d56016c2d5801da2fe0b3c8ce400b806213cc27884cd005a0f5c00e803b001a002c05680251e31002e302809b0256002a01dcf771f2217ec076401d806213cc278802d0c0a0f5c027802f085e03e4056802500c6007423e8f188063115401683d708b20cbc8a282770c5900b601f8fe308ee00fc1eb803108aa114c2668485024600b426b8062805b0f5c018832b007e45143c487a900d2115426681230fc200b42bf81e10aaa036c11f8a26805b166c3498455161600b4278824d021e3f0a018c03f07ae0dcc1b880670d4200ec7eb8d0d00de036c0e981e100623c8a01dc0670d420dc41b9836b007e0f5c22a803b01b6074c0f0869300e20e9c03a8d071e3a00345cf8f6080eb01d434785ce80e30f5c350803b01ba179c06d81e103a6114c22a8063021201c403ac07d055e00340188cf480e3018c29680190aee20142d9403b88aa133419087eb0fc21eac08880630afe00ec126868f05d900ee01d845480cf0dc401f80670fd61f843d5806f08aa13340888063152a00ee01d80e480df1fac3d5806988aa133427881111f8100ee58584f10075019e01f8fe306e23f5422a836b08a614b41eb80190afe04243dc402d89e600b2031c4f11f7500fe1eb843d03ba018c01f849700b60dbc1b683710e0a1d6c3f585ab0d82038428082170fe607d201fc06307ae10f403386c10fd61fb48a286eb0656268c1b782ab007d019e09282b903ba0f5c03789cf00ce01a408b406f85720f5c381878900dd019e15c83d700ce01be195806986de00fe281803e80cf0ae428183d70f12435c03389a280c707741eb832f01fe1e2438190d70fc2273c02d85ab13461b0415c8509059e018c033c67f01f21b7425540638572209431740498ed203140244061844a1f14098405f93ba0002003c00700020c84872404b80963d92026c0d31a15012e0178fe48017002c79240479fce17ec7f140459f4e17fc7d240419fce17fc7f2403b9f8a17fc7e140399a2217fc687403780323ec2017c62304de1d040448006805b13c47e2401d80323ea47de8d9f003a340a014c0cb00b90096073911b03c20f5c090815b0c2a01ca011c0031b29008607185ff1f1d007e0018d92802f03f40034015909e1c240798083003500460ec815100223ddc74f80c71ed6000c43a8277010607bc1f682a9016a3dcc0498f8c80233a7c2288011018e17347b58f73010617ec7c640119d3e031c1af8f6a801f00340254007801e0002002c11b19fd000e04780950006001400c8277000e3ddc00b80090026026c78c8f9b1f5200dc38a90dd0f0603a4681823f2266182403c4007800a13c401d8454800b001c43a8004800f000c04a808f024e01140038f77001221d43578f191f7a3e6c7dc802701723f1411f824b04b200d47e080d70e46116c03d4007800e002446b400789ea005404a808f024e011400388510252)) (q (ReplayFast.packedGroup 4 0x2400c8fbf1f42010408e813300510016000823d000e0064002800909ea00940d4810b1f4201040084027801a00240d48007000208f40858019055e1c54022811a804b001427a802180123f747f3800b1fc500167c380051f1a0194005c001047208fc11e8291014e076c35a40059eca3e1c0008239047e08f400c80070352095c00e82af0dbe07647c8810b00410006005800900663e8400c8025055e001400580270002002401580470142001a015c019002302740674001804a00cc005800900320abc002800104ba004401580cf023600b4027809d0642138c32a402d806600b40024011804a002c0048019055e009c020400b80660004001801c800b00cc00c8025055e00040028f65001600447b6400b800200147bb8019004a0abc01b8f64800b002c0198019004a0abc0038009004e173c0188035000900c601380090032001c190803b00621c5417680388077013400c4031804e002400c87150061002e01d80091f7e00ec00480331f42006401d80091fba002c10d80298052369a01dc0011eca00040198f6f00023ddc00c8025055e00de13f8f86806b0c8403b82ed008900ce3be800680631d5c6884025877e001a00ec0191f0e3dbc0058d988003001c017800080330064003801d0b22009200cc01d005e001c00e800184ce) (q (ReplayFast.packedGroup 3 0x400680108007180c00980c7010e00340018d7102423a82009c087001a116c0288f8c802317ec02b400590920012005c0010365001e0008013003500167e58001800e000411e8239000a1644011400584ee0014000823d000e0c842e7800b0216198c00e400b802200142e780010472006400581a904ae0abc0108009004e00c467f40218032000411c800b04ae0abc0d480111f223d9405f8f8b1eda035467d400b80423e447c6800b1f0d0046003877d000a173c000823d000e0c84008810b003b047c0108019055e00147bb8f871eca09fc7b74011800a00640088f771f2200747c780cb0bfe04cc02e4011800a) (ReplayFast.packedGroup 2 0x2002400240018016000c000801a80070544100808700060004002801504aa001c01782bf047208ec00b8291054a074c0e481068007000c0438001001d000e043800300020034409806a8007021c00180110002001412a800d003e08ec34f8f7a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31922 : (runProg 6 (evenMask 217) (s31922,get4 s31922 0) p31922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h74 h75 h77 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s31922 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3845,(R Z7749 u118 118),(R u65 Z24 65)⟩,⟨Z1180,Z5459,Z1180,Z1180⟩,⟨Z2007,(R Z6462 u85 85),Z2007,Z2007⟩,⟨(R u49 Z2907 49),(R Z7062 u75 75),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z320,Z4749,Z7821,Z320⟩,⟨(R u96 Z1445 96),Z5698,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2182 74),(R (R Z6658 u55 55) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3115,(R Z7164 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z648 77),Z4948,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1646 96),Z5865,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),(R Z6820 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3372,(R Z7396 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z970,Z5225,Z970,Z970⟩,⟨Z1845,Z6092,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R Z6929 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,Z7617,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3870,Z7769,(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),Z5506,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6540,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,Z7099,Z2988,Z2988⟩⟩,⟨⟨Z351,Z4778,Z7841,Z351⟩,⟨(R u89 Z1505 89),Z5759,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2236,(R (R Z6700 u55 55) u119 119),Z2236,Z2236⟩,⟨Z3158,(R (R Z7327 u75 75) u118 118),Z3158,Z3158⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5004,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5955,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2403 48),(R Z6851 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,(R (R (R Z7508 u55 55) u85 85) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z1002,Z5317,Z1002,Z1002⟩,⟨Z1866,(R Z6150 u118 118),Z1866,Z1866⟩,⟨Z2647,(R Z6975 u85 85),Z2647,Z2647⟩,⟨Z3658,(R (R (R Z7648 u55 55) u85 85) u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4052,(R Z7788 u118 118),(R Z193 u66 66)⟩,⟨Z1322,Z5573,Z1322,Z1322⟩,⟨Z2086,(R Z6584 u118 118),Z2086,Z2086⟩,⟨(R Z3020 u51 51),Z7128,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z403,Z4865,Z403,Z403⟩,⟨(R u96 Z1549 96),Z5801,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),Z6734,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,(R (R Z7357 u75 75) u118 118),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5065,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1763 u66 66),Z6001,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2460 48),(R Z6869 u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3496,Z7543,Z3496,Z3496⟩⟩,⟨⟨Z1036,Z5368,Z1036,Z1036⟩,⟨Z1922,(R (R (R Z6278 u55 55) u75 75) u119 119),Z1922,Z1922⟩,⟨(R u49 Z2686 49),(R (R Z7005 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3733,(R Z7664 u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z277,Z4512,(R (R Z7804 u55 55) u119 119),Z277⟩,⟨Z1378,Z5630,Z1378,Z1378⟩,⟨(R Z2158 u10 10),Z6626,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3061,Z7146,Z3061,Z3061⟩⟩,⟨⟨Z518,Z4922,Z518,Z518⟩,⟨(R u96 Z1602 96),Z5835,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2330 77),(R Z6772 u75 75),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7373 u55 55) u75 75) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z922,Z5142,Z922,Z922⟩,⟨Z1812,Z6046,Z1812,Z1812⟩,⟨(R u112 Z2481 112),Z6893,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3536,(R Z7572 u85 85),Z3536,Z3536⟩⟩,⟨⟨Z1114,Z5394,Z1114,Z1114⟩,⟨Z1957,(R Z6384 u118 118),Z1957,Z1957⟩,⟨(R Z2756 u50 50),(R Z7022 u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3793,(R (R Z7681 u85 85) u118 118),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3850,Z7753,(R u65 Z115 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5478,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2018,(R Z6467 u85 85),Z2018,Z2018⟩,⟨Z2949,(R Z7067 u75 75),Z2949,Z2949⟩⟩,⟨⟨Z328,Z4757,(R Z7825 u118 118),Z328⟩,⟨(R u96 Z1452 96),Z5707,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2204,(R (R (R Z6673 u55 55) u118 118) u119 119),Z2204,Z2204⟩,⟨Z3126,(R (R Z7169 u55 55) u119 119),Z3126,Z3126⟩⟩,⟨⟨(R u77 Z658 77),Z4959,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1650 96),Z5869,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),(R (R Z6824 u85 85) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩,⟨⟨(R Z983 u81 81),Z5249,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1850,Z6114,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6950,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,(R Z7624 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z174,Z3875,Z7773,Z174⟩,⟨(R u96 Z1238 96),Z5526,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R Z6552 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2995 u121 121),Z7105,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z377,Z4795,(R (R (R Z7845 u55 55) u118 118) u119 119),Z377⟩,⟨(R u32 Z1520 32),Z5774,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2240 u75 75),Z6708,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3175,(R (R Z7334 u75 75) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5028,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5966 u75 75),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2409 48),Z6856,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,Z7524,Z3452,Z3452⟩⟩,⟨⟨Z1015,Z5326,Z1015,Z1015⟩,⟨Z1873,(R (R Z6155 u55 55) u119 119),Z1873,Z1873⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6979 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3665,(R Z7652 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4080,(R (R Z7792 u55 55) u119 119),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u89 Z1335 89),Z5579,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u9 Z2099 9),Z6592,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3035,(R Z7132 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z497 74),Z4900,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1559 96),Z5808,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),Z6740,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3259 u119 119),(R Z7361 u75 75),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5071,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6006,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2467 48),(R (R (R Z6874 u55 55) u118 118) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3505,Z7550,Z3505,Z3505⟩⟩,⟨⟨Z1044,Z5372,Z1044,Z1044⟩,⟨Z1929,(R Z6288 u75 75),Z1929,Z1929⟩,⟨(R u49 Z2699 49),Z7010,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3759,(R (R Z7668 u85 85) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z288,Z4724,(R Z7809 u118 118),Z288⟩,⟨(R u89 Z1390 89),Z5668,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2165,(R Z6634 u118 118),Z2165,Z2165⟩,⟨Z3078,Z7151,Z3078,Z3078⟩⟩,⟨⟨(R u9 Z525 9),Z4926,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1607 96),Z5849,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2334 77),(R Z6776 u75 75),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3326,(R (R (R Z7379 u55 55) u75 75) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R Z931 u81 81),Z5164,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1817,Z6061,Z1817,Z1817⟩,⟨(R u112 Z2485 112),Z6898,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3569,(R Z7577 u85 85),Z3569,Z3569⟩⟩,⟨⟨Z1138,Z5406,Z1138,Z1138⟩,⟨(R Z1971 u118 118),(R (R Z6388 u55 55) u119 119),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2852,(R Z7028 u118 118),Z2852,Z2852⟩,⟨Z3813,(R Z7685 u85 85),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3859,Z7758,(R u65 Z127 65)⟩,⟨(R u32 Z1203 32),Z5484,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2026 u119 119),(R (R (R Z6480 u55 55) u85 85) u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2958,Z7087,Z2958,Z2958⟩⟩,⟨⟨Z336,Z4762,(R (R Z7829 u55 55) u119 119),Z336⟩,⟨Z1466,Z5740,Z1466,Z1466⟩,⟨Z2214,(R Z6684 u118 118),Z2214,Z2214⟩,⟨Z3140,(R Z7307 u75 75),Z3140,Z3140⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4969,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1654 96),(R Z5906 u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),(R Z6828 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,Z7498,Z3393,Z3393⟩⟩,⟨⟨(R Z988 u81 81),Z5261,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1856,Z6132,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6961,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3642,(R (R Z7629 u55 55) u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z184,Z3881,(R (R Z7778 u55 55) u119 119),Z184⟩,⟨(R u96 Z1245 96),Z5547,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z6564,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,(R Z7110 u85 85),Z2999,Z2999⟩⟩,⟨⟨Z382,Z4804,(R (R Z7849 u55 55) u119 119),Z382⟩,⟨(R u32 Z1531 32),Z5778,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z6719 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R (R (R Z7338 u75 75) u85 85) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z715 74),Z5056,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1749,Z5978,Z1749,Z1749⟩,⟨(R u112 Z2430 112),Z6860,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3458,Z7532,Z3458,Z3458⟩⟩,⟨⟨Z1019,Z5336,Z1019,Z1019⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6245 u75 75) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2670,Z6994,Z2670,Z2670⟩,⟨Z3680,(R (R (R Z7656 u55 55) u85 85) u119 119),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z261,Z4168,Z7796,Z261⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5584,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R Z2130 u121 121),Z6604,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z3047 u121 121),Z7136,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4906,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1576 32),Z5814,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2303,(R (R Z6744 u55 55) u119 119),Z2303,Z2303⟩,⟨Z3264,(R (R Z7365 u75 75) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z883,Z5096,Z883,Z883⟩,⟨Z1796,(R (R Z6016 u55 55) u119 119),Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R (R Z6879 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3514,(R Z7558 u118 118),Z3514,Z3514⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5377,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1934,(R Z6356 u85 85),Z1934,Z1934⟩,⟨Z2742,Z7014,Z2742,Z2742⟩,⟨Z3763,(R Z7672 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4735,(R (R Z7813 u55 55) u119 119),(R Z295 u66 66)⟩,⟨(R Z1411 u75 75),Z5681,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2169 74),(R (R Z6639 u55 55) u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3103,Z7155,Z3103,Z3103⟩⟩,⟨⟨(R Z588 u10 10),Z4930,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1634 32),Z5854,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u77 Z2339 77),Z6800,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3335,(R (R Z7383 u75 75) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z936,Z5192,Z936,Z936⟩,⟨Z1821,Z6070,Z1821,Z1821⟩,⟨(R u113 Z2506 113),(R Z6919 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,Z7595,Z3594,Z3594⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5414,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1975 u118 118),Z6428,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2865 u55 55),(R (R Z7033 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3826,(R Z7736 u118 118),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3863,(R (R Z7764 u55 55) u119 119),Z158⟩,⟨(R u32 Z1216 32),Z5501,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,(R Z6489 u85 85),Z2030,Z2030⟩,⟨(R Z2968 u50 50),Z7092,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z347,Z4769,(R (R (R Z7833 u55 55) u118 118) u119 119),Z347⟩,⟨(R u89 (R u77 Z1498 77) 89),Z5750,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2226,(R (R Z6692 u55 55) u119 119),Z2226,Z2226⟩,⟨(R Z3153 u121 121),(R Z7318 u75 75),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4975,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1658 96),(R Z5934 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6847,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R Z7504 u85 85),Z3399,Z3399⟩⟩,⟨⟨Z992,Z5298,Z992,Z992⟩,⟨Z1860,Z6142,Z1860,Z1860⟩,⟨(R Z2626 u119 119),(R (R Z6967 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3649,(R Z7643 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3885,(R (R Z7783 u55 55) u119 119),(R Z188 u66 66)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5562,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),Z6574,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,(R (R (R Z7114 u55 55) u85 85) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z392,Z4817,Z392,Z392⟩,⟨(R u32 Z1535 32),Z5786,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R Z6726 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3210 u118 118),(R (R Z7342 u75 75) u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z748 u13 13),Z5060,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1759,Z5993,Z1759,Z1759⟩,⟨(R u112 Z2434 112),(R (R Z6865 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3489,Z7536,Z3489,Z3489⟩⟩,⟨⟨Z1024,Z5359,Z1024,Z1024⟩,⟨Z1905,(R Z6268 u75 75),Z1905,Z1905⟩,⟨Z2678,Z7001,Z2678,Z2678⟩,⟨Z3710,(R Z7660 u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4196,Z7800,(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5608,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2136,(R (R Z6614 u55 55) u119 119),Z2136,Z2136⟩,⟨Z3052,(R (R Z7141 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4913,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1581 32),Z5827,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2318 u13 13),(R (R Z6767 u75 75) u85 85),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7369 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5109,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1800,Z6029,Z1800,Z1800⟩,⟨(R u112 Z2477 112),Z6883,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3521,Z7565,Z3521,Z3521⟩⟩,⟨⟨Z1102,Z5387,Z1102,Z1102⟩,⟨Z1950,Z6372,Z1950,Z1950⟩,⟨Z2749,(R (R Z7018 u55 55) u119 119),Z2749,Z2749⟩,⟨Z3769,(R Z7676 u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z300,Z4742,Z7817,Z300⟩,⟨(R u32 Z1431 32),Z5693,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2177 74),Z6648,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3108,Z7160,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z606 74),Z4935,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1642 32),Z5861,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z6811,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3351,(R (R (R Z7392 u55 55) u75 75) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5212,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1834,(R Z6084 u118 118),Z1834,Z1834⟩,⟨(R u113 Z2513 113),(R Z6925 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,Z7610,Z3614,Z3614⟩⟩,⟨⟨Z1149,Z5422,Z1149,Z1149⟩,⟨Z1988,Z6448,Z1988,Z1988⟩,⟨(R u49 Z2895 49),(R (R Z7056 u75 75) u85 85),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3830,Z7741,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R (R Z7750 u55 55) u119 119),(R u65 Z27 65)⟩,⟨(R Z1195 u85 85),Z5464,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2010,(R Z6464 u85 85),Z2010,Z2010⟩,⟨(R u49 Z2910 49),(R (R Z7063 u75 75) u118 118),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4750,Z7822,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z5702,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,(R (R Z6660 u55 55) u119 119),Z2183,Z2183⟩,⟨Z3117,(R Z7166 u118 118),Z3117,Z3117⟩⟩,⟨⟨(R u77 Z652 77),Z4952,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1647 96),Z5866,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),(R Z6821 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,(R Z7397 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z971,Z5226,Z971,Z971⟩,⟨Z1846,(R Z6105 u75 75),Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R Z6930 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,(R Z7618 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3872,Z7770,(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z5507,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6542,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,(R Z7102 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z352,Z4782,Z7842,Z352⟩,⟨(R u77 Z1508 77),Z5760,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R Z2237 u75 75),Z6704,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3163,(R (R (R Z7328 u55 55) u75 75) u119 119),Z3163,Z3163⟩⟩,⟨⟨(R Z695 u13 13),Z5006,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u48 Z2404 48),(R (R Z6852 u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,(R Z7509 u85 85),Z3436,Z3436⟩⟩,⟨⟨Z1003,Z5323,Z1003,Z1003⟩,⟨Z1869,(R Z6152 u118 118),Z1869,Z1869⟩,⟨Z2648,(R Z6976 u85 85),Z2648,Z2648⟩,⟨Z3660,(R Z7649 u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4056,(R Z7789 u118 118),(R u65 Z221 65)⟩,⟨Z1325,Z5574,Z1325,Z1325⟩,⟨(R u9 Z2090 9),(R (R Z6585 u55 55) u119 119),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3023 u51 51),Z7129,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z404,Z4868,Z404,Z404⟩,⟨(R u96 Z1556 96),Z5803,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),(R Z6736 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3235 u55 55),(R (R (R Z7358 u55 55) u75 75) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5067,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z6002,Z1765,Z1765⟩,⟨(R u48 Z2462 48),(R (R Z6870 u55 55) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3498,(R Z7547 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z1037,Z5369,Z1037,Z1037⟩,⟨Z1923,(R (R (R Z6280 u55 55) u75 75) u119 119),Z1923,Z1923⟩,⟨(R u49 Z2687 49),Z7006,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3739,(R Z7665 u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z282,Z4620,Z7805,Z282⟩,⟨Z1380,Z5643,Z1380,Z1380⟩,⟨(R Z2159 u10 10),Z6628,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3066,(R Z7147 u118 118),Z3066,Z3066⟩⟩,⟨⟨Z519,Z4923,Z519,Z519⟩,⟨(R u96 Z1603 96),Z5836,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2331 77),(R Z6773 u75 75),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3318,(R Z7375 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z924,Z5148,Z924,Z924⟩,⟨Z1813,Z6048,Z1813,Z1813⟩,⟨(R u112 Z2482 112),Z6894,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3540,(R (R Z7573 u85 85) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z1115,Z5395,Z1115,Z1115⟩,⟨Z1959,(R (R Z6385 u55 55) u119 119),Z1959,Z1959⟩,⟨(R Z2757 u50 50),(R (R Z7023 u55 55) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3794,(R (R (R Z7682 u55 55) u85 85) u119 119),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3852,(R (R Z7755 u55 55) u119 119),(R u65 Z117 65)⟩,⟨(R Z1199 u119 119),Z5479,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2021,(R (R Z6474 u85 85) u118 118),Z2021,Z2021⟩,⟨Z2950,(R Z7083 u85 85),Z2950,Z2950⟩⟩,⟨⟨Z331,Z4758,(R Z7826 u118 118),Z331⟩,⟨(R u96 Z1456 96),Z5726,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,(R (R (R Z6674 u55 55) u118 118) u119 119),Z2205,Z2205⟩,⟨Z3130,Z7170,Z3130,Z3130⟩⟩,⟨⟨(R u77 Z659 77),Z4960,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1651 96),Z5870,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z6825 u55 55) u85 85) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩,⟨⟨(R Z984 u81 81),Z5252,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1851,Z6116,Z1851,Z1851⟩,⟨(R Z2574 u118 118),Z6951,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3637,(R Z7625 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z175,Z3876,Z7775,Z175⟩,⟨(R u96 Z1241 96),Z5529,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R (R Z6554 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u121 121),Z7106,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z378,Z4799,(R Z7846 u118 118),Z378⟩,⟨(R u32 Z1522 32),Z5775,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2241 u75 75),Z6712,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3176,(R (R Z7335 u75 75) u85 85),Z3176,Z3176⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5042,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5968 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6857,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,Z7525,Z3454,Z3454⟩⟩,⟨⟨Z1016,Z5330,Z1016,Z1016⟩,⟨Z1879,(R (R Z6156 u55 55) u119 119),Z1879,Z1879⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6981 u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3668,(R Z7653 u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4124,(R (R Z7793 u55 55) u119 119),(R u65 Z233 65)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5581,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u9 Z2102 9),Z6596,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3044,(R (R Z7133 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z498 74),Z4903,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1560 96),Z5811,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),Z6741,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,(R Z7362 u75 75),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5072,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6008,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),(R Z6875 u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3506,(R (R Z7553 u55 55) u119 119),Z3506,Z3506⟩⟩,⟨⟨(R Z1064 u17 17),Z5373,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1930,Z6349,Z1930,Z1930⟩,⟨(R u49 Z2700 49),(R Z7011 u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3760,(R (R (R Z7669 u55 55) u85 85) u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z289,Z4732,(R Z7810 u118 118),Z289⟩,⟨(R u89 Z1397 89),Z5669,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2166 74),(R Z6636 u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3080,Z7152,Z3080,Z3080⟩⟩,⟨⟨(R u9 Z528 9),Z4927,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1608 96),Z5850,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2336 77),(R Z6778 u75 75),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3328,(R Z7380 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5179,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z6899,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3572,Z7590,Z3572,Z3572⟩⟩,⟨⟨(R Z1142 u85 85),Z5410,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1972,Z6396,Z1972,Z1972⟩,⟨Z2853,(R Z7030 u118 118),Z2853,Z2853⟩,⟨Z3816,(R Z7686 u85 85),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3860,(R (R (R Z7759 u55 55) u118 118) u119 119),(R u65 Z130 65)⟩,⟨(R u32 Z1206 32),Z5486,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2027 u119 119),(R Z6481 u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2959,Z7088,Z2959,Z2959⟩⟩,⟨⟨Z342,Z4763,Z7830,Z342⟩,⟨Z1475,Z5743,Z1475,Z1475⟩,⟨Z2217,(R Z6688 u118 118),Z2217,Z2217⟩,⟨Z3141,(R Z7311 u75 75),Z3141,Z3141⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4971,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1655 96),Z5914,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),(R (R Z6844 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,Z7500,Z3394,Z3394⟩⟩,⟨⟨Z989,Z5277,Z989,Z989⟩,⟨Z1857,Z6133,Z1857,Z1857⟩,⟨(R u113 Z2615 113),Z6964,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,Z7630,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z185,Z3882,Z7779,Z185⟩,⟨(R u96 Z1247 96),Z5548,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6568,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3000,(R Z7111 u85 85),Z3000,Z3000⟩⟩,⟨⟨Z383,Z4805,(R (R Z7850 u55 55) u119 119),Z383⟩,⟨(R u32 Z1532 32),Z5783,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6723,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3206 u118 118),(R (R (R (R Z7339 u55 55) u75 75) u85 85) u119 119),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z724,Z5057,Z724,Z724⟩,⟨Z1750,Z5980,Z1750,Z1750⟩,⟨(R u112 Z2431 112),Z6862,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7533,Z3460,Z3460⟩⟩,⟨⟨Z1021,Z5337,Z1021,Z1021⟩,⟨Z1899,(R (R Z6247 u75 75) u85 85),Z1899,Z1899⟩,⟨Z2675,(R (R Z6997 u55 55) u119 119),Z2675,Z2675⟩,⟨Z3703,(R Z7657 u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z262,Z4172,Z7797,Z262⟩,⟨(R u89 Z1340 89),Z5585,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6608,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3048 u121 121),Z7138,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4907,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1577 32),Z5815,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2306,Z6745,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7366 u55 55) u75 75) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z894,Z5105,Z894,Z894⟩,⟨Z1797,Z6020,Z1797,Z1797⟩,⟨(R u112 Z2474 112),(R (R Z6880 u55 55) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3515,(R (R Z7561 u55 55) u119 119),Z3515,Z3515⟩⟩,⟨⟨Z1095,Z5380,Z1095,Z1095⟩,⟨Z1940,Z6361,Z1940,Z1940⟩,⟨Z2743,Z7015,Z2743,Z2743⟩,⟨Z3764,(R (R Z7673 u85 85) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4736,(R (R Z7814 u55 55) u119 119),(R Z296 u66 66)⟩,⟨(R u32 Z1420 32),Z5684,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,(R (R Z6640 u55 55) u119 119),Z2170,Z2170⟩,⟨Z3104,Z7156,Z3104,Z3104⟩⟩,⟨⟨Z590,Z4932,Z590,Z590⟩,⟨(R u32 Z1636 32),Z5857,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u77 Z2340 77),(R (R Z6802 u55 55) u119 119),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3337,(R (R (R Z7384 u55 55) u75 75) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z941,Z5193,Z941,Z941⟩,⟨Z1822,Z6072,Z1822,Z1822⟩,⟨(R u113 Z2507 113),(R (R Z6920 u75 75) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,Z7596,Z3595,Z3595⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5415,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1976 u118 118),(R Z6432 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2866,Z7035,Z2866,Z2866⟩,⟨Z3827,(R (R Z7737 u55 55) u119 119),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3866,(R (R Z7765 u55 55) u119 119),Z159⟩,⟨(R u32 Z1218 32),Z5502,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),(R Z6490 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2970 u50 50),Z7094,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z348,Z4771,(R Z7835 u118 118),Z348⟩,⟨(R u89 Z1499 89),Z5751,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2227,(R (R Z6694 u55 55) u119 119),Z2227,Z2227⟩,⟨(R Z3154 u121 121),(R Z7319 u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z671,Z4993,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5938 u55 55) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2390 112),Z6848,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3427,(R Z7505 u85 85),Z3427,Z3427⟩⟩,⟨⟨Z993,Z5309,Z993,Z993⟩,⟨Z1863,Z6144,Z1863,Z1863⟩,⟨Z2628,(R Z6972 u85 85),Z2628,Z2628⟩,⟨Z3651,(R Z7644 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3886,Z7784,(R Z189 u66 66)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5563,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),Z6575,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3011,(R Z7115 u85 85),Z3011,Z3011⟩⟩,⟨⟨Z395,Z4820,Z395,Z395⟩,⟨(R u96 Z1546 96),Z5787,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),(R (R Z6727 u55 55) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R Z7353 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u77 Z765 77),Z5062,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R Z1760 u66 66),Z5995,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2435 112),Z6866,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,Z7539,Z3491,Z3491⟩⟩,⟨⟨Z1025,Z5360,Z1025,Z1025⟩,⟨Z1918,(R Z6272 u75 75),Z1918,Z1918⟩,⟨Z2679,Z7002,Z2679,Z2679⟩,⟨Z3713,(R Z7661 u85 85),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4216,Z7801,(R (R Z272 u2 2) u5 5)⟩,⟨(R u74 Z1353 74),Z5621,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2144,(R (R Z6616 u55 55) u119 119),Z2144,Z2144⟩,⟨Z3054,Z7142,Z3054,Z3054⟩⟩,⟨⟨(R u9 Z513 9),Z4915,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1599 96),Z5832,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,(R Z6769 u75 75),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7370 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5137,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1801,Z6030,Z1801,Z1801⟩,⟨(R u112 Z2478 112),(R Z6885 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3524,(R Z7568 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z1104,Z5388,Z1104,Z1104⟩,⟨Z1951,Z6374,Z1951,Z1951⟩,⟨Z2750,Z7019,Z2750,Z2750⟩,⟨Z3771,(R Z7677 u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z308,Z4745,(R Z7818 u118 118),Z308⟩,⟨(R u32 Z1432 32),Z5694,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2178 74),Z6650,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3109,Z7161,Z3109,Z3109⟩⟩,⟨⟨(R Z616 u75 75),Z4937,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1643 96),Z5862,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),(R Z6813 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,(R (R (R Z7393 u55 55) u75 75) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5213,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1837,(R (R Z6085 u55 55) u119 119),Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R Z6926 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,(R Z7613 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z1159,Z5427,Z1159,Z1159⟩,⟨Z1990,(R Z6454 u85 85),Z1990,Z1990⟩,⟨(R u49 Z2898 49),(R Z7058 u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3831,(R Z7743 u118 118),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3848,Z7751,(R u65 Z30 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5470,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2014,(R Z6465 u85 85),Z2014,Z2014⟩,⟨Z2946,(R (R (R Z7064 u55 55) u75 75) u119 119),Z2946,Z2946⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4751,(R (R (R Z7823 u55 55) u118 118) u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5704,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z6664,Z2189,Z2189⟩,⟨Z3118,(R (R Z7167 u55 55) u119 119),Z3118,Z3118⟩⟩,⟨⟨(R u77 Z653 77),Z4955,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1648 96),Z5867,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),(R Z6822 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,(R Z7489 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z972,Z5228,Z972,Z972⟩,⟨Z1847,(R Z6108 u75 75),Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z6931 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,(R (R Z7619 u55 55) u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z172,Z3873,(R Z7771 u118 118),Z172⟩,⟨(R u96 Z1235 96),Z5508,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6544,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2993 u121 121),(R (R Z7103 u55 55) u119 119),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z353,Z4784,(R (R (R Z7843 u55 55) u118 118) u119 119),Z353⟩,⟨(R u89 (R u77 Z1511 77) 89),Z5764,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R Z2238 u75 75),Z6705,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3166,(R Z7331 u75 75),Z3166,Z3166⟩⟩,⟨⟨(R Z697 u10 10),Z5008,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1723,Z5957,Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z6853,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,(R Z7511 u85 85),Z3437,Z3437⟩⟩,⟨⟨Z1005,Z5324,Z1005,Z1005⟩,⟨Z1870,(R (R Z6153 u55 55) u119 119),Z1870,Z1870⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6977 u85 85) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3661,(R Z7650 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4064,(R Z7790 u118 118),(R u77 (R u65 Z225 65) 77)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5575,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u9 Z2093 9),(R (R Z6586 u55 55) u119 119),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3025 u51 51),Z7130,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z405,Z4875,Z405,Z405⟩,⟨(R u96 Z1557 96),Z5804,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),Z6738,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3236 u55 55),(R Z7359 u75 75),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5069,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z6003,Z1770,Z1770⟩,⟨(R u48 Z2464 48),Z6871,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3500,(R (R Z7548 u55 55) u119 119),Z3500,Z3500⟩⟩,⟨⟨Z1040,Z5370,Z1040,Z1040⟩,⟨Z1924,(R Z6281 u75 75),Z1924,Z1924⟩,⟨(R u49 Z2688 49),Z7008,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3756,(R Z7666 u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z283,Z4716,Z7807,Z283⟩,⟨(R Z1383 u25 25),Z5649,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2162 u10 10),Z6629,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3075,(R (R Z7148 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z522,Z4924,Z522,Z522⟩,⟨(R u96 Z1604 96),Z5837,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,(R (R Z6774 u75 75) u118 118),Z2332,Z2332⟩,⟨Z3320,(R Z7376 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z927,Z5154,Z927,Z927⟩,⟨Z1814,(R Z6054 u85 85),Z1814,Z1814⟩,⟨(R u112 Z2483 112),(R Z6896 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3564,(R (R (R Z7574 u55 55) u85 85) u119 119),Z3564,Z3564⟩⟩,⟨⟨Z1121,Z5404,Z1121,Z1121⟩,⟨Z1963,(R (R Z6386 u55 55) u119 119),Z1963,Z1963⟩,⟨(R Z2759 u50 50),Z7026,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3799,(R (R (R Z7683 u55 55) u85 85) u119 119),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3854,Z7756,(R u65 Z118 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5480,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2024 u119 119),(R (R Z6476 u85 85) u118 118),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2952,Z7085,Z2952,Z2952⟩⟩,⟨⟨Z333,Z4760,(R (R Z7827 u55 55) u119 119),Z333⟩,⟨(R u96 Z1457 96),Z5734,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2207,(R (R (R Z6676 u55 55) u118 118) u119 119),Z2207,Z2207⟩,⟨Z3134,Z7171,Z3134,Z3134⟩⟩,⟨⟨(R u77 Z660 77),Z4961,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1652 96),Z5871,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),(R Z6826 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3388,(R Z7496 u118 118),Z3388,Z3388⟩⟩,⟨⟨(R Z985 u81 81),Z5258,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1852,(R Z6124 u85 85),Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z6952,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,(R (R Z7627 u55 55) u119 119),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z176,Z3878,Z7776,Z176⟩,⟨(R u96 Z1242 96),Z5543,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R (R Z6556 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u121 121),(R Z7108 u85 85),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z379,Z4801,(R Z7847 u118 118),Z379⟩,⟨(R u32 Z1523 32),Z5776,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z6713,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3177,(R (R Z7336 u75 75) u85 85),Z3177,Z3177⟩⟩,⟨⟨(R u77 Z705 77),Z5053,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5974,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z6858 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,(R Z7526 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z1017,Z5332,Z1017,Z1017⟩,⟨(R (R Z1894 u5 5) u33 33),Z6160,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2662,Z6992,Z2662,Z2662⟩,⟨Z3670,(R Z7654 u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4152,Z7794,(R u77 (R u65 Z238 65) 77)⟩,⟨(R u89 Z1337 89),Z5582,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2104 u33 33),Z6597,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3045,Z7134,Z3045,Z3045⟩⟩,⟨⟨(R u74 Z501 74),Z4904,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1561 96),Z5812,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,⟨(R Z3261 u119 119),(R Z7363 u75 75),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5092,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6012 u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R Z6877 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3510,Z7554,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5374,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R (R Z7012 u55 55) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3761,(R Z7670 u85 85),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z293,Z4733,(R Z7811 u118 118),Z293⟩,⟨(R u89 Z1399 89),Z5671,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2167,(R (R Z6637 u55 55) u119 119),Z2167,Z2167⟩,⟨Z3093,(R Z7153 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z537 u3 3),Z4928,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1627 32),Z5852,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u77 Z2337 77),(R Z6794 u85 85),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3331,(R Z7381 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5183,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1819,Z6064,Z1819,Z1819⟩,⟨(R u49 Z2499 49),Z6900,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3589,(R Z7592 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5411,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1973 u118 118),Z6413,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2861 u55 55),(R (R Z7031 u55 55) u119 119),(R Z2861 u55 55),(R Z2861 u55 55)⟩,⟨Z3817,(R Z7687 u85 85),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3861,(R Z7760 u118 118),(R Z139 u75 75)⟩,⟨(R u32 Z1209 32),Z5497,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2028 u119 119),(R Z6484 u85 85),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2965,(R Z7090 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z343,Z4767,Z7831,Z343⟩,⟨Z1481,Z5744,Z1481,Z1481⟩,⟨Z2218,(R (R Z6689 u55 55) u119 119),Z2218,Z2218⟩,⟨Z3147,(R Z7313 u75 75),Z3147,Z3147⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4973,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1656 96),Z5922,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),Z6845,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,(R Z7502 u85 85),Z3395,Z3395⟩⟩,⟨⟨Z990,Z5279,Z990,Z990⟩,⟨Z1858,Z6138,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6965,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3645,Z7631,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z186,Z3883,Z7780,Z186⟩,⟨(R u89 Z1281 89),Z5557,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2071 112),Z6572,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R Z7112 u85 85),Z3005,Z3005⟩⟩,⟨⟨Z385,Z4808,(R (R Z7851 u55 55) u119 119),Z385⟩,⟨(R u32 Z1533 32),Z5784,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z6724,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3207,(R (R Z7340 u75 75) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z741,Z5058,Z741,Z741⟩,⟨Z1752,(R Z5984 u85 85),Z1752,Z1752⟩,⟨(R u112 Z2432 112),Z6863,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R Z7534 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1022,Z5351,Z1022,Z1022⟩,⟨Z1900,(R Z6257 u75 75),Z1900,Z1900⟩,⟨Z2676,Z6998,Z2676,Z2676⟩,⟨Z3704,(R Z7658 u85 85),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z263,Z4184,(R Z7798 u118 118),Z263⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5586,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6610 u118 118),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3049 u121 121),Z7139,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4911,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1578 32),Z5816,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,Z6746,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7367 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5106,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1798,Z6024,Z1798,Z1798⟩,⟨(R u112 Z2475 112),Z6881,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3517,(R (R Z7562 u55 55) u119 119),Z3517,Z3517⟩⟩,⟨⟨Z1099,Z5381,Z1099,Z1099⟩,⟨Z1941,Z6362,Z1941,Z1941⟩,⟨Z2744,Z7016,Z2744,Z2744⟩,⟨Z3765,(R (R (R Z7674 u55 55) u85 85) u119 119),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4737,Z7815,(R Z298 u66 66)⟩,⟨(R u32 Z1424 32),Z5686,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2171 74),Z6642,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3105,Z7157,Z3105,Z3105⟩⟩,⟨⟨(R Z591 u10 10),Z4933,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1637 32),Z5859,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u77 Z2341 77),(R Z6806 u85 85),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3339,(R (R (R (R Z7388 u55 55) u75 75) u118 118) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5198,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1828,Z6074,Z1828,Z1828⟩,⟨(R u113 Z2509 113),(R Z6922 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3596,(R (R Z7601 u55 55) u119 119),Z3596,Z3596⟩⟩,⟨⟨(R Z1147 u118 118),Z5416,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1977,(R (R Z6434 u55 55) u119 119),Z1977,Z1977⟩,⟨(R (R Z2890 u118 118) u119 119),Z7036,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3828,Z7738,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3868,Z7767,Z160⟩,⟨(R u32 Z1219 32),Z5503,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z6536,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2971 u50 50),(R Z7095 u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z349,Z4775,(R Z7836 u118 118),Z349⟩,⟨(R u77 Z1502 77),Z5757,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2229,(R (R Z6696 u55 55) u119 119),Z2229,Z2229⟩,⟨(R Z3156 u121 121),(R (R Z7320 u75 75) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5001,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5950,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,Z6849,Z2401,Z2401⟩,⟨Z3432,(R Z7506 u85 85),Z3432,Z3432⟩⟩,⟨⟨Z999,Z5312,Z999,Z999⟩,⟨Z1864,Z6145,Z1864,Z1864⟩,⟨Z2645,(R Z6973 u85 85),Z2645,Z2645⟩,⟨Z3654,(R Z7645 u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3980,Z7786,(R Z190 u66 66)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5564,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,Z6576,Z2083,Z2083⟩,⟨Z3012,(R Z7116 u85 85),Z3012,Z3012⟩⟩,⟨⟨Z398,Z4848,Z398,Z398⟩,⟨(R u96 Z1547 96),Z5788,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z6728,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3223,(R Z7354 u75 75),Z3223,Z3223⟩⟩,⟨⟨(R Z775 u75 75),Z5063,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1761 u66 66),Z5996,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2436 112),Z6867,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,(R Z7541 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z1027,Z5362,Z1027,Z1027⟩,⟨Z1919,(R (R Z6276 u75 75) u118 118),Z1919,Z1919⟩,⟨Z2680,Z7003,Z2680,Z2680⟩,⟨Z3715,(R (R Z7662 u85 85) u118 118),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z275,Z4220,Z7802,Z275⟩,⟨Z1360,Z5622,Z1360,Z1360⟩,⟨Z2150,Z6620,Z2150,Z2150⟩,⟨Z3056,Z7144,Z3056,Z3056⟩⟩,⟨⟨(R u9 Z515 9),Z4916,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1600 96),Z5833,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,(R Z6770 u75 75),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7371 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5138,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1809,Z6032,Z1809,Z1809⟩,⟨(R u112 Z2479 112),Z6887,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3525,(R Z7569 u85 85),Z3525,Z3525⟩⟩,⟨⟨Z1105,Z5389,Z1105,Z1105⟩,⟨Z1954,Z6378,Z1954,Z1954⟩,⟨Z2754,Z7020,Z2754,Z2754⟩,⟨Z3773,(R (R (R (R Z7678 u55 55) u85 85) u118 118) u119 119),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z309,Z4746,(R (R Z7819 u55 55) u119 119),Z309⟩,⟨(R u96 Z1440 96),Z5696,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2179,Z6652,Z2179,Z2179⟩,⟨Z3111,Z7162,Z3111,Z3111⟩⟩,⟨⟨(R u77 Z646 77),Z4938,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1644 96),Z5863,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),(R (R Z6814 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3353,(R (R (R Z7394 u55 55) u75 75) u119 119),Z3353,Z3353⟩⟩,⟨⟨Z967,Z5215,Z967,Z967⟩,⟨Z1843,(R (R Z6086 u55 55) u119 119),Z1843,Z1843⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z6927 u75 75) u118 118),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3617,(R (R Z7614 u55 55) u119 119),Z3617,Z3617⟩⟩,⟨⟨Z1160,Z5429,Z1160,Z1160⟩,⟨(R Z2001 u55 55),(R Z6456 u85 85),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2901 49),(R Z7060 u75 75),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3832,(R (R Z7744 u55 55) u119 119),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3849,Z7752,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5473,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2016,(R Z6466 u85 85),Z2016,Z2016⟩,⟨Z2947,(R Z7065 u75 75),Z2947,Z2947⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4754,(R Z7824 u118 118),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5706,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,Z6672,Z2203,Z2203⟩,⟨Z3121,(R (R Z7168 u55 55) u119 119),Z3121,Z3121⟩⟩,⟨⟨(R u77 Z654 77),Z4957,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1649 96),Z5868,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),(R Z6823 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3380,Z7491,Z3380,Z3380⟩⟩,⟨⟨Z980,Z5229,Z980,Z980⟩,⟨Z1848,Z6113,Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6949,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,(R (R (R Z7623 u55 55) u118 118) u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z173,Z3874,(R (R Z7772 u55 55) u119 119),Z173⟩,⟨(R u96 Z1236 96),Z5524,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z6548,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2994 u121 121),Z7104,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z354,Z4785,(R (R (R Z7844 u55 55) u118 118) u119 119),Z354⟩,⟨Z1519,Z5765,Z1519,Z1519⟩,⟨(R Z2239 u75 75),Z6707,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3167,(R (R Z7333 u75 75) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z5023,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5960,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6855,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,Z7522,Z3451,Z3451⟩⟩,⟨⟨Z1014,Z5325,Z1014,Z1014⟩,⟨Z1871,(R (R Z6154 u55 55) u119 119),Z1871,Z1871⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z6978 u55 55) u85 85) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3663,(R Z7651 u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4068,(R (R Z7791 u55 55) u119 119),(R u65 Z227 65)⟩,⟨(R Z1333 u10 10),Z5576,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u9 Z2096 9),(R (R Z6588 u55 55) u119 119),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3034,Z7131,Z3034,Z3034⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4899,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1558 96),Z5807,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),Z6739,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3249,(R Z7360 u75 75),Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5070,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6004,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z6873,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3503,Z7549,Z3503,Z3503⟩⟩,⟨⟨Z1041,Z5371,Z1041,Z1041⟩,⟨Z1927,(R Z6284 u75 75),Z1927,Z1927⟩,⟨(R u49 Z2698 49),Z7009,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3758,(R Z7667 u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z287,Z4720,(R (R (R Z7808 u55 55) u118 118) u119 119),Z287⟩,⟨(R u89 Z1388 89),Z5652,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2164,Z6631,Z2164,Z2164⟩,⟨Z3077,Z7149,Z3077,Z3077⟩⟩,⟨⟨(R u9 Z524 9),Z4925,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1605 96),Z5848,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,(R (R (R Z6775 u55 55) u75 75) u119 119),Z2333,Z2333⟩,⟨Z3322,(R Z7377 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5157,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1815,(R Z6056 u85 85),Z1815,Z1815⟩,⟨(R u112 Z2484 112),(R (R Z6897 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3566,(R Z7576 u85 85),Z3566,Z3566⟩⟩,⟨⟨Z1133,Z5405,Z1133,Z1133⟩,⟨Z1968,(R (R Z6387 u55 55) u119 119),Z1968,Z1968⟩,⟨Z2840,(R (R (R Z7027 u55 55) u118 118) u119 119),Z2840,Z2840⟩,⟨Z3810,(R (R (R Z7684 u55 55) u85 85) u119 119),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3855,Z7757,(R u65 Z126 65)⟩,⟨Z1201,Z5482,Z1201,Z1201⟩,⟨Z2025,(R (R (R Z6477 u55 55) u85 85) u119 119),Z2025,Z2025⟩,⟨Z2956,Z7086,Z2956,Z2956⟩⟩,⟨⟨Z335,Z4761,(R (R Z7828 u55 55) u119 119),Z335⟩,⟨(R u96 Z1458 96),Z5739,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,(R Z6680 u118 118),Z2209,Z2209⟩,⟨Z3139,Z7172,Z3139,Z3139⟩⟩,⟨⟨(R u77 Z664 77),Z4965,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1653 96),Z5872,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),(R Z6827 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,(R (R Z7497 u55 55) u119 119),Z3392,Z3392⟩⟩,⟨⟨(R Z986 u81 81),Z5259,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1854,Z6130,Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R (R Z6955 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,(R (R Z7628 u55 55) u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z177,Z3880,(R Z7777 u118 118),Z177⟩,⟨(R u96 Z1244 96),Z5545,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z6560,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2998,(R Z7109 u85 85),Z2998,Z2998⟩⟩,⟨⟨Z380,Z4803,(R Z7848 u118 118),Z380⟩,⟨(R u32 Z1530 32),Z5777,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R Z6715 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3181,(R (R Z7337 u75 75) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u77 Z706 77),Z5055,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5976,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R (R Z6859 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R (R Z7527 u55 55) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z1018,Z5334,Z1018,Z1018⟩,⟨(R (R Z1896 u5 5) u33 33),Z6168,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2664,Z6993,Z2664,Z2664⟩,⟨Z3677,(R (R Z7655 u85 85) u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z247,Z4160,Z7795,Z247⟩,⟨(R u89 Z1338 89),Z5583,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2110,Z6600,Z2110,Z2110⟩,⟨(R Z3046 u121 121),Z7135,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4905,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1574 32),Z5813,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2300,(R Z6743 u118 118),Z2300,Z2300⟩,⟨(R Z3262 u119 119),(R Z7364 u75 75),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5094,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6014 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z6878 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3512,(R (R (R Z7557 u55 55) u118 118) u119 119),Z3512,Z3512⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5376,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1932,Z6352,Z1932,Z1932⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),Z7013,(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩,⟨Z3762,(R Z7671 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4734,(R (R Z7812 u55 55) u119 119),(R Z294 u66 66)⟩,⟨(R u89 Z1401 89),Z5679,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2168,(R (R Z6638 u55 55) u119 119),Z2168,Z2168⟩,⟨Z3101,(R (R Z7154 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨Z565,Z4929,Z565,Z565⟩,⟨(R u32 Z1630 32),Z5853,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2338,Z6799,Z2338,Z2338⟩,⟨Z3333,(R Z7382 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5189,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1820,Z6068,Z1820,Z1820⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z6918 u75 75),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3591,(R (R Z7593 u55 55) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5413,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z6426,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2864 u55 55),(R (R Z7032 u55 55) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3823,Z7734,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3862,(R (R Z7763 u55 55) u119 119),Z141⟩,⟨(R u32 Z1210 32),Z5500,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2029 u119 119),(R Z6488 u85 85),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2967 u50 50),(R (R Z7091 u55 55) u119 119),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z344,Z4768,Z7832,Z344⟩,⟨(R (R Z1489 u13 13) u25 25),Z5748,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2223,(R (R Z6690 u55 55) u119 119),Z2223,Z2223⟩,⟨(R Z3152 u121 121),(R (R (R Z7316 u55 55) u75 75) u119 119),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4974,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1657 96),Z5930,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),Z6846,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,(R Z7503 u85 85),Z3397,Z3397⟩⟩,⟨⟨Z991,Z5284,Z991,Z991⟩,⟨Z1859,Z6140,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z6966 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3647,Z7632,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z187,Z3884,Z7781,Z187⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5560,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),Z6573,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R (R Z7113 u85 85) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z391,Z4816,Z7852,Z391⟩,⟨(R u32 Z1534 32),Z5785,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6725,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3208 u118 118),(R (R Z7341 u75 75) u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z742,Z5059,Z742,Z742⟩,⟨Z1755,Z5992,Z1755,Z1755⟩,⟨(R u112 Z2433 112),(R Z6864 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3488,(R (R Z7535 u55 55) u119 119),Z3488,Z3488⟩⟩,⟨⟨Z1023,Z5353,Z1023,Z1023⟩,⟨Z1901,(R Z6260 u75 75),Z1901,Z1901⟩,⟨Z2677,Z7000,Z2677,Z2677⟩,⟨Z3708,(R Z7659 u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z267,Z4188,(R (R Z7799 u55 55) u119 119),Z267⟩,⟨(R u89 Z1342 89),Z5597,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6612 u118 118),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3051 u121 121),(R Z7140 u118 118),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4912,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1579 32),Z5825,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2317 u13 13),Z6747,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7368 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5107,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z6028,Z1799,Z1799⟩,⟨(R u112 Z2476 112),Z6882,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3519,(R (R Z7563 u55 55) u119 119),Z3519,Z3519⟩⟩,⟨⟨Z1101,Z5386,Z1101,Z1101⟩,⟨Z1943,Z6370,Z1943,Z1943⟩,⟨Z2748,(R Z7017 u118 118),Z2748,Z2748⟩,⟨Z3767,(R Z7675 u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4740,Z7816,(R Z299 u66 66)⟩,⟨(R u32 Z1426 32),Z5692,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2172 74),Z6644,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3106,(R (R Z7159 u55 55) u119 119),Z3106,Z3106⟩⟩,⟨⟨(R u74 Z605 74),Z4934,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1639 32),Z5860,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2342,Z6808,Z2342,Z2342⟩,⟨Z3341,(R (R Z7390 u75 75) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5205,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1832,Z6080,Z1832,Z1832⟩,⟨(R u113 Z2511 113),(R Z6923 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R (R Z7608 u55 55) u119 119),Z3613,Z3613⟩⟩,⟨⟨Z1148,Z5417,Z1148,Z1148⟩,⟨Z1978,(R (R Z6436 u55 55) u119 119),Z1978,Z1978⟩,⟨(R Z2891 u119 119),(R Z7054 u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3829,Z7740,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3869,Z7768,Z161⟩,⟨(R u32 Z1221 32),Z5505,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z6538,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2987,Z7097,Z2987,Z2987⟩⟩,⟨⟨Z350,Z4777,(R (R Z7839 u55 55) u119 119),Z350⟩,⟨(R u89 (R u77 Z1504 77) 89),Z5758,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨Z2232,(R (R Z6698 u55 55) u119 119),Z2232,Z2232⟩,⟨(R Z3157 u121 121),(R Z7322 u75 75),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z5002,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5953,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2402 48),Z6850,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,(R (R Z7507 u85 85) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z1001,Z5313,Z1001,Z1001⟩,⟨Z1865,Z6148,Z1865,Z1865⟩,⟨Z2646,(R Z6974 u85 85),Z2646,Z2646⟩,⟨Z3656,(R (R Z7647 u85 85) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R (R (R Z7787 u55 55) u118 118) u119 119),(R Z191 u66 66)⟩,⟨Z1307,Z5565,Z1307,Z1307⟩,⟨Z2084,Z6580,Z2084,Z2084⟩,⟨Z3018,(R Z7117 u85 85),Z3018,Z3018⟩⟩,⟨⟨Z401,Z4859,Z401,Z401⟩,⟨(R u96 Z1548 96),Z5798,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),(R Z6732 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3232 u55 55),(R Z7356 u75 75),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z777,Z5064,Z777,Z777⟩,⟨(R Z1762 u66 66),Z6000,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2437 112),Z6868,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R (R Z7542 u55 55) u119 119),Z3495,Z3495⟩⟩,⟨⟨Z1031,Z5363,Z1031,Z1031⟩,⟨Z1920,(R (R (R Z6277 u55 55) u75 75) u119 119),Z1920,Z1920⟩,⟨Z2681,(R Z7004 u118 118),Z2681,Z2681⟩,⟨Z3716,(R (R (R Z7663 u55 55) u85 85) u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z276,Z4228,(R Z7803 u118 118),Z276⟩,⟨Z1369,Z5624,Z1369,Z1369⟩,⟨Z2153,Z6624,Z2153,Z2153⟩,⟨Z3060,Z7145,Z3060,Z3060⟩⟩,⟨⟨(R u9 Z516 9),Z4921,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1601 96),Z5834,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2328 77),(R Z6771 u75 75),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7372 u75 75) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z920,Z5140,Z920,Z920⟩,⟨Z1811,Z6045,Z1811,Z1811⟩,⟨(R u112 Z2480 112),(R Z6889 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3528,(R Z7571 u85 85),Z3528,Z3528⟩⟩,⟨⟨Z1113,Z5393,Z1113,Z1113⟩,⟨Z1955,Z6380,Z1955,Z1955⟩,⟨(R Z2755 u50 50),Z7021,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3774,(R (R Z7679 u85 85) u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z310,Z4747,Z7820,Z310⟩,⟨(R u96 Z1444 96),Z5697,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2180 74),(R Z6656 u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3112,(R (R (R Z7163 u55 55) u118 118) u119 119),Z3112,Z3112⟩⟩,⟨⟨(R u77 Z647 77),Z4941,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1645 96),Z5864,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),(R Z6819 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3357,(R Z7395 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z968,Z5218,Z968,Z968⟩,⟨Z1844,(R (R Z6088 u55 55) u119 119),Z1844,Z1844⟩,⟨(R u113 Z2550 113),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3618,Z7615,Z3618,Z3618⟩⟩,⟨⟨(R Z1173 u55 55),Z5453,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2004,(R Z6460 u85 85),Z2004,Z2004⟩,⟨(R u49 Z2904 49),(R Z7061 u75 75),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3842,Z7748,Z3842,Z3842⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31922 ok31922)
