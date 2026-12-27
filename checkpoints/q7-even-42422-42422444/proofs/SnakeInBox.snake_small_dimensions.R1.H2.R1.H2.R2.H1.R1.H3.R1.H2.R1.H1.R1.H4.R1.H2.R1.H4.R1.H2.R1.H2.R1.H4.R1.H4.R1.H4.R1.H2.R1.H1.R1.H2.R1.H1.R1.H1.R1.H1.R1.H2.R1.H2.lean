import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s11806 : Store4 := (node (node (node (node (node (lf 57349) (lf 8707854109071898132676) (lf 111059801817096) (lf 57349)) (node (lf 963870386419859607) (lf 6241869907) (lf 129752439291926) (lf 963870386419859607)) (node (lf 11879686289) (lf 16443662515) (lf 134151425392676) (lf 11879686289)) (node (lf 9298010295745849426076) (lf 3326259) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 11074117765) (lf 14027432081) (lf 7453223273088327909388) (lf 11074117765)) (node (lf 122056462221454) (lf 14832853197) (lf 137450899849266) (lf 122056462221454)) (node (lf 1089973376620322962) (lf 139654218825910) (lf 111063828348996) (lf 1089973376620322962)) (node (lf 1613893) (lf 3227987) (lf 1613893) (lf 1613893))) (node (node (lf 13624270987) (lf 64327135158341) (lf 97866064740366) (lf 13624270987)) (node (lf 12416524453) (lf 1810649) (lf 137454792163436) (lf 12416524453)) (node (lf 1515703) (lf 2089087) (lf 1515703) (lf 1515703)) (node (lf 1646665) (lf 6862999530218191224862) (lf 1646665) (lf 1646665))) (node (node (lf 97316511015053) (lf 14967038163) (lf 9224173755661961019406) (lf 97316511015053)) (node (lf 130304812884133) (lf 15906726091) (lf 115458787917846) (lf 130304812884133)) (node (lf 1531963) (lf 3277083) (lf 1531963) (lf 1531963)) (node (lf 1053955576194228362) (lf 6051207670890045292552) (lf 1053955576194228362) (lf 1053955576194228362)))) (node (node (node (lf 1204363) (lf 5302214671) (lf 9002956938666584981512) (lf 1204363)) (node (lf 3959676957) (lf 8255135819) (lf 111061680865316) (lf 3959676957)) (node (lf 1466419) (lf 16846315731) (lf 107764085456946) (lf 1466419)) (node (lf 12819292335) (lf 3227973) (lf 12819292335) (lf 12819292335))) (node (node (lf 1543577607) (lf 1522266157846528083) (lf 8707664920497642422284) (lf 1543577607)) (node (lf 1315075283132653572) (lf 14832803997) (lf 129755526299716) (lf 1315075283132653572)) (node (lf 134702591025331) (lf 1702429936633724986) (lf 9224317900536851087428) (lf 134702591025331)) (node (lf 1459212463857246212) (lf 3318163) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 9961593097067841052678) (lf 134705007206611) (lf 134149948997646) (lf 9961593097067841052678)) (node (lf 828759099802157192) (lf 1925349) (lf 7231925400095752077334) (lf 828759099802157192)) (node (lf 1564855) (lf 3227907) (lf 1564855) (lf 1564855)) (node (lf 14564270217) (lf 8043735281518988918842) (lf 14564270217) (lf 14564270217))) (node (node (lf 936845489248256136) (lf 1761431) (lf 111060204470286) (lf 936845489248256136)) (node (lf 1062952877965025420) (lf 9298240007368016167116) (lf 9224434968838395494422) (lf 1062952877965025420)) (node (lf 1007675) (lf 3227941) (lf 1007675) (lf 1007675)) (node (lf 59928551710789) (lf 7231862342004387381256) (lf 59928551710789) (lf 59928551710789)))) (node (node (node (lf 2483101701) (lf 13893197967) (lf 9224011624975863758860) (lf 2483101701)) (node (lf 155035032076316) (lf 122610245066955) (lf 134151425392676) (lf 155035032076316)) (node (lf 100617462112403) (lf 1675407238955171892) (lf 111062620389426) (lf 100617462112403)) (node (lf 17114325167) (lf 3162443) (lf 17114325167) (lf 17114325167))) (node (node (lf 110512261177481) (lf 120410953375891) (lf 107761535320076) (lf 110512261177481)) (node (lf 1026915284316102788) (lf 14967038159) (lf 129755928952906) (lf 1026915284316102788)) (node (lf 846777897163571364) (lf 140204578791611) (lf 129755928952906) (lf 846777897163571364)) (node (lf 954875284611965060) (lf 3449251) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 113811198697611) (lf 1098997070630109380) (lf 7453223274187839537166) (lf 113811198697611)) (node (lf 1417261) (lf 16443613413) (lf 9002812831175090257942) (lf 1417261)) (node (lf 12416639145) (lf 3318163) (lf 12416639145) (lf 12416639145)) (node (lf 181424653697099) (lf 7231754255613330292744) (lf 181424653697099) (lf 181424653697099))) (node (node (lf 14161436819) (lf 14564384921) (lf 134149948997646) (lf 14161436819)) (node (lf 11879702671) (lf 1040497) (lf 9224173767756588924964) (lf 11879702671)) (node (lf 137451571470514) (lf 3244331) (lf 137451571470514) (lf 137451571470514)) (node (lf 114912724082885) (lf 7453286321284087955464) (lf 114912724082885) (lf 114912724082885)))) (node (node (node (lf 4630814725) (lf 14027448521) (lf 111060070252556) (lf 4630814725)) (node (lf 1286173) (lf 1126021967399051466) (lf 115460666966066) (lf 1286173)) (node (lf 837769598330101906) (lf 9298262528114529304756) (lf 8707809056576439468082) (lf 837769598330101906)) (node (lf 1548473) (lf 3293515) (lf 1548473) (lf 1548473))) (node (node (lf 900812294115631236) (lf 1089990970819895442) (lf 134149814779916) (lf 900812294115631236)) (node (lf 1425576) (lf 14966972575) (lf 134154512400466) (lf 1425576)) (node (lf 1098981675520925860) (lf 9298289549712696230074) (lf 134154512400466) (lf 1098981675520925860)) (node (lf 14430101705) (lf 3277179) (lf 14430101705) (lf 14430101705))) (node (node (lf 927837190414786698) (lf 14564384979) (lf 7748434229762512535566) (lf 927837190414786698)) (node (lf 97318390243469) (lf 16443547813) (lf 107762206408726) (lf 97318390243469)) (node (lf 16711622837) (lf 3244303) (lf 16711622837) (lf 16711622837)) (node (lf 113813212455051) (lf 107761266884616) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 10256777044239291965446) (lf 16711885001) (lf 107762206408726) (lf 10256777044239291965446)) (node (lf 11879702697) (lf 132506990543024) (lf 111061680865316) (lf 11879702697)) (node (lf 12685107373) (lf 3162419) (lf 12685107373) (lf 12685107373)) (node (lf 112713566560397) (lf 7453367386077380771848) (lf 112713566560397) (lf 112713566560397))))) (node (node (node (node (lf 17314136068) (lf 8117504253868195217548) (lf 8707773004689676255240) (lf 17314136068)) (node (lf 963870386419851410) (lf 67626072694859) (lf 134150485868566) (lf 963870386419851410)) (node (lf 16174686381) (lf 2056435) (lf 9224434976534976888868) (lf 16174686381)) (node (lf 12819325111) (lf 3424565) (lf 12819325111) (lf 12819325111))) (node (node (lf 13221601413) (lf 16174948553) (lf 7231925394598193938444) (lf 13221601413)) (node (lf 122058542669974) (lf 16980353243) (lf 111063828348996) (lf 122058542669974)) (node (lf 1482805) (lf 16712114393) (lf 8707773037675025088580) (lf 1482805)) (node (lf 1459212463857270853) (lf 3277139) (lf 1459212463857270853) (lf 1459212463857270853))) (node (node (lf 6346382602072256233604) (lf 119311307530437) (lf 107761669537806) (lf 6346382602072256233604)) (node (lf 11342749833) (lf 1810641) (lf 6567779563046216957974) (lf 11342749833)) (node (lf 12282388631) (lf 140204511576254) (lf 12282388631) (lf 12282388631)) (node (lf 14027399365) (lf 8043591150937750011934) (lf 14027399365) (lf 14027399365))) (node (node (lf 97316510998665) (lf 1761491) (lf 107761669537806) (lf 97316510998665)) (node (lf 130303739076749) (lf 16846250187) (lf 8707809041183276679190) (lf 130303739076749)) (node (lf 483379) (lf 3293467) (lf 483379) (lf 483379)) (node (lf 1053962173263995018) (lf 6567716504954852261896) (lf 1053962173263995018) (lf 1053962173263995018)))) (node (node (node (lf 9799024772) (lf 14027448523) (lf 137448081276936) (lf 9799024772)) (node (lf 6107160605) (lf 121510733439179) (lf 115459727441956) (lf 6107160605)) (node (lf 168228903354419) (lf 16846315699) (lf 8707746006181656166450) (lf 168228903354419)) (node (lf 12819292319) (lf 3260741) (lf 12819292319) (lf 12819292319))) (node (node (lf 1543626759) (lf 185823237144659) (lf 9224173754562449391628) (lf 1543626759)) (node (lf 1315079681179164676) (lf 14967070935) (lf 137452107808836) (lf 1315079681179164676)) (node (lf 103915996995749) (lf 140204713140443) (lf 137452107808836) (lf 103915996995749)) (node (lf 117111747322053) (lf 3285391) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 9961593105864873598982) (lf 134704470319301) (lf 6567716508253387145230) (lf 9961593105864873598982)) (node (lf 19998818348) (lf 1990885) (lf 7748434234160559046678) (lf 19998818348)) (node (lf 1499287) (lf 3252619) (lf 1499287) (lf 1499287)) (node (lf 972891882211803272) (lf 76974940848136) (lf 972891882211803272) (lf 972891882211803272))) (node (node (lf 936845489248239752) (lf 14564384981) (lf 8707773007988211138574) (lf 936845489248239752)) (node (lf 1062952877763625100) (lf 9298240007368015970476) (lf 7231925407792333471780) (lf 1062952877763625100)) (node (lf 138001394393267) (lf 3309861) (lf 138001394393267) (lf 138001394393267)) (node (lf 42336231399437) (lf 7453223270889304653832) (lf 42336231399437) (lf 42336231399437)))) (node (node (node (lf 4630585349) (lf 14966972559) (lf 90169349013516) (lf 4630585349)) (node (lf 155037179559964) (lf 138003676356819) (lf 137449960325156) (lf 155037179559964)) (node (lf 102816485367955) (lf 139104933028053) (lf 8707773027779420438578) (lf 102816485367955)) (node (lf 1564861) (lf 3195211) (lf 1564861) (lf 1564861))) (node (node (lf 110512261243017) (lf 1089990970954121427) (lf 111060070252556) (lf 110512261243017)) (node (lf 1026919682362613892) (lf 17114587351) (lf 134153975529546) (lf 1026919682362613892)) (node (lf 1098981675520925874) (lf 9372081034555501134010) (lf 134153975529546) (lf 1098981675520925874)) (node (lf 1026932878649892996) (lf 3187075) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 113811198828687) (lf 1098999269653364932) (lf 8707601871202370748430) (lf 113811198828687)) (node (lf 3020201997) (lf 15906676933) (lf 9224173760060007530518) (lf 3020201997)) (node (lf 12416639129) (lf 3326211) (lf 12416639129) (lf 12416639129)) (node (lf 181425459003467) (lf 76974940848136) (lf 181425459003467) (lf 181425459003467))) (node (node (lf 115460667523219) (lf 14564368585) (lf 9224434964440348983310) (lf 115460667523219)) (node (lf 12819226767) (lf 1040463) (lf 7453367401470543560740) (lf 12819226767)) (node (lf 137451705688242) (lf 3260715) (lf 137451705688242) (lf 137451705688242)) (node (lf 114912724082829) (lf 7748434226463977652232) (lf 114912724082829) (lf 114912724082829)))) (node (node (node (lf 9463472261) (lf 16174948559) (lf 1146892) (lf 9463472261)) (node (lf 1279072875734867980) (lf 1126020867820241098) (lf 1458226) (lf 1279072875734867980)) (node (lf 1089973376620331187) (lf 139654621708502) (lf 129754318340146) (lf 1089973376620331187)) (node (lf 1548465) (lf 3342667) (lf 1548465) (lf 1548465))) (node (node (lf 900812294652502148) (lf 1089990970954113170) (lf 137448349712396) (lf 900812294652502148)) (node (lf 1491112) (lf 1827037) (lf 1933420) (lf 1491112)) (node (lf 1499191) (lf 2072701) (lf 134156257230956) (lf 1499191)) (node (lf 1687752) (lf 6641539521041959993372) (lf 1687752) (lf 1687752))) (node (node (lf 927837191354310794) (lf 14564384979) (lf 97866064740366) (lf 927837191354310794)) (node (lf 130304007577765) (lf 15369543845) (lf 9224254824853300346902) (lf 130304007577765)) (node (lf 12416524441) (lf 3293455) (lf 12416524441) (lf 12416524441)) (node (lf 129207314800843) (lf 111059801817096) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 118209782161559) (lf 14564270233) (lf 111060741341206) (lf 118209782161559)) (node (lf 11879702673) (lf 2007283) (lf 9002920925262728740900) (lf 11879702673)) (node (lf 12685107357) (lf 3227955) (lf 12685107357) (lf 12685107357)) (node (lf 121509793849485) (lf 7748515291257270468616) (lf 121509793849485) (lf 121509793849485))))) (node (node (node (node (lf 1138821) (lf 8707854109071898132620) (lf 9002920909869565952008) (lf 1138821)) (node (lf 118759605084310) (lf 6107586635) (lf 97867541135396) (lf 118759605084310)) (node (lf 11879653521) (lf 1990867) (lf 7453367409167124955186) (lf 11879653521)) (node (lf 12819325103) (lf 3350935) (lf 12819325103) (lf 12819325103))) (node (node (lf 13221798021) (lf 14027399313) (lf 7748434228663000907788) (lf 13221798021)) (node (lf 122058542669966) (lf 14832804045) (lf 115461874925636) (lf 122058542669966)) (node (lf 64324987412517) (lf 16712114361) (lf 9224281871739832057924) (lf 64324987412517)) (node (lf 1459208065542299652) (lf 3293523) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 7526974222789667537028) (lf 134704738771155) (lf 1163278) (lf 7526974222789667537028)) (node (lf 11879653513) (lf 1777873) (lf 7453223278585886048278) (lf 11879653513)) (node (lf 1499315) (lf 3162371) (lf 1499315) (lf 1499315)) (node (lf 14564270277) (lf 8043618184630142189620) (lf 14564270277) (lf 14564270277))) (node (node (lf 936828446616682632) (lf 14430134423) (lf 8707745986390446866446) (lf 936828446616682632)) (node (lf 130304812884109) (lf 137454793089226) (lf 9224317875248083648534) (lf 130304812884109)) (node (lf 8254873651) (lf 3440925) (lf 8254873651) (lf 8254873651)) (node (lf 1053962173398212746) (lf 82472499068936) (lf 1053962173398212746) (lf 1053962173398212746)))) (node (node (node (lf 1089541) (lf 14027448463) (lf 6051171644292049518604) (lf 1089541)) (node (lf 6107389981) (lf 138003542139091) (lf 1343524) (lf 6107389981)) (node (lf 168229171789875) (lf 16309182643) (lf 9224254840246463135794) (lf 168229171789875)) (node (lf 17114325175) (lf 3293509) (lf 17114325175) (lf 17114325175))) (node (node (lf 1122313) (lf 185823505580115) (lf 7453367388276404027404) (lf 1122313)) (node (lf 1315079681447600132) (lf 14967070927) (lf 115462277578826) (lf 1315079681447600132)) (node (lf 134702859460787) (lf 139105067163867) (lf 9224434994127162933316) (lf 134702859460787)) (node (lf 125908377215173) (lf 3309941) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 96216999387275) (lf 134705007206597) (lf 82472901722126) (lf 96216999387275)) (node (lf 19998916652) (lf 1990891) (lf 97866601611286) (lf 19998916652)) (node (lf 3825655861) (lf 3260675) (lf 3825655861) (lf 3825655861)) (node (lf 1663051) (lf 6051162634893771505672) (lf 1663051) (lf 1663051))) (node (node (lf 12013723795) (lf 14564384969) (lf 8707809036785230168078) (lf 12013723795)) (node (lf 1433647) (lf 9298226494919463764140) (lf 7453286336677250744356) (lf 1433647)) (node (lf 104466222637234) (lf 3162411) (lf 104466222637234) (lf 104466222637234)) (node (lf 59928551710733) (lf 8707601867903835865096) (lf 59928551710733) (lf 59928551710733)))) (node (node (node (lf 2483134469) (lf 999913480378728590) (lf 97865930522636) (lf 2483134469)) (node (lf 155037179789340) (lf 138003676356811) (lf 107764085456946) (lf 155037179789340)) (node (lf 102816619585683) (lf 136905641074869) (lf 9224281861844227407922) (lf 102816619585683)) (node (lf 1564857) (lf 3244363) (lf 1564857) (lf 1564857))) (node (node (lf 756688309946753156) (lf 981902380739747986) (lf 115458116829196) (lf 756688309946753156)) (node (lf 1026919682631049348) (lf 14967038111) (lf 137452510462026) (lf 1026919682631049348)) (node (lf 1098979476296319140) (lf 9372081034555501002938) (lf 137452510462026) (lf 1098979476296319140)) (node (lf 1026937276696404100) (lf 3219847) (lf 1026937276696404100) (lf 1026937276696404100))) (node (node (lf 783713206245908618) (lf 1098999269854716100) (lf 9224110705267177717774) (lf 783713206245908618)) (node (lf 7315234853) (lf 15906676901) (lf 7453367393773962166294) (lf 7315234853)) (node (lf 16711622839) (lf 3350935) (lf 16711622839) (lf 16711622839)) (node (lf 181425459019851) (lf 6567680476157833232392) (lf 181425459019851) (lf 181425459019851))) (node (node (lf 1237015) (lf 16711885013) (lf 90170020102166) (lf 1237015)) (node (lf 104465417232526) (lf 1040431) (lf 107763145932836) (lf 104465417232526)) (node (lf 4094074909) (lf 3309867) (lf 4094074909) (lf 4094074909)) (node (lf 121509793849541) (lf 97865662087176) (lf 121509793849541) (lf 121509793849541)))) (node (node (node (lf 11074084997) (lf 14027448465) (lf 9224047653772882788364) (lf 11074084997)) (node (lf 14765490333) (lf 1126021967331868874) (lf 129754318340146) (lf 14765490333)) (node (lf 1089971177462849682) (lf 139654621708470) (lf 134152364916786) (lf 1089971177462849682)) (node (lf 1515697) (lf 3162451) (lf 1515697) (lf 1515697))) (node (node (lf 9597722763) (lf 1744981) (lf 82472901722126) (lf 9597722763)) (node (lf 1491118) (lf 1827033) (lf 1998964) (lf 1491118)) (node (lf 31339772796951) (lf 139105067049149) (lf 137454792163436) (lf 31339772796951)) (node (lf 1753288) (lf 6862999529118679597084) (lf 1753288) (lf 1753288))) (node (node (lf 1187857) (lf 1777879) (lf 8707664921597154050062) (lf 1187857)) (node (lf 130304007577741) (lf 1099008066820014244) (lf 7748542320551616135190) (lf 130304007577741)) (node (lf 16711622825) (lf 3211543) (lf 16711622825) (lf 16711622825)) (node (lf 1053962173398221003) (lf 1114120) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 963857191877664914) (lf 16711884953) (lf 115458787917846) (lf 963857191877664914)) (node (lf 16174686383) (lf 16846332147) (lf 115459727441956) (lf 16174686383)) (node (lf 12685058221) (lf 3277107) (lf 12685058221) (lf 12685058221)) (node (lf 130305886871693) (lf 9224254817156718952456) (lf 130305886871693) (lf 130305886871693))))) (node (node (node (node (lf 1204357) (lf 1695823) (lf 115457848393736) (lf 1204357)) (node (lf 118759605084296) (lf 8255135827) (lf 107763145932836) (lf 118759605084296)) (node (lf 16174686377) (lf 1990835) (lf 7748515314347014651954) (lf 16174686377)) (node (lf 17114325179) (lf 3178821) (lf 17114325179) (lf 17114325179))) (node (node (lf 1006706695) (lf 1728595) (lf 97865930522636) (lf 1006706695)) (node (lf 1315079681447624741) (lf 16980353237) (lf 1605700) (lf 1315079681447624741)) (node (lf 11363716799950966136868) (lf 136905573990584) (lf 115461874925636) (lf 11363716799950966136868)) (node (lf 1459212463588810756) (lf 3342675) (lf 1459212463588810756) (lf 1459212463588810756))) (node (node (lf 7527046286980775231620) (lf 121510330785989) (lf 129751902421006) (lf 7527046286980775231620)) (node (lf 12416524425) (lf 122060556402896) (lf 90170020102166) (lf 12416524425)) (node (lf 12282388631) (lf 3195139) (lf 12282388631) (lf 12282388631)) (node (lf 13490495625) (lf 8855364999165921312826) (lf 13490495625) (lf 13490495625))) (node (node (lf 936845489248256140) (lf 1827031) (lf 9224254820455253835790) (lf 936845489248256140)) (node (lf 1062946280693858444) (lf 1941613) (lf 129752439291926) (lf 1062946280693858444)) (node (lf 8254873651) (lf 3178789) (lf 8254873651) (lf 8254873651)) (node (lf 1679437) (lf 6567779555349635563528) (lf 1679437) (lf 1679437)))) (node (node (node (lf 872488965) (lf 14966972619) (lf 8707502790911056789516) (lf 872488965)) (node (lf 6107389983) (lf 138003542139083) (lf 129753378816036) (lf 6107389983)) (node (lf 168229171806259) (lf 2007157) (lf 7748542335944778924082) (lf 168229171806259)) (node (lf 12819226783) (lf 3342661) (lf 12819226783) (lf 12819226783))) (node (node (lf 110510650499205) (lf 185823505596499) (lf 7748515293456293724172) (lf 110510650499205)) (node (lf 810742502202318980) (lf 14967070879) (lf 1654858) (lf 810742502202318980)) (node (lf 134702322573477) (lf 140204578791643) (lf 115462277578826) (lf 134702322573477)) (node (lf 1026937276964864197) (lf 3252619) (lf 1026937276964864197) (lf 1026937276964864197))) (node (node (lf 113809185431691) (lf 1098999269854716114) (lf 7231862345302922264590) (lf 113809185431691)) (node (lf 19998916654) (lf 16242262244) (lf 8707664925995200561174) (lf 19998916654)) (node (lf 12416639157) (lf 3293443) (lf 12416639157) (lf 12416639157)) (node (lf 1486237360290627659) (lf 6567671468958578475016) (lf 1486237360290627659) (lf 1486237360290627659))) (node (node (lf 14161207443) (lf 16711885015) (lf 129751902421006) (lf 14161207443)) (node (lf 385039) (lf 9298240007367613317292) (lf 97867541135396) (lf 385039)) (node (lf 137451705696443) (lf 3195179) (lf 137451705696443) (lf 137451705696443)) (node (lf 59928551661581) (lf 7231925392399170682888) (lf 59928551661581) (lf 59928551661581)))) (node (node (node (lf 4630618117) (lf 14027448525) (lf 107761535320076) (lf 4630618117)) (node (lf 155037179789342) (lf 1126021967399051474) (lf 111062620389426) (lf 155037179789342)) (node (lf 133602945163411) (lf 9298276040563618513108) (lf 115460666966066) (lf 133602945163411)) (node (lf 1564849) (lf 3260747) (lf 1564849) (lf 1564849))) (node (node (lf 900803498022609028) (lf 1089988771796639890) (lf 129751768203276) (lf 900803498022609028)) (node (lf 12282355881) (lf 17114587343) (lf 1720402) (lf 12282355881)) (node (lf 1098981675319574692) (lf 9372081034554964132026) (lf 129756465823826) (lf 1098981675319574692)) (node (lf 1026937276964839556) (lf 3244411) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 927828394321764490) (lf 1761367) (lf 7231925395697705566222) (lf 927828394321764490)) (node (lf 7315234829) (lf 16443547845) (lf 7748515298953851863062) (lf 7315234829)) (node (lf 12416622761) (lf 3211535) (lf 12416622761) (lf 12416622761)) (node (lf 120410416455883) (lf 97865662087176) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 47830836371463) (lf 14564368537) (lf 97866601611286) (lf 47830836371463)) (node (lf 11879702701) (lf 16174940336) (lf 9224254832549881741348) (lf 11879702701)) (node (lf 12685107381) (lf 3326251) (lf 12685107381) (lf 12685107381)) (node (lf 130305886871749) (lf 8707664918298619166728) (lf 130305886871749) (lf 130305886871749)))) (node (node (node (lf 13221568645) (lf 14027432137) (lf 7231862344203410636812) (lf 13221568645)) (node (lf 2080563215) (lf 14832853205) (lf 134152364916786) (lf 2080563215)) (node (lf 1089973376486105234) (lf 136355683942582) (lf 7748542345840383574084) (lf 1089973376486105234)) (node (lf 104466222612656) (lf 3195219) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 13624254603) (lf 51132995625029) (lf 90169483231246) (lf 13624254603)) (node (lf 1384489) (lf 1827025) (lf 2048122) (lf 1384489)) (node (lf 12416639155) (lf 139104664527037) (lf 12416639155) (lf 12416639155)) (node (lf 1753294) (lf 8043591149838238384156) (lf 1753294) (lf 1753294))) (node (node (lf 79724190736521) (lf 14967038163) (lf 9002812826777043746830) (lf 79724190736521)) (node (lf 103915460010125) (lf 16846266603) (lf 111060741341206) (lf 103915460010125)) (node (lf 16711622809) (lf 3244315) (lf 16711622809) (lf 16711622809)) (node (lf 981897982156300426) (lf 129751499767816) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 963870386017198226) (lf 1794139) (lf 1228822) (lf 963870386017198226)) (node (lf 11879686313) (lf 16443662547) (lf 129753378816036) (lf 11879686313)) (node (lf 16980091061) (lf 3309875) (lf 16980091061) (lf 16980091061)) (node (lf 121509793800333) (lf 7748542312855034740744) (lf 121509793800333) (lf 121509793800333))))))
set_option maxRecDepth 524288 in
private def p11806 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19460fb81e28c9f06f410c81be82fb05f4098464d85f6185230dc61b019d192e00f81b08b7f008c2df464983f2077a323c1c50369191613181be8b77006c2a145a18b760ab40f141578422015a0a7c3310685038e0ab814f0175008601080e301690896143822e81d700d401d82250b4103a604f843e81cf039c0cd80ea815f06740cc814f016602bc16a80e884db00ec01a826d044a0b1a139c27304d606f2070c29b05320ab412f81be81bf0aec161821481b7038406d819e81b3036406f819e8ac708ac2b181a6807b00f40798055031602f22fac0410422078217bc2230bea0bda10dc1bb037e09b40e540fd81fa086c11181ba8c870b8c2c1464185b602ca31fc153017518f60e581bc8c7717140a7857a8b1f09e413a858e8b3f06ec0df82ab0b3d088e11182f68163007406180b08c730a9416340b1816205f4059463784d201fa2e2c01d0b8918d618e832104de0c9a319c2b70685167e136859e8c6308240ea438383ea0e0a1abc15101fd012e10481d506ae012a07fc0ff02f2067a10dc21b01fa0bda317c2b501410bbe00c82ee82ab0554193460982ba0c9a2ddc1f70c110d76180812d023509f613e808482e709a40df417184fa0c9a080c2a1054a08e2034c047008a0404034407980560e541ae804b0b7601e209bc171032605ca09ac137033204d2314c0d50c5118b61b1810c8af7030c05d4115822a15ea2d1c0ed0b45185e0ea82070c2e06fa315c169019d18a600885ae8c4f05942bb462584ca08ea311c28902d215a2310c2850459187e1b881d48c3b00640d24593850e164a30dc35b0095186601f81f903c1163600e858c8c2f095c11741a9803206a230ac2d1059d184e17581e70b990d461a880ce8b93027c025438b8b920e2a308c3b9065108a61d2838d0482069c2f482288c1f0b54167460d818602e2305c2e1007e07f40f0460985c20782032c00500ce0194082803a8c0f03d407c80ba8c0b063c05246038066056c043460181f601aa2ffc111015d17f609d80ba8bf70d4406645f9817605fe076813b0aed04fe11e82328183030409f80ba826705fc099405b8146016a2f6c17d01ee067a1cec35101950c461208310871317b41c4837103a2081c1ce81be8bef09dc04245f5843606ea2f9c12f023917c613f822c8bdf00842a145ed834607040de839d84ae0e722f5c22b0bd3070412b81bc8b47168c05e45e780e204822f2c1630aed178e0098029069117461a485d106e216c22f0c5590699177e1b4853f019917760e381bc8bb7023c02545c78b8e06a22d8c5b103a10a361468293058d176612585d7846e175600381b68ba70e1c0d2439d84560e841ce8371070e07442d881a28ba3171c0d2456d850a15b21adc35b06e9173e0df81bd040e07042e6c55103a1172e00f81c703690cde0e181ba866b0cdc16683348b6b00442da45c98ac208ba2b2c5650195152e2a581d08b8f0e1c00145c5818602ba2e1c37501951706013834e8b7f07fc0db458b83d2162a2dec1d50b77095c2dcc207037d16de14281bb037a081c12b856d83aa15b40ba45b580520d3a2d9c13b0b5f02f405d80ed017e16ba2afc28502ea058c1d0855f0a7e04ec2ba80ce8b63070410381ba8b5f0d2c06543b382160ecc05645ad828602f22d5c30b00da050c09045a982c616922d3c0cb0b2b02fc07680b88757058c08680cd0753048c06880b4870b0a140b181d5021e0d8c1cd4175850a08ba04dc17501350e0600f859486a70e141a94363870a0e021b0c3a906c50d161d5836080070d14001435386a6000a1a3c3470005163e012858e876305e41d845a5821e0df40664577821e033c1bec57706f9168e09d810e869b0d34001435b87520d6a1dcc3ab0771155614481d4876f0ca41db822e86b3027c015804b000615541ac45a18202019a2cfc21f05420b1a2cec22500cd01ee03d815304e1166e16981b28abb0b4c0db4091800615740484599807e077a138c271010908160d881b505a60812177c2ef034d165e00f81c7036516560e3803a8b27059c2af4591838e00da2c7c2db0369163606180b08b0f01040054317859a0c5a177c58701510bae17782c905d5162e00981a48b1300fc005458786d60e361d4838c874708bc00183a307560d322c2c2b7058d02760bd809c876b0bf416743b181ee03a21d7c2ad075e0a7c15081b6875f08641c1c1c5058d0d96181831a86bf0594087435d876a0d72093c3af06bd026e04d812706ca0ec41c1458386060b3a2c0c1830aff061405e457d85be0b3a2bdc18302d915e609d85748aef0eac1b9457581da02f22a7c1d10a9e03322b9c2d3059d15c618582ce86af0d5c1da83928adf074c2b6c37107410ede1d083af076d15ae18382ce8aaf155c0ea43498692000a2aec55506bd0dde01e855c86ab0d541bb435186ea0d3e0018351069d15a60ea854f019d0e561da835686e30ebc1ca434b86e202a41a583688acf008c0fc81b68acb0d9c1b64563870e0e721d2c3a9074915861d583a28abf08bc08783a507520dfa2aec02300150ece1bc836787660d9a2adc125021915661d5837c8aaf000c1ca8555875e0d222a9c019015115462a581a48a9f0dd41ccc3a9073115360f481d28a970e441c3c3b3070d152601e805f00b1151e055854580060d9c1d983448a8700f4005454186ea033a29fc3af06e1) (ReplayFast.packedGroup 6 0x68c33583c10bfa08fc00b8397068a15642b0817504ae06fc103828502c60e1404a814d0219068e19c847482670d5413d8241045a068c0b18132845b0d5413d8241045a0b2c16484b10c1e122400c8363824a18b40d4427b8cea08b613d835506c60b640b184bd048204cc0d1c2c900120e9c1c7822d034608aa1b1c28109190d5601c855a86730b64241806f09710126024865a84f709ec00c80130912058c1a4427b8072122c0b181f30d1209040d4813386aa0d8c2d1408182c6168a01ec14b04d200f41df4049829609a41df820f0c0a00f605d827b010100e601e848d05aa12ec01c839f0786058c2fc83dc80730e7c1e181e905b20124038807505960b241eb80c30c1a02ec076813b0a82005c20a80390882027c03c836f0726033c065862b0776058406884a10672171431d81328a830e7c02482630b9d00e6061803901750e7e1cf869689230d3c0778540873f0124257839f040e01c424d84138056027c0b180ef0c350f0e00980290785012602484b6873f0b240048650807b012401e837980e212da133c2670cdd072606a80ca807b00f424d41278012104c328403d873e049400c803c80bf0d3c085403d82c60de201cc00700be00f409380b7007200d40e4865c824f017c00481268827081c1acc0ef06b10e7e24d82810ce90b46163828d049208ca15ac54b0c390a0600c81f284cf07a422f4213869e0dd414041e38426083416340e984ce084c0df405d856a015a024c04900ba0b54246404983c6199c00c80490ac6081c07441e383c619d2093c0550cfe1522074c2850c3e1882049c285074e0e6c30b404980920b5402ec1e3097501260f185f100321a1433284450cca005c00c81e30342123c20980e905a2124400080070012186430581fd04fe081c116839f07420e5409380490126017404c80448be317c434bc5c7095d17c62f8866783c6090433a45f18d2206a20f1c66705b2078c2f8466b83d20e220f1c1e30b8d199616480090b3d171e16480090cc9078e33382d90cf2171a0d1c25704fe06f40f181c103ce068a2e3c02b044e01d403985c7002619ac1ee45f1895e15bc25e45c78592002434885f10b8d0a560f483c0851f035434a41e580be0112046c1e5052a0a3c046469580561a4e077839c8ccf199c0f4848d00320f02333c2c9001212bc24685530cc9192601881ba8ba70d1404b43c18bfa16dc1c881c10ba50d262fc840083cb07941e081e283530e9c1c783c4821f00241c683a503521924116409b813e00ac0b1834f069202441ba837f024e199c087810d012e035c04d428182c604f607780ce813704f4140809a8aa7035400c802b00060d241b3853f0aa51a4601583528d1f0c7c0c6c18d0c651a3612e81bc8ccb167c22245f584ba19922cfc5f50422167a26bc68d00e2135a256c49700e212b22a6c2850a991a36264806f0a0d1a2e267806f0d0111f623e80710d1515be0f4856e8d1711f40378476894b11e403784a48ab712dc037847e86fb03540b1866706fa156a29dc48d05aa12ea280c53b05aa0b44280468989660b64244414d829a026a343c165019d122e256806f08f511d623a806f091514ee27f82d90a751a1629882d509f119d633a84ba8a6714c416885328adf0a142b7862184821882210c019002e1082341c017082512e625c82d909151a0628c806d09c511f623e806d093119fe15c80a2890f0054243467d81a616ba334c2410cd119ee24d806d08fd19e612084bc8be3079c1d385f103c519de03a80728ceb0b4425e4673894a01c424a45f98c1a030c2fc46718032121226bc06d09ad168e2d180ce8cdf03541b583750aa7169c2a9462d82c618b2336c1630a1919ae0a2857a8cd3120c036849e8ccf058c066417f817605fc05c4151817202f40a880c88cc7052c05d42c5858a00e22f5c01107b116c600485b08bc3051418f45b180be152402b818f831e028a1bdc1450b5d0de62ad837906f60d9c29f80ab0b2a033a2d2c36b08bf0e341cc85b10c390f162f581a683c309940de408d807e0234163820b03c10f0e0f485d08783083c046415982b20c9a110c22104010ef60388134877709fc11885b903a907ee2f0810c83e7058c06a85af02761692047c4590482117a046c1f303f5022e16586628113022c04483bb011a0f0a044c08f0111022e1de83c501160f02332c1c90379198e12c8273046d0aee15d82bd04a9198606380ba8cbb054c04244498cba112232fc0e501ba067a32ac0710ca9197609284408bfb0a140e9410b86d60dfc05580bf0bfa042a32ac14502390d0614281d484a70a7c163425184a60b041284329821e0ca409d8341064107ee0fd82c68c9309fc324465183c2167e2cf81e48c93079c0f143af807e0eba1c1c1c307050a7610b829c8c4b005432a40af82a202ba2d0c1f70b41176616b85d88c130b8432841578082055a301c06f0c49179e01f864880430b54010417184f218220afc15f02e109f60af827c84f709ec301430d861a179a162c15b01090a7616182c5043206cc0d882d7049d0a6e14e82bb0535196e0a580bc877f09a40de408981120efa32cc02b0aad195e182826304751866170803f03fa078a1d7c1f9004618640f183af0365158e0dd81bf0382095c2b144918cae124230fc61f0741195e12084868cab034c054463d8c9e18f2329c277010d)) (q (ReplayFast.packedGroup 6 0x49400a80d30765057e17183b480ff09a40a5807f02be0c7a129c2cb04a608ea0cdc1bf0c9e16120c9c26f037903d60c9819b01e90d8e0e381ba86bf0ab410a42af841219620efc247047206e40ef4239836206bc00382cb0471077e1198235059617520dbc1dd03be0b2400281b68447041c111427584ea0c4c19340a5855e029218bc2c9062d0d2e2bf80fe85db159c15585e685d3004c00b83cc84ef09e410c82c6835b034c00a839c8317062c0524087897a049424d408380fa020c13b8086818f0314063819e827306b409c81bc83670ac40d9821705350ace09d835e819b0d2c066426d83c609b43248056854f0b8c08942a3824204742c08177033d094e0df82ad0c9e08dc04582528207083c16382a7020509460fb82d30aba06bc00281c50386094430482c70546040e17482ed0206088a0a9c1470565021e0a9808683c3071c0f04361803e161a1acc30904650d5606985df0c490d362bc835e8197034c065434985be15ca1a0c20906810d1600c80aa867307dc2cd430184c616e2168c3a50732185a0b8c307023905662c7817102b20b420b7c18702dd0bf618085f285f7056c13842f5828a0afe05d80f9017909ae06280f101710626183831d057e09bc0ac413984d60a9c1634131831206140ca8193027204c418081208317062c03f80a085e70c14119424f8552093a178c2f1050a0a1c29242f18a520a2428f42d1804a1902161c0070169075e15081d705310afe18381450641028e03680a280ab015433f805885670c1c09042ab853e09ac15582c683a707ac0e9429b836a06cc1358638852f07e40d9429586120b42114c21904510a3e00b848685030c1432a425185c21682117c01f0b21087e17f85d88137026c0098163021a087c1a4821f021a026c00c84f8843f058c04d800d0042002c0098017007e087c2fc83d2843f026c0068021001600fc0f7c0190d05026e04d81a9821a12ba0bac2fd05be18520abc17902d9026e0ab86910352090410f81750136190c25f409b813614020abc1a1044e008403a8157088905d60d08227004201d40ab817505c60b840f7821f03e614f20f7c1f308dd05d60e781a1044e008403a815702ea1a440d486790c9a07cc25d417588e207cc326846e82af161c0898041042209ec07480cf05c606ec12e80a30452072c0178156824f03b409d85e4822701042cf410b874a0202079c34f0cdd033e0a480f30179008611380f7045e049c01c856b0342033c00b80190026042c17082df053610642448021022604bc12881ee8217012401c8007091e02c41ef40cf859a05d417082df096a033c12b81bf028a0c8408580bc82eb012401c84b102ea13040678257037e081c1088359088d049e07b803905020b3c185812685030a0416f8127824e12fa140c049097507be25984b5048207ba118c5750c55049e0b48126845f043c33d41ef850e05a41e441d581de18aa0e7c01904820d8a0d2c20f037d01e604f807881030dfc1ba8080834709040d4418d86a60e8c1cd85bc824f0a0c0938257037e081c0ea8569072e0bd4308413384820f12093c283045e0edc1d0837105e6075208bc3030af9043e08480f7807a01ca04bc2b30685023e09f81a68093073c02480710012023c113847d01ee00641478441042219bc0dd81bf071a070411881a30c39023e0e78049044e03dc00c84ad04c604ca03bc1230a8d012601c8049059e073c07b80190012035413385af0502045c2cf807708fa049c22c4077803219bc1a783a506c203542d78117021e025c2a98077011e0bf4230409785f619a2024c4b7034a073c07b801901aa16bc3378361071a0e941a7828105c6012403a855300ee05140c6846080ef0a1c0b4822500ee025a0c6c0f70342084407481bb037e06342d881c104ae187411281ef0855012607b80d5003216bc0e78049028a1332140c0f701aa00642d781cf028a144213dc211037d08fe06a85a8843f0a1c0b3802b013e174c1a641a5850a06920e7c28101ed06960f480f70032087c10381cf07220e5c1c38561034a17a4117421f837606fc0e08257071618720e8c68f063503de07b848c819f05a41438225076e0e8429f82f5019d01a6154806881ef03dc10f81d0845b0a1c1db82f105e60f1a10fc1a1044e001c01c80b1047e087c103822d02120f74222867b00260d6211fc2270cee001c01c80b10342126c116816300920f9400983e5089a009c248421f801206ec10d82c3057e087c32881df05c60a5a116c0090422167c0dd821b05c608a616182bf043e08a20c6c009037606fc10d8257043e0632114c29703bd074607b848d095e15341c88387000e00e405885b70382162c1ee41a383ce077a0c6c22f04fe077a07bc0f7096d05d6171857081ef01bc23f8039000e123405883dd0026001c01c8071093602c41ee80290bc60d3c29f837f075502c6058860d0186163405d80b301ee06240b9c0e3033d053618f831b031a06fa029c20903a101260298048811b0b8c0464049809205ca01ec03d0cb6014c0b982b90c0904ce0f485ce812b08241ac4039812a00e433d405382e600f4029865a821706443194095826602540a68019024a0d54142822902150536099809506aa15bc29d40958266025400c8355052a19d2086c163050a157c12b81bf040e0e142bc8568812b04cc01c850103d2) (ReplayFast.packedGroup 6 0x62c18d81bd04f20c840a08327034a081c0b384ab04c60c140e686450c9e062c18d81bd04f20c840a08327029205640e08207038a07742e681eb03ce023c06f822301c208f413a81a705d60e3c32f86910839023e27485030056023a0b3c2890aaa059c1cb855907720ca20acc2630c9e06f40c280b102b206940fa81ca82b3098c32781bd0c8a0c14131814d042a0d7c0ac80f883bf18f415e821480fb01bc0f0807c827f0d4c2ab838f04fe04fc15040a981aa02a20b7c2cd02dd06860d0824081f30c1411a408b84c6022a02ac0f900a900d612281de8037006c01a4253855a094a0a3c269028d086601c81168207086408141b9837e193c1af81b90429088e11180fc84c309841ea802b07c509860138029089508361068336846f109c2dd83f4814b0064251408380320054217407d8612180c1328293046e01f40418653032a029212fc3030691096e29982ce84b3055434a424b807209da123c0190bd508ee00c8015086108e600c8672846b098415d82328393069416882630c8a193c07d80df0b09038e0a780e281530dac1ba80a90b2a072210fc06d02410636014818c843b0c240e2421781da0722105c0210241017e092801100bd08160158490818b01b41858143018a16aa0fac30505820af414c825a83bf0c1412d8323058506ae0d28263060a0b440de864f037e03ec14681ab03be01aa0eec0490239023e00c83530aae0e3c13f808e8367007c2ee81c7036606ea0d2c26303490716132860300de0a7a0e1c123014d038e0a2830703f202ec17a81830ad603240cc80e302ba05bc08d41af83f215aa090c307028a04820b7c31d066205ba0d2c1dd043e0b4414081be81c30bfc0ba80e1046504ae197831a823b0c141ab40e781ce0602062c12b023900de162803680c7085c31c403580c6031401a418b856e08520aac0d501a610a203ec18b00f903ee18d8155064100fe00f859706c6071c2ee8039041601ec01f406b84321612034c06b00d1022e18280fa80d7090c0e2806b011606ba034c1a502e601a4145820f0521069609382c9059a175c1218247037a070c0d282c683570c1410b8657046600e40d5827683e30a341ac41dd84960bfc11941b9847608d417f82ba831f0c140c781d0836f007c0054127836e097c12c81f1041606e4093828b047106de19b825f04b207c4093828b036d01a60b9828b03b9008e03480230b1106c610e83628203007c0e381970b9601ac0d88205059604020cbc1c30c96085c19b406b800e00e40da405b80ae01ac300819700b507c60fa81f085570b8412881f702e60aac30481dd000a06e419c429183be0b1a145c29105150a8e0b4866c852f009c0d6425384a6005400783e884a7107c00883d0814f03542b280a68337151414b40a781aa029a07dc19b0635013601c801d001500ee002803b006a013407d859c830b00e41318252819707ac0c2845f017e0dd405c80ed019506160f585a50c4905b600d85888243048408e40f5830a03d40b64055832e015214bc1ad0b2a18920fcc145057e00e416582a301c60472034c039000e00240fc8567052e0b5c2cc859704e6070c108820f00d20b1a16bc039075e076c176425b848a096c119403980720b6c16b848c85a3071412c81bc85070a0c168837506fe0d3434342d785ae0de41b242d7865a0b5c01c838b07ba071c2ee81bb04ae081c33d83710b8e03bc1ad438b85ae19ec008832d070b03542da836b06ea169c0544055820a01521adc1c906b600ac2e4437d802200541e743718ada12ba15cc1c50d19028631780a1057206fa0adc15b0c7d0a1e14282870a290d9616b849a80bf009c02f4333832a032216bc32d06fa00e416b84bc865b00e416984ba862f06ec158829d042900e601c84a680bb00240df805d00ad0a2e14582c6824304ac09040db81e204b406d4183803e17740e3829d030606ea14ec29d066d0ba60cd8320832709e40c94189828a06220a3c06d028d0ab600c82e884a30b8412842a18032069a14bc023052d02c600e80b085370c141b2428185420a6a07ec0fd017100fe2c3800b006e00fc03241d7855a075a06bc0d701a60354207417788d611940f5840e82a706440c28332829f0a040a28176828f051c1838153029e0b3a096c1490282067a094c129025a067a06bc40d01ae114a186c2090bb618c213bc007030606f20c7c263041e09dc0de4059871a0e94099405780ae063c02c42fd80221702120c499093e090424a42c3865a0c5a0f8c1f1058d08860ee82ab037d05de095830c82e7082c19b412b82ee160415f8172824f097c12382c68087002400380430442011a08fc1c3058d044605d81270171036e06782bf033d036600983dc816f02dc00b8013079502de1ec800f082d025e06c8191060e030405b8343012e0af40a285e1064e0b6409782c305f902de05b819105ea0e1205bc19101820c1c06c80b70256067c06d81450241036e08882be816f046c08f80b706e103660c880c101b603641d885ed060e051408d438582d603040cf4371800e17fa176c1bf066e0bb21b7c005036207640dd4365800e0d5e131823b053f08dc0c3c1bf0c9e0ab414f8273058d053e16681bf06420adc0c3814e81ff061407f408d807e0232195c32b06c90a6e1568217058d060e158829a8167060c05a835701650ad60f582b4863f))) (q (q (ReplayFast.packedGroup 6 0x3dc017c037024212340178017007a010424b83d700fa0a1c0c684768083020408683db0b6a11ea017c587008208440dd8229007a03a402b805b005e01ba049c2250b260e8409d853f04610226014819a80b7084402080890046016a048c1430b5a181c2c08131023101ee10881bb01c6051405d803100dd00fe0b98089038e0b8c0c181bd03760b2c158807b03b20dbc01f8139017a054c303408f81fa041c17b408b804e084a044c1b300720d8203dc1c7049606da037c1bb0452086a005c00b007206d432385bf01d2047a032c2ab0c12061c128400d801a150c129406385c2193202ac10d006d013e069804e80a703bc14b4051804e00441a98092809708fc09d8628806f006c25b401f803e006c0c180390016071c0de829d006e012c032404f802a16cc18f4033877e198c0a580330c6d005e00b851100a6071c027805100a6071c2ee81bb04ae015411e810b0455015615881970429014e02980170a21014e00b80510a42026c01e84de80a3005c00d852e802f005c02981c7009f006c0c181bd037600e40db8051009e02f403d822e80a7006c00b801f038e0c5c0de401780c601bc02a805300420a1401685b70382005c11b406f80aa01a600d851680c7142402ac10d00aa0224029801b021e16ec0b18111017e13f41aa843480ab01a402a801b09fa099c29b405380a601bc031808b01621834061803d05b203b405d813b08b60d041c9839700f2158431084d0811701bc284405380de018c00d850708b2014c044c2d50161014e00d851903d2006c30680c3007a03b405d84cb027601e41c9805280df018c034c0c30221018e0378063007a01a4277809b098d01be0318069003200f4086845b050a0abc266406980c604342844063803613f402a801b003200f4222809509c10156293801b8036098c0de864501d20c1402a806903a209e403181a50c7901a61828185059e098c0de81ab0c7a09cc13c812b0465018e07d8069064d015600d86450bea078c1828185059e047403880090536098c13d81bd0c9e03a4067826b0162088c02a819900c607441728327067e0924179831903ae05f41754063860a0b7c0f88295067a0aa4031813501f6079419880e680ab04b406380ba806b03c402a80b8802f005c01a406b85c2044a01ac1eb0aa2074a00dc08b006a023c00d4069832a0d0a00dc30504c6006c0de8185029a193c05881930395006e00d8035019a006a01ac12700d206f40df820f0705006e0a7829b0036023c01a8485023a00e403584570092022422e406b844e00e4250806b09ae0124044868a80d700ac113823901de05a41a84035806a006c08e803900de01ac0248305059e0b84240406b844e129201ac01b006a01ac227811d00720124229808985c20c14167406b806a01d400d808f023a00e40508263060a19140c782cf03b604dc119824905520ef42248088806b19141038412803700d400d806b016601bc04884ed098a058c1028450812302cc037808f0072006c01a8263060a053432281bd0c9e0b3c111827d0326037c0e0835f05ca062c31e80fb040608cc189823d05d6034407580bf05de128a00dc0b3006a089c245808f026e02cc0378039006a098c0de81bf0c9e070410380df042a0d7c15e8305029a03e417482cf046618f413e8315064a0c4c0a482e5047a006c0cf865f0302026404884ed08261142048c0a508d200ac04f869101220e3c15082a28167098c0dc408f81160b8c1848185059d022e01a84ae80d71084216801509e5019e15f80bb0666181a025c15b04e1010e06c84a6806b053c01a804b0086019c0d580b680cf010c131804b061200d400681cd0bea061403381bd0c9e06fc14681f101be01ac047808b04aa0ba418a831301660cd2021c1cd0096010c0d581cd04c6191432781de8087098c18485f50bba04740de864f037e086414681f101be01ac045825505d20c4c19a811502f605e4021407d87ae0044242406780fa00d400681cd038e04041218037036201f4033819d020a17dc1c0404b806a073413180cd0096061408e81bf040e02c4182822701ae19cc0b384aa81af006433881670925012e0e680cd060a098c01a80d700960c040b340d781b212aa066c305039102762218019087d023e14781ef082d004e047801900260f9a047c4eb00220fba025c0d9092900d60a78034808f03bc0254035839a023c1848263023a0a6c0d58645030a193c0048219059e038406f835f006a062c174820101160d6431e8141029209d4058833502c2027407a8157008e02e405f813f01ae05640ee80cd089d05660e681ab0c8a081c08e821902ee153a09fc1ab027e0774253413f823a086410e809509cd03860df864f042a0d7c15d8358811f073413183050c8a06f432782070382062c190831b028209e419381a5011e04fc2aa81670722115c1c381dd034e038422e413f84c606f418281cd0c8a193c0c5831b04f20c840a08327034a18f40e2865d029205640e0820708aa119c15a81dd082211cc00d865f05ee04b419f8612811f098c18281cd0c8a193c0c5831b037a09e41908141064e06940ac81c1040e071404781e10a1a134c278802b027d07860e6811d060a098c0de81c10c8a081c0e28227051215542ab839100560e1c26b84c303ba0a8426780e1847a037c070408f84c60c140e686450c9e) (ReplayFast.packedGroup 6 0xea42fd400382da005a000c0090006038c00180050002053c27e40058002000c10584f48003000c0a784450002002c0028003001a004410f814509ca02f410480ed0c45004610f84dc8003002c00280010006003406280110242086413384e28023031426e4005800a002c0008003035e0484170804908d90016006800b0002000c0848005007201242b582e10d0100360008003005600642488161060e051405d811b017e01da005c0010042001609080028003002c00280010006003418381af028a02741238479017a02ec303866101de02fc2c08191023618d404f8123014e12a416f806305e2011c0524005800a002c2314005800a002c001830703f2051c0a280bd0176181c05f85810236048c2a380ab00560da426d853f03a90036001806d01210016002800b0006031426c802b0d220d1c1cd839503f2051408b837b017a03540768523061a0d42005c0e30005001600182e3035d000e246849b088a001400180ef002e015401f813b0c4e14d2002c0030036001400c810f097e059409e836d06e60d9c2ac82b3017600fc2d780bf02da034c06a8345086e04940318438800b00140b2813d06e61564159803f0016129a002c0050a56002e2fa80230bba09a400f4005881614ac02980230875000e001801509dd000e00a845b002a006c28b800302ea0054002800b039a005c009803d04c20d3c054849c801705d400585130a16008400c800d006605b412c84ce801b03bc285801907ee00f401f8027099e04ec03c83468017002c00b83f10a0a004c01380f2801703540af8039001a00cc0b6800b0069003606a8013007a0984349400580360034001803f02ea00540a5851b01aa0fd426680110d29000e222801500d2000c00a8051039a005c1fa400380360054001850f0606190c01c807f099600142838019005e023c00d8459005603bc34a81ad01a21094046861903fa064c12e832b05d500be16e8642800b006c22c800d0046012c1f94003802a116c00a8003000a005c1f8802704be00bc2824005802a0014181821900fe142400c803102da106c06980358d2a1332018c015000a0c0c284821900fe0984017c01906a60e9c1c781330a39001616f817305a601940fb8251000a166c139802e80070054001801707e201042894003802a190c16e83030c8600e403f801b001a008c1be826102aa000c1b38030802b00d400a404185fa03bc06a85c2806b006c0874015888a00dc0228041002e005401a8175021a013c01384f301b2015e1a78080809f0fa41f583ed01b207a42e8803d00560f8201ac041002e00d4013810d09e603641a984f3034613ea01ac017021a0faa00ac0450082005c00a804f02ea00d200ac017002a013e17e8080802b015400a4035821a00d40f984028083006c02084fd0036010402b816d0106013c187805902bd013e0b6805b0036013c21a405b803614e202bc057061e057c00d805b00b1015e00d80570036017c203405780b6022c2044041891a01040b68057061e057c11d805983e619d202bc04102da08ec0b68057039e013c218405781de05b40b18577027619f421c404b80a6106a022c01b001a010601f813b01de179201fc067017900be0818220802b006c1fc83ff039e1012006c03f002d002e00c80150845002601b802f00120b7c0d7802f00120b7c17382a7091a002c181800d00aa0a9c173817505be0c0c08b800d011e0064065841b00ae068433a801900b20eb41c481e705d60cec0438310801b14440e7825a801700bc004800b04be0154284400b805e0a9c004825f0a41002601b80090016003401084a8801b002c090849d005e0a9c00580550961002e01782a7001200f4005800d008200e42c18303008a051402e80bd0176046c07680bf038501160108017021a004c264838507dd01060108520801b0034017800b04ce0a9c257400d8082002401782a70242005c006800b007a02a402a83ef0b6a1322020c009005e0a9c290400b8012010400584fe8083008427a400b801601040f48009005e0a9c0908017001a00f42e8804507ce00a42614045821a002a020c00909e9002e01782a709f1002601b80e30096015428d804b091a01040718055007a00e40c180070012002c1be80a907ea16d4266400b81aa083415c80e9058e038c0c1800b03fe0934127807d006201141b480610a7e085c0a8404b805e038c1538511005e123402082a70a6200e40c1802f054e012c2004041891a0ddc03580e3005e0a9c288851b0082109a035c377005e12341538109002e015401e84010866137c008808880b7006402d405d828a02f405d816b02de057406d405b80220fea02bc0d101ba039409685ae808300540f680a9073217f201ac01900220fe2018c087015900be01b8041005e0024018805700da00d407480cf035e0514183834305ca02ec18e832102ba18d40678145017605740cf826f00da0bec05e80e901460c1c01c8007001204a41ae833f011e032407f82eb06320a94136405780420bc401e8057002e016c2648505002606341f7405b810204341fc85b509a9015e01084f309d60a0c27b4031805e0024108803100da01ec02e4031805e002410881bb045209ec12b806b00820084151813700ae00f401a805d05f208b401082a30a1a14b4025817f00620ff202bc02109d6024c27b404181c6)) (q (ReplayFast.packedGroup 2 0x440148027007a10f2008c02d0086015a005c02d001600a4007c03d08fd002e00d8001001602dc02b40078836003c1ee4003800e000a006c0070241002e2f78007807a006c03980710002001c0a2800a800f0304183814502e202ec08d800700720d2c05a400b825e062404b80bc80130134058400583f6) (q (ReplayFast.packedGroup 1 0x24306857b00060074007803b015e01d42fa8084800b002c01b8005004606a2002c01b00160004012803d08fe00a416d802d000e058c002400b8016) (ReplayFast.packedGroup 0 0x3424d801b0002042400283dd0186)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11806 : (runProg 5 (evenMask 217) (s11806,get4 s11806 0) p11806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h55 h57 h67 h74 h77 h83 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u16 := (R (R (R (R Z6209 u10 10) u52 52) u74 74) u116 116)
  have u80 := (R (R (R (R Z6210 u10 10) u52 52) u74 74) u116 116)
  have u128 := (R (R (R (R Z6212 u10 10) u52 52) u74 74) u116 116)
  have u13 := (R (R (R (R (R Z7196 u10 10) u52 52) u74 74) u77 77) u116 116)
  have u21 := (R (R (R (R (R Z7232 u10 10) u52 52) u74 74) u85 85) u116 116)
  have u99 := (R (R (R (R (R Z7259 u10 10) u35 35) u52 52) u74 74) u116 116)
  have u123 := (R (R (R (R (R Z7281 u10 10) u52 52) u59 59) u74 74) u116 116)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s11806 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1971,(R (R Z6857 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R Z563 u67 67),(R u13 Z2302 13),(R (R Z7183 u10 10) u74 74),(R Z563 u67 67)⟩,⟨(R u96 Z1241 96),(R u113 Z2928 113),(R (R Z7554 u52 52) u116 116),(R u96 Z1241 96)⟩,⟨Z1570,Z3561,Z1570,Z1570⟩⟩,⟨⟨(R u65 Z67 65),(R u112 Z2071 112),Z6951,(R u65 Z67 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R u112 Z2376 112),(R (R Z7247 u10 10) u74 74),(R (R Z772 u77 77) u80 80)⟩,⟨(R Z1306 u81 81),(R u123 (R Z3051 u115 115) 123),(R (R Z7742 u52 52) u116 116),(R Z1306 u81 81)⟩,⟨Z1712,Z3701,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z233 65),Z2144,(R (R Z7042 u10 10) u74 74),(R u65 Z233 65)⟩,⟨(R u83 Z1017 83),(R u112 Z2477 112),(R (R Z7286 u10 10) u74 74),(R u83 Z1017 83)⟩,⟨(R u123 (R u83 Z1395 83) 123),Z3211,(R u123 (R u83 Z1395 83) 123),(R u123 (R u83 Z1395 83) 123)⟩,⟨Z1818,Z5236,Z1818,Z1818⟩⟩,⟨⟨Z382,(R u123 Z2227 123),Z7127,Z382⟩,⟨Z1139,(R u113 Z2713 113),(R (R Z7377 u52 52) u116 116),Z1139⟩,⟨Z1466,Z3446,Z1466,Z1466⟩,⟨(R Z1920 u97 97),Z6765,(R Z1920 u97 97),(R Z1920 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u55 Z1993 55),Z6866,(R u65 Z28 65)⟩,⟨(R u13 Z621 13),(R u13 Z2315 13),(R (R Z7207 u10 10) u74 74),(R u13 Z621 13)⟩,⟨Z1254,(R u113 Z2936 113),(R (R Z7691 u52 52) u116 116),Z1254⟩,⟨(R u96 Z1603 96),Z3635,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z2105 u9 9) u33 33),Z6987,(R u1 Z90 1)⟩,⟨(R (R Z906 u17 17) u50 50),(R u112 Z2387 112),(R (R Z7252 u10 10) u74 74),(R (R Z906 u17 17) u50 50)⟩,⟨Z1337,(R (R Z3131 u53 53) u57 57),Z7753,Z1337⟩,⟨(R (R Z1737 u33 33) u50 50),Z3756,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨(R Z322 u5 5),Z2168,(R (R Z7050 u10 10) u74 74),(R Z322 u5 5)⟩,⟨(R Z1041 u116 116),(R u113 Z2507 113),Z7343,(R Z1041 u116 116)⟩,⟨(R u123 (R u83 Z1404 83) 123),Z3321,(R u123 (R u83 Z1404 83) 123),(R u123 (R u83 Z1404 83) 123)⟩,⟨(R u99 Z1853 99),Z5733,(R u99 Z1853 99),(R u99 Z1853 99)⟩⟩,⟨⟨(R Z404 u80 80),(R u123 (R u99 Z2235 99) 123),(R (R Z7146 u52 52) u116 116),(R Z404 u80 80)⟩,⟨(R Z1145 u85 85),Z2781,Z7391,(R Z1145 u85 85)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z3491,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z1930,Z6796,Z1930,Z1930⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u99 Z2016 99),Z6900,(R u1 Z38 1)⟩,⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z2332,(R (R Z7212 u10 10) u74 74),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨Z1283,(R (R Z2971 u50 50) u57 57),(R (R Z7706 u52 52) u116 116),Z1283⟩,⟨(R u96 Z1607 96),Z3661,(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩,⟨⟨Z186,Z2122,(R (R Z6995 u52 52) u116 116),Z186⟩,⟨(R Z932 u81 81),(R u112 Z2432 112),(R (R Z7267 u10 10) u74 74),(R Z932 u81 81)⟩,⟨(R Z1354 u74 74),Z3146,(R (R Z7803 u52 52) u116 116),(R Z1354 u74 74)⟩,⟨(R Z1760 u97 97),Z3861,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨Z342,(R Z2186 u74 74),Z7087,Z342⟩,⟨Z1095,(R u113 Z2553 113),Z7350,Z1095⟩,⟨(R u96 Z1444 96),Z3326,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6721,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R u65 Z452 65),(R u112 Z2275 112),(R (R Z7160 u52 52) u116 116),(R u65 Z452 65)⟩,⟨(R u83 Z1180 83),(R u55 (R u51 Z2792 51) 55),Z7521,(R u83 Z1180 83)⟩,⟨(R (R Z1517 u77 77) u85 85),Z3521,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z1951,Z6831,Z1951,Z1951⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u112 Z2061 112),(R (R Z6909 u10 10) u74 74),(R u1 Z45 1)⟩,⟨Z671,(R Z2345 u77 77),(R (R Z7241 u10 10) u74 74),Z671⟩,⟨(R Z1301 u81 81),Z2997,Z7713,(R Z1301 u81 81)⟩,⟨(R u96 Z1648 96),Z3668,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R Z190 u67 67),(R Z2134 u97 97),(R (R Z7024 u52 52) u116 116),(R Z190 u67 67)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u112 Z2436 112),(R (R Z7275 u10 10) u74 74),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1359 u74 74),Z3156,(R (R Z7820 u52 52) u116 116),(R Z1359 u74 74)⟩,⟨(R u99 Z1796 99),Z3870,(R u99 Z1796 99),(R u99 Z1796 99)⟩⟩,⟨⟨(R Z349 u67 67),(R u99 Z2217 99),Z7121,(R Z349 u67 67)⟩,⟨Z1133,(R u113 Z2557 113),(R (R Z7356 u52 52) u116 116),Z1133⟩,⟨(R u96 Z1452 96),Z3385,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z1901,(R (R Z6754 u10 10) u74 74),Z1901,Z1901⟩⟩,⟨⟨(R Z538 u9 9),(R u112 Z2285 112),(R (R Z7178 u10 10) u74 74),(R Z538 u9 9)⟩,⟨(R u96 Z1232 96),(R (R Z2892 u116 116) u128 128),(R (R Z7540 u52 52) u116 116),(R u96 Z1232 96)⟩,⟨(R u96 Z1547 96),Z3553,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z1957,Z6840,Z1957,Z1957⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z1972,Z6858,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z564 u67 67),Z2312,(R (R Z7185 u10 10) u74 74),(R Z564 u67 67)⟩,⟨(R u96 Z1242 96),(R u123 (R u113 Z2930 113) 123),Z7560,(R u96 Z1242 96)⟩,⟨(R u96 Z1599 96),Z3566,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u112 Z2073 112),Z6982,(R u65 Z68 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R u112 Z2377 112),(R (R Z7249 u10 10) u74 74),(R (R Z773 u77 77) u80 80)⟩,⟨Z1307,(R u123 Z3081 123),Z7743,Z1307⟩,⟨(R (R Z1733 u33 33) u50 50),Z3703,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨Z294,Z2164,(R (R Z7043 u10 10) u74 74),Z294⟩,⟨(R u83 Z1018 83),(R u112 Z2478 112),Z7309,(R u83 Z1018 83)⟩,⟨(R u83 Z1400 83),(R (R Z3261 u119 119) u128 128),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u99 Z1845 99),Z5242,(R u99 Z1845 99),(R u99 Z1845 99)⟩⟩,⟨⟨Z391,(R u123 (R u99 Z2229 99) 123),(R (R Z7131 u52 52) u116 116),Z391⟩,⟨Z1140,(R u113 Z2724 113),Z7378,Z1140⟩,⟨(R u21 (R u13 Z1483 13) 21),Z3447,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R Z1922 u97 97),Z6768,(R Z1922 u97 97),(R Z1922 u97 97)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u99 Z2004 99),(R (R Z6873 u52 52) u116 116),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u13 Z622 13),Z2326,(R (R Z7208 u10 10) u74 74),(R u13 Z622 13)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u113 Z2937 113),Z7692,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1604 96),Z3637,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z2107 u9 9) u33 33) u57 57),Z6991,(R u1 Z99 1)⟩,⟨(R (R Z907 u17 17) u50 50),(R u112 Z2428 112),(R (R Z7256 u10 10) u74 74),(R (R Z907 u17 17) u50 50)⟩,⟨Z1338,Z3134,(R (R Z7758 u52 52) u116 116),Z1338⟩,⟨Z1749,Z3823,Z1749,Z1749⟩⟩,⟨⟨(R Z326 u5 5),Z2170,Z7057,(R Z326 u5 5)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R u113 Z2508 113),Z7346,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u123 (R u83 Z1406 83) 123),Z3322,(R u123 (R u83 Z1406 83) 123),(R u123 (R u83 Z1406 83) 123)⟩,⟨(R Z1870 u116 116),(R (R Z6714 u10 10) u74 74),(R Z1870 u116 116),(R Z1870 u116 116)⟩⟩,⟨⟨(R Z405 u80 80),(R u112 Z2269 112),Z7147,(R Z405 u80 80)⟩,⟨(R Z1146 u85 85),Z2784,Z7512,(R Z1146 u85 85)⟩,⟨Z1499,Z3495,Z1499,Z1499⟩,⟨Z1931,Z6798,Z1931,Z1931⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u99 Z2021 99),(R (R Z6903 u10 10) u74 74),(R u1 Z39 1)⟩,⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z2333,(R (R Z7214 u10 10) u74 74),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨Z1286,Z2984,Z7707,Z1286⟩,⟨(R u96 Z1643 96),Z3663,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z187,(R Z2130 u97 97),(R (R Z7010 u52 52) u116 116),Z187⟩,⟨(R Z933 u81 81),(R u112 Z2433 112),(R (R Z7269 u10 10) u74 74),(R Z933 u81 81)⟩,⟨(R Z1356 u74 74),Z3153,(R (R Z7805 u52 52) u116 116),(R Z1356 u74 74)⟩,⟨(R Z1761 u97 97),Z3866,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨Z346,(R Z2187 u74 74),Z7090,Z346⟩,⟨(R u21 Z1101 21),(R u113 Z2554 113),Z7352,(R u21 Z1101 21)⟩,⟨(R u96 Z1445 96),Z3327,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6725 u52 52) u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R u112 Z2279 112),Z7166,(R (R Z455 u74 74) u77 77)⟩,⟨(R u83 Z1191 83),(R u55 (R u51 Z2804 51) 55),Z7523,(R u83 Z1191 83)⟩,⟨(R (R Z1518 u77 77) u85 85),Z3522,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z1954,Z6832,Z1954,Z1954⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u112 Z2064 112),(R (R (R (R Z6911 u10 10) u52 52) u74 74) u116 116),(R u65 Z62 65)⟩,⟨(R (R Z697 u10 10) u16 16),(R Z2346 u77 77),(R (R (R (R Z7242 u10 10) u52 52) u74 74) u116 116),(R (R Z697 u10 10) u16 16)⟩,⟨(R Z1302 u81 81),(R u123 (R Z3046 u115 115) 123),(R (R Z7718 u52 52) u116 116),(R Z1302 u81 81)⟩,⟨(R u96 Z1649 96),Z3670,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R Z191 u67 67),(R Z2135 u97 97),(R (R Z7026 u52 52) u116 116),(R Z191 u67 67)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u112 Z2472 112),(R (R (R (R Z7278 u10 10) u52 52) u74 74) u116 116),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1360,Z3158,(R (R Z7834 u52 52) u116 116),Z1360⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5060,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨(R Z352 u67 67),(R u123 Z2218 123),(R (R Z7122 u52 52) u116 116),(R Z352 u67 67)⟩,⟨Z1134,(R u113 Z2558 113),Z7361,Z1134⟩,⟨(R u96 Z1456 96),Z3388,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z1911,(R (R Z6756 u10 10) u74 74),Z1911,Z1911⟩⟩,⟨⟨Z548,(R u112 Z2286 112),(R (R Z7180 u10 10) u74 74),Z548⟩,⟨(R u96 Z1235 96),(R u123 (R u113 Z2921 113) 123),Z7543,(R u96 Z1235 96)⟩,⟨(R u96 Z1548 96),Z3557,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z1959,Z6841,Z1959,Z1959⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1974,Z6860,(R u65 Z20 65)⟩,⟨(R (R Z614 u74 74) u80 80),(R u13 Z2313 13),(R (R Z7204 u10 10) u74 74),(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1244 96),(R u123 (R u113 Z2933 113) 123),Z7689,(R u96 Z1244 96)⟩,⟨(R u96 Z1600 96),Z3613,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u112 Z2074 112),Z6985,(R u65 Z71 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R u112 Z2385 112),(R (R Z7250 u10 10) u74 74),(R (R Z774 u77 77) u80 80)⟩,⟨Z1316,(R u123 Z3082 123),Z7747,Z1316⟩,⟨(R (R Z1735 u33 33) u50 50),Z3704,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨Z295,Z2165,(R (R (R (R Z7047 u10 10) u52 52) u74 74) u116 116),Z295⟩,⟨(R u83 Z1021 83),(R u112 Z2481 112),Z7312,(R u83 Z1021 83)⟩,⟨(R u123 (R u83 Z1401 83) 123),Z3317,(R u123 (R u83 Z1401 83) 123),(R u123 (R u83 Z1401 83) 123)⟩,⟨(R u99 Z1846 99),Z5603,(R u99 Z1846 99),(R u99 Z1846 99)⟩⟩,⟨⟨(R Z401 u80 80),(R u99 Z2230 99),Z7132,(R Z401 u80 80)⟩,⟨Z1141,(R (R Z2731 u85 85) u119 119),Z7382,Z1141⟩,⟨(R u21 Z1484 21),Z3454,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z1923 u97 97),(R (R Z6773 u52 52) u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩⟩⟩,⟨⟨⟨Z35,(R u99 Z2010 99),Z6887,Z35⟩,⟨(R u13 Z628 13),Z2327,(R (R (R (R Z7209 u10 10) u52 52) u74 74) u116 116),(R u13 Z628 13)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u113 Z2939 113),Z7696,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1605 96),Z3639,(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩,⟨⟨Z141,(R (R (R Z2108 u9 9) u33 33) u57 57),Z6993,Z141⟩,⟨(R (R Z908 u17 17) u50 50),(R u112 Z2429 112),(R (R Z7265 u10 10) u74 74),(R (R Z908 u17 17) u50 50)⟩,⟨Z1340,Z3139,Z7762,Z1340⟩,⟨Z1752,Z3848,Z1752,Z1752⟩⟩,⟨⟨Z329,Z2179,(R (R Z7062 u52 52) u116 116),Z329⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R u113 Z2515 113),(R (R Z7347 u52 52) u116 116),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 Z1414 32),Z3323,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z1871,Z6717,Z1871,Z1871⟩⟩,⟨⟨(R u65 Z446 65),(R u112 Z2273 112),Z7153,(R u65 Z446 65)⟩,⟨Z1148,Z2785,Z7514,Z1148⟩,⟨(R (R Z1513 u77 77) u85 85),Z3517,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z1934,Z6801,Z1934,Z1934⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2027 u119 119),(R (R Z6906 u10 10) u74 74),(R u1 Z41 1)⟩,⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z2335,(R (R Z7238 u10 10) u74 74),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨Z1292,Z2988,Z7711,Z1292⟩,⟨(R u96 Z1644 96),Z3665,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R Z188 u67 67),(R Z2131 u97 97),(R (R Z7016 u52 52) u116 116),(R Z188 u67 67)⟩,⟨(R Z934 u81 81),(R u112 Z2434 112),(R (R Z7271 u10 10) u74 74),(R Z934 u81 81)⟩,⟨(R Z1357 u74 74),Z3154,(R (R Z7807 u52 52) u116 116),(R Z1357 u74 74)⟩,⟨(R Z1762 u97 97),Z3868,(R Z1762 u97 97),(R Z1762 u97 97)⟩⟩,⟨⟨(R Z347 u67 67),(R Z2188 u74 74),Z7094,(R Z347 u67 67)⟩,⟨(R u21 Z1102 21),(R u113 Z2555 113),Z7354,(R u21 Z1102 21)⟩,⟨(R u96 Z1446 96),Z3328,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6737,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩,⟨⟨Z512,(R u112 Z2280 112),(R (R Z7174 u10 10) u74 74),Z512⟩,⟨(R (R Z1198 u85 85) u119 119),(R u55 (R u51 Z2805 51) 55),(R (R Z7525 u52 52) u116 116),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u32 Z1531 32),Z3524,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z1955,(R (R Z6833 u52 52) u116 116),Z1955,Z1955⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u112 Z2065 112),Z6931,(R u65 Z64 65)⟩,⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R Z2347 u77 77),(R (R Z7243 u10 10) u74 74),(R (R (R Z720 u74 74) u77 77) u80 80)⟩,⟨(R Z1304 u81 81),(R u123 (R Z3047 u115 115) 123),(R (R Z7720 u52 52) u116 116),(R Z1304 u81 81)⟩,⟨(R u96 Z1652 96),Z3697,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R u65 Z221 65),Z2136,(R (R Z7037 u10 10) u74 74),(R u65 Z221 65)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u112 Z2473 112),(R (R (R (R Z7280 u10 10) u52 52) u74 74) u116 116),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1363,Z3194,(R (R Z7836 u52 52) u116 116),Z1363⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5116,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨Z353,(R u123 (R u99 Z2223 99) 123),Z7123,Z353⟩,⟨Z1137,(R Z2574 u116 116),Z7370,Z1137⟩,⟨(R u96 Z1457 96),Z3424,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z1918 u97 97),(R (R (R (R Z6758 u10 10) u52 52) u74 74) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩⟩,⟨⟨(R Z560 u67 67),(R u112 Z2287 112),(R (R Z7181 u10 10) u74 74),(R Z560 u67 67)⟩,⟨(R u96 Z1236 96),(R u113 Z2924 113),(R (R Z7546 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨(R u96 Z1556 96),Z3559,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z1960,Z6847,Z1960,Z1960⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1977,(R (R Z6863 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R (R Z617 u74 74) u80 80),(R u13 Z2314 13),(R (R Z7205 u10 10) u74 74),(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 Z1245 96),(R u123 (R u113 Z2934 113) 123),Z7690,(R u96 Z1245 96)⟩,⟨(R u96 Z1602 96),Z3632,(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨(R u1 Z89 1),Z2083,(R (R Z6986 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R (R Z905 u17 17) u50 50),(R u112 Z2386 112),(R (R (R (R Z7251 u10 10) u52 52) u74 74) u116 116),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1333 u10 10),(R (R Z3104 u116 116) u128 128),(R (R Z7748 u52 52) u116 116),(R Z1333 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z3706,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩⟩,⟨⟨Z298,Z2167,(R (R Z7048 u10 10) u74 74),Z298⟩,⟨(R u83 Z1023 83),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7314 u52 52) u116 116),(R u83 Z1023 83)⟩,⟨(R u123 Z1402 123),Z3319,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u99 Z1848 99),Z5728,(R u99 Z1848 99),(R u99 Z1848 99)⟩⟩,⟨⟨(R Z403 u80 80),(R u123 (R u99 Z2232 99) 123),Z7136,(R Z403 u80 80)⟩,⟨(R Z1144 u85 85),Z2734,(R (R Z7383 u52 52) u116 116),(R Z1144 u85 85)⟩,⟨(R u13 Z1485 13),Z3488,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z1924,Z6795,Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u99 Z2014 99),Z6896,(R u1 Z36 1)⟩,⟨(R u13 Z634 13),Z2329,(R (R Z7210 u10 10) u74 74),(R u13 Z634 13)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2946,Z7705,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1606 96),Z3641,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨Z180,(R (R (R Z2109 u9 9) u33 33) u57 57),Z6994,Z180⟩,⟨(R Z930 u81 81),(R u112 Z2431 112),(R (R (R (R Z7266 u10 10) u52 52) u74 74) u116 116),(R Z930 u81 81)⟩,⟨Z1342,Z3145,(R (R Z7797 u52 52) u116 116),Z1342⟩,⟨(R Z1759 u97 97),Z3854,(R Z1759 u97 97),(R Z1759 u97 97)⟩⟩,⟨⟨Z330,(R Z2185 u74 74),Z7085,Z330⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7348,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1440 96),Z3325,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6720,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩⟩,⟨⟨(R u65 Z447 65),(R u112 Z2274 112),(R (R Z7158 u52 52) u116 116),(R u65 Z447 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z2786,(R (R Z7516 u52 52) u116 116),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R (R Z1516 u77 77) u85 85),Z3519,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z1943,Z6829,Z1943,Z1943⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u112 Z2058 112),(R (R Z6907 u10 10) u74 74),(R u1 Z42 1)⟩,⟨(R u13 (R (R Z644 u5 5) u9 9) 13),(R Z2344 u77 77),(R (R Z7240 u10 10) u74 74),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨Z1296,Z2993,(R (R Z7712 u52 52) u116 116),Z1296⟩,⟨(R u96 Z1645 96),Z3666,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨(R Z189 u67 67),(R Z2133 u97 97),(R (R Z7022 u52 52) u116 116),(R Z189 u67 67)⟩,⟨(R u83 Z967 83),(R u112 Z2435 112),(R (R (R (R Z7272 u10 10) u52 52) u74 74) u116 116),(R u83 Z967 83)⟩,⟨(R Z1358 u74 74),Z3155,(R (R Z7818 u52 52) u116 116),(R Z1358 u74 74)⟩,⟨(R Z1763 u97 97),Z3869,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R Z348 u67 67),Z2189,Z7118,(R Z348 u67 67)⟩,⟨(R u21 Z1105 21),(R u113 Z2556 113),Z7355,(R u21 Z1105 21)⟩,⟨(R u96 Z1450 96),Z3384,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z1899,(R (R Z6753 u10 10) u74 74),Z1899,Z1899⟩⟩,⟨⟨Z530,(R u112 Z2281 112),(R (R Z7177 u10 10) u74 74),Z530⟩,⟨(R u96 Z1229 96),(R (R (R Z2891 u116 116) u119 119) u128 128),Z7530,(R u96 Z1229 96)⟩,⟨(R u96 Z1546 96),Z3525,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z1956,Z6834,Z1956,Z1956⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u112 Z2067 112),Z6949,(R u65 Z65 65)⟩,⟨(R u13 Z735 13),(R u112 Z2375 112),(R (R Z7245 u10 10) u74 74),(R u13 Z735 13)⟩,⟨(R Z1305 u81 81),(R u123 (R Z3049 u115 115) 123),Z7741,(R Z1305 u81 81)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3699,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z2141,(R (R Z7039 u10 10) u74 74),(R u65 Z227 65)⟩,⟨Z989,(R u112 Z2474 112),(R (R (R (R Z7282 u10 10) u52 52) u74 74) u116 116),Z989⟩,⟨(R u83 Z1388 83),Z3202,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5122,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨Z380,(R u99 Z2226 99),Z7125,Z380⟩,⟨Z1138,(R u113 Z2712 113),(R (R Z7371 u52 52) u116 116),Z1138⟩,⟨(R u96 Z1458 96),Z3445,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z1919 u97 97),(R (R Z6759 u10 10) u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩⟩,⟨⟨(R Z562 u67 67),Z2295,(R (R (R (R Z7182 u10 10) u52 52) u74 74) u116 116),(R Z562 u67 67)⟩,⟨(R u96 Z1238 96),(R u113 Z2927 113),(R (R Z7552 u52 52) u116 116),(R u96 Z1238 96)⟩,⟨(R u96 Z1558 96),Z3560,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z1968,Z6856,Z1968,Z1968⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11806 ok11806)
