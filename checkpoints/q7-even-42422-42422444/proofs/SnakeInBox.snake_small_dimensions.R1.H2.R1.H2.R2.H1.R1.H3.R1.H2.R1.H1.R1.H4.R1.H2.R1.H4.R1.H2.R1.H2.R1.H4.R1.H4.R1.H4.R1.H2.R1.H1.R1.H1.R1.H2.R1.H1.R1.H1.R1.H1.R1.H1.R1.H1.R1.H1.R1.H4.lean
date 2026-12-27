import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30264 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135024764781297750) (lf 90117) (lf 90117)) (node (lf 11879686289) (lf 107761669537806) (lf 11879686289) (lf 11879686289)) (node (lf 16846119067) (lf 891820483057057830) (lf 16846119067) (lf 16846119067)) (lf 3260711)) (node (node (lf 25839664226315) (lf 311329) (lf 25839664226315) (lf 25839664226315)) (node (lf 67623924949019) (lf 1125982378402283542) (lf 67623924949019) (lf 67623924949019)) (node (lf 1135037413930401964) (lf 16778215498) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3318163)) (node (node (lf 12416393367) (lf 1098953083654029320) (lf 12416393367) (lf 12416393367)) (node (lf 1459208065340948484) (lf 84665751093274) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 140204310192311) (lf 9076897070334237114436) (lf 140204310192311) (lf 140204310192311)) (lf 878287698908119056)) (node (node (lf 10773096719422698307588) (lf 882782497342373900) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7583965201) (lf 13288128548) (lf 7583965201) (lf 7583965201)) (lf 1056895) (lf 783720904101576748))) (node (node (node (lf 1188972292932182020) (lf 5756068777307456864272) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11363716799950966136882) (lf 1071934784022134798) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8523604059) (lf 130849266286630) (lf 8523604059) (lf 8523604059)) (lf 3326259)) (node (node (lf 113811198828687) (lf 16375513121) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 130851950936086) (lf 4094009373) (lf 4094009373)) (node (lf 1974385) (lf 134156391448686) (lf 1974385) (lf 1974385)) (lf 3342697)) (node (node (lf 10404369013426501148682) (lf 882780298721918984) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13289160840) (lf 137449289236506) (lf 13289160840) (lf 13289160840)) (node (lf 136905708339384) (lf 1062964968028782666) (lf 136905708339384) (lf 136905708339384)) (lf 810737553325326360)) (node (node (lf 89464347826477860678582280) (lf 1125976880844455948) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1531272257522516036) (lf 891820483057057828) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3482023) (lf 918829992434565166))) (node (node (node (lf 9597722763) (lf 6862963500321660567580) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 1098956382189207566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 197920146923560) (lf 13288128562) (lf 197920146923560) (lf 197920146923560)) (lf 3195205)) (node (node (lf 96766755192972) (lf 639585916293333000) (lf 96766755192972) (lf 96766755192972)) (node (lf 8523341883) (lf 891795194558070806) (lf 8523341883) (lf 8523341883)) (node (lf 16846332147) (lf 1098987168514752562) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 10537361549) (lf 82472767504396) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233317385788735498) (lf 8560181047596826542106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140204713140459) (lf 9224471044914414518380) (lf 140204713140459) (lf 140204713140459)) (lf 878301993364799516)) (node (node (lf 103365905588364) (lf 9002686725987477143566) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232641470487) (lf 134148203823140) (lf 52232641470487) (lf 52232641470487)) (lf 3440913) (lf 963870386754863158))) (node (node (node (lf 42334217805837) (lf 9395511308) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639157) (lf 9224480000436622770190) (lf 12416639157) (lf 12416639157)) (node (lf 16846282987) (lf 135253084520516) (lf 16846282987) (lf 16846282987)) (lf 3342667)) (node (node (lf 1252047977422454807) (lf 7305604282303086018568) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1564857) (lf 9224443976037650251798) (lf 1564857) (lf 1564857)) (node (lf 136905641074869) (lf 1126034055449444402) (lf 136905641074869) (lf 136905641074869)) (lf 3375485)) (node (node (lf 105014031999119) (lf 1062926485121433612) (lf 105014031999119) (lf 105014031999119)) (node (lf 129756131000460) (lf 9003083049351756234778) (lf 129756131000460) (lf 129756131000460)) (lf 16980599021) (lf 878304192522305566)) (node (node (lf 130853696299150) (lf 1062927584633061390) (lf 130853696299150) (lf 130853696299150)) (node (lf 5973401685) (lf 606246) (lf 5973401685) (lf 5973401685)) (lf 3326235) (lf 981896882039767116)))) (node (node (node (node (lf 1597579) (lf 1117012567442522202) (lf 1597579) (lf 1597579)) (node (lf 16174686353) (lf 127552879132686) (lf 16174686353) (lf 16174686353)) (node (lf 1794253) (lf 1071964470836232230) (lf 1794253) (lf 1794253)) (lf 3424553)) (node (node (lf 25840603750411) (lf 1056818) (lf 25840603750411) (lf 25840603750411)) (node (lf 104466222637210) (lf 945838390623125526) (lf 104466222637210) (lf 104466222637210)) (node (lf 62129856700463) (lf 134154512400466) (lf 62129856700463) (lf 62129856700463)) (lf 3473761)) (node (node (lf 1269787) (lf 107761266884616) (lf 1269787) (lf 1269787)) (node (lf 116561924366530) (lf 1044919782924927002) (lf 116561924366530) (lf 116561924366530)) (node (lf 1144050661371592886) (lf 1062958370958950470) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 918823943845543952)) (node (node (lf 1324083581899038754) (lf 882782497745174540) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1522263958689046594) (lf 15838576676) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3162371) (lf 918828892922937388))) (node (node (node (lf 10268844169) (lf 7822104113566684741648) (lf 10268844169) (lf 10268844169)) (node (lf 134153036562613) (lf 882783597256802318) (lf 134153036562613) (lf 134153036562613)) (node (lf 12987084340326780502048) (lf 1071972167417741350) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3359035)) (node (node (lf 927837191354310794) (lf 115454224449569) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107373) (lf 882787994900512790) (lf 12685107373) (lf 12685107373)) (node (lf 111225898279995991999184944) (lf 137455329034356) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3342701)) (node (node (lf 102815008776331) (lf 9224263824355973709832) (lf 102815008776331) (lf 102815008776331)) (node (lf 50033081294923) (lf 1044919782925025306) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827377979451) (lf 1126015363751493706) (lf 69827377979451) (lf 69827377979451)) (lf 918823944382414872)) (node (node (lf 101166882300040) (lf 9003074034455920082956) (lf 101166882300040) (lf 101166882300040)) (node (lf 16443416787) (lf 1062957271447273508) (lf 16443416787) (lf 16443416787)) (lf 3227913) (lf 1135002774548742190))) (node (node (node (lf 1155085) (lf 9150422816960100646942) (lf 1155085) (lf 1155085)) (node (lf 135252682408119) (lf 8707908115977032499214) (lf 135252682408119) (lf 135252682408119)) (node (lf 16712016041) (lf 15838576690) (lf 16712016041) (lf 16712016041)) (lf 3342661)) (node (node (lf 14295670937) (lf 8559928836122088685576) (lf 14295670937) (lf 14295670937)) (node (lf 12819325103) (lf 1071939182068842518) (lf 12819325103) (lf 12819325103)) (node (lf 16846315731) (lf 129749620441138) (lf 16846315731) (lf 16846315731)) (lf 3252619)) (node (node (lf 10537361549) (lf 693631311784656908) (lf 10537361549) (lf 10537361549)) (node (lf 59928551710789) (lf 1098962979258974234) (lf 59928551710789) (lf 59928551710789)) (lf 9372081034555501134010) (lf 954852741669879836)) (node (node (lf 1433647) (lf 84671925010446) (lf 1433647) (lf 1433647)) (node (lf 65427317907479) (lf 1071972167417741348) (lf 65427317907479) (lf 65427317907479)) (lf 3211543) (lf 918836589504331834))) (node (node (node (lf 86321394720907) (lf 78070291898382) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622761) (lf 7305604289999667413014) (lf 12416622761) (lf 12416622761)) (node (lf 68726792478765) (lf 127556637229126) (lf 68726792478765) (lf 68726792478765)) (lf 3162451)) (node (node (lf 100615985504407) (lf 8781343808202534502408) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515697) (lf 10335059994) (lf 1515697) (lf 1515697)) (node (lf 1117027414004367540) (lf 9076689904751377694788) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3473789)) (node (node (lf 104464276209806) (lf 1098955282677284876) (lf 104464276209806) (lf 104464276209806)) (node (lf 43435743043599) (lf 3355754532) (lf 43435743043599) (lf 43435743043599)) (lf 69827243729007) (lf 981891931754414110)) (node (node (lf 3288719401) (lf 1125977980355772430) (lf 3288719401) (lf 3288719401)) (node (lf 8120901657) (lf 15972810790) (lf 8120901657) (lf 8120901657)) (lf 3473693) (lf 1135019267223158860)))) (node (node (node (node (lf 4630585349) (lf 1117024657037197379) (lf 4630585349) (lf 4630585349)) (node (lf 1378133375436873762) (lf 135249460641806) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 2072789) (lf 945864778902454310) (lf 2072789) (lf 2072789)) (lf 3522861)) (node (node (lf 9961593097067841052682) (lf 13288611910) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1548349) (lf 1125982378402299926) (lf 1548349) (lf 1548349)) (node (lf 140203907735759) (lf 130857453863016) (lf 140203907735759) (lf 140203907735759)) (lf 3195235)) (node (node (lf 50031738724379) (lf 127552476479496) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468220762757849154) (lf 108861986488346) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 66528306077785) (lf 1126008766681661510) (lf 66528306077785) (lf 66528306077785)) (lf 981891930814890000)) (node (node (lf 26940786663461) (lf 8560181039900245147660) (lf 26940786663461) (lf 26940786663461)) (node (lf 981902380739748034) (lf 16778215460) (lf 981902380739748034) (lf 981902380739748034)) (lf 3227907) (lf 981879287706239020))) (node (node (node (lf 1138699) (lf 6862891440528599253016) (lf 1138699) (lf 1138699)) (node (lf 65424767508519) (lf 9002893891570336563214) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925283) (lf 1126029657402867750) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 82209907429036952849072140) (lf 630578717038575624) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 1071939182068645910) (lf 12685058205) (lf 12685058205)) (node (lf 132507192107241) (lf 945863679390810162) (lf 132507192107241) (lf 132507192107241)) (lf 3309935)) (node (node (lf 981871590655615114) (lf 9224317867551502254088) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 50032947060747) (lf 1125984577425653786) (lf 50032947060747) (lf 50032947060747)) (node (lf 69827243499579) (lf 1126034055449444426) (lf 69827243499579) (lf 69827243499579)) (lf 734173611149213724)) (node (node (lf 1044936280432255112) (lf 675618011981463566) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 16443416787) (lf 108856617779236) (lf 16443416787) (lf 16443416787)) (lf 3358987) (lf 981891933230809140))) (node (node (node (lf 42333143932939) (lf 6863008549512073887796) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825655861) (lf 9224416950041839468558) (lf 3825655861) (lf 3825655861)) (node (lf 8255283307) (lf 16778215474) (lf 8255283307) (lf 8255283307)) (lf 3260743)) (node (node (lf 116560313417880) (lf 82472499068936) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819292319) (lf 8781596017478249103382) (lf 12819292319) (lf 12819292319)) (node (lf 68727597867061) (lf 1071972167417741362) (lf 68727597867061) (lf 68727597867061)) (lf 3408249)) (node (node (lf 1548445) (lf 8707556834106585333772) (lf 1548445) (lf 1548445)) (node (lf 44535388872717) (lf 9002956948562189631514) (lf 44535388872717) (lf 44535388872717)) (lf 68727732084845) (lf 1080971123422527516)) (node (node (lf 61027123585063) (lf 9224065669270903930894) (lf 61027123585063) (lf 61027123585063)) (node (lf 118211661586583) (lf 1108015258624950308) (lf 118211661586583) (lf 118211661586583)) (lf 3326231) (lf 981891933633462330))) (node (node (node (lf 112710479126669) (lf 10335035418) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622825) (lf 9224065673668950442006) (lf 16711622825) (lf 16711622825)) (node (lf 62129722466349) (lf 135253218738246) (lf 62129722466349) (lf 62129722466349)) (lf 3293523)) (node (node (lf 100066162573463) (lf 9127100424) (lf 100066162573463) (lf 100066162573463)) (node (lf 614467) (lf 84667361689626) (lf 614467) (lf 614467)) (node (lf 69827109511255) (lf 1126007667170033732) (lf 69827109511255) (lf 69827109511255)) (lf 3383707)) (node (node (lf 270361) (lf 9395847180) (lf 270361) (lf 270361)) (node (lf 131405532684431) (lf 115454224154660) (lf 131405532684431) (lf 131405532684431)) (lf 140204578889967) (lf 837761900606865448)) (node (node (lf 3288702993) (lf 78070291939342) (lf 3288702993) (lf 3288702993)) (node (lf 52232909905947) (lf 107756703334438) (lf 52232909905947) (lf 52232909905947)) (lf 3195173) (lf 981897979403911246)))) (node (node (node (node (lf 1122313) (lf 1144046255204073539) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 78070292037646) (lf 33538661834789) (lf 33538661834789)) (node (lf 2072733) (lf 1126008766681628710) (lf 2072733) (lf 2072733)) (lf 3195187)) (node (node (lf 96217938927759) (lf 15570108449) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107771) (lf 10066935830) (lf 8389107771) (lf 8389107771)) (node (lf 1144046262788374734) (lf 130857722298476) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3342691)) (node (node (lf 50031738707979) (lf 135249057988616) (lf 50031738707979) (lf 50031738707979)) (node (lf 13356277897) (lf 129752707727386) (lf 13356277897) (lf 13356277897)) (node (lf 136905775554793) (lf 9224434995226674561094) (lf 136905775554793) (lf 136905775554793)) (lf 878287699444989976)) (node (node (lf 57727649128487) (lf 945832893065281548) (lf 57727649128487) (lf 57727649128487)) (node (lf 1744981) (lf 130849266090020) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 1116987273641484332))) (node (node (node (lf 1812062219) (lf 6862900447727854010392) (lf 1812062219) (lf 1812062219)) (node (lf 65424633258007) (lf 9076689875064563744782) (lf 65424633258007) (lf 65424633258007)) (node (lf 1908841) (lf 1108019656671526950) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 97316511015053) (lf 7231754255613330292744) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564735) (lf 882787995303313430) (lf 1564735) (lf 1564735)) (node (lf 132507124990128) (lf 1107993268392067122) (lf 132507124990128) (lf 132507124990128)) (lf 3482023)) (node (node (lf 1286173) (lf 639588115316588556) (lf 1286173) (lf 1286173)) (node (lf 58829174300683) (lf 8560172040397571784730) (lf 58829174300683) (lf 58829174300683)) (node (lf 13946306041455445753914) (lf 9076870056433054236754) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 783715955829489692)) (node (node (lf 59926403915789) (lf 7305586271203111387150) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416773) (lf 115454224449572) (lf 16443416773) (lf 16443416773)) (lf 3211535) (lf 837769597188259894))) (node (node (node (lf 42333143965709) (lf 74769341095944) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639449) (lf 9003083042754686468110) (lf 3825639449) (lf 3825639449)) (node (lf 8255266891) (lf 127556503011396) (lf 8255266891) (lf 8255266891)) (lf 3195211)) (node (node (lf 30238650343447) (lf 693629111821877256) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325151) (lf 8781713111068560949270) (lf 17114325151) (lf 17114325151)) (node (lf 1675407239156768820) (lf 1126029657402867762) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3219847)) (node (node (lf 86441664369572614550798350) (lf 882782497342259212) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15906480325) (lf 9224416956638909235226) (lf 15906480325) (lf 15906480325)) (lf 14020102025498824900668) (lf 756694358199435294)) (node (node (lf 131403519221903) (lf 882783596853886990) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211594469526) (lf 1126035154961088548) (lf 118211594469526) (lf 118211594469526)) (lf 3195163) (lf 1144016570873266234))) (node (node (node (lf 918820095555379338) (lf 1071941381091762202) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 33539064487963) (lf 891795194289356822) (lf 33539064487963) (lf 33539064487963)) (node (lf 132507057627309) (lf 15838576714) (lf 132507057627309) (lf 132507057627309)) (lf 3359063)) (node (node (lf 1253401) (lf 1125974681820889096) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 1071941381091786778) (lf 1728707) (lf 1728707)) (node (lf 1684415537855774774) (lf 9076861041537218084932) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 112161125400643)) (node (node (lf 319523) (lf 130851279847436) (lf 319523) (lf 319523)) (node (lf 130855776862350) (lf 135247849373732) (lf 130855776862350) (lf 130855776862350)) (lf 140204511772910) (lf 981877088682983464)) (node (node (lf 11879702697) (lf 1098956382188912654) (lf 11879702697) (lf 11879702697)) (node (lf 67626072629275) (lf 129749620244518) (lf 67626072629275) (lf 67626072629275)) (lf 3326245) (lf 981901280086278228))))) (node (node (node (node (node (lf 286725) (lf 1080983768276009050) (lf 286725) (lf 286725)) (node (lf 16174686381) (lf 108861181181966) (lf 16174686381) (lf 16174686381)) (node (lf 138003407855771) (lf 107757106135078) (lf 138003407855771) (lf 138003407855771)) (lf 3309863)) (node (node (lf 25840603766799) (lf 1056806) (lf 25840603766799) (lf 25840603766799)) (node (lf 11585104751533025091610) (lf 10066640918) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1957999) (lf 127557442535506) (lf 1957999) (lf 1957999)) (lf 3375457)) (node (node (lf 101715094462601) (lf 1107960283042988040) (lf 101715094462601) (lf 101715094462601)) (node (lf 1459212463387459588) (lf 891797393312628762) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1144050661371822294) (lf 9224480030123436720196) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 756694357259911184)) (node (node (lf 10773132748219717271556) (lf 76970780409868) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1728595) (lf 606244) (lf 1728595) (lf 1728595)) (lf 1056893) (lf 810742501865848876))) (node (node (node (lf 1188972293469052932) (lf 5829855753602429288464) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11363716799950966136868) (lf 1098956382189010958) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6376054863) (lf 134148203823142) (lf 6376054863) (lf 6376054863)) (lf 3391797)) (node (node (lf 783713206245908618) (lf 16375619700) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107757) (lf 134150485868566) (lf 8389107757) (lf 8389107757)) (node (lf 62129856946281) (lf 135255903092846) (lf 62129856946281) (lf 62129856946281)) (lf 3457387)) (node (node (lf 87421711769739) (lf 9076680864566774104072) (lf 87421711769739) (lf 87421711769739)) (node (lf 127556637982856) (lf 882790193923768346) (lf 127556637982856) (lf 127556637982856)) (node (lf 136905574121656) (lf 1071972167417741386) (lf 136905574121656) (lf 136905574121656)) (lf 819744752580083736)) (node (node (lf 89464347826477860678565896) (lf 8707809035685718540300) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1531287650886656082) (lf 107757106135076) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3547567) (lf 927848737299611694))) (node (node (node (lf 10403029131) (lf 6715398556030482104350) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669463) (lf 1107963581578166286) (lf 135802102669463) (lf 135802102669463)) (node (lf 16712081641) (lf 606258) (lf 16712081641) (lf 16712081641)) (lf 3227973)) (node (node (lf 96766755192968) (lf 639585916427550728) (lf 96766755192968) (lf 96766755192968)) (node (lf 4228309039) (lf 7748524306153106620438) (lf 4228309039) (lf 4228309039)) (node (lf 16443662547) (lf 1107994367903711282) (lf 16443662547) (lf 16443662547)) (lf 3309941)) (node (node (lf 12684861595) (lf 693631310845132812) (lf 12684861595) (lf 12684861595)) (node (lf 1679437) (lf 9002902905366661087258) (lf 1679437) (lf 1679437)) (node (lf 140204713140411) (lf 9224480052113669275756) (lf 140204713140411) (lf 140204713140411)) (lf 837759151358033948)) (node (node (lf 129754989985965) (lf 9076473702282449567758) (lf 129754989985965) (lf 129754989985965)) (node (lf 65426781003847) (lf 135247849668644) (lf 65426781003847) (lf 65426781003847)) (lf 3457297) (lf 963877534855512118))) (node (node (node (lf 81000833945388945089052676) (lf 9396297740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416639145) (lf 693636808403271702) (lf 12416639145) (lf 12416639145)) (node (lf 1941613) (lf 137452107808836) (lf 1941613) (lf 1941613)) (lf 3391821)) (node (node (lf 10256777044239291973655) (lf 7748326140072920563720) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1564849) (lf 9076897045045469675542) (lf 1564849) (lf 1564849)) (node (lf 139104664330421) (lf 1126035154961088562) (lf 139104664330421) (lf 139104664330421)) (lf 3391869)) (node (node (lf 855771350710796430) (lf 9395552268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1695823) (lf 9224443978236673507354) (lf 1695823) (lf 1695823)) (lf 16980549869) (lf 918823944785068062)) (node (node (lf 130854635823246) (lf 1071934784022020110) (lf 130854635823246) (lf 130854635823246)) (node (lf 5973401625) (lf 14093533222) (lf 5973401625) (lf 5973401625)) (lf 3375389) (lf 1080976071694614604)))) (node (node (node (node (lf 13020446858) (lf 1135026963804553306) (lf 13020446858) (lf 13020446858)) (node (lf 32439284441139) (lf 129751902421006) (lf 32439284441139) (lf 32439284441139)) (node (lf 2072795) (lf 1107993268392067110) (lf 2072795) (lf 2072795)) (lf 3391789)) (node (node (lf 43432789794827) (lf 13153894433) (lf 43432789794827) (lf 43432789794827)) (node (lf 137451705696443) (lf 1044917583901671446) (lf 137451705696443) (lf 137451705696443)) (node (lf 61030076637231) (lf 135254024044626) (lf 61030076637231) (lf 61030076637231)) (lf 3514795)) (node (node (lf 32437673631771) (lf 108860778528776) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630279) (lf 1125984577425555482) (lf 1630279) (lf 1630279)) (node (lf 1144050111280234678) (lf 1071965570347909190) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 927848735286345744)) (node (node (lf 1324087979945549858) (lf 8707745985290935238668) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1522266157712302146) (lf 15972810788) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3187075) (lf 918841537910636588))) (node (node (node (lf 11342585993) (lf 9150341744470226436112) (lf 11342585993) (lf 11342585993)) (node (lf 1499191) (lf 8560172033800502018062) (lf 1499191) (lf 1499191)) (node (lf 194620672196642) (lf 1108000964973576230) (lf 194620672196642) (lf 194620672196642)) (lf 3391803)) (node (node (lf 1187857) (lf 115457378631754) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 891795194289471510) (lf 12685107357) (lf 12685107357)) (node (lf 111225898279995991998988336) (lf 137455463252086) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3211631)) (node (node (lf 120407194820747) (lf 945830694042025992) (lf 120407194820747) (lf 120407194820747)) (node (lf 58829174317131) (lf 1062934181702942746) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727732002875) (lf 1099008059235991626) (lf 68727732002875) (lf 68727732002875)) (lf 981874339165716504)) (node (node (lf 127555698294953) (lf 9224434963340837355532) (lf 127555698294953) (lf 127555698294953)) (node (lf 1745107) (lf 1071964470836232228) (lf 1745107) (lf 1745107)) (lf 3260681) (lf 837768497676632116))) (node (node (node (lf 24740152582155) (lf 9371783745845017919518) (lf 24740152582155) (lf 24740152582155)) (node (lf 135252279746710) (lf 8781695092272004923406) (lf 135252279746710) (lf 135252279746710)) (node (lf 136355549880488) (lf 15972810802) (lf 136355549880488) (lf 136355549880488)) (lf 3162439)) (node (node (lf 14295670941) (lf 9002650693891923230728) (lf 14295670941) (lf 14295670941)) (node (lf 12819325087) (lf 1098960780235718678) (lf 12819325087) (lf 12819325087)) (node (lf 1126035163149394130) (lf 130849266286642) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3277175)) (node (node (lf 12684861595) (lf 7231817308207136849932) (lf 12684861595) (lf 12684861595)) (node (lf 42336231399437) (lf 1125984577425850394) (lf 42336231399437) (lf 42336231399437)) (lf 9298289549712696230074) (lf 963859940924637212)) (node (node (lf 26941189316623) (lf 7748326143371455447054) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 1108000964973576228) (lf 65426780905495) (lf 65426780905495)) (lf 3227927) (lf 954865386523361338))) (node (node (node (lf 112710479093899) (lf 78073983221774) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622745) (lf 8559982887014198624278) (lf 12416622745) (lf 12416622745)) (node (lf 59930564993069) (lf 129755660517446) (lf 59930564993069) (lf 59930564993069)) (lf 3195219)) (node (node (lf 118208171548823) (lf 9002704737087451774984) (lf 118208171548823) (lf 118208171548823)) (node (lf 104466222612656) (lf 84665751076890) (lf 104466222612656) (lf 104466222612656)) (node (lf 1135041812513849524) (lf 945863679390859332) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3506557)) (node (node (lf 104464276177038) (lf 9395650572) (lf 104464276177038) (lf 104464276177038)) (node (lf 52232104534031) (lf 107756703236132) (lf 52232104534031) (lf 52232104534031)) (lf 115457138711704186634616894) (lf 1134996726899245086)) (node (node (lf 3288719377) (lf 9529769998) (lf 3288719377) (lf 3288719377)) (node (lf 1794139) (lf 16375513126) (lf 1794139) (lf 1794139)) (lf 3490077) (lf 1135019264605519939)))) (node (node (node (node (lf 2483134469) (lf 1135039058432458864) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 137448483930126) (lf 1482805) (lf 1482805)) (node (lf 1745053) (lf 1071965570347876390) (lf 1745053) (lf 1745053)) (lf 3359023)) (node (node (lf 9961593105863934074890) (lf 606241) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094124085) (lf 10066739222) (lf 4094124085) (lf 4094124085)) (node (lf 140203907735727) (lf 134155988795496) (lf 140203907735727) (lf 140203907735727)) (lf 3228003)) (node (node (lf 32437673615371) (lf 129751499767816) (lf 32437673615371) (lf 32437673615371)) (node (lf 14430101703) (lf 10335371290) (lf 14430101703) (lf 14430101703)) (node (lf 113643749955258445950812216) (lf 9076743949046417866822) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1134996725959720976)) (node (node (lf 31338833174565) (lf 8707754992490189996044) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089988771796639938) (lf 107756703334436) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3252619) (lf 981891932693938220))) (node (node (node (lf 1006739467) (lf 8043483061248158040088) (lf 1006739467) (lf 1006739467)) (node (lf 34638307680295) (lf 9076680867865308987406) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990851) (lf 1099009158747635750) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 82209907429036952849072136) (lf 630578717172793352) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 1107967979624480790) (lf 16980091061) (lf 16980091061)) (node (lf 132507192107185) (lf 1044942872669356082) (lf 132507192107185) (lf 132507192107185)) (lf 3342703)) (node (node (lf 981886983952629915) (lf 9224434961141814099976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 58829040082955) (lf 7305793443383040573466) (lf 58829040082955) (lf 58829040082955)) (node (lf 67627146502203) (lf 1126035154961088586) (lf 67627146502203) (lf 67627146502203)) (lf 756694358065217564)) (node (node (lf 1417261) (lf 82472901722126) (lf 1417261) (lf 1417261)) (node (lf 16443416773) (lf 945864778902454308) (lf 16443416773) (lf 16443416773)) (lf 3178765) (lf 1080962877555081268))) (node (node (node (lf 42334217674763) (lf 9371765743541136310324) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825655849) (lf 8781713106670514438158) (lf 3825655849) (lf 3825655849)) (node (lf 7315742795) (lf 108864805060676) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 14228553880) (lf 675614714251886600) (lf 14228553880) (lf 14228553880)) (node (lf 17114325175) (lf 9076743922658138800150) (lf 17114325175) (lf 17114325175)) (node (lf 66528305913909) (lf 1108000964973576242) (lf 66528305913909) (lf 66528305913909)) (lf 3424633)) (node (node (lf 1302559) (lf 9002704739286475030540) (lf 1302559) (lf 1302559)) (node (lf 59928551661581) (lf 9224317877447106904090) (lf 59928551661581) (lf 59928551661581)) (lf 14020102025499227619436) (lf 1116982328255512604)) (node (node (lf 61026049777679) (lf 78067876003854) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164759) (lf 1126029657402867748) (lf 135804116164759) (lf 135804116164759)) (lf 3408153) (lf 1080966176089964602))) (node (node (node (lf 112711552868493) (lf 10335821850) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622809) (lf 82465922514966) (lf 16711622809) (lf 16711622809)) (node (lf 68726792233005) (lf 137452242026566) (lf 68726792233005) (lf 68726792233005)) (lf 3342675)) (node (node (lf 117658348617879) (lf 882780298319003656) (lf 117658348617879) (lf 117658348617879)) (node (lf 680003) (lf 945840589646364698) (lf 680003) (lf 680003)) (node (lf 66528440148023) (lf 9076743947946906239044) (lf 66528440148023) (lf 66528440148023)) (lf 3408255)) (node (node (lf 270353) (lf 115458116829196) (lf 270353) (lf 270353)) (node (lf 15973605574) (lf 129749620146212) (lf 15973605574) (lf 15973605574)) (lf 140204578889919) (lf 918826693899681832)) (node (node (lf 7583703085) (lf 945833992576614414) (lf 7583703085) (lf 7583703085)) (node (lf 67626072694859) (lf 108856349179942) (lf 67626072694859) (lf 67626072694859)) (lf 3227941) (lf 1135020366734786638)))) (node (node (node (node (lf 22541129293829) (lf 1135043456478969976) (lf 22541129293829) (lf 22541129293829)) (node (lf 64324987412517) (lf 945833992576712718) (lf 64324987412517) (lf 64324987412517)) (node (lf 1135026967093543068) (lf 115454224449574) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3227955)) (node (node (lf 113810124972175) (lf 15570313320) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094074925) (lf 115458787917846) (lf 4094074925) (lf 4094074925)) (node (lf 1144046262788374702) (lf 134156257230956) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3178857)) (node (node (lf 10404224882845128286218) (lf 137448081276936) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 15637995657) (lf 130852219371546) (lf 15637995657) (lf 15637995657)) (node (lf 136905775456441) (lf 9076897071433748742214) (lf 136905775456441) (lf 136905775456441)) (lf 734173610880778264)) (node (node (lf 57728185999399) (lf 1062926485121744908) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933972369477) (lf 134148203626532) (lf 48933972369477) (lf 48933972369477)) (lf 3326211) (lf 1135001675037114412))) (node (node (node (lf 5033287691) (lf 6715371531134182948888) (lf 5033287691) (lf 5033287691)) (node (lf 34638307581975) (lf 9224263827654508593166) (lf 34638307581975) (lf 34638307581975)) (node (lf 197920146980969) (lf 1126034055449444390) (lf 197920146980969) (lf 197920146980969)) (lf 3522881)) (node (node (lf 97316511015049) (lf 7305541231908302716936) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228341815) (lf 8781532967083465801750) (lf 4228341815) (lf 4228341815)) (node (lf 132507124957360) (lf 1126007667169984562) (lf 132507124957360) (lf 132507124957360)) (lf 3506545)) (node (node (lf 1279055281669775386) (lf 78074720927756) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 58829979607051) (lf 8707745992987516633114) (lf 58829979607051) (lf 58829979607051)) (node (lf 13946297033705294348346) (lf 9224435013918372233320) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 878297595318222876)) (node (node (lf 11068532865974057410572) (lf 675618014397382670) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1761367) (lf 127550328750116) (lf 1761367) (lf 1761367)) (lf 3244303) (lf 918834390481076278))) (node (node (node (lf 42334217707533) (lf 9127075848) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639541) (lf 9224443971639603740686) (lf 8120639541) (lf 8120639541)) (node (lf 13355992209000642732106) (lf 129755526299716) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3244363)) (node (node (lf 47832447000599) (lf 84671522357256) (lf 47832447000599) (lf 47832447000599)) (node (lf 499769) (lf 9224434968838395494422) (lf 499769) (lf 499769)) (node (lf 1675405039931916340) (lf 1099009158747635762) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3244411)) (node (node (lf 86441664369572614550765582) (lf 891789696731217932) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13758931085) (lf 8781713113267584204826) (lf 13758931085) (lf 13758931085)) (lf 139105067245805) (lf 774708756708950046)) (node (node (lf 131404458745999) (lf 78070291922958) (lf 131404458745999) (lf 131404458745999)) (node (lf 135254360342678) (lf 409638) (lf 135254360342678) (lf 135254360342678)) (lf 3244315) (lf 954875282128011340))) (node (node (node (lf 918828891648401546) (lf 294945) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 67624059232307) (lf 82468338434070) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135039063399416012) (lf 15972810826) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3539287)) (node (node (lf 10330573028833030774806) (lf 9127116808) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1613893) (lf 1098962979258662938) (lf 1613893) (lf 1613893)) (node (lf 140204444672215) (lf 9224434994127162933316) (lf 140204444672215) (lf 140204444672215)) (lf 734170311808974864)) (node (node (lf 417827) (lf 134149814779916) (lf 417827) (lf 417827)) (node (lf 5436465229) (lf 137447141064740) (lf 5436465229) (lf 5436465229)) (lf 140204511772862) (lf 981891932425502760)) (node (node (lf 11879702673) (lf 1107963581577871374) (lf 11879702673) (lf 11879702673)) (node (lf 12765696389844702937114) (lf 130849266090022) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162407) (lf 1135023665269669972))))) (node (node (node (node (node (lf 1161964990027087876) (lf 1080983770423492698) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 11879653521) (lf 9530064910) (lf 11879653521) (lf 11879653521)) (node (lf 137453652033690) (lf 945863679390810150) (lf 137453652033690) (lf 137453652033690)) (lf 3326247)) (node (node (lf 43432789811215) (lf 127550328455201) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001394393243) (lf 891795194289373206) (lf 138001394393243) (lf 138001394393243)) (node (lf 69826572574827) (lf 129756465823826) (lf 69826572574827) (lf 69826572574827)) (lf 3408225)) (node (node (lf 12416393353) (lf 1125974681820905480) (lf 12416393353) (lf 12416393353)) (node (lf 11953868503918561476612) (lf 84667361706010) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1144050661371822262) (lf 945864778902487110) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 774708755769425936)) (node (node (lf 10773132750418740527108) (lf 1062926485121548300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50033618231379) (lf 14093533220) (lf 50033618231379) (lf 50033618231379)) (lf 1056889) (lf 819749701120606252))) (node (node (node (lf 1188972293469110281) (lf 6641512492847125954576) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16443187381) (lf 1107963581577969678) (lf 16443187381) (lf 16443187381)) (node (lf 8523604055) (lf 135247849668646) (lf 8523604055) (lf 8523604055)) (lf 3424565)) (node (node (lf 927828394321764490) (lf 16509747233) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107741) (lf 135249997512726) (lf 8389107741) (lf 8389107741)) (node (lf 62129722695761) (lf 137454926381166) (lf 62129722695761) (lf 62129722695761)) (lf 3178861)) (node (node (lf 102815008792731) (lf 9224254817156718952456) (lf 102815008792731) (lf 102815008792731)) (node (lf 15570878600) (lf 891797393312727066) (lf 15570878600) (lf 15570878600)) (node (lf 2056315) (lf 1098993765584617546) (lf 2056315) (lf 2056315)) (lf 837759151089598488)) (node (node (lf 128104984289417) (lf 8707908114877520871436) (lf 128104984289417) (lf 128104984289417)) (node (lf 1531287650886656068) (lf 945863679390810148) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3178761) (lf 963877534318641198))) (node (node (node (lf 10403045515) (lf 6863008537417445982238) (lf 10403045515) (lf 10403045515)) (node (lf 135802505322647) (lf 1125977980356083726) (lf 135802505322647) (lf 135802505322647)) (node (lf 136905372803241) (lf 14093533234) (lf 136905372803241) (lf 136905372803241)) (lf 3260741)) (node (node (lf 96766755176584) (lf 78074452492296) (lf 96766755176584) (lf 96766755176584)) (node (lf 8523341855) (lf 9076689879462610255894) (lf 8523341855) (lf 8523341855)) (node (lf 16846348531) (lf 1126008766681628722) (lf 16846348531) (lf 16846348531)) (lf 3342709)) (node (node (lf 1286299) (lf 693631310979350540) (lf 1286299) (lf 1286299)) (node (lf 44535388921925) (lf 9224263834251578359834) (lf 44535388921925) (lf 44535388921925)) (node (lf 140204578660539) (lf 9224471046013926146158) (lf 140204578660539) (lf 140204578660539)) (lf 918823944650850332)) (node (node (lf 129754184654988) (lf 9224047654872394416142) (lf 129754184654988) (lf 129754184654988)) (node (lf 47834326425623) (lf 137447141359652) (lf 47834326425623) (lf 47834326425623)) (lf 3490065) (lf 981884785264377910))) (node (node (node (lf 81000834017446539126980612) (lf 9529729038) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416639129) (lf 84672461881366) (lf 12416639129) (lf 12416639129)) (node (lf 62129722712141) (lf 13288161350) (lf 62129722712141) (lf 62129722712141)) (lf 3457357)) (node (node (lf 1252047979033067543) (lf 8559982879317617229832) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548473) (lf 9224470997635414523926) (lf 1548473) (lf 1548473)) (node (lf 1135043461982863572) (lf 891820483325509700) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3416479)) (node (node (lf 87421510402190) (lf 882782497342275596) (lf 87421510402190) (lf 87421510402190)) (node (lf 52232104534087) (lf 9224470999834437779482) (lf 52232104534087) (lf 52232104534087)) (lf 1139548161054703804) (lf 963877533244899358)) (node (node (lf 1450033) (lf 1098956382188896270) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 15570108454) (lf 8120901717) (lf 8120901717)) (lf 3391773) (lf 1117004868713644108)))) (node (node (node (node (lf 872488965) (lf 1135026961187029059) (lf 872488965) (lf 872488965)) (node (lf 1378131176279400482) (lf 130851414065166) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1794205) (lf 1126007667169984550) (lf 1794205) (lf 1794205)) (lf 3440941)) (node (node (lf 43433863536651) (lf 13154394180) (lf 43433863536651) (lf 43433863536651)) (node (lf 137451571470490) (lf 1071939182068547606) (lf 137451571470490) (lf 137451571470490)) (node (lf 13503521126143666798638) (lf 137453047332946) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539297)) (node (node (lf 50029859676187) (lf 9127411720) (lf 50029859676187) (lf 50029859676187)) (node (lf 179225630400578) (lf 10335174682) (lf 179225630400578) (lf 179225630400578)) (node (lf 2039929) (lf 1098987168514785350) (lf 2039929) (lf 2039929)) (lf 963877532305375248)) (node (node (lf 1324087980348203042) (lf 9076680866765797359628) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1522266157846519874) (lf 16375513124) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3195139) (lf 954857689941966892))) (node (node (node (lf 11342651529) (lf 6862963493724590800912) (lf 11342651529) (lf 11342651529)) (node (lf 31339772796967) (lf 8707745986390446866446) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 1126015363751493670) (lf 1990891) (lf 1990891)) (lf 3473723)) (node (node (lf 9346855575561) (lf 1108000964973576225) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091067) (lf 82468338548758) (lf 16980091067) (lf 16980091067)) (node (lf 111225898279995991730552880) (lf 891820483057057842) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3244399)) (node (node (lf 120409073901723) (lf 1044909887320571912) (lf 120409073901723) (lf 120409073901723)) (node (lf 43435877294091) (lf 1071941381091901466) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727731871803) (lf 1126030756914511946) (lf 68727731871803) (lf 68727731871803)) (lf 981891931351760920)) (node (node (lf 127555161366664) (lf 5682272792713718054926) (lf 127555161366664) (lf 127555161366664)) (node (lf 134704470319301) (lf 1107993268392067108) (lf 134704470319301) (lf 134704470319301)) (lf 3293449) (lf 918833290969448500))) (node (node (node (lf 42332338626571) (lf 8043618178033072422952) (lf 42332338626571) (lf 42332338626571)) (node (lf 135252682399894) (lf 9003056021156922195982) (lf 135252682399894) (lf 135252682399894)) (node (lf 1925227) (lf 16375513138) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 12080873624) (lf 9076437670186895654920) (lf 12080873624) (lf 12080873624)) (node (lf 17114325179) (lf 1107967979624677398) (lf 17114325179) (lf 17114325179)) (node (lf 2007157) (lf 135247849668658) (lf 2007157) (lf 2007157)) (lf 3309943)) (node (node (lf 12684861581) (lf 7748326142271943819276) (lf 12684861581) (lf 12684861581)) (node (lf 59928551710733) (lf 8560235090792355086362) (lf 59928551710733) (lf 59928551710733)) (lf 9372076526007534436538) (lf 981874339434151964)) (node (node (lf 61026184060967) (lf 8559982882616152113166) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215052822) (lf 1126015363751493668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277079) (lf 963872585778118714))) (node (node (node (lf 112711552835723) (lf 1107963582316724238) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711622837) (lf 8781343815899115896854) (lf 16711622837) (lf 16711622837)) (node (lf 68727060930637) (lf 130855172161606) (lf 68727060930637) (lf 68727060930637)) (lf 3227987)) (node (node (lf 118209782161559) (lf 9224065665972369047560) (lf 118209782161559) (lf 118209782161559)) (node (lf 565315) (lf 882790193923653658) (lf 565315) (lf 565315)) (node (lf 1135043461982617780) (lf 1062957271447322692) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3539325)) (node (node (lf 270367) (lf 107761535320076) (lf 270367) (lf 270367)) (node (lf 61028197556239) (lf 108856349081636) (lf 61028197556239) (lf 61028197556239)) (lf 115457138711704186097745982) (lf 774711505823563816)) (node (node (lf 7583703087) (lf 78068681326606) (lf 7583703087) (lf 7583703087)) (node (lf 52232909905995) (lf 16509747238) (lf 52232909905995) (lf 52232909905995)) (lf 3359007) (lf 1144026466477916236)))) (node (node (node (node (lf 4630618117) (lf 1135039055815114819) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 882783596854001678) (lf 31339638579237) (lf 31339638579237)) (node (lf 2072781) (lf 1098987168514752550) (lf 2072781) (lf 2072781)) (lf 3457327)) (node (node (lf 9961593105864873598986) (lf 1056842) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124077) (lf 107762206408726) (lf 4094124077) (lf 4094124077)) (node (lf 140203773485263) (lf 135255500439656) (lf 140203773485263) (lf 140203773485263)) (lf 3260771)) (node (node (lf 50029859659787) (lf 130851011411976) (lf 50029859659787) (lf 50029859659787)) (node (lf 117661570228418) (lf 115459056353306) (lf 117661570228418) (lf 117661570228418)) (node (lf 113643749955258445145505848) (lf 9076843028238220197958) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1135014318145765392)) (node (node (lf 22542605918217) (lf 9002902897670079692812) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970819895490) (lf 4966465572) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3260675) (lf 1080958479508570156))) (node (node (node (lf 1812045835) (lf 9297861658262689251352) (lf 1812045835) (lf 1812045835)) (node (lf 30239992635415) (lf 9224254820455253835790) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990819) (lf 1108016358136594470) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 82209907429036952849055752) (lf 76974940848136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 1125982378402398230) (lf 12684992669) (lf 12684992669)) (node (lf 132507192074417) (lf 1071964470836232242) (lf 132507192074417) (lf 132507192074417)) (lf 3408241)) (node (node (lf 981886983818403978) (lf 9224470989938833129480) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 58829979639883) (lf 882790194326568986) (lf 58829979639883) (lf 58829979639883)) (node (lf 13946306041455445885018) (lf 8781713144053909782610) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 878294296783290396)) (node (node (lf 26941055082509) (lf 675618012786769934) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745093) (lf 1107994367903711268) (lf 1745093) (lf 1745093)) (lf 3244301) (lf 1135006073083625524))) (node (node (node (lf 15944059559941) (lf 8043708256622689763380) (lf 15944059559941) (lf 15944059559941)) (node (lf 8120639543) (lf 9003074035555431710734) (lf 8120639543) (lf 8120639543)) (node (lf 8255299691) (lf 13153943620) (lf 8255299691) (lf 8255299691)) (lf 3342663)) (node (node (lf 14228553884) (lf 9076473698983914684424) (lf 14228553884) (lf 14228553884)) (node (lf 12819226783) (lf 8781695096670051434518) (lf 12819226783) (lf 12819226783)) (node (lf 68727329169461) (lf 1126027458379579442) (lf 68727329169461) (lf 68727329169461)) (lf 3449251)) (node (node (lf 17044242358287) (lf 76968364376076) (lf 17044242358287) (lf 17044242358287)) (node (lf 12249124497688531386380) (lf 8707908122574102265882) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 14020102025499227619388) (lf 1134996726765027356)) (node (node (lf 11142328850567662002190) (lf 9529753614) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 135804116066455) (lf 1108016358136594468) (lf 135804116066455) (lf 135804116066455)) (lf 3424537) (lf 1116994973108994106))) (node (node (node (lf 112711552966797) (lf 84665751052314) (lf 112711552966797) (lf 112711552966797)) (node (lf 9150418326558640242840) (lf 10066624534) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 13429734148749316948012) (lf 14093533258) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3391829)) (node (node (lf 117659959230615) (lf 891787497707962376) (lf 117659959230615) (lf 117659959230615)) (node (lf 1614019) (lf 1044919782924910618) (lf 1614019) (lf 1614019)) (node (lf 1684415537923153974) (lf 9224317900536851087428) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 94568939282476)) (node (node (lf 1335331) (lf 127552744914956) (lf 1335331) (lf 1335331)) (node (lf 13893157006) (lf 130849265991716) (lf 13893157006) (lf 13893157006)) (lf 140204578824383) (lf 927833893154439208)) (node (node (lf 7583703057) (lf 1062927584633077774) (lf 7583703057) (lf 7583703057)) (node (lf 50033349713947) (lf 4966465574) (lf 50033349713947) (lf 50033349713947)) (lf 3260709) (lf 1135020364117164099)))) (node (node (node (node (lf 9740061028098951421956) (lf 1135043453861691459) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 64325255864357) (lf 1044913185855258638) (lf 64325255864357) (lf 64325255864357)) (node (lf 6376087639) (lf 127550328750118) (lf 6376087639) (lf 6376087639)) (lf 3277107)) (node (node (lf 113811198713999) (lf 15838576673) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074909) (lf 127553416003606) (lf 4094074909) (lf 4094074909)) (node (lf 1080995317913600174) (lf 135255768875116) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3211625)) (node (node (lf 10404368998033204142090) (lf 882780298319118344) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15637979273) (lf 134150754304026) (lf 15637979273) (lf 15637979273)) (node (lf 136905708437736) (lf 9224471024023693590598) (lf 136905708437736) (lf 136905708437736)) (lf 878288798956634136)) (node (node (lf 57727112241161) (lf 1098955282677579788) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327403610195) (lf 135247849472036) (lf 64327403610195) (lf 64327403610195)) (lf 3350935) (lf 1135001672419401772))) (node (node (node (lf 5033385995) (lf 9150404799263056248856) (lf 5033385995) (lf 5033385995)) (node (lf 65425170161703) (lf 945833992576909326) (lf 65425170161703) (lf 65425170161703)) (node (lf 1621361844068098088) (lf 1126035154961088550) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3547567)) (node (node (lf 97316510998665) (lf 9076428662987640897544) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341807) (lf 9076680872263355498518) (lf 4228341807) (lf 4228341807)) (node (lf 132506990739632) (lf 108856617779250) (lf 132506990739632) (lf 132506990739632)) (lf 3178869)) (node (node (lf 10478020867438799962124) (lf 8781289767206029213708) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 99740291179273090748661770) (lf 9002893898167406329882) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13946306040904549089338) (lf 9224471042715391262824) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 810737553593761820)) (node (node (lf 130304007577741) (lf 8559964868217642598414) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106587207) (lf 129749620441124) (lf 48934106587207) (lf 48934106587207)) (lf 3293455) (lf 927848737836482614))) (node (node (node (lf 24740957888517) (lf 9127862280) (lf 24740957888517) (lf 24740957888517)) (node (lf 8120639529) (lf 9076897040647423164430) (lf 8120639529) (lf 8120639529)) (node (lf 16040960235) (lf 130855037943876) (lf 16040960235) (lf 16040960235)) (lf 3260747)) (node (node (lf 47832447049751) (lf 693629112761401352) (lf 47832447049751) (lf 47832447049751)) (node (lf 96718788214909369626001440) (lf 9003083047152732979222) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1675407238955171892) (lf 1126030756914511922) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3277179)) (node (node (lf 87421577519247) (lf 76970780295180) (lf 87421577519247) (lf 87421577519247)) (node (lf 130305886822541) (lf 9003074042152501477402) (lf 130305886822541) (lf 130305886822541)) (lf 16980599029) (lf 819744752982736926)) (node (node (lf 104465417232526) (lf 945833992576598030) (lf 104465417232526) (lf 104465417232526)) (node (lf 135254360244374) (lf 13153894438) (lf 135254360244374) (lf 135254360244374)) (lf 3277083) (lf 963882483530252364))) (node (node (node (lf 918828892453707914) (lf 1056804) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638576115739) (lf 1071939182068531222) (lf 34638576115739) (lf 34638576115739)) (node (lf 1135039063399415980) (lf 16375513162) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3359067)) (node (node (lf 10330573028833030774792) (lf 882780298319020040) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 46734412128261) (lf 1125984577425539098) (lf 46734412128261) (lf 46734412128261)) (node (lf 140204444672183) (lf 9003083072441500418116) (lf 140204444672183) (lf 140204444672183)) (lf 878285499884830736)) (node (node (lf 29140078370853) (lf 135249326424076) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965261) (lf 409636) (lf 7583965261) (lf 7583965261)) (lf 140204511707326) (lf 1080956280485314600)) (node (node (lf 16174686383) (lf 1125977980355788814) (lf 16174686383) (lf 16174686383)) (node (lf 16846119123) (lf 135247849472038) (lf 16846119123) (lf 16846119123)) (lf 3211559) (lf 1135023662652096579))))) (node (node (node (node (node (lf 1335435) (lf 1117012565295038554) (lf 1335435) (lf 1335435)) (node (lf 16174686377) (lf 115458251046926) (lf 16174686377) (lf 16174686377)) (node (lf 1794261) (lf 1062957271447273510) (lf 1794261) (lf 1794261)) (lf 3408169)) (node (node (lf 43433863553039) (lf 409633) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001528610971) (lf 82468338450454) (lf 138001528610971) (lf 138001528610971)) (node (lf 69826572574767) (lf 130855977467986) (lf 69826572574767) (lf 69826572574767)) (lf 3440993)) (node (node (lf 101165338640520) (lf 9127215112) (lf 101165338640520) (lf 101165338640520)) (node (lf 14295867589) (lf 945840589646381082) (lf 14295867589) (lf 14295867589)) (node (lf 1117028513516011702) (lf 1044943972181033030) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 837759150552727568)) (node (node (lf 30239724216359) (lf 7305793435686459179020) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470404365078758056002) (lf 15570108452) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 1056881) (lf 837764099630121004))) (node (node (node (lf 92919001391241) (lf 7526956208386795044880) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443220149) (lf 1125977980355887118) (lf 16443220149) (lf 16443220149)) (node (lf 8523603999) (lf 137447141359654) (lf 8523603999) (lf 8523603999)) (lf 3359031)) (node (node (lf 927837190414786698) (lf 16778215457) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107381) (lf 137449020801046) (lf 12685107381) (lf 12685107381)) (node (lf 62129722695729) (lf 135256305746036) (lf 62129722695729) (lf 62129722695729)) (lf 3244397)) (node (node (lf 120407060603019) (lf 9002902895471056437256) (lf 120407060603019) (lf 120407060603019)) (node (lf 15570862216) (lf 945840589646479386) (lf 15570862216) (lf 15570862216)) (node (lf 69827377979483) (lf 1108000964973576266) (lf 69827377979483) (lf 69827377979483)) (lf 878304192119652376)) (node (node (lf 128105521160329) (lf 8781695091172493295628) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295916741) (lf 1044942872669356068) (lf 14295916741) (lf 14295916741)) (lf 3211529) (lf 981880387217866798))) (node (node (node (lf 84671925944459) (lf 8043618172535514284062) (lf 84671925944459) (lf 84671925944459)) (node (lf 104465954168982) (lf 9076743918260092289038) (lf 104465954168982) (lf 104465954168982)) (node (lf 16175145129) (lf 15570108466) (lf 16175145129) (lf 16175145129)) (lf 3293509)) (node (node (lf 12147990681) (lf 639585917232857096) (lf 12147990681) (lf 12147990681)) (node (lf 12819325111) (lf 9224263832052555104278) (lf 12819325111) (lf 12819325111)) (node (lf 16577880275) (lf 115454224449586) (lf 16577880275) (lf 16577880275)) (lf 3211639)) (node (node (lf 103914386186381) (lf 84671790792716) (lf 103914386186381) (lf 103914386186381)) (node (lf 59928820162635) (lf 1062934181703139354) (lf 59928820162635) (lf 59928820162635)) (node (lf 9372081034555501134042) (lf 9224480053213180903534) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 927831143905607708)) (node (node (lf 129754989961356) (lf 693632410490978318) (lf 129754989961356) (lf 129754989961356)) (node (lf 65426781003799) (lf 1062964968028782628) (lf 65426781003799) (lf 65426781003799)) (lf 3162391) (lf 1135007172595253302))) (node (node (node (lf 81000834017453136196747268) (lf 9530515470) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16711622839) (lf 7231817313704694988822) (lf 16711622839) (lf 16711622839)) (node (lf 68726792478797) (lf 115462009143366) (lf 68726792478797) (lf 68726792478797)) (lf 3539277)) (node (node (lf 1252047979033116695) (lf 8707556831907562078216) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548465) (lf 9224480004834669281302) (lf 1548465) (lf 1548465)) (node (lf 1135043461982863540) (lf 8781541999571487998020) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3441021)) (node (node (lf 104464276209814) (lf 1062926485121449996) (lf 104464276209814) (lf 104464276209814)) (node (lf 61028197556295) (lf 311332) (lf 61028197556295) (lf 61028197556295)) (lf 2089087) (lf 981874339568369694)) (node (node (lf 3288719405) (lf 1107963581577854990) (lf 3288719405) (lf 3288719405)) (node (lf 5973385241) (lf 15838576678) (lf 5973385241) (lf 5973385241)) (lf 3440925) (lf 1117004865827602499)))) (node (node (node (node (lf 2483101701) (lf 1144034163059310682) (lf 2483101701) (lf 2483101701)) (node (lf 1378133375302656034) (lf 134149948997646) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1745101) (lf 108856617779238) (lf 1745101) (lf 1745101)) (lf 3457325)) (node (node (lf 43433863667727) (lf 13288128545) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451705688218) (lf 1107967979624382486) (lf 137451705688218) (lf 137451705688218)) (node (lf 13503584176538449985582) (lf 129757942218856) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162467)) (node (node (lf 50029725442059) (lf 115457848393736) (lf 50029725442059) (lf 50029725442059)) (node (lf 179226167271490) (lf 107762474844186) (lf 179226167271490) (lf 179226167271490)) (node (lf 66528440393833) (lf 1107994367903744070) (lf 66528440393833) (lf 66528440393833)) (lf 981874338628845584)) (node (node (lf 1384489) (lf 891789696999931916) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 16509747236) (lf 120410953392339) (lf 120410953392339)) (lf 3219847) (lf 963864889196724268))) (node (node (node (lf 92369178460297) (lf 5829873772398985314328) (lf 92369178460297) (lf 92369178460297)) (node (lf 31339772698647) (lf 8781532962685419290638) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925315) (lf 1071986461069115430) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 82208726765350394861289480) (lf 5239505895649074839560) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058221) (lf 945838390623223830) (lf 12685058221) (lf 12685058221)) (node (lf 111225898279994892218925104) (lf 107757106135090) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3285391)) (node (node (lf 837756402579759242) (lf 1098953083654324232) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 58829979623499) (lf 1098962979258777626) (lf 58829979623499) (lf 58829979623499)) (node (lf 69827243630651) (lf 1108019656671526986) (lf 69827243630651) (lf 69827243630651)) (lf 1134996726496591896)) (node (node (lf 127555698237576) (lf 675618011847245838) (lf 127555698237576) (lf 127555698237576)) (node (lf 14295916741) (lf 1126007667169984548) (lf 14295916741) (lf 14295916741)) (lf 3326217) (lf 981883685752750132))) (node (node (node (lf 24740957888523) (lf 7527109346167288709164) (lf 24740957888523) (lf 24740957888523)) (node (lf 1515577) (lf 9076842997451894620174) (lf 1515577) (lf 1515577)) (node (lf 7449976939) (lf 16509747250) (lf 7449976939) (lf 7449976939)) (lf 3227975)) (node (node (lf 14228357272) (lf 675614713446580232) (lf 14228357272) (lf 14228357272)) (node (lf 12819292335) (lf 1125982378402594838) (lf 12819292335) (lf 12819292335)) (node (lf 68727597867093) (lf 137447141359666) (lf 68727597867093) (lf 68727597867093)) (lf 3342711)) (node (node (lf 1286285) (lf 8559982881516640485388) (lf 1286285) (lf 1286285)) (node (lf 59928820162629) (lf 8707809043382299934746) (lf 59928820162629) (lf 59928820162629)) (lf 2072701) (lf 1080953531236483100)) (node (node (lf 34637770711055) (lf 8707556835206096961550) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116164807) (lf 1126027458379579428) (lf 135804116164807) (lf 135804116164807)) (lf 3293463) (lf 981886984287633466))) (node (node (node (lf 95118293082253) (lf 10066599958) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524441) (lf 9002704744784033169430) (lf 12416524441) (lf 12416524441)) (node (lf 68727060930605) (lf 134153707094086) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 118209782210711) (lf 74769341120520) (lf 118209782210711) (lf 118209782210711)) (node (lf 581699) (lf 891797393312612378) (lf 581699) (lf 581699)) (node (lf 2023543) (lf 1107993268392116292) (lf 2023543) (lf 2023543)) (lf 3359103)) (node (node (lf 270365) (lf 108861046964236) (lf 270365) (lf 270365)) (node (lf 61028197523471) (lf 4966367268) (lf 61028197523471) (lf 61028197523471)) (lf 115457138711701987074490430) (lf 774711499381112872)) (node (node (lf 3288703017) (lf 882783596853903374) (lf 3288703017) (lf 3288703017)) (node (lf 67626341195859) (lf 16778215462) (lf 67626341195859) (lf 67626341195859)) (lf 3178789) (lf 963883583041880142)))) (node (node (node (node (lf 4630814725) (lf 1135039060579942512) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 891790796242960398) (lf 64325255864371) (lf 64325255864371)) (node (lf 1679517) (lf 1107994367903711270) (lf 1679517) (lf 1679517)) (lf 3162419)) (node (node (lf 87420906365067) (lf 14093533217) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094124061) (lf 108861718052886) (lf 4094124061) (lf 4094124061)) (node (lf 140203773255855) (lf 137454523727976) (lf 140203773255855) (lf 140203773255855)) (lf 3309923)) (node (node (lf 50031738740763) (lf 134149546344456) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637995717) (lf 127553684439066) (lf 15637995717) (lf 15637995717)) (node (lf 113643749955257345633878072) (lf 9224416980828165046342) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 734172511369134104)) (node (node (lf 57727112241189) (lf 9224263826554996965388) (lf 57727112241189) (lf 57727112241189)) (node (lf 1089990970954113218) (lf 115454224252964) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3293443) (lf 1116987276527599660))) (node (node (node (lf 5033271307) (lf 6641539518842936737816) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 7748524301755060109326) (lf 65424633258023) (lf 65424633258023)) (node (lf 133056612024482) (lf 1126030756914511910) (lf 133056612024482) (lf 133056612024482)) (lf 3473729)) (node (node (lf 79724190736521) (lf 630578717978099720) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091053) (lf 7305793441184017317910) (lf 16980091053) (lf 16980091053)) (node (lf 132507124990184) (lf 1098986069003108402) (lf 132507124990184) (lf 132507124990184)) (lf 3457393)) (node (node (lf 981886983952621706) (lf 9224479997138087886856) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 50033081278475) (lf 7748515301152875118618) (lf 50033081278475) (lf 50033081278475)) (node (lf 13946306041455445884986) (lf 9003083080138081812562) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 774708756574732316)) (node (node (lf 59926672416805) (lf 7231799294908138962958) (lf 59926672416805) (lf 59926672416805)) (node (lf 2007253) (lf 1126008766681628708) (lf 2007253) (lf 2007253)) (lf 3293453) (lf 1135006070465912884))) (node (node (node (lf 24740957921293) (lf 9371783759039157452854) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639465) (lf 9076861011850404134926) (lf 3825639465) (lf 3825639465)) (node (lf 7449960523) (lf 115461874925636) (lf 7449960523) (lf 7449960523)) (lf 3162443)) (node (node (lf 1237015) (lf 9224047651573859532808) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 9224416954439885979670) (lf 17114325167) (lf 17114325167)) (node (lf 1675407239156768852) (lf 1108015258624950322) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3187075)) (node (node (lf 86441664369572614550798358) (lf 9395535884) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12249124497688531337228) (lf 9003056027753991962650) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 14020102025499227553852) (lf 1144003926019784732)) (node (node (lf 91277957943850287122137102) (lf 78068681310222) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135254360342726) (lf 1126034055449444388) (lf 135254360342726) (lf 135254360342726)) (lf 3522841) (lf 1135009371618508858))) (node (node (node (lf 774704907479523466) (lf 84671052791834) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1531963) (lf 82466727821334) (lf 1531963) (lf 1531963)) (node (lf 13429788191944845393964) (lf 15570108490) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3424597)) (node (node (lf 117659959279767) (lf 74771757039624) (lf 117659959279767) (lf 117659959279767)) (node (lf 1630403) (lf 1062934181702828058) (lf 1630403) (lf 1630403)) (node (lf 1684412239320891446) (lf 8781695121958818873412) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 102265520676922)) (node (node (lf 303139) (lf 129751768203276) (lf 303139) (lf 303139)) (node (lf 15973605518) (lf 134148203528228) (lf 15973605518) (lf 15973605518)) (lf 140204310388927) (lf 927848736896958504)) (node (node (lf 11879702701) (lf 1071934784022036494) (lf 11879702701) (lf 11879702701)) (node (lf 67626072694811) (lf 115454224252966) (lf 67626072694811) (lf 67626072694811)) (lf 3309861) (lf 981901277938794580)))) (node (node (node (node (lf 1188963496839159812) (lf 1144052854756982908) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 64325524299813) (lf 1062927584633176078) (lf 64325524299813) (lf 64325524299813)) (node (lf 6376087631) (lf 129749620441126) (lf 6376087631) (lf 6376087631)) (lf 3309875)) (node (node (lf 113810124955787) (lf 15972810785) (lf 113810124955787) (lf 113810124955787)) (node (lf 8389107765) (lf 129752439291926) (lf 8389107765) (lf 8389107765)) (node (lf 1144045712696787118) (lf 137454792163436) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3309929)) (node (node (lf 10404369013426366930954) (lf 1125974681821003784) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15570878660) (lf 135250265948186) (lf 15570878660) (lf 15570878660)) (node (lf 136905708437688) (lf 1044950569250865226) (lf 136905708437688) (lf 136905708437688)) (lf 774708756306296856)) (node (node (lf 57727112224777) (lf 1107962482066538508) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 137447141163044) (lf 64327135158341) (lf 64327135158341)) (lf 3449251) (lf 1144008874291871788))) (node (node (node (lf 9814001127880497659915) (lf 6862900449926877265948) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 65424633159703) (lf 1071934784022331406) (lf 65424633159703) (lf 65424633159703)) (node (lf 197919610052648) (lf 13153894450) (lf 197919610052648) (lf 197919610052648)) (lf 3178821)) (node (node (lf 79724123619464) (lf 5534662808028219293704) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228341791) (lf 9224254824853300346902) (lf 4228341791) (lf 4228341791)) (node (lf 16577896691) (lf 945864778902454322) (lf 16577896691) (lf 16577896691)) (lf 3195253)) (node (node (lf 1279055281669775372) (lf 5682272791614206427148) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 99740291233316286277107722) (lf 9224254827052323602458) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 140204713140467) (lf 9224480049914646020200) (lf 140204713140467) (lf 140204713140467)) (lf 819744752848519196)) (node (node (lf 130304812884109) (lf 8707538820807587446798) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232641470535) (lf 130849266286628) (lf 52232641470535) (lf 52232641470535)) (lf 3375377) (lf 954863187500105782))) (node (node (node (lf 42333143932933) (lf 1044909887320236040) (lf 42333143932933) (lf 42333143932933)) (node (lf 8120639513) (lf 9224470993237368012814) (lf 8120639513) (lf 8120639513)) (node (lf 16846266603) (lf 134153572876356) (lf 16846266603) (lf 16846266603)) (lf 3293515)) (node (node (lf 1252030385236410391) (lf 7231817306008113594376) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1564861) (lf 9076870023447705403414) (lf 1564861) (lf 1564861)) (node (lf 139104933028021) (lf 1108019656671526962) (lf 139104933028021) (lf 139104933028021)) (lf 3342715)) (node (node (lf 105014032031887) (lf 945832893064970252) (lf 105014032031887) (lf 105014032031887)) (node (lf 15906480269) (lf 9224434971037418749978) (lf 15906480269) (lf 15906480269)) (lf 139105067245757) (lf 837759151492251678)) (node (node (lf 130854635831471) (lf 1044913185855143950) (lf 130854635831471) (lf 130854635831471)) (node (lf 1108003719927611542) (lf 13288128550) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293467) (lf 981896879892283468))) (node (node (node (lf 1171471) (lf 137447611514916) (lf 1171471) (lf 1171471)) (node (lf 67624193450035) (lf 1107967979624366102) (lf 67624193450035) (lf 67624193450035)) (node (lf 1080994218401956012) (lf 16509747274) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3391835)) (node (node (lf 10268893321) (lf 74771757056008) (lf 10268893321) (lf 10268893321)) (node (lf 1459212463857246274) (lf 10335076378) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 136905775308983) (lf 9076870048736472842308) (lf 136905775308983) (lf 136905775308983)) (lf 734172510832263184)) (node (node (lf 29139809902597) (lf 137448349712396) (lf 29139809902597) (lf 29139809902597)) (node (lf 5436448785) (lf 13153894436) (lf 5436448785) (lf 5436448785)) (lf 140204243271870) (lf 1134999476013858856)) (node (node (lf 11879686313) (lf 9529868302) (lf 11879686313) (lf 11879686313)) (node (lf 14698569883) (lf 137447141163046) (lf 14698569883) (lf 14698569883)) (lf 3227943) (lf 981902379597906006))))))
set_option maxRecDepth 524288 in
private def p30264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ce0b980b29aff05ec6bf420f82f6083a0c5c179031506260bc818886230bbc188415b82da056a711c1731c8138062c38e228dab0bd4700468d84d2378a1c9c2f907250e4617c8390872b0be41ca439785f20e5a31ac2dd0c6a182636a86088c770b74214868d0c7539c60a081348c6318c416e4e6f85ba18f431d4e6d82ba0292735c371062939a602080b700f538660ae8e189b2705e46c94dad88b2114463c484f808a213a6a7c2ef078636b2356c42b1a9e1ab20f1c1d317bd07860f082e303c516ee01c85ba9ccf00f4732c3491af936a601d8da89ac311546b04e6185de3982309c6f10c25398e6aa85f09cc305e43024855843621526cdc17b1b3536b61f98dac8b2711542b485929cbf355430c45bd8d0216f272ec177002e387272dc50f09ed396617783111caf13dc32886cb8d5e1b2a6d1c1771b451b7635786dc842305ec108464d8db21934186c2ef061938760c285ef885638742f74d5782ee355a72ac44f1b0d36de1778db71a9536f61778dbd1a951b6e6a686408b2714f42c986da9af305ec6bc418d831a165e00285970c0538ae0bd8e2a9ca710ac00285970d2d39460ae80f69c9f0bbc18880050c9a1b642c64dc18bfa062a6b0c569091d213e0ae80a89083196424786ab8db21aaa34cc699085520b6427884100b220b2349c6931ac135ce0bc8dc08b77055404a80051ae616ea726c2010181392e08280d29c93082406144ad8b0e12b2723c2a50aad39160b78297022204ea721c4c30d770be41d883948b87097c1f484290b8603ea302c60503151a2e12e81a28b8b1aec34585c49c8307d41c080b09c6f38dc6a885589c7f0a942ac813b1aa31bac2f5c68b0bd519de25f84368ba70bdc2618d508b3f05bc2e943a38b3e0e8a2e9c0fd0ba604ea1d1c677074538f6152813f82de04fa718c1711c61175636a85d49c7718d416e4e0d9c1a0b72713c1711c4d189e3788626895f07b42574e3988ba126271bc2a5027d38d605b83748b87175436a86868b4316842e145ed8de217b2719c0eb019d38c607e85d3027d38be27c8e2d8c321b1e36c86c69c570a046bc45958b2a0012714c0ff01e90c2617a83089af710b4272430987720c226abc3051c3e060a35acd570855182e35a860a8d1f1a3c21545e5885635ec19e45d38bca1b942e946b78b421ada713c0b50b82167c2ea80fc80db01b40054e259ac6192a711c1f5070212ba371c6e50dc5388626783e50a2e0e8c33a86d09c3f17dc323c6810c8d175e26184368b47168c2eb463f885618fc70ec6d70d1d386e178803b0679386602281369c2f0e34337c0050cde1abc2ca4e15804236d62fd85a58dae1692302c6051b6a0c3a709c3d106293846022800a9c1f11142914df7883a37da706c6d30c690c5617b83149bef37dc09f4df5824e002a1d2c4291bea0e926ffc2cf1bfd382e26084369c130c4c1ba4e07854e0a22702c3070641380e021800a9c03101c20483088c6718cc16e4dff83f207726fec2a7051537ce6f982dc9bf70bd41844df9808601da6cac4c50a051a362d1868c8b9336542e446d38b3e1b4a6fbc4290bca1b943424df58d0a19d637286749be718c4377c6f10ddd37c636c85c8978b2f341fa8bc48c471b943114def85ba188c372863290730a0441c4ded824219b42edc6c90bb537ae1408c3e9bd3117c2404de783fe0abc0e046258daa18926f2c4c5086d378e15782289bc3117c21b4ddf858e0a226eec2f70015376e08380cc9b870bd46e14dd985ea002a6ebc2f5086d375632d866c9ba702546e8cdcf0c9d371e1528dc68bff17fc6e7c6c90b75373617b83cf072d18a637886289b97118421b4dc98ae2142a2b7c5810add371e2c182dd027e18cc6e2c6e50bc9370e1d783948d6b1b9435a46798d921b6a338c6f10cf1166633884dd0b321b0a352c6d70d4937062fe81888d231a442154dbf8c02173635785cc9b7b36c418646538d02194a6bacd75068116462c880049b77360c2fd4db9800a165e2cc85968b3b16743024db78c0a0c446dac59d0ca9163e2c782ef0c9a0c426d9c2f31b5916e636c85b89b530bbc1b48da89b1f05e46c7818c9b1b05e411b8d8d1b1136c632986810c0536be17983c31b5b0c441c68dab8c9a1b643354da988a6359a32dc6c90cb5369e182858b8c7e162c2c4c5890009369631f86d70c2d368e00b81849b1305e46c445f98b3a17e21c5c2f3071536866b186689abb00146ae81849b2f05e46cb4d9f8d0219c234ac42b07161a546cec6af0cdd17f621585fd0db21a426cdc2f3071a08446ccc6710d02187a6cbc1d30319365636c86189b27065c0c54d9182f208dc6bcc42b1af208426c7c5fd0b1e18641084d8d831a362e6a686189b1308dc1084d878d2a10aa6c2c6171b071b5c2f74d819afe35e42154d7f8436083a2d9c6d70b6535f617884531ad135ee6a7865a9af31a5430ec6af0c3935de19f8d75800a196c6b9c6c90b2135b617c8d6c9ae302dc6b7c041014d35b61d783089acf359c1a0465f8d02197a6b5c2f106920cfa6b4c33f1acf164c32d4d659aaa196232bc6571ac71b5c31f4d6185e210aa6afc0051abb17bc36b85889ab710c42178d598082002a6abc6911aab1b6432645938b26354e349842a9aa30f441cb4d4f8d921a4a6a6c6d90bf9352e0bc818c841b05ec106438785e60e1a6a4c313063d) (ReplayFast.packedGroup 6 0x3f1e03084731f8b04f46a885568a030b4c280857a9f8708240624f67833a11047b3818a9f8305340664fbf87aa0c527dec4b109393eee204840f07293ee603e80790402030a7dbc14f1f6b0eac7d9c0d5019e09ac083428f896211fa146c28d05be0a3a7d8c0331b713ebe32386c29f5b13741c58fab9b3e1b0a7d4c01706063e9e70f81829f4b0d8c1864fa3858a15b27cbcf9706093e8634886871d913e7e377856c9f3b100c0984f9b8aaa1bac7ccc5eb02753e5e0bb863e9b8305e46e04f95833a0622302c179079608fc3024f93846a08327c8c0451cd93d7601c8f5c9f1f0f441cb4f8d9b06060a2f7c177002e17bc0c14f8b87ea0e2a7c4c25d0a2d3e1e01e83409ac3005c18046ad8d5a35827c2c01706053e0e1cf83029f03361c7bfc61d041938760218e1c9efb0c0c70f8f429ef7084c7bcc14101a917f60bc85fd1b2d3dde1d883929eeb114c3494f3986d23ce470d4e71847239c27b9c03100151a9635284769ee30bdc21b4f6f802e0c127b6c19703113bae00b8eea9ed736841c44f419e82083a7b4c1891ecf16743504f65802e195a6b4c2f11ad13d8e115820c9ec3117421b4f5f9d5a0c427aec15501293d6e1808f599c3e06127abc65306193d5630f82109ea71b7429e4f5183a606227a7c0391b710e1e1cf83869e9b360c7a14f4b8c7e0c0a700ce010b8a388a7a4c17b08553d1e1f9838c9e8b08d46bc4065806601927a1c01703011216242842a9e8336641c54f3f8be235340c54f3d8d0e110279dc59703150cf619e8f398c9a196279bc5af0ca93cd61808f339c4a0c3223ac4a30d4a11d2798c4c908060e52797cd9f0719397e72f820c9da308ac7684f2d86920c1419f8f2b87320fac1ca4f29846e062a793c23f03153c961dd8f2387320e4a790c4031da93c7e11c82109e3b0be47014f1b85f2384278cc5950bba047278bc2af03ee0baa78ac2f10b153c4e28784409e230e7c26e4f0f846e0832786c34d06922602785c34d06922592784c6cb0c013c1e07f80d29e0b128421f4f038456062a761c3c71d853c061e1830e9be737cc2b64eff8cb60cfa77ece890d793bee1cc83eb07153be61dd831091df00444774ef587a23bd277bc34906093bd61fe8ed49b4b36941074ef38c3a1652770c4c91dc1357e6af81809de3099c28f4eef80f63ba677480789ddb13241c94eeb8602387c0c0424d86d20c32125c24d05c2092a774c2b503851aee26483fd0d753a460e48e909dcf06740c54ee587560e52771c4c9075e3b861fe83949dbf08fc11b89b49dbb0fac1dd8ed49db708fc6c946a58d4a1a3a76cc4110a953b5e1d683929dab13241cb40b9817201da73dc1410de2033c06a8285050e39ea17fc3890cd2358c17f458b8b160c02769c3690ca60c42768c21304193b3e00885908d270cf432d86929d9b37541c54ecb88c239ca764c4a3087d3b1e0a481309d0b0fd47424ec584723aca761c23f01cd3b0618a8363067a195e32b83009d1b065474646b58d6a3afe1b383109d7b003c6dc4ebb847e352a75ccdf101cd35966b283409d6f1ad418745e585e20d242f2462b8c5618ca75ac017001e23f2759c21b04193ac628784da9bef37dc2154eaf9bf60e641878ead9b560e22755c5cd0b293aa607f802e9d4f00446dc4ea59b723a8e30f820c9d4305740514e9f850a3a7a2afc4c108c215342a585750abe0baa74fc28705d51b4636886e30aa93a761ad8dfa9d370d2474cc0110601019605680649d2f084c1074e95842613a2749c3c3078e29e2748c567093d3a3e0cf8e8d801e0602745c3411d130eec743c36306293a161a08dd50d793a0e1c48d9904193a06260855d0a9539fe10d8e7d841a36166c281849cf709ac1754e798c861a2423b4e778026060273ac0431bb139ce17a8e0a9ce31a44723c6c709ed38fe1cf83889c6f03fc0674e218c2a166a70ec14100f937de6cf83889b8f375419f46f1808639c2372c2f71c051b661a6833c8daf0cf432b82fe8d93188433046c186920c0235ec3f507191ae61b483108d5f13e41c6856707d61532353c1771c391a8e0b78df68b8705c42e1469d82de38da34dc16f1c7d1a062c18e208c7b05bc6e3462f8b06391a257c587095d0bfe17682fe860b0bb418245178b0a145a28ac5850a2904f60b7813c827705bc09d456b8b0215aa2b6c5810ad902be0b980ae86070bb4181430185da0c02289c5850a2506060bb8180861f0bbc187418582ee06120c1c177030502d60b980b4816305cc05844a98b0e12a207ec17101f903ee0b880fa8aab160c2aa45598b0615622a9c5830aa5155e2c18556867b0bc419e433f85e20cfa1a0c2f1068112ae2c384aa8c2318f430840058c5e0012310c62f0c41178631785e08ba318bc2e845af8c5e16ba2efc6810bbd173e34085ce8b6f1a042db45ad8d0216b222dc6b908b5199635c86648c2b1ae430a460f8d72183a33fc6e50cfd198e37286628c571b94315403f8de200fa33ec6f10cf91a5e35786c08bbb1abc2ee46898d921a9a2dac6c90b691a1e36c869c8b4f1b642d346858dae1af2341c6d70d35116e351845a88571a5c21544298d1210a231cc687085118de34284288b631a0c21442dd8c720b722cdc63705b900fe2d8803e800b166c002458d8b1a00121c4c2f307110e36179838c9c830bd46ac415782da055a0acc16d02b1)) (q (ReplayFast.packedGroup 6 0x3ae675c8618a24f0bbc82a5125816e01da891c23503153dae7b58f6ea24308dc7305115878a44548804ec9832e3b22234c39f043611a2799cf331d31447e00888f0a15b067c8564ff39fe60c32867c39f219d43561cf90d4a23b067c775511b805e063c77551198856445e3238d609b3719ac6cd8df10226039a717c2391c5d44566d5838ca2270e7c5bf5111850211446c0510f8c421b7a861c3c505de430a886c39f211b0fd401e908ca2173ccc6b0510987ee115434a5107878a0c422c7c3c50b1e4022882c2d502cd3bfe1a18fe08cdf19bc80446439dfe190a881cd831ac61a0c7a18d6108e210fa880c3c5061d43fe01e89c89193065c0ca88c8a1fb050406750fb88a618fa520ca41073e28f287cc40f1f7143de15781c2a1eb08a415880cea1e709b429146b588ae1ad2851d0a3140943c609c811ea1df0b9c15882af018601da876c5ad0bed434e00b90d29b4340240088da0a1d709ac06750a7940a114c5054f118aa214ea344c14f019d17ce0c284770d1217ca234c017214e3c4423450e99e1e36666cc83889eb33d647b750e786be43960a7807ca1c7195418750e18a1e39c286fc457141943762b88546a1b7192418150d9829e03527bfc1831efe17d20dec1bf037a0baa86bc5670a0943567ef8302a1a7358c18150d187ea0cfa867c21b002e0e242cc86691b06358c0c284731edd43361388522a1970bb40bb8699002e4302862d0c5141943260ca8022a18f0f0c6fb50c588ae2812784c1971e11430e86086730d79430601e80049e1308fc0c58f091cb542fe10d8f0ea17b03e4069446b88d6060285dc0f9004542e67998302a16f0c0c85ace25061d42ce2868fcea16342741064d7787ea00f46bb433186620e2a7c9c21b1f2542be3298647207d42b60c184d308811b6e36d8302a157114c854c3491f2d11a618286490c8a17e434b84690309429e00b817705da361c34c8f970d2e17e426e8473030942968298698a1471164509432f865e0ccc8464f11802e11ac23381851e221a5c2fa50a184560eec6e4509f87e6116434a509d8456141a84dc3bb04561434283509986863dba84bc1951f5142561b181c9093d424e14083f71b35424614083f71e81423e509845114154236337838aa04b00448124d7588ae35d27c0c17b1f0139c60bd8e709bef0bcc6fb458b85da162a70bc17b1c2d408601d90209b0305dc6c04fa1889e3e822f2c4530bc9422e0218ec6a0eb07c483a507382e641ca844c17b20a93e5e00b8f969cab05dc72a4ecf85da3b3a75ec1771d79170e2c285c28d3b0a9434e4d5785da355a76bc4c31dad02c60fa80b0a0a70bbc8294065801a0192833c4611bc93f1e1518fc68d37160c34d4e0f84e2383a0d7c38120cd06b60d782e9035940d62309034a0270fa48094fbd88ba3ef27e6c03d1f9937262628dc89f9f13147e7505785a2415a843c2d90af5421616c816aa1073c041e18eaca1030fac1dd8396a0ff12c4225507d86de074c6db507b85c60ba412340b1870202c42e29066a0f30f2c187507783ee077283ac05b037541ce14a81f11cdd41c62648436a0df117433b506d9b16062a2ccc21b0b320e2229fc45f096210dc834853f08f541ae1b18d66a0d31174258849a9b9b131c6e6506783ea12aa832c56909f1418e28c844aa0c30f0c7af4fa38bd639127cccf9905b91b462138fa28c4f1b4428b42418c62189c120505f8b42166a82ed0530caa0c3282dc4091d0141660b8816d078a038278cc23501bd3ade0b7816d1e3122162ed811c90bf0bbc75b4859910a217c0cb8858910b06540cf888486af004c00b8356a0af03bc0b3505580720012829c17900093a1601e8e8488d311a426e505182aa037a827c2b703ee0702826c5db0241412e22f84c10ab6152a824c6870be135d6178836d1ae9411e30d866d041e0e2c109904587320352821c1c50f113ac61cf8eb0a08310b4272826d09d540fe180832b061940f61e78314a077113c3474f9785da3e5a81cc4151bf51a5617986948b1f163c3354e77837239da81bc4bf0a1540d62b8849888eb113c23a4387873e36841c3503380023ffa818cdb1061936ee6dd8180a05f084c066502d800236166c2820ea05714642734f5b8276055c2f685e2858b005c7ad4159884e0b140ac5029854a1552813c6d30b813bce7798210a04b143c181900d088118161768604a0470fdc1c641c79c9a00ba0e2c1c505ce071a810c3691c9d407e1b7830c895b07d41c084aca03b0bdc2488372a0370bd417b831ea0330be417b83d6a02f0bdc1ba5015868a18e2809c25f0a2540461fb838aa01f0e246d0cda106054036323869ea01716940105009878a0e22803c141025d401616c8168a0070e64069500182f605e45ed4fff873e3f827fec2d30af53fee24c849f1ff307f425e4ff78b4e19041814fab87163eac7584ff58bc219827f6cfed00413fce32586831d913fc61ea80f49fdf183c3164fed8b5e19227f5c50f1faf3f5c2204fe987e63f927f3c36d06813f961a08dd507193f8e321865b1c353f861828fdf9b420e2a7eec3c51b653f6e17786049fb310fc1868fd78ca61a7a7eac3af1fa737ec20483949fa3039c18885d10ca93f3e2b885029f9b11641fc83409acf0bc46b34f7d802e3df279dc179046a3cea04ec499013a126a7e5c4611c153f261e984c70725) (ReplayFast.packedGroup 6 0x4044123839904c246c2497d23b050205ec1c19165073e308c11a909304220eec30f831b1cd624bc52080391d4d459614083f7202245943398621042208d461189f11cd60c6c1dd88ff00220e1a91dc2811a1a0e7c80886730c42084411a8c0ea213442463d516585020fdc01c9164a2133204884839f07320fdc140845518fa443e25f91b12422084c2a7820f221e14ea6f6c3f70502404433486731ac6188410880dd1bd94426640817b221137b66f68001060548e660c8bb71f263472815c4bf20551ad617686b49bd3156c6f45237a11a31fa91ac55b08f948ce8a2861ea01f005c8075231898247b2712ce25060948be1e2922f06720cec7ee522f82f6393c19a8e16a45b0bb421583311ca5000e00180010d2a0bf46b44275834e09d2915c23517c148a62e6811701cd366e1e28d9b0719489e27584e5042614341068e2d9c5a13da912c6290505488e0cb8e609b330f0c6cc8d88a4431174625521f98ca487601b896ea43705b40b880de9fbf0fcc7ef45378b02160c29b4fdf9fbe3bda90cc3c30711485e52d8457148948563299100a42700f41fa8e1682b717b40ad5211897e14642724f1188a23c428cec61d0dba4674107520f81ba408a8ced19d0a7548361fa8c80a41731cc904c45918c9479e1fa803d05da1a548f38d68a40f156c23d515da2ba36e25a5cb4b08b22d8a6a2c4591a89337622b845919b93e1e1fa8f86a40b365c4e44efd87ea19cc3308efd1f0d480e22b8c4aa3e30bb48f8520188b22a9a8ffd10f0a7945161769144a3fb115c643515d878e45728fdc263049145762e78d9f22b947e61408ef2a3ef0f1c1cf8d991d8947d610281aaa3e70f1c11c817b0b2a385c2e6861d01ce045c78f506588aa41928f8c45720d547be0bd858a87830f048df45978b2e365a8d2c55b234a412a8f6c55b09d5210e0aa81d3108547ae11b8d96a3d30d2c4b3506b8856367c83551e785fa394a8f2cd9f1e8d41ae35e83f5007a41aa304cbef08aa2fa20d0c609034128f601e80391479478e63a845919193a9e1768ea6a3c30e7c8ccc17b233147768ee8ca8a3bf320422a8c7aa3bb116463e51db9b5a327a766c3f51d9a43428ecc62121b53bce0bd8ef2a3af0a0464f4ecf82f60bb476785951c2e1b5e2ed861d0dad4756590845916252d2e22b84551695474e58990ff807643fa745c17b000a385c3308e8aa3a3084c89584e88ce319c41e6506b877641ac18a51cfa112436a86ac39f0d2935d61fb90d495c300ec6ba4acf87ea309a564cacf08b211545644acf959e115c57051cd9e7e06028e5c20121ed47267068512a38f1924360507188c241c28e2c235047230aa8aed15d1d8546f601c8155237a16528e1cc81098231f2896c213225947061e3823902f6361c6bc85cd1b3a3b0c08b838ca28b00548a251bf873618ea74ac50d1d2946f62e680e6a0cb361c3659064a377053c03c51b98a3214128dbc3c71b323c7a8dac03b13d546ce25f91b18a3213a28d7c1491f7146b61db84eaa357146428151a987f20cfa8d3c3bb1cd5453e283914f0a0546962a382cd0afd468e27584e504da1482897c179225d3b062298ec0a343118463d4ec1869200f4760519d8a9e46728cfc2811721467610984ea831b08d40c6519b87ea00f422983490c854666176908ca32f0f54735518182ee065c8c0511985da0d4c88c51958afa142a8c9c2ed02f2369a752c2351d4946460e9809492bf00544af518f817a0baa779c2351de541ce1299072a2ff00442c55179802e45e25a3d17f168d463622b8698a3170d2488b5189807a310a8c3c03d18f9461601e8c78a29b114c8a65183868635828c0c5971ea145ae1a4817722d545860bb9160a27f44fc10843318002191c6cf8331060945fe01e8b188c87190c182517d88ae0db46b3517b88ae32628bcc17722e945de22b842a9aa3354431746ad88aa1ab28bac2ed1ca545ce05b8078a2e315546a88e3ca2df005c5be516d85da369a8b5c0171e29399e1fa8e668daf048406e821085ff0bfc1dd831506c61b5a8b4cd9f0d99459e16781dca2cb05546f6cded0715458e11a8d96a2c3005c176912ea2bf0a04639515d822a0e328adc507229f0b4c2be452388a6148a6b5c03d07ea114c6b550d1807a43426e3d0c10ce6453a291c3491b8d099e1338522a2b30b2c0b34d5f832e357a8abc3691aca1ae28aac3c505de394c21586531b3e441c19bc3370719454e1dd86b888531994214443d8b0e161421e5151866a0e326c5cd8b04213ae675c8210a29f0f1435e514d889e31ea742c2ef06d216ea734c0e7022e08424e7c3691d09075e30981d692a325444738e69139d371e01e83f51b8e3e2e1cf8f8a8c7f0bbc31f514b802e00544ae50798b6e17da7d2cfa51ae1395e72b90789df30d8c77c51298ae215326ddc1971b763db2804d1290a1519be0bd82ef0cdd19f633e85569b5744046d59008a293255c00a8b7e9d5b0f141cf8ead2201451e060802ea28b00d46dc514397ce06e44b1467d8dc219f41fd51419f26362c891513f8242177c30f4dd39ba60c3221dc687087544f607c80dea277180c6a54f69894606747b4843ea27309dc6bc5137889e394a31fc63f060144d611a9133832a44c679f8182a25f00e4729512d8a9e17ca715c4511c5544ae28684409e9f0bbc7a75123832e448a894c567091d))) (q (q (ReplayFast.packedGroup 6 0xa0411487d7055e1544761438f96ce2f6c5f59051077641745f1801704360c0c32486450bf2188434b818509ba42f46bf9051071e153c5ed8b6717d6086c21a843104ee152c5f7852d205e1eba85ec54f036610d4218839508121f6c240847317cd40be13b8bdb086a001c21880cb071e04d42a5902ea0bb0e7c807505196ce2fac5ed821b20a22f7400b90bd17c60e7c80783030c9219143108d9d0d2e417426d50bd886a42c61d58392a0bb2d9c5ed821b086a426c10684f317d941461da8f2ca05f2bfc7d3c28117dd3cb621a839317c637ec5b386d51d3a0d644b181c517ce06e43c8878d070a1e3a767c39916ce2fac5ed821b000e10c46c18685030a13740d9854f09022f9c23981b90f5a258c065807c9d8712045f34eb9845638a2756d0fb1d3539a67d383009c2f31740e98bdc8b2f05e401985969bdb074c625409582a602526e3c1951cc1366e01d917c9aaf0bc48c64c198076455a5a3c2f122ed24d617890c091f30bcc70b487f85de4172319c63318f11d768c28b468d3b160c34e46d7802e355a319c45322f5188e2298f2c878309ac114422381ca096410641a3828203320bdc0f92005000e00183c52202445490a865107ea187c2e6922b1cd1044e17b8d588007044c008801711e2044c00b8b670226005c0d1801512ae2e0c1fa82f70002042406b817b046a399c001844d08ae11645c48b8b17220f044ea8155044644fc1cf8277171a156c26081650a9210dc3ae857104950f0605b804106e202948828d7084470554000838b0cd619b43398df10bb61884828811d041a03e409c902e834721fc089c1130781066e20380d48333081c25e411385da044c01e8199126a044c0cc82ed007a068c0bd88f90b1a32546a69123171d066617686d7050209dc0cc8bef098a05ec8f88be908c215c42a6840b0a91066617686d704f209f414083f5007a068c0bd8ea5218242342c68eb7042619841cc839f1a9a35ac60c91231e76066c0cc82230c4621f43194c19992e324c64784c523d9044e0898be092030aa41444113834631dc60c8b8305da448c0cb86030bf6167479d85cf1b06436c08981830732240260cc235034631dc10886191a9a448c5c14c158ab6151a1e0c1a302f60bb4632803d0dae09f413c8bdf18d222444478ea51e7647bc846921304ae06641a283c0831b05ec0c646d787ea00f40bd92130b221b5c2ca49018426082c4804b7780b6008249ad1f317d9240689e80d28c6b065c8e642178732084c06941a3842e18d421c81a30c0f005c5b341a38022005c11a92150c06187c6a5818b042208340f4827904ae068c30386231d5a088a31ac21702f60bb46e38be1022b0f1411a86351b36046408a8eb88c6b08d41e2817b0b2a385c9148ef284b3084c85e4217842e0bb412c8635002e240406b824b07060f7c63883c704721f0c3e09093176e2f7c8e0844d1c1518d612c821705da18d41e388f924262f8247cc3c702f645748f9861f1e3e24d408c868b9be219ac1c6463597da05ec1768c7f16ee00f486083991d4a3bcc3308213050235ac65592311939096610b843911f20e7c60a801700222e3c1e38239236e0e2413e82790cd619cc6f88d4d0d8e1884072921b041a09645b384f909ee3aec0c5858103d218d43454c1591f20e7c10b82ed23322ddc8fb8b8296ef05ec91b49359d86044c8f948f9842e2e341768017194e461c8f94217842e240447c492f8a462e22480c011002e0c6c47848f9842e21fe00b8b80842f085c49780d705da21fc28c84c502f6484c84683bb0732365428391b10ae60984123487f925e05ec176887f11f244345c648f982f60bb4886831b122e2fac01e82ed1d9d21fe497817b05da44346374539868a46fa10bcc15125e24d44808011042e2ddc29c831b11f114e61fa8538842f24bc60a8901126a3e2c33586731be23534310910f16f608d490d8211041a09f413c8217002210e40c58d4b03d2068c43f863496ef32a41fa803d050211645bb82fd21a219742ee861d1b3a0484907821096ef37b4849823516ed240649a83f5007a0bb48f08901097e45941cc91b123f2084c7528b7a92032404654493587ea00f40bd82ed002e435c49a84bf0a3245941cc91b123f2084c752831b120a3a9c60c9212926b005c01e82ed120230ec18d89351d9f065479d490187ea00f417682811de63b3c18d8900982b24bc60a90b0a21f0fd422c8002a1630fd48878bb70a73116429c83992161443e6378f8b0ce618848878211050248e2887c23516d9305660a892ea1630a048874c198776187c8584c15802e00f417690d7182a12fc1fa803d22ca0e648d882131d4a30648fcc28108b2443a752c17b1d4945960bd908ca1af005c8f04c159a3a47e460a492f925e31945c18017098a435c86d8399073e31f48d8821317c208d410686171b06060c0ca91098636243286bc62121ae31f47c98be0a1af18845f08235041a084c1db91b0a1370e7c10d84db0712426c106509d87764272848c5191f9d290600b820d1cfa187c0d9864721321202497cc8105020fdc88481090706101449784bf14820bdc29c8399221e113421b828d0f9d14e628c84bf05020fdc80890910cda19cc10986790c4240ac108854f0456435c29c476982aa1da2520c519097e0a0406b8c0f046a424c10883bb0c3e141c2818d9f0aee) (ReplayFast.packedGroup 6 0x228426183b107260eec07185cd0c0222041259123079e40bc44c45df8252046c44380ff01a60ec445085c9843621ea094c22b110e046c17c817102e605b42e4886f01fe1c840668837104a002c04b80690246011a08dc213110e0be40b8816f02da08ac08d85df0c36032c38b882f0b9221bc00580ef025204ac79088311066229c208852d1069186e11588870236177c0a280ce8b9305c40b685c88bbf084c0b8816d01fe1724437411b8426221c17c816f02e605b411588710236032406385df07d6186c08e80350072199c4308865016e1bfa30dc5db0c3608322efc871110e05bc0b683950722132482b828d114e0a0441f411b910e21c410982f902e205bc0b6822b10721c5c417866720ae083430f85df0236047414083eb1daa229a41cc88701960ac46ef840d10e205c40b683950722132482b8839114d3f6600b888a9d6f01a40054667806a00e44308d5910c9184617883f51d6d05de177819702ee005c8858fd9221a0c343258d551b06060c14d887f00a6184419986908c1f07cc30781ba8c230df40f983550cce18440dd510da21611c47ec50dd85e636e2860c407209542f66aa8f0082f716b4323802302f60c0a0e3c0ff038d40be1d884c3072646cc1ee45c9841a172406f4cf5819a104c0694bc58786448259acb35166f2cdc1fa83f719e12cde67a83f919d52cd659f8b3707e62cd2578cb0515fa2bcc1f98af0960b2f141fc83f717712b3e5678c2d160e0fe460d4acf959e0fdc1f98b04959f2b3c585468b878e1a2c0734f4b84d603c2796c16701453b3e14982570c613a0604d81649b4b03fc0794d8584120302274c4c30729119e00b817705da3d2a232c4b1082211ea1e0c46121b901468608050871f3a6c5f341759aaa0c3a028c3c107d60e3c5ed843500a22f8c20583fd07fe05d45f78be115fe17d422c8281233901461e083eb00a20eec1c686691b06102c0bac4e907822d9c36a840d08122f747678da280a313a41e0838f16ce10d40ba800707262f8c1798d85081a102436a840b1d9e2f742728017030a17dc6c1864706021194193802900f2258c6ae804d00a21bfa232c1750862110c23d8be70d1e119c23288129b0b0f0420680ce89d30f04203821307820e3c21a840b09d5138e01b834b067d0f061c78b67086a2f846d283c1073213a41dc83b117ba2f8c1f98bef09c6084c273855b21562f9a271c4311d022f84274838f07820ec45f183f317de2f6c5b383b917ba005c6d2843509c6139c2a580cb04ee3b3c6c244e39d022f84274838f07820ec45f183f317de0ee45ee84e30ab642f43d64ecf96ce001c21881b300fa12048a144e99b4a3a043ef83c108622f841c7843507722f741a5834912c62f9c2748bef0ab6412c27384810a8e089416681bc89d30e3c1e083b117c60e645f08175213d0f066d28e8117c20e3c21a8dfb09ca13a45ee82b31e5a0d2c1a4896317ce156c76786f107820b2c1454ecf9d022f8421a839517c60e3c6d284e51bf62f74796834917ce156c5f783f31d9e2f6a796cb671d0237ec5ee8017086a36941c784e9042613942a7839517c62f843ef83f307ea2fbc57f855b17ce114c2f981b3037238744b14da59d020e3c5ed8b67218237ec5ee8f2d0426137c88687df0fd235848178da4a21b3cb41c784df1d0243046fd8bdd17c20d2c4b19105829e106a796c43521820e545f18e811bf62f745f0838f17b613ac796834b0692258c5f3855b17de0fcc7bc8ecf95fe0a347674f2d886a43041ca8be31d022f843ef83f307ea2fbc7968afea1830edc1c750bd86922f9a796c38f16ce137c2ad8f7917ce258c0dc90429d9f0a043e74e81886a3b3c1c784cd000e105c20784151e5a13ac85e874d10160a941138e8108c60d84024813f0bd61bac2aa852521821f3c87dc28d21af0a2c1658130a1832f6c0038277050204d457f4e81881e105c21a8ecf1e5a2f7485e841510161d341c784eb04262f6c266817508621a6c34e9233041e09dc1408e8117dd42f65f08b671d9e103c7968bdd002e10d41c7841509d6084c20b8bdb072e2f8c1798343099a05d421883f307ea2fbc7408277041e187c30e8647060a0e146c3874b1002114c34d4ecf868610d420b840f1f7610545f08435071e1394275821317b62f8c1dd800708623b3c13b820f0c3e367c1c686bd15fe04c41f98bef019e151c828c0eb09f60f6a767c38f000e10c4740813517de2bfc22c8dd49d872f9c2298be09bab1af46ea90d08783001c763438f97b62d9c21a843117d641441dd838f17ba3b0c5f18ecf1bf6102485e8d7f0c3e367c1c68be107e61af45f78aff082a152c1428417019e0f0406a50bda17a41441c78bdd1d9e37ec2048bdb16ce2fac10d8435086209dc86087af082a202c2a584cf17de201c294826d101e13ec28f50c1871e2f747678dfb082a0e3c5ee8ecf1bf6102413b8ec317c610d4218854b17de0fcc5f0502f84ee10d4218854f205d42f6828838f17ba3b3c6fd840917b63b0c5f183bb17d62d9c21a8431071216643fb86730a9e18846bf8277205f14b42a58bee9d9f3b0c5f1838f17ba41441dd8b6707320c1c1c4866b0cd23554767800f11f60c641878bde9d870e3c5ee84351fa90e3e82883bb17d62f6c5b38435086241745f1838f07320e5420483fd17de103420583ff019e035457f828d04d6)) (q (ReplayFast.packedGroup 6 0x2ea41a58bbc8b3f10c4240800700fa084c150923312ee01843ef87290b3e2f1c5de83f507e6354409d459f80c20a840288c7918b6321436b83f5032606547b583e30b3d48ce3f4922d80c225da915c52d193d48a63aa84730e89381e722813b0f0e04241658e06a42b07d4059520f8012001c6e542ab82620aac14551fb87a242c26dfcd4b1b7e039a2fec4550bf944a62628461225147e6462804111693a0617c84c91bc1030e04d8e8102d20b7c17082e3018547de1f98838a3b736b48ed84531901030e06180c101fe053c06680cf076e08a2741c0cd019e084c1cc8e82a3e70da47af4fe980760da47f451f1831247be6d88310a3db004485c51e7807600128f0c2ed239f0c148e0cd630d1d46fe22b91bd87ea20c283cc4571071019683c8064a28b451400e51b18c3e3c7a8ccc3cf1e4118ce8a68632a31f0bd48335107a1ba441a8c6c3671f9935f617683431af9461e227842aa30b1144215517f878a1c9a8bec1b31bd145ee1cc86fca2ef0f148635175878e431a7f4c4591fd1190e00a834b0732190a8b6c3991ebd16d62fc869880c7018c2da8590a2cb0014324515d898a141a8abc21b1efd45561a4882e8db300dc22986d8a2771d8489d51458b4a162270ac1951c2a062a89bc3bb20b1449e177910f031144861b6911988ae3e1a887cd4d0b1944360068fb0a18f0bcc86350e39b3a20a286ecd550d21435600b8182a18f41941c6505985de4162751c7611d45430e30e8828a14b003c0ca909fa002060a846c39f1f5141ae0068760a0cb00143395059800a438a82ac34d0e413d9e2878f66a097396c81dc6cb105140be18680050ca940861f58838a0031d842fb4fb1a0023ec27ecd00121b939968008e649d5b40047564fa1a002431a35ad0010d693dd6800922c9e9f40048324f15a002451276ad00121493b2680091749d6f40048354eaba002427a753d00123cd3a16800917e9ccf40047334d57a002355a729d00121a9393e80091bc9b3740046cd4e4da00244da5a3d001168d357e8008d5e9c33400488c4df7a00245526dcd00120a918fe800863e9abb40046ae4da9a0023a126d3d0011e9d361e80091269afb40046d34d77a00235da6b4d001211924d680089349acf4004861485fa002217a197d001065d1a9680086a49aa740047294ae1a0024082442d00115c11a568008694907f400481d4839a002359a41bd0011ee920d68008fa0906740046fb46ada0021ab2418d0011ad111d680084748b2740042c94485a0021212417d0011e291a4e80086928bcb40042f2458da00216322c4d0010b11164680085908b2b40042ca4699a0021a62414d0011b0d1a3e800868e904b40046a9442ba00210aa348d0010d211d868008db8800b400400245bba00216ea393d0011c9d1c968008da88e4340046be471d8456488a38cd0011d4d0f0626283c08b1740042c546fda00245b2295d0010c92191432386210d2e10ac107852b09b91bee1a48b828cff0fac721466785a203d40b2461b81ea059a308c251041608822efc361082a11f21fdc3290c6e19fc1fd45b78e4a1c9c005413384020702092c75f0ec2002a08dc06f1c99032e1fa811c8177046c43780ff01760e640b8816f02e605b411580d3042621ec443820d0c3e16dc065871b0e3a208c0058611006221840098063068637ec071888a819708ac09280bb0732034c4438213041a187c323887b04c20b44065888b002e3dfc0c7802f02660c0443080e38696224a065c0cf082e37ea05dc11b10de03fc67a822b110e038c44b80bb114a21ec06588610026084c106861f0c8e367c1c483c3111e0c64181888a8197221c08d886f01fe046c43780bb0bbe0494071889705e6032c432861105a2092411280d3019a0ee40a0887b111621c400b91ce8c2305c40b7816d0e361c7475b882e8bbf05c40b9816d104600bc2e4c2d123f502ee092811b10de038c44b82f302e205cc1158243048a400444380ff10f602ec09988290b920ee47ec4133817a04cc11382ea8b9305c40b986fb0dfa002c701803110e2184444940cb81fe05c40b980b700821bec37e800a817703fc43d817102de05cc43080130b92084c113820d05d6187c7d88865017620a406588208b9303fc1db80d28abf03fc67a4125823621bc092839901fe034c0678261056208a20bcc8850cd9049645088870b920492099cfc1231d049608d886f0456221c071889701fe2204106861f1b3e0e241c583bb01e608ac443820d0c3216e40b8816f02e605b4092871910421c5c0058097006221940488363062a223c094c369112504961f5822b110e083430e817905e604940948e190282219443080330b2a004c43d412990e20fd44494125824a0aac6ef411b81c6225c115811b00620bcc09981291d56486a094c12911160054430804310e2000c443413382f22202094c319111e41641e285cd0ca20c3a08dc22b1102046c4508887243637c430c8f9310f5046e115921b1be2186408d8213041a221a08dc22b01c6225c90d8df10cd6186406b88870236084406a80cd04ee0e641dc81050716222c12383eb00060b440998870823710341db822b1102486c6f88619042209dc06b907b0496171c3418e4b048e0b4409b88710502229c825855f2366227444f88991d9221ea071c17102da08ac443811b0252177c437887b0436) (ReplayFast.packedGroup 6 0xb54087c7330e7e061c39c40ed854204443e487d50f9601841f280ed027d03260878736816b10d4027840b072a10546fd855d00aa0acc20c84cd09be158c11280cf00e6001c1458135166a2b3c57882eb03ca476c03e821301921cdc3a987490e86036c2c283e5052a045c05a873102ce03a4075873f0e96141c12a82bb070a13cc4568e3a81930324087c78d0f2e1e1c1f28e4501db02d42f340c98192044406dc94703722c6205ac6d305da02d42f740c985421f243ea87cb00c20f9409f85e70bd21b4c05a8771040e1f4c238860e816b09740cb851680e71e4440387f70fbe1d3415083e500c205bc09f85e70bd217ac36986b7016a0a2c03987ce816b161415c82e301661de40f7825d05b902ce01681a880e70bac0f2807304ba1de4102802d040e07e438781ad10061e9c1bf843908e212ba039c58505ba144c15d84ef04921f1202fc05700b21e2202ac05f00aa105420c85630191017e157804f1bc60ba4135868903810156157804f01660fac02a910501b10156157805521ee0d7c0e0405580be0abc05984cd00aa0b8c10080730e2638f42f586eb20521494296828b0e0d01ce0278055055e10d4059810f00be08040fb81ff01b60d7c03981e505c605bc20b834307d60e5426681b3000e03b471e85e90bd6168437590290a4a14b414587d3026a0e0435180b481db013c74e843507d60e5426682130ff6204c2c3838101da200414b8d490626418c1eb42978f52204c218849d0fe635bc8a680870912278c51780170be501ce74e816f086a0fac1ca84cd08621a743fd88130e261ea42c3838101da2004039849d0fe635bc043848914a5036e0ff81f7040205bc21a83eb072a13340e2846306b21a743fd88130e261ea42c3838101da200406d807380e6352206dc7a90e26204c0038431093a1fcc0538087091224f2039c8130872418c70083d7010e0c4c3f9405f821e105c05983eb099a0abc039846306be0d6409981c105c607940fb805e80e7105c087874f0eaa160c0278749055e10d4272826d019e02cc1f58395099a001c0e290f71d3a01cc17181f703fe1bfc2cf87390e6605cc1c080ed0e960a5c831824907b61cfc07581870262036a14bc7390dfe10d421885211a9213fc27d87471ade1cfc2a38087030e27f2087c20308f243da059c0b3021e105c204874c821f0abc21a804f09ca001c2188dfb01b2053c1a88079021e033a059c2af086a013c27284cd000e10c409c80cf0166202c20486d501b20d4403c810f88f600a4221832681b310c406c81c4816704e402a82af000e1a7471e84630bd217ac0e290f70b421bac1a882e3040207dc101902908121c3c3d388030a4a388c145807f010604d40b4876680ab0abc2188049038a04cc0e0846305c6079417481f7040608a4266856308f6105c204835900be0154401880b0e1e1e9c152869b0702156408486e905121adc82d84ab0906121c2be880e80ab0abc0248de70266071423181c105c607940fb820305d208a42668563086211ec20b840906b2017c0b7804f019e10d47dd84e50366084c00380550d361dfc3fd87130f52204c1c0858701661f1c0c380db026204d4145854701da414440040ed883a0e141f083a30c71036e21a8fbb08620a2482d8ace81671ea4389800720f603b40748801014604c43b583850106272a02ac4351f7610c4084811105121c1c82d805501b5017e3a687550dfe1ce43a7859f0702154c37485a10d6e12ac2578483091210e43a3832706ee006403f80b2809f10c42078411076a017c024804f038a0abc06cc47b0406070202fc0d9076e017a06dc111021e2c1437b8d5c81b3104c2078463069e03261a881c480bf0324203805f076a104c208840f0862001c1f1848108f60abc6f1868d04060b84127826d04c2070403c80db052e0364395872f1c7a17ac375862f0a4a14b414585b6852f201c40d8e3d0bd61bac31785250a5a0a2c3ea40d982de10d400384310b0a0fa406c87e910161dfc14b85250a8e152c144810902620fec2e187f2852f202c003828b026a1f5c5788acf052e065471840d9800e0a9471e8e310bce17ac2ea86eb01f618bc06b8525051604d40b386a30f8a03643b346a38a4a14b45788acf032a1dc206dc435000e10c43a687550e8a1c5c3a9873f0b0605c41f4859f01b61b9c2ab82990e860a2414581090262151c1fd87470b87026c248837687f7107c1bd83fa81b70fa436985d501fa03ec00c80d701b61d2c19383db087213bc28a459f8a4a14b4145874287c7104c207897706a3001c03c91cb00f9017e21a8ee4809f013c2078789069e10c42088481246610c4208840f09020d3c02787891752104c39b805f080e1e441cc8213183e33246768351030a17dc2fa8d9f0c3a1a5c1db8d2b075603247c98d210e3e136c2e1841d07110d3e209804f0e6e10443cd82a50b06101c3c8840f0f12001c03e83b7076a0eac064871f05fe0f8c1a7895c87c70d244b6434f933a26244cc8983219e0d3c1f186a285ff0d4c1a68c54809f001c209840f00fa101c208839904260edc1da83ab0192167c914923b009e018402e81b900a22e145c186f916fe114c76a82ff170148ee4ab82a100a225c44b9896d12d625ec1a486d7219e1ca40c9819507c638c22cfc4310902001c03e859f0e8a48e64bb923798f248ce1a58c5a9753)))) (q (q (q (ReplayFast.packedGroup 6 0x13c05a841b08020a2416482e30572377c1fe8525019e10c402a8481000e01f46fd80c901fa48dc3a287e90f761e840b782a10c5e017c2c181e70dda1c2473780c504a6009c3b940fd83722e145c18b7f1cce2ba2064c2a700e6013c05a841b08020a2416582e305721514292805908620154240800700fa13344bb9229054204fc2f185eb0dde1bac06490290fd1032623884731026207c3b584b9084e120c2b640b5886a01cc0278055042610c41588417081a05140a780b505120a341668546816b10c42408dfb086a152c05a87cf0f0e1f241d180ed246e266c1fc89aa816b10d41ca8431090237ec05a879b044a032205ac4310902476c21a83951bf603f406480b5246e48ac3ef40fd886a0e546fd86f50f222bc472e8b3480b301cc02a804f086a10c402c82b1082e10340a2814f018e08a4240839505c2093c13682690512152c07e879b0f221c7c3c687870f2e1db45678af10a5a0f9c14c84cf032e189a07ec431086a152c1ca8dfb03e6032411281ef016a1b9c91b85d50fb61f7c3948773159e2bc41f3819501f908963f4880b246e06e457840c992ee25fc06487e910160bfc59a40c988e603220f9cdfb0f920e8c12e9237135107be14a81ef016a48dc2ab80c98a5a1f7a05ac1b908e62bc43ef405980e601540278435000e10c4067826b04520b7c1738291054e03240b780590a961524204807d090202d43cd87fb0fd21f5c03081f3027e11c42f588130972124c2b887a90492079c15e87c700a2218c4b5822d05b902d600380550862013c067826b04520a9c21a807300b2152c204807d0802032414882e705be02d437585eb1c7a04ec02f82bb00c21f24384810b018a08943b142bb8f0e1c1408580c50eb6089607f8166816b10c402a8073009e033c1358229054e10d402c854b081212042a4852501920b9c3179029044a1e243c6846d099e1e543cb80b509710896239846f0fb61f8c26784b90fca02d62b8851e80b3032405a804f019e09ac11482a705220b9c16f807300aa001c02c86d51d3a37ec1ac880b026a1e443e7858301661c3c02b81ef92ee08944bf4059819202d402780cf04d608a4153829105ce0b7c0398055086a001c02c8fbb0812202c09a87910fee1f3c0f7835f00ee0aec3b3810b162a2c8458e839f0aa22cea15dc16702d2026c07f80eb062a0c820f7c58301661c3c02b81f112f607bc085876702ce03fc07481a90f8a1de415d82530c7907be4a5839f129902ce0b780c501fe009c12381670ef21f143b381ef0576094c0858f9880b303240398055000e01f402c80b306fe01840dc87e9171a15445c8437f86fe25fa1d1c7d708e61f221bfc2250fd20d464b682ff869225c2159c27f12d508962a8897a81670164218805500e61204064804f019e09ac114829105ce1e243cd878d08da1e5425e8439022e04fc2f386d30166110c3b6879707ca133c7c4411785fe1e2202cc43100aa01cc240800700fa032402780cf04d608a417382250f1225dc02c81170e090896218805500e61204003807d009e0324067826b04520b9c4bb805700c21c2408bc0290189032605a804f019e09ac11482a700e6015400384310e6e1d343a4874308121b5403e84810e8a48a40f980c901da0ffc08b41f38daa0ff408bd2371352262c1cf89a281db036c57b40c98e8a48dc4d58281130902d602780cf04d608a4153829105ce0b7c0398055086a001c21883eb072a106c2a5813501da118c8738359166a02d439b87550e921d0c06485830a5a045c2ab87310dda059c07f80e90352031439f87330dfe0aec83940b5886a013c1f58395086209ac11482a700e6152c0038acf15e2015423e846305ce0b7c0f982250192043405a812521e6147c0b384b101d603a48ca40c985660322112c111044a0ace1cf8b1483e71fec3e58e450a5a3542076c007009e033c1358229054e0fac09a8431086a01cc2a582e705be03b40f982b30ff60a5c3e542b384d6147c2188229054e10d403983eb0a96013c1ca82b30fae044458a8b21070a14c440084fb103d0ace135851f086208a4153843500e60fac2a5804f072a0b9c16f8007052e0acc086812502ce03fc07581a90f9a1dc41c28af1159e0d3e0ca890e85672c8429387d9163a13ec2a887cd070a2d3a14bc111052d07ce00383eb026a10c421a854b072a033c3aa87490e8614b459081170e62059c07f80eb03521d2c3998385185a2f340ca893081db001c02780cf04d608a415383eb026a01cc07681f30ea61d54267874883e7013c03982a704ba10c421a83eb0a960e5414882e705be01540b781111c8a179c2f586d3052e1e6c40d87fb0b0a0f945908531103e15ec2778b15070a200428087c704aa0aec16e851503e610e425e8812852f14b4590425d8fae1f5426787ca81db013c067826b04520a9c03982e705be03b2112c111163903b600383eb026a10c421a854b072a033c5788acf019202d43aa87430a5a32a205ac007021a0444092816701fe03ac07481a9016903265a48b5107e62d9205ac7d70faa1f2c3e687b90ee20e1412a81970d0101ce02782b3083201cc875822880e7102c0038415086a013c1ca84190566015410984cd09be158c2ae8225019e01cc05a80c902620b2c09a40c985c6476c003807d1bf60a345788acf166a032406d80ed0e86045c39880b305a2) (ReplayFast.packedGroup 6 0x24240ca800f003902a688b861e8133015c02e843100b2020c82d843504ee3eec109895716fa2e141af82f317122e0c10784532185015e02780b5086a01cc02c84e504da0174218808320b60a9c2048547059a0bac144827701ba3eec02a8213019e03e40038131086a1394028805716fa2e14179820f0c32187c6f88099046a29d40ae80ff13aa4434478409982a603e406f8a7501d603a43e087c5070a1efa02bc051000e04c40a98109002606e402b8c49190a0bcc10786190c3e37c47d88a0b02ba3c6454f4057886210d42a384cd08fa12cc10481fd040e469427e810f00ae1a6c389408381ba017420480b5086a01cc027805909ca09b4003843101da04d40418049018a160c151811702b204ec054852d0e9a015c38780db0502042c5be87670372033c80282d901360264624857d016612cc24e40db80ba1024062813b015214b405a874d0106001c076813501ba016426680db08c61a6a06dc04901b502a609d80b500ba102406e80ed0106031408b8159000e04d421a8fbb00e6013c02c84e50f9e1d0c02b8707021a02a206dc0db15d104363e78049000e10c40868125200a421c16c8099013613ec27e81670afa127430d80ff1f8504ee05a805d081203b40038135086a3eec590815701ba03141518059099a15543768007016a017420480ed026a020c5908583042601444538c51172209f400981b50275056600381350eae203c14b87d8822f031405a805d081203b408b85290a4e1f3a08bc0dd018a0a8c2c18083000e02d402e840901da04d421a8fbb00e6013c02c84e504da133402a85550dc21bb43778b21022e055e0ac87ce822f10d42728431058201444538c51172232340da81b9022e39bc64f874d032611f402b87790e1e11148fa4117858210d421081110ad61d2411b8385244d031600380b500ba1024076813500e61d543eb880b0222031440f853116410316039804f0ff60174204880b000e02d40768135086a3eec3eb875502222c541c2880101ba020c02b87130092016427284fb0a0215ec84383db05c603c407f80c48107001c05a805d081203b409a80dd086a3eec039804f00b2139404187550ff61f5c40582a1022204f458a81170bc60fbc1c285310bda200440f84fb07b615ec84380d70572055c3b54083810602d402e840901da10d47dd87430e9a14b408b8159a41a323208bc007016a017420480ed026a2c82041c11702b2001c05a805d081203b409a80dd086a3eec039804f00b2139413684cd00aa089c34e846308de020c3e7875f021a02a658983f31629020e003852d0a52200c3b3880f0216020c03b820905d612e416b84910f4e02a43f8808f1391056608b8007016a017420480ed026a037421a8073009e0164272826d099a089c34e846308de06dc29685291006056440741b7800e02d402e840901da04d421a8073009e0164272826d0f9e1f4c29387d902b3401484382d924220bac2be8ff9041204fe24880a6822f03741518059099a45c206ec05d081202d402c84cd00e601543cd811701b903b600380ec822f0154039879b016a1cdc152805d08121e4421a8059099a001c218852520b6151c81482a7059a1bac14485eb1c0e04c206ec00701ba1e1c076c2a721f503763c887370a5a40a47d186ea80bb01cc02a804f086237ec240805d0f12037408b923681bb0154039805d016a013c3c484310902001c03e8dfb01b90176218805500e6120400380b500fa013c6fd805d0eaa1fa403080dd86a225da060c95906922572041c0db12850176041843100aa01cc2408007016a01f402c84cd04260a8c06e87450f9203b4060855912ee327c376805d02de0a8c2c18051171231240da827f027739bc0c9822d1efd0306076808301ba1f2405a8745009e01cc02c800700aa01f4218848101820a8c2c1843509ca11bc3f1813b00be06e43848b7d172208246c28281097a2ba428c812f02be15ea09dc7c912fe0acc3a2816f000e01444ab896b036e0a0406d813d025e17ac84382dd09fa08b43dd40ed810603743e480b50e8a013c0398059099a001c02a807d0862120420d80c1054637ec29283fd080240a437086eb0c2617ac07680fd027d03b63ae80ed02161d8c802807f12ee017c38480990f42079c15e8c79190a46fc0ea40dd88e6013c03980b5000e015403e8431019312046fd9238818310d42188549018211cc64f80c9245a1d5a064c4730a5248b43a140c18f921fb42948c9f12fe06e45c84083886201540398481000e02d403e804f083637ec15380c9051a0a2c1ff812d05720b3416382c901ba020c3aa87490e8a1d5c39f87310e7248a42c182a3084e05b40f39237131626144b3899b134608b429c408381ba0a9c064828b05920b341718073009e02d420d828d025a042402c800700aa01f426682a10276178c2f681ef03e6207c3b587a902b201fc04180c10e2507ce239869a83df1fb43b187a102b201fc04180c10e11037615380c905160b1c16682e3057201cc02780b508360a3409683ff021210d402c84e50862015424084cd0f121e6c39b87850f3e1d6c152869b084e11b47ad879501ae037425e878f0a320f6a064c2a7086201540398481009e02d420d8059099a14942a2840105120b8c16582c901921e6c39b879f0eb61e0481486e10dde1b44241848709721e52064c2a700e6)) (q (ReplayFast.packedGroup 6 0xd2431f425d86ce3d5c5a3424f832e4352112c3af1e61087610e8acd07a2343a10ec3cf07a62b02102c3b11e61021e043802083e70bcc01a800d0b2907be16c8166836f15c4230849a83530b5c2bd415988f6413c23f4157855a0baa088c4ad0b8a04420a8c0091cd904fe2618f76827b081c22384ba827709cc0834125859605aa08bc2730a3d04461c09214821f2e0463581b912dd043615382c905d5042e1f9883081fb12c471c40ed85de437478040e5847e0f2c07240dd8022005445840db9c5e3c7a06ccf531051032611b8a768183057407840b395560f0c5574099956629fc10d8ae281070a0448d407385261842030ca85151e0f0c544405fa1ba0c3202ec2f10d22355476a832d0619015e1a1869280ab0bc46a9404f832a003c893402d802e061470f8302804f199c0b44007800e10c40138083081e1044209804f00aa01f42408057005a1fa43cd806112c2017406040578862020c208840f009e01542408007082601f401387450e6e48a44b083b5175100b621880830822103c02780550902001c209807d00ae009c016807300be02645c18b89171a0d34268855120861c243f28b9108de03341da83ab0fc609cc07e82091d3d02661db808280e7009c0038083081e104c027805500fa255a02ec3b50105013e04183ab009d015621880070106104c208840f080e015c21a8055055201cc231847b01b214942a3804900f20b341448109026201742e180990e8e1d543a28329083e0a7c33e409980ba020c208840f00ae0a7409e85e90bd61994375862f0fd21fcc194837b06a9017604184130822101c02b880b0e9a0a7c7e2404f8862001c04184130822101c0138435026a152c02787cf00ba2df41408ae8810700b40648435005a13ac0138431171a043406a814502a2105c2068ae901b237ec1ca848116fe2e0c4978b8480af009c01680b300ae105c20987ad1bf61bec5bf4057805a0354085802d080e015c04c405d973e467c57e4057805a104c39e840f080e1ed4218805d08c6015c240405d805a104c39e840f0f5a009c00380550f0601f4239806112c1015600381c50552020a027c435000e10c409a854b15e1009e02a804f004e118c0168415082201743d68dfb038a1e0c0dc835080ab013c01680db00aa1eb206dc02d009e1ed4013846308da11cc3d98783040607140e182b505520264203810c809f013c013802d086a086c076810b01ba043c275810d01b625ea087c10b01ba03b402782190436009c1cc8413076a0edc1d58c5f1912005c1a48fdf23361fa47cd874481db00b4076804f043600b421a91ad18f9043601690d8821700b4076c4110193106406a404f9886009c231802d009e03743d680c9069a1e0c4b5847300ba1ed206ec02d00ab105c02a40c988c6071401687ad00ba1ed423687b30406070c15a82a903361eac39e87b5086a001c21887af026a152c088852d1661013e01380c9009e25ac06dc46303720d34821404f8192009c231804f00bb001c20c807d00f20adc02e40c9882a013e013802d086a013c27580d5029e105c6fd80c91e1a32bc1a9898281931fa43ed84d51899031600b8ef6810701e402ec2010385013e1cc802718860ed422990a9187d009e01680070862014405980c5081e10442098407076e0ed41d580cd004e086c6248c43187e311423d84810406013c1fa83f3161a314409a81311d3e020c137810500f23ee4483809b032a1dd41948772809f10c4240847b0406087410d80510e9a202c3ef84d10696201c4b58e0f04e606fc3bc82eb03220172013cc7d18be32240138ca907e61f7c1a580c8804f10c464d848108f6080c02884350a96151c1548083059a009c1758289020a042448b8195009d03263a6869d10150316059802d086a10c406a814f02a2105c20c80d909d6120405acc490436326a059c02d086202cc06a814f02a2105c20c80d901921eb2059c02d000e10c420784110826101c3d6873d0132015c3c1848100fa48b204cc7af0e7a1ed421a800708621eac2a58135052d015e21a8431055201cc2a382cd00ad020e15481c0804f09bc003807d00f207fc01381a880af0a24084805680e7001c87d405d857218f202cc2a90269015e01687ad0f6a0a9429282851f8e18bc3c186eb01b217ac024813c80ab103c06a404f8efe1a6c399402d8132015c02e843100b2020c82d82a7086a01cc02784e504da10242a382cd05d603747dd80b500aa001c028802d12e60d7c03b8c850412081405e834f018900b604c805700ba10c402c808320b601cc027827706860154109802d016611f44bb8c491d3a083c0548c5a816700b4179805700ba10c402c808320b60a9c21a8073009e139413684090a8e0b34175828904ee02d402a8213041237e44bb896b0966083c4b889790c3a115c414402d80a2026402b80b5000e0174204843100b2020c82d82a700e610d42a382cd051204c402784e504da033c175827701ba084c23180b312d6083c30b8d8301b643540c1896d001e22d4016802901fe0c74062908503fa04fc25b40db832a065c45a8975063a0d82059c0510132013c05a843500e60164272826d00ba10c4041905b054e033c07c84090a8e0b34175827701ba0d0c02a8213000e3a7403b80ab0412081405e80c5032a241c059820e818b1dfc237877c8167014430c85a70152) (ReplayFast.packedGroup 6 0x7ce17c8f6082f30bcc34741718982117c60a416f898e0e020b6c2f3220d04a61d78390823b0eb427440e185de10aa06fc3491eca0cfa061c4c31fa902ee18d89088123009444b802b111e007c0488ee1114e0e441f58e1306c605bc0b683ff112621c401e845906823fd408e409180a2222c036885b002205c40b98399095d01b600f80bb1c5221bc440806d10ca221c00f802b111e05c40b9816d046a037c2e58dcf062a224c1b1803b012101b6015888f003e39ac44f889308ae11e4028888b05da05c40b680df0b9a20a2028c02b111e0c64440801f0056223c028886f062e226401288971dae228442d83af004a225c7e4888705322292028c85b003e00ac4478025112e0ebc1c984c7110e229411c84ab0185007e015888f003e222c028885b00da171c2d280c280db00ac4478025112e0f4443783bb02e205b40704051803e222c0158319111d007e094802b111e009444b83d110de0f3c45283bb02e205b400f885b01c21734300888110f608fc0c581970636226200fc02b111e009444b83d110de0eec0b8817302da03842e385a5003d00ae0b8805100da216c00081730056222c00f85ad05de10ac2188339112501b603680518056222c0288129802e21ea028c2ef22ca04a46aa830d02523554449805110c200ac445836910ca0c3c1dd8025112e0be46ac8435052d04a6177858c81c70574031c0ff01e10146015888b002a0bbc0b781730912224a015c025112e05c401580bb063a22647ea84c70986229428e888711422204287841d046e21bc07f883c8057216c0128897075e009444b805107760e4c26488a700c621846fd88930686116479c802b10c9018e177817102e6003400f85a70b1a00dc4494051912637ec012889705de0d0c028886106ba3f4c44e84c9061e229c329918480a305bc0b9800d006e018a015ce41086a3f4a012c0070056222c17a800b004a038c018802500a2223c015888b05ea38440948864819705bc0b680ca825304a4091c17302da02446e8831081df11648fb40259102009411580bb0246216a012c051111e0f1443783bb1c52216c440817102e603bc2d484730049048e0b9887b001e3852077c5db110203bc239885a81df216c028888f02e205cc01285a50c960c344498051111e0f1443783bb02de05b41b488651ca221c401e80ca80a300ac445817102da0144437831910b6030c2d585cd0921030e0b88173062e009444c819d11010146015888b0186014418b80f5113208ac05d885b110205c40b9819d1dce36d401240518056222c18c805081c7038c438405187aa2294061802b111605c40bc887103e603bc02882f500160ed409141f385ea05c40b9816d0e36208c25b84b282f30eec071c1791125014602880e30e4505e601e81788187121c438802b111605cc0b680ff03e621ec18b8859035a1d6438180eb01860c520f9c85b0056222c17a800b006207cc1dd889302f305bc0b683f502f21af20f9c02b11160bd4005803102de05b425d886111260fd408e85dd03e512ee018816f02e605b4020886511260fd408e85d90b723a1c048448781fe121c42d44b782de05b437281410e61121e015888b062e226417a82f302e205cc440819d000e39d400588610062121a259ce11017d121e0069144871311641b491f680572204015885b0966228443d8171002205cc0ca801d0b4e17c486a8213090e0e6417d8389114a46cc193438980560e22259c02b10b60e7c243887a895f3fdc00f4487802205c40b981951fee00721c4c85b002205c40b9887b032a00742d6860301c6062a015c48710de0bec1c180bb005638a407f838907320e7c06788a107ae0c7c20c921080db01b444944ad831e44c21c4c48710de02ec71483bb071219a46b1887b090e21bc05d8e29077600ac4478f6f1ebe20cc1958892805702ec243886f1c52121c43783d5114a21ec05d817101fe0c6c44c802b1102065c41d80e3846e221a015c0ff02e205bc0b9802b1042053c20b886101c6209a243c48710f5124606f8887046a2202243c48710b612444494487802e05c40b9816d1102065400e85ab0b9a121a255c5ab0b9a486a248c01705e605c40b6888100da16346f8848680db05bc0b98031007600f401b886510e2218405b814100ee1c0437f806d00f112261a58062890f037c23cc235110d11ce0ca887a88df0f0c72c83111ebe134c72f446d88c240d424f81fd22cd10c60b881730022007c79b830c884f08e40aa8e5b01ce174436744218022005c47842c7858e0b44097410d821a0b54097441d8a1e0f2c11c8e5688370bf434a40b9808202e21fdc84f1df239421f7c4c905f2372a1f3c44d08550f8e6358c6518ce2c44637852318a50e8e22b88410745015e1b4803b00ae37ea1edc65304990e8e01d84571fcd0e5611c868a81ef054c1dd80f687030f3c858437f880e0e4a1a8c2f30b190d3e1cf801720ba086c18190db0c8a188434b820d09e6136a111c5cd0c3a088a17fd06507110b7616f82e703b90aee22888290dba3c4215cc50f1e7a1a4215ac26104920b7c11442b388b20fe44184087810e0622158c2371dcd048e0918e32855b43b401042a381fe009c6d242a1a1ea034a14ec197046e3cfc86a41258262049409a4299846e3d9a14bcf2306050a4622c8ca8850b0b9c174822884df0654734426b88a6))) (q (q (ReplayFast.packedGroup 6 0x347c3a78d210eb634a4692851d0aa2143c40e8411207106c66918579094615a440c410785da1c5c17882ef05e6341418c82f105e6041c68f818f12560bb438b82f105e60ecc6fd84bf082a1394275850d0426110435085f90c5e2ee2083c74f0eb643343af820705e20bcc866874f1a421d6c6948d250aa2041c408881d082a15943f382b708e21e62083c2f105de0bcc68282ed0e2e1d3c3ad90cd0ebe34846948d250aa2347c45588a90a22041c1898319076a40e417682f3102a1ff43fa87b7094a06c43ce83a108e219d43f586370812107c406410785e20bcc3a78d210eb634a42a8821309a60bc417782f31a0a0f5417687170632041c1da80d108321ff23afc2f105e634846948d250aa20bb438b82e504d215943db881d09a60ed43fe475b85e60bc463a8ee30ea11d6687880d48eaf0bbc1788c648eab001c740475389920ff4772474f8e9e1d4617882ed18a91d3e1ac8dfb074e1d3617882f318e91d2e1d783591bf51d261d6807480ab114c02a47018cc21c023a3d0850b3d1d162638fd48e07003c38142238732088a3a1ca071b722c520ccc44703311cfe15780d48e7b005c4af4739837225ca25ec4bd1ff51cde63187339bd62c3a25ec1a90af6127417184bc8e630bb48e083008e5f1cbc009800d11e51cbe4ac800f11711cae0ce843e8e53065486a472381ba0c022b5c93b0ad6275238fd1b3225a484238dc3c30d7115762ae8cda8e2f0bcc1788cea8b971a0c6c1819f0b96409238ac4590d311c4e214860285ff0e7c1e382fe8e1f00f4384c45922f11b8e71f86d3a2d2396a214c2f100761d821aac6490caa0c341878d61207e3e14211837b06aa0f8421445ff80760da4308458388b225c22abc453018a0d2473c45158776394226dc3c301c2367c81144d786d2353a02bc3af00ad0d160e991630bfe3d7216dc00720cd0a7e2c18345202a18dc36986e3053e145416d825b0aae137214fc4db09ae0a7c2ab45838b06161426b4707802e171a382c15300c51c0e8008e8c8e03192431140eb81d6059a0abc2c902ad1206275848107324262147c3530372019473b408d88ba0a3a045c043200d022617780891b7e039c7e885cd011a1652044c2ef01121954188808f011644ea044c59d20a602246a546ff8a1e40ec27a46fb825e103409b46f9a33e2ba237bc00f002622da37ad1e71aad144e28783c7047238b476244a7888210fc2c28513094e383235bc2370d6d0e560aa83948ddf0fd46cd46ed98ba1bae17984571d6d1ba63178ebd0bed1b9e22986d08dc308ac80446d185e63ada367c1970d6f41b475946a3846e199234ec2f108a61a622d5c2350b551a6e007890885970b2c051456d87e615b2346c19d1ea11a2e70b8a008d0314648ad85e28cfb086c3174671800e0bdc2608f608ccf0f541514665801e44ca31fc09f02d118f64a3896b050225fa00fc02b003e0c5231cc47120e918be0cf8627801e060a086c2e30219186e1cf91f28c230bbc817460f807a46fa2f9d0c100e917be1788eac89fb115c27e40df88a6037a159c03d05650e8e1b683a282171164085446588ba119208ac2ef022917b61789212854b0a947cd45eb85de41aa065c03d019517a601e91a88bcf0bbc8c341b184d206c22f1c4bf2355037600b80dc8bb3009444b406d80da216a015c02b111d0246048886e8bab014444545d1802e3d622e5c00f21590cbe178832e8b8f0bbc76a45c585e235da2e1c2f11ad116de0e281ff1dd116c61e2885e85ff0bcc17f45ab8472302a2d4cb29046a2c222d0cebf1635167e1ec850a8b0f06e4746457f85aa0b3c0784573802e36a22b6d0e3071915ae0dc8a0a8ac706e464c455d95ba2d8467e80031a6d156610d908c8aab398c0c04553850a376a2a3ccc3078a334a030c0610a8e305c1e28c2a8a8f0f1c1e58c10816708dc11f80b28a8b2b4c11b8aae8a73005c137453196220f0c58a452da44a18c228bc3c70a2d14a61798fd91e910b7616482dd051112a633885b0838314b44f9412d859604b40b441b183fe06c203ac0750a4d04ce22f850080eb0bdc17a831f0982156c272844300ea14c4918855b08be11ec1af855b08be11ec15781c105c6240482d407585ea0bdc9188531055e13042ad84e504da117c23184cd0a4a042429c847b0a52151480d8075087248440de82eb064204cc0f28019082e15fc2418fbd202e01fc08885530d361ba43a886b70951044640b81110e29151616b8f1680eb002417182cd05b2070403a812e8a73117c2ad84c104063a7c200854a8a6337a422f855b08fa13042989211096210248d24531a036149a296c9c713da26c400189ee8a5310240b8452788be148e26085008a2f0f2c6334501800e10da27fc0150b1513f61b38d651d7d13ee1ff83ab0721137e8ff8f1e88eb0bc41a6847489a3191c7c144cf898e0e5a25dc343007a46f225bc041016e3cb2259c03706961a4a11dc519235645742b98246845f05046fc41f1801e06741e291011cc2192c11d822f0b4a360c34180211d1e060c21f81f11c460a6c82f44af85de354a255c2f9098e3d8209cc5b31ac6019c18281392089124617b809b06e9081e10381aa891316046f94487832a065c4884479970a444c5c6447384361a3c34284d8858316041608f9f1d9d10d685a8300886300dc418441d9aaa3afa14bc1972261) (ReplayFast.packedGroup 6 0xc5c0ca84370d6e2d0c3d583c30f3110de59788db086e2c323d5c107165e23ac4a98195001e00dc8878f2888ff3b8c58a443784361a8a1d6c66b22a10cde1d68ed68663001c17a8de081a72c3c0698b1e844311643d5817881a7041c0038337086e0e0c5898ae9002e034c5858acf08b208f4581842b0cbe138c4a28113138e00ec1108b00846347940704221820e3a2a069cae9066e10dc1108107162608c422c83f30e2a20a43108d9d047a2c9411b86951e1e3d1c3d0839904260f1c47080d301fe29a211ec10708b21fd2118cb13168a1f7c0764221820e2ba400b8337086e2c4c1188b2108b20fcc0bc87150856360c6b1859d0cbe138c11e87e70442065c7a181b31ac20d0c1a4842912a108f608384590e2a16740bc86831ac6360c11088db1ac20d0c58b8197049e3d0c793843f042606cc250823d0f2e10b423f42219b0606541108f290b962ca211ec0170efe119c3c08a6e84632c4c590810708b20c6c38a859d02f2360c19884cd11b6088608381950f421ca47468f291ae608c411e829b0442079c43b88751bdd1ff61dd8f468ff706547948b0c8fef394c58e45df89623a340d985df01191fd61e1856c8fe711647294437886e2c7a3dbc1070f6d1fc60d987eda30602323f5c18f00d11fa622c845316bd1f9e083842b23162d523f2c3d11c520c9a005c00700151f6e3ed88e88f5b07243d647e3802e18bc0cf821302f510de19b843715fd1f060838d80886f2c4c21b87df020e1a6431087c115d11f6e6a5818b0f9b07240c787ada0d241fc2b3850d09e910de0838b130fbe2ba43e68ae90fb62c5408380070fbe1a446a682f9098610dc7b084310f5a356c4a347df88b22c823edc23716191f5e1e8837e8fab1f5458a4431869610c47958f968fab47ec53247cf802e0cba3d7c39f065d12ce0038693096643fc6ac89468f5b481458d46af84261ca219bc337163d0cbe7ba832f0dfa0cec7f043378f5a2bfc08387af16262ba43ea86af16662cec59183c308a608dc7c0869110521de40bf8d551b3a171c19b83108d5f1f5c26087cf085e2c441e181070fb21a4441486c71b3a1abc58647d988a62c623eacb0f0faa1f5e58883c3163a2c341cf821b21d11f5658887d316191abe11b91390d5d1f4e03a85f3073209dc6cc47bf846e455a3dccb4116862c9410d824e8f5f2c3c5898ae90f5e1ee43e78b0d16322c7411b87bf0eb51ee60838b1305f21ee45a747cf800e382c22681070f9b1edc58c47ab86921eaa3e2c21b046e3e023d6c7ad163e2bfc5878b130f8a2ba23e4cb29217e2d5a3e2c01705ee1f145868b17163a08dc0cb85270f922c623e5c3bb1c511f2622987788f8f065c3bc47c5961a2c5c3dac2370436065c7bf47ad963e2c3c3d687b515d22bfc5898331963a041c1cf80170f82187c19887608f832c7485f8b0c8f6b2c7c3d687b5161d1efe30e8eb28f6b1ed4589810715d21eee58c87b988a61ede8c5842a8f6b1d545838af316a22c9c10d86a30636238a3d9c0310ec51ebe3aa8b148f5b001c17b8b130a4e3f2c5878b1b020e2ba458c8349107e1eae6b18d608f5306543d3c2370ef11e860ca87788f3f0ee403a479d873201d23cdc3d71c511e661ae8eae8f2f041c34c868f08ce17e4341839923a243523cac1070d32119c2fc839921aa084c8d947919de241fa3c7c3c5046a39823c6c3b90f1337ec20b8e368f0f3fac7804785820e16d42c3478382ea19aa20cce290776403c1cc9211083238da3c0c0ff20051dfe7c1900d1e251df61728dda8ef3041c6e0477584260e648d946d5820e0d4c8e74129800e3dc204bc6d5025101a60038da501fe002c71482d1005e0ad41248097019a0ba403491468ee7041c7c047719e26412486a476f861e398c39443ad879e0c4e1d683128ba7041c8878d9686ff130c1bf85d28edb003c89a43e7820e0f9a3b5c3990ecf0fac3ab409f87aa3efc333809f1b491d8e0038ddc8ebf0db42f2475b820e114c41442678ae2099a36dc6db03151d5e1e883908ea3362c0c5474f846e08d4566474d88b20fcc21847179bfe00ba155c23f011104de15581368ceb041c6b945659da2034a290c585043608648e44511a3de062a275c9b3152e0da454c44df802e42da252c9350e01128e1cc85c28273084c09c42f1a0623e52095c2d1025605a2176cc4923ae2c62083c2f105da041c62a42678a06099c28541078e9a041c6b644718a9e11ea20fc281041d0fbe205847a874328140e98be0860f001c1f741078e9a0adc3ab8751062e041a179c3d105df0c1c2048390856f10242078390836315a426f411d9882457c5884107820e0c9417882f305de34143a282ef05e20c1c20482f31a0a0adc08e84150361041e1838319020e0f441d0410786b6041c3a782f105e62ee46908d1f183626640cb81b9038a1dba083c751083e041c1d38471074235b40834471820e0bc417783d118c9107e18c87568743105c7d943138986468c205811c856f0bc4177874f1a121d6c688854f0aa2343426191a283630bc41778d0d1a1e0c7428e8d070a1e20720ccc3a71d39041e176871705e20bbc1798d05062e0bb438b82b707720bc41798d1f020e1d3c1778d05033206c415b83130eb60bb438b8dfb082a12f46bd90410a4106c617982f11a4e1d3c690875b036234a215bc2f105e60bb438b81071a4e)) (q (ReplayFast.packedGroup 6 0x5e43fd8d831b3a2c5c0cb824f0f723d0c7a383bb0536065c22c842b0cbe138c3488d4d097e13347b6877903ce08ac0dd850b0c1a159c312807301b11fde1f98459002e1a442158d4d0cbe138c3fb88b1085222e48918b0c917324fc08989ac9163253c214811313991fde7df83630f6603ba3f9c38316262bf457887f315f51abe3578b0e8c4f065431346b588b215b2357c6230702034c58986af0d691dd610d839f1e811ad63ef86b516411c560ca85588d6b0fcc3fb46af95d2005c58986af0fbe1c540bc46af8d5e2c841f985190fbe1ad483f818f0f291ad628c84bf0fbe2c3458d8b110d2a1dd435a46af96421f7c0bc8eab1b060e6418d91b30d5e236a456c3d5229d22ae3d78b6491530cd4393438980760e223eacd9d0b29188e5878b150faa0e0431180d28fd3358c347462396262ba426387e916321fd432d868f1ac6005c17c84310c451c0600287008c47188c4a3881d21fd229e0cb88a88fab034c57487d5114e2c5458984ab162e065c5888b1b11530d9c18681771e9a192a453c16f1629227e3b086028fab034c1c08ae90faa227c2558b14913f2c4c3ef889f0d2122961d88fc8913f2c4458d83670c991f5644f87d49143001432447d5962a2c3458e84c704361f5418d876d11b5227e17b84bf10362c541e7868087030e0458747b988a6005c13590ab0d221a3c59283991a9a360c6b19123049e3a6c53482131e0e2382333d1970cce0c9a3d5c01708ce0cac85c47438f5e2d5a1c0c3810f562ba235ac4570d6a42743b947159ac61ee2083c1070e291c0e083874280bf041c02f45d7820e1c0a003c0070bad2276083909e8dff041c37f46e9820e1ba237ac1070de9226608390e0912f041c825488f800e3762255c007095511ce08384729117041c88841f3800e07ca15dc107057522060038eca8573041c15c40d9820e03622fec1070bf921ee0838ea290e3041c8c2452b820e14aa437c007231d21960838fb090c7001c6fa4113800e044a0c6c10703192186083922e90b7041c7524859820e3d12420c0071bc9165e0838596907f041c7a7483d820e3bca41dc107230120d60838e4e9057041c8974829820e3932413c1071abd20960838e2a9047041c6ae453f800e14fa410c1072111207e003906e8d4b041c352481d800e356240dc0071ec120660838f3a902f001c7e54815820e3952409c107106920460838e708d5b041c3564593820e164a242c1070909203e0038f1c901b001c78d480b820e3af2403c0071bad200e0038e749003001c708458d820e16322c4c1070b11164608385908b2b041c2ca4699820e1a623fdc10710511a3e083868e8feb041c412442b820e10aa348c1070d211d860838760800b041c00247e7800e39ca372c0070dc916ee08385ba8d4f041c3534677800e19da3edc0071c051f260038e408f7f041c6bc47bb820e36423d5c7ab1626041c3dd47b98d822c623d5cb130f9e0e641cf807516391c7e6b0910b0c820d8c3438f05206916d61cc8f848adb041c6a94557820e16d43dc44b382ee36ea1c0cb1516260e040038e8105f241c42ab8b0f0fb20be41a48b1116360d9c25943818702034a2abc0071d022c621c0c4c5070113ce1a48453002e1c7c1cc85570ba2153c265c2132055107632386c081a72bfc0698b1e85630e6434a42598b4e42ea069c107083a034c5898ae904b20e0c27984cb0f8a1eac34c86210ada0ac408386990c421f240cb87db0f7e42fc11e8b428f7f041c3df47db8fb642fc18c88ea8fb70c6446e42b1820e1a6431087c9032e1a446a682b10f7f0ae459747ab820e2c4c1c184cb0f8a1a64310831d0f5623ac85f88dc8f57041c3488d4d032a3ca40768317164915b659890bf16c913ce589856d0f7e1eac3ed810707e611643f381970e2a05e4414859d0d0636740c5844109e63d1a3f3c8e516821e3488a8a6a8fb7041c5988b4516b208dc1e190bd032e144433591510d211efe58983190f56239447687bf11b91e9e22c87a68f572c4c3d5800705ea0ee46fd83431ee6042a3d5cb31046e47543d0456d862e1eac2b683c30fb515b608384590ad91f6e3ed831d11c11f6e22c87a101da08dc59247ab968a1eac5988195178902b628e80ad105516861a18dfa84b32ba420e80d304b2168458987df020e1a446a687db1b26041c34c862116523acc5ab47db820e08dc5948b2f032e0ae2179c2f31ad91f165a5847f0fd11686069841d15d2096458985a116a62d3459387bf88b2065c3d345a18186034a12cc10716260c5c2d0825916a62d4459384590f89096658982590f56116418e88e105df0ebc42f8dfb07760bba3d5c31d11d909660838195001e0ebc3d587150b5e17e4011825903051eae007819516621efc5b245a19626030c5a98b2708b21ea418e88e28a6310a44e8447f800e0bd47b0441d963e2c4c0698ae9083a11fc2988b17032e2c7435b8b0c8a63001c08383831ce63b2c22686911aaa168418c85308b43168446d447f88fe034a2d0c1070d2235343fd441d883a2c7a21bc107214910760698ae9162611fc21b831d083914c629885a11621107620e87ab020e1f643e28b0c883b001c18b8e731d96113408383830d2214c4588841d16351eae5ae88eb165e114c3d4443785ea149c18e8107086e23ac46e90bf046e086c30c8f811a9a1b1c22b87da886f) (ReplayFast.packedGroup 6 0x256645c848118c9254e00a856c8b0f402c2c44065837201942c34951846e086c43d494f98de31ac2348c408a131434284494d898a201a4a5c77302fe1de2237c23708dd251e0a9815d152a08d41e28fd0928b06548f84943846a0f146db493f9742000c53c470586de074c6de8dd304561c1249ec957001a23c2498c39900ea11e2497c7c918ad144611f83cb0a212396473881711c91d668598440870b0e641c287588d37005c34d492b846e21ea46ec8dd12f52406009858d0b4e06542eb8b771d09166e3298f0088b7116c2cd48f387023182476c919217e245a475cc61217e317a474c01311690c36009893a810f005c0ca80870619239e6228c8b217e3222472cc45191647ac64348e3832e0e02470c9ff2136283a46fcfd90c3e28444ff90bf141d04e609c882291bb01d44bb48d98c063ca245cc035007224ea29fc21b086d056625881590a7d0e2e3ea838a889f113c70c48b19fb2180c63481971e5231c2456c0391075227e44f818a8b2f08dc2cb48ab802e315a43cc00f032a227c7a84877802e004c4b643ad878642f411b83ad0a2121d61e1916d00e91ff614a852c8fe70ce41998f348b6b16d403a47d9832a3ca227ece4309fa04fa3e2c3b100e91eae01b8946867b00ec1b4833c84630f14118433d877237ec1a1833c89fb0eec1f584fc8ebf08e43df47438f1a0c92395c3c3218d1c2681087568cef3cbc07046239da60382308c00f0ad9183611c85a984361dca2abc21b1139150622c853181de10ac1b18d9f0ffa0c52240c34b105d10ee22f85f30ab60a2448082a708fa120427384a10c82143421d44dd80761c22253cd7f092b1d8430f43e98062002a1eac7271dba1b5a1d9c01722f20cae308832b0b150cb63e58ebe85db00ec2b642b180761d7a14dc03b22f1095610d82548483086c1204255807621ea128ce470d21090611c887a843f0d0c1588dfa818b03147d784dc833b08ac3b940d380462bfa039c2f50ced008e19683830aae034c2778b13033a0954202802315d21f7c03981970d22353410f8b0d22461fec6ce861d0d2235345908f4707760904759822b1c522992120ca6f1d72062a10fc0730d1e360c3488d4d032e06b4455818b0312087c1d983f3051a0fa4426421f858621dc43a8b31165e23741f9862f1d1e094410f81e7222a0902039caf516ae2d64594821b08b20fcc0bc87730ff6360c11585a91b3a29ac1c683bb1c52189c4724023865a09540ce855700e6034c589802305360bb422c8b4b16622d948a0831914e223b41d99197001e14c42fb42ed85da008a1d9cb650cfa23b2176c3190d1e360c5868b1d0cfa236a14dcb1301a601cc2ab832d033a095401182f515d62bf422c86911a9a0c6446c8ee7046a298c7df800b06c600c4077402395ea2d5c5ac8b29043611640bc87730b4a08ac2d48a6b06323fc447280f9032a003c0114255865a01cc0698b13098a0cc412a82ed15d2065c14d87d90d222c441c0cd4d1aaa15c4230818b031208ac0e48dc91df2127a14dc4c5066213bc3f9842b0cbe1a446a68d55032e2c4414d818b161a08ac11a83b31c52454c31142ed8aae2c5a12ac07301a60bd416d8b1301a601cc2ab819d098a0cc458b8ae90fe60c643478d83032e2c3458e867d11ce204c474419d865a2c4c06984ef00e6155c25f819d07aa0bd4280844d099a2c5c57481970d221fec6a686871b3a0e0423f8b0d16420fcc7558f4707320f848ce82ed04f609fc220818b00a2095425343e9841618bc46d438185ea12fc280844d099a13bc1f4878d07010fa60cb88db001e0fa21eac2f50a0211341988881162e2ba414d86911aaa35345888b0d22461e341d9c72b14d90a6e2a08b19032e1a4434785a71a9a360c5888d9303121eac3a182c3045a23a443c81ec833b01cc069855705ea12fc280844d033a2c5c57481970d223534343829b0c1a3efc1ea84952256140a14dc6910d0e35340cb829b0c19067618c82f5097e1404226833111022c5c0ce81970a820ecc3488d4d0c1b2c348918a6487670f5489583b28a831a1c34843b385ea12fc2808d950a820ecc272419d91b22bdc57c819d10250e063e281970d221fec3bc86871b3a08ac1c08f47077618321c0cb4514e20e045b1472b9d7e0f1453243e98d2210ac2b685a70d0e10a401b8023004210fc2209013204e388a0f6c197001e18bc011872b08820fa40f6852091572c945a188e10fef19f42fc86988fe7115c2298b5a8e872cb43a18b2a8f97355434847b983a619d23d5c19716221d0e1b38ff28daf0d04312c65b0b21155e5748b1301a601cc31286af0fbe2c3458e821b0d1e155c6c186268d5f0c241dc84152421189617a84c505b60cc418b8b110fb210ac32f86911aaa0934311cb19163627241b387c90db2251a2abc31d11b50e061b3816c865b034c0398745162901ce0698b130702188c3578073065a2bb459f8b3916462cf422c9141043605e43fd8a670ee6360c6ce822b0cfa3d1c3e588de865b2c4c3f980170c4a1d0c36b845902f21a642ab8d6320a6017c19683008daf065c5988b65168a0e7c10d87ab0dad189600b87f7115501ce31183810d5e034c58984bf00e62bb459f8b3908b2065c0bc86910ff61a0c6a68d9d1e8e0eec6c9822b0c1b44ac283429ba25622b2039c0d30c460e043578b1315d22c8422c83f30fee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c34940958176032c007890f019602ec15a801718ae31d4254836900020254643831d0746128a04ac1d3068a2a6c04a831d190512a606580bb002e315c18c8c66894721bc64543a386d20c2c64181970a222a6c470822b031636c412642b581763112095c197057102ee06580bb0eb60fd425183691b5e0e8c25482f50616003c08488911b660eec367886f12322a9400588e10f1a369415a8ca705a204ac31f88548d9f003c48a8aa10f1a38a418e8ca104561b3c6484891819602ec3ad83f509460da46d784a905ea003c448892711c60b6c48c492790de2a92471c30b11c208ac18e824d0caa16746c98c4691230da4126864f0cb6480c7c3475b819602ec2548c4311221d6a470c4611c5225341eb489185ea032c44882db18fd2246007890d063a31dc0cb8bc48eb7003c0008c7b121a0dbc1a28705153112a600780170d560da41fa8fdd1b660eec084890905462a52251c3691fb912360008839212a19d21b5c6730c4219ac6a68f2902fe3c3a05dc4a3091a032c00780bb06d60bdc254888105b61d6c44883191231224618c84870d6e245a3adc319120d12a61b584a90dcf0bdc16d44a9802e21b46308c59032e1adc2de867118bd0dae23080170002314c37384ef098a01cc23f8c4107ea17644488c6918de31ac8a0875b08a61c846ce869510720dec35e839d06d612a2373c3f5001e31046388c69032e1adc4858c6f18e21e341ca8a968177032c3738317001e005c05d486d802e30fa373c00f002e314c18e890a8947128c065448d8196128c1d1848c8947003c00b84a28d57005c62a45bd98a61b9c62d44a398ca243418c8c54891b003c00b8c6d18ba0c6448a448598da0c6c48a43a387ea44840e9836d08ae196432f83a30d56121424643dba2123192065c0cb140e128c06583da8b6b08ac6a583f183920dd424f43db8bfe31d2178c3db0855056e6418c451346322a04ac1971eda0bc48f88603121e0eec2de80951b49032e25183f1140a00f42c688e10196056c2e3845708a6294c4718a4882b7131401e90530ce616342e185c70732115c03a815b07020cc40cb85b51455056e5258a21131e2962065c03d0b2a17740658fd90c0617dc829867307ea1cac527886d032e364c7b6889d03022894116823303ce08641058d670d7a18c409083bf02b52386502803d20a619cc49388e112b21314226845708a61af44038a53077628b42b88f8b0bc629524acc03d0b8d23862628331007a3f6430f90530d8a19cc2e1839900ea23845004927940a00f41fa872b142111b61e1905887e3128c23685ff07e200e42c6892718f6271c1c043f18a4a176463f83f1188511b625185ff08d9179e7e783bb02e903de11580f688db25646d385250bb2310c63c85e7234231ec1f88c7f08da13144038c7d08d23152236c571098214647e785051c1211b21f8cda70d9a187c301803907861cac1f8898292b3361c3398da70d86237e30f87d388be310c3338c7d13a21314403909b18a9199e3e985f30ab631fc13b8e972055128e2518a3d0cce31d4458c055190922b63388c888ccf128c333479f85ee206a333c45f147a319c17b85230aaf21044d644a38946155c50290a7007a15b22abc4a30aad16d67c58a4c8aaf117c5028a0305ee148c22f8841021243fc46f44a389461e7c2ab8039000a19842da91210cce015401c8c8f1932065c44e88810169199e2da803900aa00e4002866122423f643018109191e316c64c8c49032e000c7948a9f0cce32722dac03918ee065c4568c7b0b6a2274621821b110231f22dac0391fb2180c63b88ad18f6065c0848c551886000c54c8f290cce31fa2abcc6500720014330912118da11842da8c41116231a403981970aae31ba3cfc79f12b20c5c01c80050cc2448417b899d1ad6265461f89ab98be0c6c10d84371211267601c80050cc244842ca8d9d18b632647c588171935256618b80390b12358c62a89591f0631f24accc7905ee00e429188b9905246823cfc039000a19843cf8c6522420bd401c8fd90c3e31b444082db13391e7e63285b5807200143308c6b1ad6314a251c8b909460d746fd83990b8626a401c8fd90c3e1e7c4e844a3917216d425189f300720fd42ca8d9d0bba3f64301895914c6299c47c81971356170a533cc591f16324a4f9c0391fb217dc63b8c4318aa093c456821b18f623b63388c7c89473194476835d094523b663280390b2a36742e1839900ea31bc7c58c528b6b16d418b845f05ee210429180390b2a36747ec861f0c0627cc18d8a6311da06547948c611f16329a531cc4d1f1630fa4f9c03913c73f6430f89d1988631fc4e6d0bf18f916d62da835d18ca128e2518dfa8b6b00e42ca8d9d0b12358c6328c531f1616d463748b991720bd40848047808e002a4e5c18f1d51271e0cb8c76935b1d8430f88e69357062c44e821304160e124d4c4c50661268e0cb8f28924f20ec63b47d99982346c3ec8926933b310463790bf18e1266e13b85f293170d344c5499585ee205c62e496788ae15b245cc8b912ce314a4c9c45f02b231724c7c1970aad1ee622b87b89317114c2e24139827216224c2c00315b1260e11b91eb1e52362478784f903220b0245cc8b912cf0424023876292bf115c8bc495985ee149a45ccc671172165400286611b3a25644c78f8b1ad626544c984a300e9) (ReplayFast.packedGroup 6 0xefc18d82f507b60f9c42043db923221e465188170a7e329a1dfc03b000a0bd4099cc71098a04cc34e8c6a877b0bd4292823712563ca48f590bf1b12352c10c8191032a073c1418051090a18a440b88a31d9d022604380ad012a034c044803318ca1b944b841c787723de2044c089077e086c0e391a10fce31f20e3c4830d9e0c642aa41bb8ec2180c2778f290a22065c0ca8319125902263b08603000a0efc10d869905ea113442080890a4634ba044cf29032a0f6a043c089010e280404a80d30376071c4078a068477238c86f41c79276281c01b834b22f63cc20ddc32f07320e7c5078075214e282c0dbc41d085502a6292893b141e00dc0338075141502265028087812a034c044808701523152072c80f18ad02a637281c6810f02540698089015a021c05484290bee06ec01d804308fa084c10d81411ef20e6437e834300fa06cc7a181971906081464940a998ee065c05482131ef2068c1cc85b30bee180c7a18f6d22463ca47a881b303922a6463f8c7b045e06dc07f8e48815331dc0cb8895112601241de829d0dca17c46c185f918fe31943478381229a0d52043c089015a025406980a9007616346f885890b4a001432a84290c0606ec23e82130436174435c808707763c844878c89034603fc08284c101f22a6c11d80e51915174610d86e518ce0814637447d8076001432a8823036609340218e1d06861bf41cc8f310ec6319a0ddc03b0852187c02485250376084c14acf7907320cba0ddc0051046227443d820f0d3a0644119829503763fbc14140a98112025406980a9101e31d2054c09501a60224056847d015116ce3238f8488fb086c63e821303270edc7bc40a98dca319405485f10bee17d46aa85a71a9a367c30e8697010e3c3c106890d18fe08ac11a84c51532426c20c8c7c8153225444985251b4643540d98193032238741a180a908ef083410782330ff9116e7bc8efb0de10efe3b0861f0a4a208c44e820d041e064c0c88233052a0a0c44988950c550ef61278c76853f13140994089811225b44b8803b053e25cc26487010eaa25da14fc03b053e17fc4b7429f800a192414f8f8312f50a7e17b8523089a45e2068c30718f5022601980ad012a034c292808900ce0342147c91300ea245a0e5cc6f00ea31aa068c09501a602b404488650c3e034462d8177038f17fc62940678b1216cc00286a908a60d340dc84771046019c10d82a482ef0bdc22f8527108223aa068c09501a602b40448033000a19241a58d608113219430f86030bee00cc2928895112631540688c7502ee24340448c77032e20ec7b6824f1cee10ac0e781cb0432085422d4177806616242d288650c06001432a8195051e21e421b808718f231ec10d88ed18c90346790820518fa12a410d83d3125631fa044c03301a231940bb8a99046a02220bbc8650bee00cc0028649053e060409c818f06a6071c0bb429f8066001432481b3037205de63c87ed0e0a31ea068c0050c920bdc86d8f83073231f403a8523117231e2056c09501a602b443682f50fb6004c4b540ad93fe02b414f40bf86da0fac36b40ad93fe310c068809501a602b462380bf077a131423f8c45233205da1decc45189e13242018f211e620eec1de8c4d1e122a4c7c783af02ed0ef6338874902ed02fe6238197240637b433a40ad988602b405f84c5077a11fc1df8c4d0f5e30fa1dfc67102ef30fc0bb8c40817f034462340ad812a034c0688c43188e065c1df8c4f08fa31340568787188102b66278c4d0a1e0bdc3ed896b0efe30fc18c81ad120e02fc056447d8ce201d4620839906d241821dfcc47077b37b43898f6c860b313c4a68c3e81a327fc068829f988600ec02a8c4881a3310c4db830701a23114258845f08c610e4292847d09de13142b88807206a05644ff8887187e0d8c626839f0c9a186c32086bf077a0efc14f830488fb27fc258847d06d20c2c6278c4d0786186c61f831d133a241c0e4894488fb117c03a855b11020e6423d8343189e30fc712871a81a3310c4db830701a2286c50b867114460c5c3d78a1481a3310c4db8307188a117c06884c5025231020acc45f0ab605c4204847a81a302540698c43136e310422f867109620c5c17b803b189e313461f82ff073e2a4c3ed896b02b215840a2834b081e11f418281b30c9217442fc82130bbe034407f8906936f27fc01d92030ad91f2e3e5871a935b08ac2b891b8933b0dd47de4089878a02224cac76318c918c61b39078887b10f43184993807a259a4c7c367223125661dd86bc924f0db422b8e1a91c7206c85348e189fa28ba464c8cd118e232479443d586ce115c1ea4891936e39944df485592121c04489475b989e3c9c54946cf90f220ec49646939326316a1a2c36d068918fe264920e8aab342c41d8d068a23343c4d18d0689d70be416d44a995323e4c63e43ad8636319204ac753012905de0cb836902ee155412643a58776369215ac3d11b49032e61f87011891025604a8a07012a032c00782b511890e8e1e1836b0d790ad61d2809501960ad4251830b002e000450283f510ce176418e8a09032e0eb41d188390ef245041b3822b09d6238450643ad85ea43141d682db1421128e00b8a00874b02544ff421f843e20c21d1c83110721a4434a837b06ca355418783bd07490ad604a80cb002e280418c8a028177)) (q (ReplayFast.packedGroup 6 0x31747e783bb0f061af21b5c11506630254182c01718a6044c43b4133822a004c00b836b0129045609180d3022a0c141f383f5007a0bd409990530e56198434e898f063a0cc416d8ca70a7e2462198cca3098a0cc464c4133807a0bd40028fd90c06187c18e8317026613bc85f87d887cf0454069830505ea205c01e85c3000a0e64330807507ea00f431985a1067d0c1608a812301a6025418283e705ea0b6c440841d13c50f9e1f3841d806a0c321f3c5291fb2187c82986c50ce60f9a182c31718c906760898c64822b048c0698305007a0fd40ce811520a6170c2f68fd90e561a741dd861f083a0f8c1cc848518be086c7598437045624247148a94890b01d48488cf8883b00f48298661131e31741f1c03d20a6192432a903f0b8d0676182812301a6025420e8461007a06741f189ab18a50f8e1fa83e31cd60eec2f643e3870631bc1f1821b073e3ffc2588fad08e30d0c238419d88c20fd4260812918a6121425880750ab60672242cc5307ea00f47328c6a883b107424286ed18a5121601e848512be245429f8ca0890b0fd423484571ca60c6c637446998da32840898fff069625e220ec4c1099a00f420e8129089a001477e441d98a60fd463684571cce1a541cc81ca860b315420e8305024611a41f8846d898224340ca8bc518fe15c428c85e30a0a0eec1158dc688d3107409180d3060a02542368c7d023211a48298fd918f219cc36288de88db045454c846d006a25c405b848509c2185c6c189cb21a913862608f0f041a26b463f4485842611f607f814f019911b62c6846d18fe14642f3441d860a048c20e8c5507e211f44868633032a03b43ca8c7e883b315409180d3060a025420e8485023300d4018897118fa02dc1cf84e1023240cc1a191ba89c3086c0188d7f205a187c0d98647213201ea242c0d302460c1420e8115090a09dc08c85f3153231ec63c8633102a03b434a861d18fe0e648d982131ec61062242ca9908fa18cc07687bf18fe08ac20c447d80ea199c1cc91d8883b414c7ec91790ce61b1430f83e78fa618ca182c123012a0eb462a83e7060a31921f3c3e707e331f438a890c87cf130463282f70252149c2268c790f0a24321edc4c102510efe08988bc824702540918017077b004c61f87c912d50dae62a830d8f9225c2182c11312e1048e06980950246310a0acc34b1ffd048e01e815905f60c146209053024619cc02a839914c601d4624430582b20c141418c4c860b0bdc1fa803d0a4e0a167328c4885070e7c2e1419d87323bfc23d413983720d4c09c415987ea00f461f87c912d60c5c620872b13160c1422f8c488247414c3248f84815b0f145704095812a034c02880a9015a200c25140ad81520c3402840a9815202540698051015a200c009822512e502b60568051033a025406981590152200c17a8013000214944b8812312ea25f40cb87b904770b6c4bc419d8152014404a80d31006004c007816d92de039618c88b4815302a40288013002e025407280d2815302b4054815900a2003c00b8001012a034c292816d18aa048c62a8369061631644848c61032e1ee462e84610ae20fc42628141128647c454a83bb01fe38dc7e781a309c2099a091c36907861c6c6d781230ca219541f6861d0d9616744c1416d90ee01420acc051012a034c0ac8803001e004c18e88b482b3014404a80d302b2004c00b80e581ca25b20acc051001e005c484809501a6014400b823b015a0a0c009896d18aa31841b48159033a05b454a419d828203fc71b81a30732084c7af83bb033a38a20accc5508ae114c62e8c5b0ae212c483481590392250c54a80ff034615fc14281dc85070e0c1858013002e13bc1b582370786486483e838d07320fac4b681411cf63de471b907b050a0f7c62e87c3102d08ee0548051001e004c04a80d304760c5c485423b85ea0c6c3ed896e81a3339437289888153014400b809501a6314c044c6e510ed021e1f4856c80a302a40448087015a025406980d105ea281402883bd140e3c8418383bb065a2832028c2f5047608dc29287bb0d321de43b9859d032208646a582bd0506014443383be8477281450384c90475034604a82f5140a03441f482f50a520ef622688411421034629280d101da0cee19d83391b5d071e3b088d88153071c0448087012a034c0548a03142228244d48197214e282c34c85f91cee1b9449d40a9815a071c0448087012a034c50282371412065c7bf86b70426283c1dc8f790151071e0438089062e280a068c2370ec224ac301861f04323ca46a58d89032215b415e828308ae075430a862c8113025406980ad010e02241de80d10bfe31fc3a28c7481a30bd427780d108522b84301861f07763c8447240d1838e47ac0688c74838f08dc301860110ca1874759820d04263b8c4cc81c71a490ef61de85ff05ea31fc420844d23420dbc02f43bd8786166c11b85250c06187c3668f291a963c3c6c484f90322073c10c8581050601441df4089877a022404380ad012a00ec21486030c3e0f6c002852500a210744d483e708fa086c7598823113a08b40c88197113611da23ec69d19350f9e1f387e6883b00ec64a81970dea2274651821b1102329a1edc525046e24ac7948d891a9608640c88197039e0a0c028889b077f18a476743bd810e0224056803b012a10a4301861f077a) (ReplayFast.packedGroup 6 0xd8417b819701ae00dc3b088270c0606e43ad829f189108364c889a50f3e269a072c32d01ca0f8c62182f5012a1f244b58013006e083420ec80101a508360cb83f513261cac106858c87e30f0c33b43e3987e0394621833101a60cb402a8095152625ac0a8848d120d0cc600b83e280ab30fc0098054865b013c623415182ba010400b881d016e05440518363039212ca142c0171529039604a82850026003c196833102260392198c32d05ea0a140098095103a25ba196c331050b0a146208c43012a1f244b5803705ea20040698fd907ea2d1c86391a718950a3e0278c76850b30fc621809507ce0254142843701a50a161a5803707ea3ffc7f08399189a01d4142425988a6386204fc09f0ec5032e71081d4809f0254027880d019506de22b832c82ef21846fb40e3806e2502027c04f012a032c04ec045111d013e027869b009e0254065801700020c1443b8c5518ae050405b836b1bf20d0c1af81b318b6114c352883701da20c42a7836718c20fac1e08c5c809f025406580e308ee06dc12c8c57021231540bb8c53009e25b4147809d032a10ac3d086751bee194c11581c907f62a5204ec44d08ae114c19d8c5d18b631842588571013a1072147c19510320ce454a404f832a00dc2f58005009e2064301865503922a540c5822b07f505de292811312da00dc033876118b6187c0bb42598196025414783f1032a0114270897309ce0d0c1378d610426190412c81a287e3032c04a8045065e17bc1cc839f09c223742738f790686084c137428f98ea06541478c6507e22f142368c7f0f2a18cc2ad807520560e641099096851f065429282f7022615641f88971238604a4293844d0f0a31e20dbc909121a243c1978399073e0a3c22981b688ef30fc0718c450196241c621848d08ed139e0ca81411c3a01e40d980ab055a3a32246c095091a25ac270c0371201123619c8a93078a36840da876e86730504022815d080204c2199c33906663cca23bc0cb012a10de620839d85ee2002106cc4f0702312a071c0e3012a032c10680450ec6315c6298c3f073a00dc4b6836b086e0d7c62d869d1bee188454a840f09c10e76022876318a604542ca8a95078a08d4111866e86d701140a09172841b038c04a80cb06d60834022876318ce002c1a38973028202dc117807903660d0c1af839d190a03fc54d83d9046a39fc64484f31916092c1e587c2841b0dac07180cb012a08341978399073e0d1c23b8075091a37dc21586990c8e188427086c1153d13860ae80ff0aca018a246c86108a62a7c4bb8485828238da23bc97b016e3de487e822f020a378a106c36b01c60254065804500161d8c106896f028202dc117807903660d0c1af839d18d603fc54b83d9046a39fc63784f318e2092c1e387c2841b012401b834b2326072c231820c83970e641cf81ca86d7038c04a80cb008a1d8c6228c4106d625ac0a080b7045e01e40d9834306be0e7462480ff08a637dc549436b988a038c02ac34b006e1bf402a8399073e312403a8c4c81c7038c62a411582ba44dc6d240e3822a025406580450bb2310c63a80e312e2050405b822f00f206cc1a1839d01fe2a641e282351ed639f40dac3991ef5038e04a80cb008a002c219836b01c6084c10d8c7d0ab6121481584e70cd631fc28686c7078608dc27b40e3912a0114005842f021206d4071436b809231e41a9820d83720daa071cc7d073e16cc30f820d095208ac07141b58a4a156c03a83990b6629042fb861f045a368c0da8476890b156c03a902b0732486463f4115812a045406544378672251c200908a87cf31041b0c11312d50d1e1a580370b15045602289948197032c08a8095068e13247ea8095019604541a382f9103a21da1a3c01311560bd409cc81d12e5032e0658ee3019604540698c75007a1d8430f896705ea321c40b82db11cd032e09c83470196034c04a8c5505f2207401e800507aa132417c83e706c21a7434943e79036317209cc3470196034c09c803d07aa132438083e70ec2187c26482f908be206c4208c4b194608dc75987c519410f9e1838c9882730d1c069809505f2207409c83ad806a25c209ccc4312e20eb409c8c78875b1d8430f82f908be210463f87c513990d1e08a8c5701a604541a38c74873b02dc88d436b86c207143c54347807a22c401e8c45068e09e4258821b026632221a3d1fd22f109e600286490fe2208a099c45f00ea156c1cc8d7d08f5032e1a3836b0d76132485883cf0eaa09e40698133007a0e7448481950ec2180c01e80cb1e5231821cec39d007a10dc38080b4873b00f442a436b868e04cc08a8c57022a034c17b803d06d6117c293855686d700f400291c719090d1e0698133068e0c1c4c98c6c868f045463342798636314c099831b022a025463382f9103a1324183827884fb0014330834b09c63cac37e427998da25bc22b84308267310c1d6811518ca0bdc4868c75032a132477a875521622a6463c83cf046a31fc35b87a118fa205c8a6412385f2002a08ac09500fe0454009800f02460bd418e91f90015048e08a800f002e242406981150266048c1b5809507460fd400b800118c2223443b80251ab602dc1f38c5f043618c462e8571083a316c22987210f8220e434a8773091a0d1c13e827906ca0e7411681910c751076020835f23750f9e1fa85190c62))) (q (q (ReplayFast.packedGroup 6 0x30ec760821b04f230c2106c03b041903162a880c4839727ac0b7825917b600ec17c8a8317da2d9c5ee823910f6086c5f584c31036072a04ac5891ac60e6437e8ef70686025212cc16f04b109be22c8457186d096612c89ed136227f44e989fb13ee116411c883f0ee60eec10d826b827e27e212cc03b16ce18248bc8bdc847711640d8c3f90361085611c8824841b11641fc86d6840b1f6c4ab41cb8e022f9a0c9cc09110a27ba0bbc03b0d69056e1bb8e1282a305147da40e587fe390a06bc3d109f502562328bf8812300f41fa86d680cf013c5c14055809e2dfa029cb85009f0094027809505f2004c00b8ee3023100960278013002e00940bb8094809f01540278c77012a014c406806680a7024402a8053009e034c01e806707aa039449580d681cb019c04880d3007a014c02a804f0436324c89b813e81af32542758c9081230154027809500ce0be420e8c69022600f400284c90ada1a7422b820d1faa120462c406780ce01563a9805501ae014c04a807f01ca0be4048815081cb02540c9819700a60094027807f0bb2072c07280d3008a223c62b82051916056c11b8603215e1de2102c8a7190e065c1c0871f0be219041a58183060606d44b940e5807a03920e5c19718ce072c08982370c6a0a5c3bc8739043647f44568c848397319c6458113232e25cc8fe80370ad9064e06b80251535035e0cb8053012a035c40c91230c0218740c981cb040a034c01a81d512e108162018e430951075617c881c839701540c9c0532246180c2e78235052e084c0cb881900624504012803d006e034c0c98f210776039c0a98f9d028208144bd41939912064c4b941bb968e321a0bbc92f12e5014e029809502ee0be40cec81d12d505de17c8095083a13247ea8c3f006a310c0b6c34b09fd046640e896c80cf00940278c8280ab009463a4053804a3112025c3f5043d009604a80250026012c02a805300ce000417a881d1002034c1d183f512fa18c411d4067804a025402580130619009602a80670232012c17a809500fe00940a8c0e5007a107208cc04b111e019c029804b05ea013c04a8031008a414c069866107ea263c3958c9105b63252033c28f00a60c2c0258055009e065c44780311032227454c821b0e8631f2029c04b05ea02540298013001e20740b64053804a019c029804b00aa025403f81f101cb065c44e8761042a08642fb86030d3e2d1c0c08f6d0316079c11981d50c2610f2033c095033a01540258067009e25c4486888f0062175c0dd81b918fe26a463c406786323192029c04b05ea013c04a805300260a7a029c095009e01540258c77111e00c402280d30bda0eec294845718d239ac648404b8096013c04a830506160c7a025c0e500ce014c0258055012a25b408c8c5302ee2a540a8803d0672034a0a8c1970ec216345a382588233044c04a40e580ce065c029804b01ca09ac198832f01a60e641cf88dd1ef2084c86a85f10bee360c6aa8647207e1a3a072c067032e014c025805501ca08d4001832f22823dfc3bc80d30732084c229829511b9039603380530096025407281131282046445a85ef065e0e641cf88dc823301540cb80950ec6011404f897d046e3dfc08ac2130abd03960338053009602544b78197103a10cc07281cb065d039623184530f2e253a033c04f18b2014c0258055009e019c1988177065e034c54e8399073e25d464981411ef201d471b8213191e24441a4826e80cf0254027804b12ea044c634405380960154027809500a631dc891860312e2044c329910118c9014e0258055009e025454c8c5518ee25c402981130646013c63b819700aa02540898c65178a31fc2628041016e054406981190f2e019c63c863307021c7c2f8846a80cf10ec2f982c90595014e0cb8971112a00940898c6520a614a42c4910306a9012e02a804f0096014c01b83511a9a448c42d821b0a4a3164649834b0006464c03380e480a7012c01b805320a6163408a81970766355c12cd0bd11e6317208ac053009600dc0278095153a3164198890101a60454488405380aa012c0298197012a096454a8c5305ee0ab462e919718c2200435b80d318be0edc03a85bc855b012c01b896684b30254025803706960ab412c832d05ee39ac1dd83010c8a367435e841c865b072c8c942ad80aa012c02981970696025415682f7065a20040698eeb07ea158c7f0879d08d10cb61a580950c1e0e7406942ad869631b422b844f03963e5a072c39900ea323a029c095006e013c54e8c6918b20bdc1a580531922465c64a834f192645ac2938c8e80a70254307841c809701541478197009608d489188190c6a31543018053222d012e147805500960394147819700aa025454c8bc518fe0ab401a80d302ba369403183bb0e390ab62b691270b1a21fc1c0848b18f50396147805501ca012e0cb8c55121a0cb4025911d1e860134156404b8092014c0258fed0e450cb662a858b0a7e175c1a18353246e45f463e40e5851e2a64632819700aa02544ca80ff008a027c63f82371efe084c67a4055812a015417d83bd01c90a7e40e897481cb0154072804f012a311c621819701ae1f244b580370ec2209c30181b90eb626a462441f18062223a02ac86d065a310c072809500fe00944448c3f053e0f1402a8331086a07c44b580d306860dac483429f9882) (ReplayFast.packedGroup 6 0x3b6c4da40f981f204ac56482ec8133008c04a8099039e289450e8a2713ae288c0cb84590571073e0118099012a00ec0e782f304aa2e7c1968b9284ab09540cb827908b2338c6708f130d42167478187e484f31a3c156868319723c4c65b425599aa0cb465941cf8076073c35a8b9e839f073c0cb82ed08b22ad467187131e4d073e01d86b519a90266011809501320f4417981cf04f2279c4ef89e513d20a6422c8255118109e604a8279032e0ce410d81830be2360c343868f1e2611645304339812a297c3d38a5c84f302545278a5104f229320e7c1cf05da09be22c8b90839f00ec0e7821b05da1164137829704561f92137c92b1a7d073e14882ec8133025404c80f9867209bc22c8a5114be45044f440998076120c04c856d08b22b9c5408ad70f6a2b9204cc03b046a216c41e84290b1a0a4c30186cd1be2486c2b68819031a116412b81e9039e02645e78bd917ae143c72d84f50792122204cd123043634f2011c0f913fe026407c80231b9a0fac44284c7244204a207cc099098e04a422691fb012a0bb413789b28133008c04c91fb085a056c1e884b1056e119423d840b0ead026604a8099074603e404c83a31592025417689c3138226bc10d86a3063622fa1d1c099012a0e8c66e82ed144a275c11f87a10636231a1d1c099012a04ac1d18459242d0e8e1378094825708d401d85d310b62e2c10d8d450ad902660958a930256025404c8339938627044d789c504f308dc10d84590ee50266011812b012a00ec04c823704f211645408ae504361a8c18d88d684f31a6434887790b3a1b1c0c787ad1a95026618b8a7f013209e455e412b8046025409583a3144a289c22c81070d22167436383388747008c0958095007615b422c8ce30852180c3668339847e3aec3e68f2682570254011812b214609be11a83388257025401d84290c0608d440c8d4b031e072483f90690a3e0b842bd40238746008c26391fb080626ca011c02307460254095908f04de0f44179842b0c8e0f8c20e83bd07aa287a20ec9e10d8227621f1ca570d8228ca1dec6911a9a0bdc11b87a111921fac794426f937a270c4da89c1137e26bc4e2850f0aa211ca095c0230746025401d84031c260d8c17983e3077a09bc1568b93196604ac65b43e385da114c22c83e31a7635045e98cfb04360a72201c2ed08a6116456d40f9956226d455a8ab306da074c356402380460e8c04a80f9144e287c438831b062e191c4638e9b142903e61de803b080608ac54983d101ea0c6c18b80f908560ab42d68b9321922472201c03b080629dc15683171725100e01d840306360c5c3d082ad123909be66b826f1971100e3d0831b11a5008e0b78095004608dc20e840313cd107604a8023046e0bb41f1c45308b2350a011c3a307c6423c04a841d13d227844d7882507a213ec011441d812a1fec3d0861d06363acc465440394ba295c10d831b062e23345198e9b1c3e1ca21f1c09505da114c22c8d4117a6086c18d8665126509be1a4826e874705bc1d143d58f6e28521dec45308b233621d4c935020d0e8e04a83a3046a08fc62743a3a3b60bb419c89fe871f2a9c41f8aa086ff00dc01d893a82a30c640a8436188b22fba1aac45321620eec40884d31ded0d4638c842a869f15a437f43398ee6283c10d89d4865b1164156430d859615b2182c459192d0b2e22c8c50855b10ac3238e1306c60c0c3b5883884df3f8c180426b800a041c5f74193981219c460340958ea602520bbc63f0ec502560b7809502ee09ac61e8b7913f62ff401d87d71872064c10d8c0b0dd20c64481419393f611640c98b7884d705dc1e8809504d609bc22c8b7b13fa30345ff803b06323b5c4828c3b04361ba2137c26b012a05dc1e886990bf20bb44f689ef13a60c6476b88c30cfa27e2135c09502ee09ac1e882f708b22dec4fe8bff00761f5c61d821b0dd21dc43f5890484d702540bb83d10d321a3c31082ed13da274c1358eb30b9608ac71488c284ab0bdc034818f0571064e01d842b0cbe191c70983631f0a1dac1a0417782ee114c0c982ed1361064e0bb845303260bb44fd419384aa130c09f83b107760b2c11c88111d2a1dca0bbc2ad04de05dc182825509861e7c2618e431faa0fac0c94177986205dc4fa426f84de0ab65488177136109be156830d04de10ac21489ea84ab0954165430d8f3e130c1658255060b30f40bb89fa859727b40bb8bfe84ab08e41658b7b13fa095461d42cb84721164083842b0c4210a44e98eb313f10ab65b98c3109ba27d2133c4c504cd0a5600a86d4821b0b84086428f90ee452212cc03d0f55037606e872e800f0be4003420d88be48d20bdc4590bd10396008817a81af2fbc04a845901ae034c01e83f90502039412c903d06c6083212cc25909860a041fc803d08b20ea48ce859484b30a041fc825916ea164c5bc425985020fe422c87c11872164c619420d807a1b5a072c371063640f447d8a8317da2d9c40591b081af039406b816f04b229cc5ba820d16f109660b7845915062fb43068bea841b08e441f81cb877613ea06bc16f063603945418bed17ba2fac47d8b6704723b1410d8e7d0c3e06cc32387ed071d02565f2831703960f4418a837713d600ec0e583d1062a0d8c06b8bff17e2116436b80950ecd035e01d81cb07a20c541b1837f01ae034c1068c0d16f6)) (q (ReplayFast.packedGroup 6 0x13c53a419183222fa4011880d079e013c5c54191862606440e881cd17da2c7c6558455086d07360c881d1047203440e6821d190210d458941cd8472115c0e6846d0ad22c5c37f8b1c82a3054458740d181a22fba0e8c02303a231fc58f8457007a11aa0e8c525072e013c5c181cd8472115c3dd87790ff61a443b982570b9a3534149921b1d7607440e6846d10e614b21f1c11307c511b601e8457004611ae2b68113051d0e5e5f58be517ba2bfc5f084c90046115c01e88990776044c1cb8eed12c60fac321419186260642227c05517b9064617b81910c66149c10e41918d7606445f6843d963e32ac21bc235089d064635d84c30046044c0c880d2879f31ec58d8ca5194604ac21a434f901a2c32189c80d004509fe10e8a9915262a9455382810ad20fe406c423b8696195c271421d8906115c8ef41918472054408490b107761d7c41f919f0c7a10c4640415182121cdc6318c3f04763152068c45517ca2fb41a78bea810f0eac3ab403f9b1a3182011c0d1010e008c01f82f302a1008e01f80d303220c5c277831305e6149414684ef0046310c63b8c7d15320a04287815502ca1474424419180463204771803e810f008c0b78c7e807f008c6218023140a021c01f819102de1f5c01183cf05ee10dc01987db12e100fe01f80231531064601f80230616034c01c819104fe0a0410e87d702de10f42538d2e887b05bc21e8c231afe187c405806911fd10f624a8d88886f2f8463e895118fd087654387610c3e36246bf821d027e2b2a13fc03f00462a6477a8c808323008c00b800f15720644490415b809e320201fc023170600fc01182f704fe08d41e7800b0062056c43d43cf8dca10820adc213043631f41d88e4310c6035201fc0231706034c01f802302de0a0401c86ab0ec20f3c7aa403f807e008c0ad816f079e00e43b0861f106a3acc1dd90b1060e130c698415b802e05dc67840d180462812043c023170501462638500807f0144011808700462814011803f084201440688c7b02de008c13f85fd02b61d3a13fc02317c103466138d2d134205bc2cb8d32807f008c5c18051004600fc043cbf5199e332c50c81d302de3334356808706c6384c5564087847e17f201fc04900a2008c01f80d100460bdc8ef808681a30c2c00b800f157224840688191813e01a201fc04900a2008c355843713e221ac4348a45147e08d422a87730f7e15b43bc828104fe00fc0c88ece886f01440118c8117c231ec11a85fc886b0a043af433980722812028c02306720144210d14b1312004c5d14339867201460118b8300a22f8219cc16f099247ec0118339049610840278bbf172a29ec3a7880f02ca034c0f0884288432dbc00b8c02879f08e463f43399452005c4ed40f9a23e10ea054cabd002e29fa044c4370869008e0b780891dc6008c1e78421011205dc011806901520ce421e40a9804611ac40780d301f2005c0548bdc81f329d407c8b6688d70a3c011446996d6004c4b2408982de0222232cbaf001e2492227c2810f7d0ad622c87be850b0a1447e800d12c90226044844f00d30f4417b82b51c5204fc2e48068889f022417984218046108421dc909001e2dfa1a2ceb50689022621d83190112275404484a3004510f64e9801713dd10ee04480231f6e10ec0078013115d10ee460800d127110de0088015116d10d648e800d1301107620e8923002a22f220ec00d002226321f1c8b5002a2422142c011002a22ca044c02301120a1453b8017001e2aa418c88d2850b0f8c1428a7488070a043dd4285802e003c142845911ae0c6455f4285801e0a14201840b846e252a1f1c3e314e9100e18c88d487c70a1418c800f119d0f566cd8bfa879f21b45be43bd901e034a1a2c8ef16d502260118089068a2df400783bd063235b4401834301a60acc48f43bd86321bda1a2c089077a2e440118b8f00020d121dec0230112003c1de831912350ef60118013001e02240008345077a203c069828d02ca055414083f9108e10246b643bd863222f21a2c239068a0544069408980460ef41ea8c3f16fe08d40008c6301120f3a1eac3bd0046005c5be801704de2e3c14782f70fb6034c8cf87ba879f034c1a2c15505020d121dec02300020ef48b78cbb172611640098981101e034c39b815507f241343fa43bd80460ef41e785ab00020a3c40780d30e6e055433f913e879f318401183cf101e0a3a1e7c23901a60a340b2873702aa3c7c42286191ffa3bc46f8884b109213c407343c9802626321dec60700450d161fc913e85731fa418140bf825615b204acc490986206a011c0950046013c4ea803b012a0ae4011804f099202fc1e791991dea034c1a28a7714fa208422b836d03a6174c35986e0868b4664069803b009e05542c88dcf07460d145cc43a380760db48c84345a332034c02780f9868a2e2a05fc0950572008c027803b099203e41d18a7f17aa3e3c22b80be8747013c5be803b046e0e8a07cc0950572008c027803b01f208fc1d1c5d3171503e65ce80f917a90ce602789d4857b07a415e80cb8526095c065432d809e2df215cc307004509e622c8c6284ab0d2415941cf88ae11646a3412b88ae1164652409988b232aa011c02309860bdc04c87b30ad903e60e9818c81331134280402382de008c04a809902b603e466e86990b3a0bb45128a1d13ae) (ReplayFast.packedGroup 6 0x113c17b8e671712149c0c88b9b22de0a0a0c8c109171e2d9c5c68b87046e1b8c1dd82a282a3206c5c440bf82a204a4027844f07ea399c0c88bdb17da2f9405f8bea8323013c17b84c110362f9a0a8c129089e05440c841939732366c4eb41918da205de22b8b8a82b300540ac4151809e0fd401e8e6702a205dc1cf8f8b21a619a20bbc9f91b3630ca0a8c04f02ee20e434a839900ea30bc1b689f48253007c5c2804f0113007c5f140238636008c044812902a206448b78a9307ea00f4141917519bd064600183f514ea013c551839f04362a2c7d58a8e82a304a4044801f188a007c54d801f007a05445c2416f83d20b020a8c01f002e013c6158241191104a60448c3f00d22a541fa812902a22eb45d389d9078e109a0a8cc590a263182094ca31072a3402044c4c108c204a2034c01f18ad008e011801f007a01a4044815102de336c5cc8f8b002e1f520b7c3f508ae183c34c869505fa24d20a8c03d19a2257c5cb408980d2007c084808907ea000c375855d15be29f456a80bf873e086c7d54089807a042400f8089179215745688d39002e0902044c03d08ae45e4041c01f170901a600f8083009e01a465886eb196901a603486eb19fa2aec67f851319ed01a600f8c048047007c034804f0106008c22b80891731008e02787f50cb6008c5cc89d722422e5a011c04f0046022653e80031791008e3fa865b0d22353402780890f76266c011408993ce44845e54023807a008c8f583f500062242041cbab174a1bbc4ec406980d2115c229808317f6007c04485f300ea09dc6148a8d186a0e648db4089930a34d2041c45308ae064a034c6d10856042400f8b710382301400b8428804727745e482b1178d007e18980831626072c0418c430046007c0b783d11cd6020c034815105ee20740448023003e05bc1e88e6b010605441428c03184a309c3048215050203643b582b88113477c215808919de3c544cf40898f76021e1408c8081070544011801f07a239ac17b808705f601a4189808319ba022405f881d0476252205fc08705f601a4041808902a2008c00f83d11cd633740c840898046044c04440838626034c011801f05ee207401e816f02a2021c17d806907a239ac04181cf083a0ab2041c023003e0bdc40e815100d2073418983d11cd604ac05f87bb0106003431e40bf807a02fa034c01f02de01a211dc03705590736011801f07a239ac043811302a218240d480fd0559021e0438317003e384c1b1802302a20f44735812b05ee20741d580e70e11021e043832703970bcc00f4087803e0f4418a802306c60c6408980e702a239ac095883907d6021a0d4c017002a25520c8c03d055905de22b8be882a33bd400f414b9e1647a200fc16f003d03f601b896281cf00dc4b640db85d2077a06bc14b026903462c1897e819709e462a4095802a08ea00fc095062e007c62180cb231200dc586880f12d5032e00f8c3f012a1d4c18d8251061a310a00fc01f154a007c06b80950046034473583bb06360c5c1b882350ea603f463f8c611232327412883491d36162c320803d006e37c458f897d01ce0ffc0a9908a803f025401180d1062e0c6c00f83710ea603f454c88d1152a17bc54f401f81ae008c068809506e2036c07e80db23b6008c73583bb06e2120c03f801f0195036e0118e6b07760dc4264846107fa036c77082771db103f67de81a901f9035e04a80d106360c5c21c8be117ba094418380d681a3034404a802318fe20346518457062e2c7c630803d22f22e3a068c0d1032208dc1258aa1039a15e4553856902a2072c1c74151954e05dc53240d1832202541258313046e095c2bc828d02a231ec6408b130ad203420a8c257062e04ac0a8831b04a21a6449a80d282a3054462e42578eaa013c3198b83062e1d54264823700aa1aec21586990ee6191c18d8251126a2c641aa8b1c84a3008c00883e283232fb40c88a82842b30842b48c26832308e41258be90ea62fbc2b4857906262fbc57f8177851a03461408856812b06445498023101a064401180d11cd60eec17b8bdb188e313c6218b0d047e00f40bb8c51042a0b2c1fc8c3f112e399404a8c4c842b008c1b883a71fa637ec2168359097906c600a827c83230c4c0c840db846a036c7488d8e8323008c0688e6b07760c1c0c881b1042a2a645518aa5153a480411b8896842b03440118e6b07760c1c0c881b106e208d410a8b1f195631fc14082b4842b007c1dd848300fe032c10a821d860a31da10ac01f0776120c03f80cb23ba45040e8c26f170506c65f08beb15062f945f68361113106460118371003e39ac1dd848300fe0bdc261881b23b606440d88a65154a100c55341b1846a032c58f8cab104a3272065c2350f7609443bc842b0ee61a442c285cf1a9a039c6a582bf03d2032a0c8cbef15062bfc5f6821517cd03460688a9317b6313c11f8c471896064462192031dc6314419b85690dfe3132068c1910046027406881910362328c58d8c7b1dc632940958402836303440e8821d04ae06c421e425784fe29920d8c21d04ae31dc64b8b17050206c212bc21d046e1d7c3bc81970df10746771819081a32fa4541819117da08e40618ee301a106460c88c4b06260644011830b187e2c346218b471e2a0f9a0c8c19115420c4c0c88aa5150608dc5328a9908ae1efc1408aa7039b)))) (q (q (q (ReplayFast.packedGroup 6 0x22847c14355a36631da1a3c21b083d0cde4dd800314510c9e1b48fcc8243177430e812086370f6428343158de614ec6e28e3c8627070c87b877c84230ba42a940e584260392090cd9d01ed01362d686470042013474c40f785020fdc811821101ee0482186c3c709f10c1600b8013130d0c0e1a5834912c1081610288f6844f089c7e042ff803e2e0217ec01707910bce0ae812e81af100474f80d682b30fd40ac42c18026003c45d42bf89f21b1c34842b586ce1b62158c00f1fb10ab61ae8308852700f4025428587e6087a141c03d075909fe32e85dd070909f6622800518e909e60d68bb284df0b2c621426b92d600dc62142578256477a128c40900f1090614582a70ef908ee05b802e81230db40484215800a2ee2102c00d12b907a60298b70839f142426c41cd903a255a0e5c01103831a446aa830f1e4a0ae20ddc037040a034a0d7c39907d613a20d6cb8b04ba2e0a0c8c3c5139d05e61e984ce82e7131c36b90810e4d05b61d78788829700dc4ab40fb81da2f0a041c81d12b5009e021835b235d0076041804f000a007422c8cab08b2013c013800f032a1a8c79482130c0618046cf87610c3a00f401b8d890fbe09dc22d80d0804f013c07d401d8296020c00e800503e2184402780270a8224da0a5c01d03e20154041c14b003a020c1b0800502da07c42a0416d85ee27f440086d101a5020e041800f007609ac0a5c01d03e2052c00e83170436020c3748be48297020c00e831717d60bdc293888117ca2f9c5f4819f102503ee013891a8107009c47d401d8106013c002830b029605b40c88cab002e0cbc1cd819508b20fcc0bc87a108561fec33a85a51b0608cc11a822d1b3e1b743948e8d1e8e086410581e701b214dc21283cd0cf6168c73780fb02e600720c8c017009e009c49b845907e610ac32f842909c60efc466416d802e013c17b823702da06543d08f2908b2180c3b0803d006e0644069416d804e0bdc0d6803d006e05b20d6c04f004e45e40c9c459123505b645a87db11b5052e041804f0326340c22c802702960bdc2b6803d006e05b406941938106009c11b804f04f21e84484414b809e000400784651246116402a4083804e001417b808306c21b4421580d311f61f6c07e880a81072f740138345000a020c22683db0f5e2faa041c027068a2f7400282f70da210ac06987db222e0d2c041814a83231f6c4bf416d8fb6263208ac03712a502fe01e8fd8813f003c0cf8e8f1d32008421f86390c1606ba002c01f170a007c0028be3004e243c04f8c850dca25cc01b800f032a0bdc29f858d0ec232246a68f291916207c0dd40bb806e45e204fc01f17c6013c8f18027121e0014372878512e5001600f8b8501a6007c013803d17c6243c29f804f032a003c6448405191a0a348f180050b2a0fe414086df0c3a14ec4268d89083e153c0d684cb1915008e0118027188502563b982170571008e18c80271706009c0118b13012a027c05d82f70fb6005c3b18801006228140028649022a31fc7c18c7d017e013c640883b0ada31ec40f8dac822b28144b888650c063ca40cb80bf863631da05dc02718a902560138be080ab102c2b64027863202ec02a8095004e0bdc3ed828f017e0d1c06840bf85ee1f6c14782f70fb610ac21487630062011450980bf127502ee17b801f00aa02543ed800b006205b44b940958046034a013c02700aa013c0118ae905ee1f6c04a845308ae007c029804f051e2e2c5c4867108f20cba04ac2f70fb6013c21582f710022754147842880ab025402a82f70fb61ecc13c828f0ad9015602a8026812b008c5874089869a042a041c42b0c8e0ae47c1839900ea25a2013cbdd05ee02ec04a87db011203f44b18027073a27aa013c34b05ee020c5f482db06c2009c5f740bb97ba025405d831b17c902ee05d8088817f0d2c08540bb85ee1f6c3b1803117da258c00a834b02162fbc17b915517ce149c5f584d105fe1b0c54181151d6102560118afe804f0fcc04a40238632008c62181930176008c05f819118aa013c8ef91db0f3e013c00181091532320414083f70eea31f425f8c7f046e424c1dd8da501fe39ac01340bf817e064e0118b828323008c5f040bf817e45840118a0502260eb48bc40bf8046315205dc023013f007c63a408386da02ea011c319004500960208409081a45ca011c08307ea008c0128e6b07761af433686690cb6358c04f8d6b02261b44147838706020c0c1a5839911ba034204fc6d1089e09e2012c083013e007c753845702562e2c0128be8813f1bb4041c023003e315c04191e300a62f8a041c01f007a044c39e856c80d30fd401e8831083620aa011c02300d2020c16586d08107007c622406980d2008c0418191017e000c084809f154d06460118069010602fc03480231722432c85190cb0636005c1b084290c0608744d18caa825347142a28a888107020c387801f191901a6011806904f21b4205fc4590da1008e01186e70252064405f802303260ddc7df419387ea064c0018a7d0dde26ba0c8c04f017e0fd401182f7032227b416d83d48323064405f802305ee0b6c001804f0212027c3758a8c832302fc011804f13de0bdc37782db181104a601180bf05ee0b6c09486eb145d04a63778c5c817f020c01182f705b601a400f801702121c0c6ab8c8680470c6c0118129017e) (ReplayFast.packedGroup 6 0x25c1dd86910d1e35546c1830f056101960e8869100ca35541878bb707f22ec2032c831170500a609680b502da02d41d7804723b60bd440e880d003e131c1c98dc30776102420680cf0052217c0e2828d023a043c416896e808f04b402380b500ca041a023c0b51ada02d40238803075e0bd41a1806b23b602d403286911aaa025c00d80ed01a501ae005806b1c6d03b605a801f01860eec09c82b3061e03b2023c3af003e011c04b8d6d082e38dc1ee416d812e007c0b683dc808f131c6e183ff008d041e00f832480cb006c05a83af003e37ec18e8343033a31940cc82c1021e019420b80d50426041c0c2419d816a476c1774139803e030c09c83af1bf60c3c1dd82b6827304e46834183802600d42e340659252346451d8065132d04e66868cbd22822b02076ccc51a2e34748a08ac6816b04b409c82fb0baa476c05a821f0d1e1a643fd85a51b061a0c2ce8d9d01da323c6248c9f190a31e46358197224608f46c981891e8e2a7c1158233045a0eec0f68e29122503b609c91db0856197c3478d83016a087c17a80ed191a319c6418c75032e39dc4b9881d140e1f6c1938b1481db476c09c87fb1b3a1a642ce868f1b0602d410f82f501da0c241a18183032e39dc192825b033a31942d8878d1531067617a83e90215060e63485b10e862a72076d1db0ff6367434c859d0d1e360c17a80ed0306065c73b825b033a310c63e8971111607c20cec68f1b06065c73b87fb0dba367434c86210b3a1a1417a83f3039e364c11887250456067411e8f47077638a41058aa2833b06744ff41cf988231bc85f8eb3039e31c212dcc8118a225fc8918d93154e08ac3ed8e2912b22c820f8c7db1625060e6348c77192e0fcc1028725053e282209cc31d23b60bd409c827d193d04e68ed80b5043e0bd40c18c6718ea243c17887850272281a0c1d1db0d22355417a80ed0d5e060c7808cab050a31fa0c1c90b18821ea463840eda3b61a3c6c182f5056203b40f8825b057620740c142bb85ea0a161f4828484b70bd4654891b07d214fa0f8c2f5188631441f9881d04b503b63478d83057603b448681f118f903b607687fb0dba1a3c34282f1142623145078a1107e6073c3d042bb870a27fa158cc6f121631040f8c21b0c4d060e4868c790f0a25c205ac317043e476c01181f1090e1a3c15d8d830d0602d41dc83090882105428684ed0426060c31788e8816b0ac40098e77016a060a158c8b512d61fdc4bd41f18046476c10f81f112261844372875c83e3008c10f81d305620c241a181f105fe042c308890c856307c421581d30046200c17f82b10c22245c44588da85630ac448342ff8c22246a15dc911191e1e144ba427d801600c413e428385060964589429986fe0d9c502427d990a0a1463c421f83a2006c17a880115e22e1417a800b0062087c5c1420b954a073e11588711b3e154422882bb071a14d410583bb0ace073a133c39921f9096e102896a842b027400d4205806e415206bc2e501ad022601b808883a7007c13e41a9897e1a020b8c01f042902ae02091728127117c903409181fa2f82039c1a908d101a601e833880af096c290401b93aa0bfc5b38073170201a413380570046006c5c580f91706074c1e8836d08ae024406987610b1a164436b86b10b72196c1f5848f0746249c2b3815302e2422c055401b80460f4418483431716074c102836d124e0a6432c85b91a9a024c7a8801b11e1081618b802304090a66184834307a21894493420583a623dc5dd868d1ed2180c5de82ad0409099e011805700d219c444080f9072e099a034cb8303a20a641818ae900d2015c14c830315d2074425d83088607008c372893c85330744133c3d10ad902ae1818b7e80af01cc5c08b830156015c5bf8479004623c40a8c011065d01a60348b7e81572e0c0a8845301562e245c6802316fa26a44788317171e0a645c34151871e00ec18c83c881572e445c183a7015504b61ac83b51bf502ae5c0807380ae2e145b380ab17060f3c039836904ce0cf40a8803b06d21f2c0964267872e054643a8b8e825b2eb42f28bd080e72df40d680ab17060f3c23080730ae213041b48151072e2dfc03a855b02e217fc00883990a9204b44788f5f0b1e0eec6d28a7482a306b40a883eb225209dc31190a10f7d05462b8846100760da41858341183219641dd8d4d0b6a3722055c057079a07a45b38b7d17060da41ed8b8306d20f341f181ad00ae15c41f38267171a41a45bf8479039217fc008861b0b1e054447883bb14ea02ac6e480ff0e2d099e0d68b7f171a186c1dd826687cf0e5c17843e3879a015c0f48b6716fa0f345c1836907aa0f6e5c6846f171d0f5617a82db03590f4601d8b82840b25741028864879f0da401d80ef17210bfe5c2805780ae0bfa0a8c03b06d2024c6e7864f0499015e0a88ee303a2015c5c14151803e2e041e684c902a10f360e882f1170505465bf82f9170606b41b4803b0bca05421e4c93d0ad9041e2fc8106877f02f411743359bee0cec8ba833522fd0eb601c8b0e8757480454c4099813231fa0c9c19312190e9e22c803b0a610e3e368838e872f2e0c1cac45317110e3e40180d2870f00ec62a435598fa0d5463f438585e2310a1bbcc7f103e31f2023c2f5008d0dc61b4803b0c46420441c4367806625c21aec03b06d20fcc22c86d686b7)) (q (ReplayFast.packedGroup 6 0xa440e68bed129a2f72002c007022e03cc0c78193001e00140a580cb00ce06540e791e3011a482c17b839d0ab206740e387db0531023600381950196095c079801906162f142ac81d30646381404641d38132032c003830b04ae03cc00c91dd064602348d98343042614e20e7c007032a007c90581d307323f2404c82370d46073c73041d3800e007c90581951f52137c0e7c21b077604fc8ee4005800e045c0c9800f031e01445ee8be103a627ac0e6800517c62f7c0e78f3083a7045c02880070326003c0c78bdd17c207344068be2839b01440d2c0f3014e0cba0c7c117031e064e0e8805116cd063e08b817500a203e408b817500a2001c00782f505b62f8400e8bed17be0a441128be282eb0bec177814a828746d45f0411784de2df40278bda822b09847a540f39d86476c02783968183048c675406d80521082035c3cb0555001e08a8007009e2df408a800700a3013c0608b82800f045422681d300da007c0c981d12416005c003821d04de01ac028809880d707440cb8fdb0756005c14e823704261e0436d4007803e482c0e891db04ae113400384ab23ba0264137821b01e6019c11b9131075632040c7907f0f2201ac08b82e105ca09b4078828b10a2421c297885281e70f2c7c981750c3101b68f181d300da04540c980f30046482a079c23104b6026464081d1002e476c12b81cd07760f141d580ff01e638a4168822b048609bc10b821d09620a5c15d818f034a44c444f82eb04263f04066814305050aee12b91db0962005c83191dd1f06086c2954297802e0e641cf83550542084c2569062842f005c0cb8297042e1b6a0e6c1d1002e073410e8197216e488c187839b0c9619546c186830b3a09bc1278f4308823db411981e700ad07360e891db04ae12c415d839f039a09ba15dc25723b612c404c81d123ba418c0c78e6104de08ac11a84190755096e1188c81078609bc0ba86190cd63624299838c8463019c13741d385de04520e6c44d0b3211c47b541bb87320e7c1184151802e006a08ac0f911f62f840a88be306c2114c5f3811517ba029c3e78b6682df05740abc025211505465f080f905f2114c5f3825b06c1045608a8be317c23b8c1b0411586322f7c08a814b86c22f8208ac88117d62f842298be708fe13145f68bdb07860c745f2811513d62b8400d8799058104565f683c317c20c2c17a81150d7a200457f411597da0e0c33586c7057503e65f4845717c1029e1cc839f00ea2faa022c045014d0176060806717221fec6ce80f9170a3aac7a38399078a29d40148b7f00ba3a9c08a8ae9090a255a07cc01b00ce0be401480f90ada207414740f9807a0ef40a5405d96fe03e402e87308183019c0a8804f03762e140d6887d061600ac2308483003601fc29286910ff635546ce816f171e13142b88381039a08ac11a8dc90a0a29d41dd83110d7a0e341b180d307d6127c0609129078207641398156839b1a446a687bf039a1dca0b7c7fb0c3a1a446a6823707e20f0c3dd8f291e1e352c1f6816f057d073615e8d4a8377132417c8067009e006c0148b7f01f607320a8c04f00361494159815105fe2e2c73583bb00522e240e9802305ee2dfc07c83490bda06ec41742ff9712008c00d802901f220a4089814a82a3013c01188f103a6007c0148b7f025724c40a8406788b2115c095804f00ce0acc5c581d3072e19c40118b8d00522dfc07c87ae80cf04ac027839700ce04ac02781ad170a0bce17c825b8992206a033c0670256013c10f406782560bcc1c1804f035a006c22682fb12620cbc14780f921062e3c17f8b8700ce36ac0c7825b14e90bfe258835f0ac211ea179c04f07290a4619d83c3115223e2095c2ef03a2005c095845918e61fcc1d9412b82560bdc002845900522e4400e802305e6476c065881f0f5e0a4213dc0291469086613d8219041d0bce0278017001e00a449242ef8052032a160c01312c50aee72d822b04721e6c5414083802e020a15bd20b009e2ec2159cb81009e31ca158c4591d4d0a7e01d8be0850b2bfc541800317b9053e2db807a817309f414281f7029e02e2142c0b70082077c16a8373014909f61b98d7084b703fc11d423180ea308a116c14101a5087e0148b7e8107006c00a808281cb06540728728841712dc1b581f1881e3de20f6c6911aaa35346a581c91f4906c61f981b0839f0e640e741af906206bc8f041cf86d247b20e2c041224906c61fb8b1283530a0c406829881c7038c54c40e781ce31520cec37704ad06661e981a882f7007c62041538116068c0a9913c82f305e42038fc880a30be4028417186d20db4673416d802a1d820a2c2350ea104e61a5874c8233050402190d70de1043e022814505e5041e08c8a0081f700dc0d840ed8052280205ac15f0115025e05b822e80d7147c83f403392da00cc5004067898a15c4033822b1b9214141dd850d1fae0c3a033c18b1cc217ec1dd86830eb1012e629802980523b8c035812d009600a4027817100360bd44008ae900ce0e54149404b809600a40278b8080d70cb4014404b80d61f2417a806b100200a40278ae90506025c096804f170a0e5c02580fa812f00a402783d480d700a4032c04f0035011e0bd86c9083d00a602387c9016a011c04b83bb00520ebc00f82f51bf60d0c40080d305060192014c12d016a00a4061801f23b6) (ReplayFast.packedGroup 6 0x2d45238d27053633ca05ac00505ea0bdc1e28ce914720a6c68740ab85f20bdc56289c315ce2b4c1c48acc81530be417b80a9015608dc3a7823502522b144e18fe915cd02ae17c82f7015608fc76f8545155a02ce55584d7156902ae17c82f719a6330c6718a2507123332054c2f905ea0bdc05980970e9e08d40948ac513862b9c054835c812f0be417b8547156501d600282f901a6011417a82f700ea00f40ba8b8518ae1c1c633404580ca011404b84b7039205da04bc04501a6013c03282f905ea0bdc0ad8097035a24fc13c4097816e10cc004842f03b615d40519159004a1532022c065008a0a1c05a404580ca025c05b81bd015601140fb80b9038502ae17b80b901560dca05cc00905ce035a055c48300ca025c08480b700fe149402c824b05ea0bdc217801905d607640ff82030936050410580ab04520c7c2a184cd08720444152873b0e6a061c3a0405985f210cc17b80090306062409b801b016e028c0af82470b3e01642b880b880b302dc0048058826f0624004804f026e02dc02cc19d00b202dc0ce8118826f06240048137048e05041634137809e062417c843305ee00243a3818d028e0bac05e8137033b00240a48250828f00240a3812f02620aa40c9c40900f9063617c843305ee1d1c0c480090df60b342cf41898306062c00d80650311062e17c843305ee002405b84b70146047c0f7859e8313062417c840501a60634146819303161f420c9c00505f20bd439b8281002e14a4646418f831a062a0c4c15b01a505f617b817d0311063617c82f5007200f451e83371431062e00282f905ea45e459b41838392060c0bb818983c206240ee9077077d062617c843305ee0b3c2bb859e8307072417b817702fb02e400481d903b600941758059828e01640e2417781a6056c17c82f500a201d401e817518ae2a6c0c68017170905d614682f9080a0bd41fa87d102561cda0adc2f905ea0bdc8c48075188a30fc5498b7d18820fd400b917682b31ec43bd817d0f25052e0029178828b30146088573183504ce13282630475047e004811e82570014753411f859e0b44051411785f22f8a07cc00505e103ce5ee82c516cd02ae0048135081202aa06ec00506a103660028730819700c40034099800a1a3a036c0050855016e50289ff000a026414083f9007a016c241801b13d603443dd87f5104a20e406c85db0cf208cc1b2856f062a047a02dc0cb007a016c06e84fd00da095452d40dd800a27ac00d80cb007a016c50787f50cb60374445917904f5037602d8a27231a2882068c0050305032e002805b1432291414080cb141e1f0400d40cb800a28644f588590f7626ec4528a428133016c509408d800a12ba036c0c311c1019e002885e80b701944f5400d800a0702003c56d000b00340368067000a03cc1b080f915062f7c00f867117c62fac0038bdd13520c5c0c78bed17ca2bfc5ed83c707ea08e4369838c800f01b400380110f5d00360368007001a004402d400d80da019c1b08bdd001a3b8c5f1400d80ce01b40028a8306c20bd407c80f305b62fb41e58007066a00343cc8962810306c464040759532310c62a800318e901b65f080678052020422c807500da019c02780cb1886001c03381950c0a013c079878f0eda478c10d82f903390206033804f0312320203ac067009e08c403a815b00cd01d6036800700ce065402780f308b2115463d808d05ee007c8f18c43028a08d43b6852f0316086c30083770d960c32036c067009e00141d540679706019c5be405b86560ccc003402185662f7a002c00504ae03e402781771705001603a8021009e05d40368021013201d402780d1000e065400280190102037414181171d0a016c2c3407597c2052c03681b30132020400280f317ba2bfc4b1807509620c1c1068be302b22faa03ac09912c602045ee834b029601b40d980f3000e00845f2819f1d32190432486870bf210fc250820d17d619f45ed406d81320204003806d004204ac0a5807517ca2f744b1834b223901d604080f3000e300c60e819f1d1e3df42f8839903761a1c03a8c1b18463f247898c2482570014010800701320a0c2eb406d81e612c40c9812b03a20c1c5f081d1000a026414180f300da045c5dc813306b62f02095c19303a2064c0798081000e0c1c5bf812b1709064e0798099000a0204003800f01a6064c0ba804f060e2f745f1896306960fd40538fe082eb05d41b04193800a001c04c82830bae2f8204cc0810132113c06540998132064c07c814b01e606941798be2834b001c00881a4832702640c4c06716fa05d6033804f0595026600381170022026208bc0810196300c0278ba2813300145898be11706013c64080992412007c0898c7500d216540908c4281332f840278c81000e06540028b1301e6026463a84051aea06c4621828d178a0a043e8819c81332f8402781cf1885023615b8bde810303cc1ac8dfb02ea00a41cc8005000e3b8c04680d316ce02045f1408d80522f82040c03d07ea003c1c54005800a00860c98116800b0234027826f011a001c0ca800503663a342f88d4d031207242d38d55001e473411585f7009e095c11b80990ec2008485183fb232e482a010c007032a062400780810041071e1008ea0811b2d9c0a58be117b603e404682f705b60072046c007001e11341838bdf17c6))) (q (q (ReplayFast.packedGroup 6 0x1ec5f98239182d01ee0028bdb0b62471201cc07b00fa00e404082d905a6018a040c0ff05f20bdc1eb80f51b4a092413081a3200900be223802e80fb00e401282f913d6006417b83df00c242143f78765011e02143d2870d05ae02f40ee4039804a0be44f58019005a0bdc217849f093207f48b381dd05920b54045806301a62a0c1ef806102aa1d9200cc019007203fc03e40398032020401c802d004a10cc004842f0092024c03f80b701460584050849b012a03ac82b823b0a0a111480d40a181a6120c17c82f5203a15c4202828d159e1f4438888050e6e3e9c0588bf516d2462406f409585ea10cc17b842f0936140c221831e812700640408e090545006604080390032062c80b40198102034c01c802d0906009417c82f7009200641ef824b00c21e94049807f016e0252049c2f705f201841ef8a8313d605540b2876480fb01f480b40818072024c2488080812b0be417b83df00c21c343e181eb015e0b0c0eb85be8127405c1b58343045e06cc01c80090146057c750802505ea082c10980f281030bdc71a82f70012028c1ba403986c600e40408157004a034c5f082f917c6001401e82f507ea2f6c14283a51fc9020601c83630126077405e80808127001401282f913d6006c0e482f505ee0b3c164806301162a0c06985bb028a005c60181911801020600d802d092e00942198009085e077483b81f9045e01dc01782dd081a031c2a6808080730bdc0508374805b0094004802d01fe2a0c01c80b70172024c1b180a505aa077c0fb822f02cd024e0498025005a03fc5418039017202dc03f81050012012400c80a50e160b540ef824703ca07e480d87bd015e1ddc21c825303421702049c2f706e501c60048ec680730bdc00d89eb06f2078401c801700de045c3d18071015a021e0f18c1280e30e84610406f80de303c1b68c1280df0dbc1b48c208073078417b837913d60bd4601868b02e21e8a016c039016e009400d82f5005a021c038840f019d00b60d9806f019a033c10983990059021e00490e481030be404a4039807200bc09e80810012021c2098078810f00bc01c813d081e0206017802505ea10cc17b801921fa0a8418f844909ca105417c80090092053c0498405159e1f8440288090e5a1fe4388837d03ea097c1f28e26807300e405c8087010102e617b827c810f09b467a40818102069c80d4081804a006c17482f505ee002418f844b097202040438cf4812b10145678158810f0b84172828901a6009434482e105f210cc2178407082205a42a58115008b2b3c0224081834643f4109839921ce06cc016c02d17b901164f58a8302c61da2012c005004a011417c82f5188630fc6228b7d009e3144158846701a60e64242403985c2036a012c05100720114012816f01a60a3404a8175010e02043e84095808a00e40b780d305f2025405c80c1066231d2060c2f9125d02e617c82f718cd025617c8b8480fb02dc11d901901ea02e408f824880f70be417b80ff04760f5c03e4039808a01ec07f82f900ca006c17b8039012a03046618cd3199a0e2467140c1800a0be417b80c1197a331c66784db1f42099c06940c1800a0be417a82f7007645e46568cbb09ae32c204ac2f905ee286450b8a1b144e08f45124039800a01ec01c869101ae31fa01cc005003600e414d807b1422001400d8039002e011407f8237012900e617a8a01000a00e403d801b05ea0bdc01d805505e233a201cc04500f603fc00d82f505ee00246778ce51452030402a8237078600e41168e8280ab001402a40d785f20bdc63290bd18e902e6081826301e901f671485c91b4901ee02282f508660bdc03d82df05c2091403e822900c60b642828519063d01f623e804480f7011403d901b017201ec022807d05d60abc06b407da03601ec03280450866002412180a9022a09a4282844b02d215f4258814921ee01f46fe84090269035e07f800905ca089c0a682a10193103c03e40b981fe3f041758243015209d205ac40f1c3901ee02280bd00f607fc754407b817a002403d40b3800a1de2055c00903ba02f40fb807b80f6105c03b4059800a19d2022c04500b202a417c843305ee0c6c022826504c600bc02c809704c2019400d8e4b0346033420380d30236063c0ac40a985ea0bdc28d831e812f0be421982f700ea04cc18d407584e209cc11d405985f20bdc1ef824b00b202a402c82f904962a6c00282f905ee0f7c03a8aab14f208dc02787bf0ee62b1c3fd82770502084c6ce845b01a501d61e180b50f86013c0644059954a001417c824b05ee0f7c022805900ea330c5da82350f8e013c3e18d150156069c082823a80b3001417c82f505ee344c6938cd319e62f2c11a917903da00ec5234045800a0be417b805907be092c04b8045154a02cc6898cd3046a07b2059c2f718e201d61e287c3046a313a022c00500ea0be402c804504960bdc1ef82f5015202cc05a8aab14f22adc11b8467036a1dca05ac3c30f8608dc556823d156902ce002809705f2016417b8ac30a8a07b2054c2f905ee08fc28b87c2812f0be402c804504960bdc1ef801b01521f0c05a809701660f2c1e38cbe81670be417b89b5155a02cc55740b5800a0bdc055840b016a02e41e1856d158200ec4dc40b985f22a6a05ac00508160be417b83cb078e34141768a368157001417c82f50156) (ReplayFast.packedGroup 6 0x2bfa084c0b517c2040611a80c100b902d605a8a9881ff3b8c5f740b5950602d40148a94816b037c0a580e3007a02b2021c01f070602d402140e985f200a44008a0101f2315206ac2f900160ec472181271c6d033600f80f312dd032600f8bdd18a601f607380ae80f3003403c80c31c8600641f5828f0032007c17c880103521644066865b00fa03241a58a0106d2314a064c01f12de0da449d400d818631545c18017003e3194261800c80f303a403c80d30036130c06182f90192005c06a8069015d035640d80d481d3034c061801f05f2314c632802101060ea206acbe117ce00f4252407981aa034c26180df002e007c0748be100f22f7a074c017003e00bc074893518c903a600b80af01d20a0c01e802d1219037e00f8b6700ba2e0206ac0c316fe030c06980c997ba30fc54a804f00e2318a05ec01f18d602bc5f340bb84ee01da059c235012e05fc05940b580522e82056c01901a501ae027806b1956320401d836901bd028600b80991b0606e41a980c9030a1354050409b846e02ca02bc23700ad01ce1a2802d00e5023e01680ba811b0064459408b80260232043c6470179013601b816c805700ac00f85d8800300040264079807a0232038c281016101867c6809880bb2e0c02e8b7c80a708dc022404396e2007c5b6401d803a013c0288b7c804f1cbc003401d80320074039802712ca0244056402797c20074013800517b9009e5f08037003a01cc0568b6a804b4874003401d935200940148be1042a009c00e8bde804f00a45ed4025805204245f04019804e009470e84090236009470e84090dca200c00c4027804a07c470e401980a6010c0a08131004a08bc013801b00c239ec01c81fb04121f6c2178491093a0062030c0250169009e0218141026200940138e1c80a7010c0a08131004a38740328027805a05740944025804a0b7c01386f1050e0462013c0250282010c20384091ef2043401380390282010c7d9884f1f71009e0218141004a0b7c17181c3025a009c089802d0641009e7dc802306e9009601381410086014c407802504ee0aa4145806500e20d0c5f0814300c20fac092407180a6050402180391f71018603e865b17b6411c5f1402780a605040218039004e43e406a40278072014c0a08043004e040487c90fc804f00e4029907705d6044410180270dca00e400d837508120464032808f0fb600665f089eb1d6a00642ff808680a7010c02982af00c2057408a82eb1e2e071a030c04302820184098802d011610041204061901e03fc0168053055e084c0898141008604a41ec811700f204441cc840701360bac08c87db04da4574030804f00e1023e230849c80e3203c038802f07d618843788277041e2df2038c09303d1014e7bc83b700a605740384053805a050408f81bf0252010c0a08079034600b409d8f79101e03fc1cc8113080e0f64098811901361f6c8ae8061009e014c0478e93171d01865f080610ffe1f7419487ee8253103c7d9411f84220c4a08dc6f1054e046208bc16b005a3eca088c141008601e41008e1c82130bd440080ba820b222c5b3410396ce040c18b8bdc8207004c024809109022f8206ac14d1c6e43bc06a40ff8282010c163824704ca09840d140fb803e2f7a05dc0f913d501c640e8141033601c2002c005017503d600281ae81e7001407d40f1800a0a4a075c00506e103a600281ca81c300143e340df800a05ca06dc0050571035e00290ca819f00143e540cd800a1b5a064c0050529031e0028430818300143d040bd800a038205cc00508cd02de0028dd48163001442c40af800a171a056c0051d9102ae0028ecc8153001441540a5800a4342051c0050b89028600286a4812f00143b94095800a1f02049c0050d29023e0028832810b00143fd4081800a1fd203fc0050d4d01f6002833e80f7001429e4077800a1efa03ac0050f75017e002805e80df02440a54045800a16a201cc0090fb500be0028698805b002440e402582d604ba00cc9eb05ee0de403787a2801310bc0168019005e01fc004849f093207f40ee916705aa018c00c8433001200e417c802f00fe10bc016849f093207f48b3850b05ee0f62004c02f00fe00e401680250aee15c403b80bd001201d4175804501fe0022022d085028e011203ac2f908660bdc08180a904ca0c6a004c02d007215c42bb802f00fe0094004807b05ca0a2c03a8243210a1bec022c2f901a610140224075807200b42b8857700f60b9414580a900ee02f4217801900ea1274017807f05f210cc17b80090a0e0f6480d80f1096240140e18149032604d203dc077017a00b401c857700120bac113814d1f82033c6f180c880ef00b4217801900ea127417a82f700120c7c25884b51dde0024207841700ee1cfc0e14075805a00e42bb802f00fe02aa017c039003200b401282f9009227ac05b8d7100f63e44017857100fa10145678710805f01ec01680191ae2076400480b7014a10bc24c8075026603a411d802f035501d6217802d0032126405b807b1f2235c40ed8009014a00e4219850b0a0a03ac03a8443040e08ea03ec0d309060be417a857109260a342028acf0fa2201439b8fa701622fd45b48bf704422ffa03dc02d003235c40ed8009016e029401c82f908660bdc04b82470b3e05f40f74039804a0be417b803915060f7c12580610f86)) (q (ReplayFast.packedGroup 6 0x13c0408679005e18846318c3f0e660d1c03b807b18be08ac2b390368007003c027801d010a367401786210bc2005c001800909de006406980a9004a00b450989ff003e03dc4d94025801e013c0128c81123600f406e4025801e02146ce802f0bf201b48088399073e009406e87e30e5200f41098354804b020432d802b121a217401e8d6b0065000e012801d02960064069800300f100960078019005e034c62a8935016630fa00ec00b18ae002c00b802f003a243c01680190e05007601785f900da0394007400980160024645806d18ae005c63a801d121e00b42148a06803b002c007802f0b3a06547948c448013003c027800918c632ac00b806d1902314421482371426030402940098012003c00e8c7f188601d414080ac803b0ac40564009809231840428d9d003a00240838c55070e0e247a380ef1d12003200ec00f005e167448481951e5230fa009c029001f003c0188013110600ac5f3801d17de00945f08033810a3674755810b01de3d1c211837b07c218dc3318357000d0096012803180162f8c018803317b62bfc140809517d600dc4b18035077237ec1a18be1008e029405580b7042609fa01bc00f055a2f9a019cbdb15fe00c41428085024200f45f0403197de2f8406980f107ea003c5f38bdd014e024a012cbe1003203f2009c00b17c5003e0058be100622fa4009800d004a2f745f1806d0cbe0ad44c7896315fe1f2401c91b5001e259a018c00b00262f8c0128bdd00da197c5f0803117de00cc3e4809d12c62bfc1a680a48067002c5f0800d17c627ac067886f17d900c60058013001a2f8c0128bdd07e60e24102807113d5004e005803317c22f8c01889630026118c8a1802517ba02245f7888117d601fc10d8bda806700c44b1810317ca2fa4231914308ea2f82018c02517ba01b408989eb053e0c6440588fa804b002c5f0802512c62f8c095810c804b0bec039835301b1003e007808c802308ac05d400d970200344b78013004a3192006cbdf0052002c0068bb300222e82006c00d01590046036801b176200b447a8011003202fc577400592e6001463a402180520a3a00fc06923a50056005802917c5003663280d718a5002e00a801f001603e4621400b801a010c06f82f90052002c0188055007e005c0354015803e00ec01b803300b6272400a80190ad5005606f803b0086007c01b802f0bf2016c4e48e8d118a00e449d801501d1007e0bd801f0086012c00680411f920e641e9801f004200ec06f813f18de086c0628c64808300dc0218065008100ee019801f18d600dc0198a0b006631e406f8043007600cc07584c71892015464e4043803e2f7c0288037803e075402280370086255c5c08015043d010e0ea804500ae0134057804280af00a443b404d83aa20341414043803e0114025801f03aa25bc01b8043014231ba021c01f03aa25bc01b8353008a010c03e80f518c900de0198b8903aa00cc4bb801318f200dc05e404583aa013417c880115fe2f6c0618beb008a041407f404d809a03ea029c02d123501360198be717ba00544b14041803e31c40208b80808b00cc5f34015802a0d4c0438300806700cc0bd874b0eaa007c5ef8b8118a6005c036804118e2131c63280c7085225bc0ea8a028083021430e800d003e08dc6c480450182047463780d5121500ce06f803300da194c6218041049a27fa020c033069e00cc030874b187e005c017918920a500ce030874b006601040f984c3098e317c0298c60808301340a5403380c21d2c01980410056065c0708059005e0264119868b0bf21a0c00b80b900ce093c0c0844107c2079c02b403380660104648805f141101863a58bdb17ba01b4329806f00c22fa480f89ea80df1d545f780850c3a086404c868300da191c01785f90b5e118c241845d00de23ec7c28067013e0e641dd8d6117ca0e441a184b107dd01be5f0808f00dd01f600f921e80f3462458640718f92258a030c0610083203403881ad05f2002c018804101a601f4061807880fb015417e800680e301c40d6880d001a3f241cc83d3005201f417c881d027e01e6068807880fb02e45874079809e18f404a897a80e300347e48071075e2f72038c00d1f920e6417c80db002a20744b1403380c206b40198017009a02ba02fc36f00bd01865f4825d17c100fe17c80cb001500ce0d6803f006601845ee88fb0f92003c048800680c300fc0d68071005224240ca807918be086c0304079809e0654006819901363182019c05101da00fc0288071005202bc1d68019006501c6014843a80a327ac07c8be0807f0c745ee8051001a06b402780290d1601c439b8179007d01c60288029035a00e40198055001a01ae0bc8c6080a3014401681ad005221dc03e4051863a2f72026c0310245010e00f82f9010600a41828042801b003400f8bdf18ca2e04026921d00aa31c426380cd0095013600f8051016a02c400c811c801b037c006804d0122022c4b1404d801a040447d808f17c1003608080b500ba014402680c3001a01c46318017123601ac0168a1280e301c4056400d816a013400680790986030c02e8877019204fc07983bb036e25e2026c23500ba011463e8051195201c40148077010a01b404b80d318be09dc2e6804d0426054c4bd407380e60542080c0b50212037c080800f000e03f401e810d8032) (q (ReplayFast.packedGroup 3 0xc0008b6700360e740898b8315d200844ab834b0145001600580011709000e001800116fd000e000802916cd000600980010006039c003802680030014001800f009e0024000896b12fe25c40a5837f04b202140608d9d045608d47a3851501c500060078009032a052c000806c801300140038003001e013c45a890d0272246a003c00f0006001c004800304d50026002800f000600240428023001a0a0c14c801101c60f146d58235044500460ae810f0022018a004c00f0006001a002c0150016315c0018004800f00840034003801e00a400e8009001e013c0018c63010a00646ce8b0f07ee408c1dd8b0f001e) (ReplayFast.packedGroup 0 0x1800d000201745b34003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30264 : (runProg 6 (evenMask 217) (s30264,get4 s30264 0) p30264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h73 h74 h82 h83 h85 h89 h100 h101 h110 h111 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30264 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1241 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u110 Z2331 110),(R Z7588 u83 83),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3503⟩,⟨⟨Z303,(R (R (R Z6401 u21 21) u83 83) u85 85),Z303,Z303⟩,⟨Z1485,(R Z7319 u82 82),Z1485,Z1485⟩,⟨(R Z2785 u114 114),(R (R (R Z7666 u21 21) u85 85) u101 101),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3756⟩,⟨⟨(R u74 Z594 74),(R Z6815 u83 83),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z7412 u83 83) u89 89),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z3044,Z7766,Z3044,Z3044⟩,Z3980⟩,⟨⟨(R Z906 u50 50),(R Z6982 u89 89),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u48 Z2050 48),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4314⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4733,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R Z1330 u10 10),(R Z7124 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2404 48),(R (R Z7608 u83 83) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3561⟩,⟨⟨Z346,(R (R Z6481 u21 21) u85 85),Z346,Z346⟩,⟨(R u32 Z1533 32),(R (R Z7339 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2840,(R (R Z7682 u21 21) u85 85),Z2840,Z2840⟩,Z3800⟩,⟨⟨(R Z644 u9 9),(R Z6840 u101 101),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z7433 u21 21) u85 85),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7798 u101 101),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4070⟩,⟨⟨Z1014,(R Z7015 u101 101),Z1014,Z1014⟩,⟨(R (R Z2158 u10 10) u46 46),(R Z7522 u82 82),(R (R Z2158 u10 10) u46 46),(R (R Z2158 u10 10) u46 46)⟩,Z3335,Z4386⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5091,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,(R Z7149 u101 101),Z1383,Z1383⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3633⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z6734 u82 82),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1576 32),(R Z7362 u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2924 113),(R Z7702 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3847⟩,⟨⟨(R u74 Z702 74),(R (R Z6920 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1897,Z7455,Z1897,Z1897⟩,⟨Z3133,Z7847,Z3133,Z3133⟩,Z4144⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7065,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2202,(R (R Z7543 u82 82) u101 101),Z2202,Z2202⟩,Z3394,Z4490⟩⟩,⟨⟨⟨Z267,(R (R Z6053 u21 21) u85 85),Z267,Z267⟩,⟨(R u96 Z1440 96),Z7172,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2718 113),(R (R Z7650 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3670⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6784,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1644 96),Z7394,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2988,(R Z7731 u89 89),Z2988,Z2988⟩,Z3873⟩,⟨⟨Z767,(R Z6954 u82 82),Z767,Z767⟩,⟨(R (R Z1973 u101 101) u104 104),Z7483,(R (R Z1973 u101 101) u104 104),(R (R Z1973 u101 101) u104 104)⟩,(R u110 Z3192 110),Z4212⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7090 u82 82),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2243 48),(R (R (R (R Z7570 u21 21) u83 83) u85 85) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3449,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4700,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1247 96),(R (R Z7112 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u110 Z2376 110) 112),(R Z7593 u83 83),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3510⟩,⟨⟨Z314,(R (R (R Z6451 u21 21) u85 85) u89 89),Z314,Z314⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7325 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2797,(R (R Z7670 u21 21) u85 85),Z2797,Z2797⟩,Z3761⟩,⟨⟨Z618,(R (R Z6819 u21 21) u85 85),Z618,Z618⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7417 u83 83),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R Z3050 u115 115),(R Z7771 u101 101),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4014⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z6993 u101 101),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R Z7507 u21 21) u82 82) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3317,Z4334⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4744,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z7129 u101 101),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 (R Z2471 u46 46) 48),(R Z7614 u83 83),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3589⟩,⟨⟨(R Z352 u67 67),(R Z6601 u101 101),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1547 96),(R Z7343 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2862,(R (R Z7686 u21 21) u85 85),Z2862,Z2862⟩,Z3817⟩,⟨⟨Z658,Z6855,Z658,Z658⟩,⟨Z1873,(R Z7438 u89 89),Z1873,Z1873⟩,⟨Z3109,(R Z7802 u101 101),Z3109,Z3109⟩,Z4086⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z7028,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u110 Z2168 110),(R Z7526 u82 82),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3353,Z4414⟩⟩,⟨⟨⟨Z247,Z5265,Z247,Z247⟩,⟨(R (R Z1408 u83 83) u89 89),Z7158,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u100 Z2674 100),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3641⟩,⟨⟨(R u74 Z501 74),Z6742,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1600 96),(R Z7373 u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2936 113),(R (R Z7707 u89 89) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3854⟩,⟨⟨(R u110 Z706 110),(R Z6935 u89 89),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1930,(R Z7465 u101 101),Z1930,Z1930⟩,Z3153,Z4162⟩,⟨⟨Z1148,(R (R Z7070 u21 21) u85 85),Z1148,Z1148⟩,⟨Z2208,(R Z7548 u82 82),Z2208,Z2208⟩,Z3424,Z4518⟩⟩,⟨⟨⟨Z275,(R Z6137 u101 101),Z275,Z275⟩,⟨(R u96 Z1450 96),Z7298,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2743,(R (R Z7654 u21 21) u85 85),Z2743,Z2743⟩,Z3697⟩,⟨⟨Z544,Z6789,Z544,Z544⟩,⟨(R u96 Z1652 96),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2996 u114 114),Z7739,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3877⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6968 u83 83),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1990,(R (R (R Z7490 u82 82) u83 83) u89 89),Z1990,Z1990⟩,Z3222,Z4236⟩,⟨⟨(R u32 Z1206 32),(R Z7094 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z7574 u21 21) u83 83) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3455,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4711,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z7116 u21 21) u85 85),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z7598 u83 83),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3534⟩,⟨⟨(R Z322 u3 3),(R (R Z6459 u21 21) u85 85),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1519,(R Z7331 u83 83),Z1519,Z1519⟩,⟨Z2821,(R (R Z7674 u21 21) u85 85),Z2821,Z2821⟩,Z3767⟩,⟨⟨Z628,(R (R Z6823 u21 21) u85 85),Z628,Z628⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7425 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z3066,(R Z7775 u101 101),Z3066,Z3066⟩,Z4032⟩,⟨⟨Z990,Z7003,Z990,Z990⟩,⟨(R Z2131 u73 73),(R (R (R Z7511 u21 21) u82 82) u85 85),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3321,Z4350⟩⟩,⟨⟨⟨Z194,Z4910,Z194,Z194⟩,⟨Z1369,Z7134,Z1369,Z1369⟩,⟨(R u113 Z2517 113),(R Z7626 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩,⟨⟨Z377,(R Z6717 u82 82),Z377,Z377⟩,⟨(R u96 Z1557 96),(R Z7349 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2867,(R Z7690 u89 89),Z2867,Z2867⟩,Z3824⟩,⟨⟨(R Z666 u73 73),Z6868,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1880,(R Z7443 u89 89),Z1880,Z1880⟩,⟨Z3121,(R Z7816 u101 101),Z3121,Z3121⟩,Z4122⟩,⟨⟨(R Z1041 u82 82),(R Z7055 u83 83),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u74 Z2172 74),(R (R Z7531 u82 82) u101 101),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3361,Z4452⟩⟩,⟨⟨⟨Z256,Z5587,Z256,Z256⟩,⟨(R u32 Z1414 32),Z7162,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u49 Z2686 49),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3647⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6767 u21 21) u85 85),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1604 96),Z7379,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2959,(R Z7714 u89 89),Z2959,Z2959⟩,Z3859⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z6941,(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨Z1937,Z7471,Z1937,Z1937⟩,Z3163,Z4176⟩,⟨⟨Z1166,Z7081,Z1166,Z1166⟩,⟨Z2230,(R Z7559 u82 82),Z2230,Z2230⟩,Z3430,Z4536⟩⟩,⟨⟨⟨Z288,(R (R Z6301 u21 21) u85 85),Z288,Z288⟩,⟨(R u96 Z1457 96),Z7306,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2750,(R (R Z7658 u21 21) u85 85),Z2750,Z2750⟩,Z3704⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R Z6794 u21 21) u82 82) u85 85),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7403 u82 82) u101 101),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3005,(R Z7747 u101 101),Z3005,Z3005⟩,Z3881⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6974 u21 21) u85 85) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2022,(R (R Z7494 u82 82) u83 83),Z2022,Z2022⟩,Z3248,Z4270⟩,⟨⟨(R u32 Z1215 32),(R (R Z7099 u83 83) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2308,(R (R Z7578 u83 83) u89 89),Z2308,Z2308⟩,Z3489,Z4630⟩⟩⟩,⟨⟨⟨⟨Z141,Z4719,Z141,Z141⟩,⟨Z1312,(R (R Z7120 u89 89) u101 101),Z1312,Z1312⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z7604 u83 83),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3555⟩,⟨⟨Z334,(R (R Z6469 u21 21) u85 85),Z334,Z334⟩,⟨(R u32 Z1523 32),(R (R (R Z7335 u21 21) u85 85) u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2834 u115 115),(R (R Z7678 u21 21) u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3774⟩,⟨⟨Z638,(R (R Z6827 u21 21) u85 85),Z638,Z638⟩,⟨(R u100 Z1848 100),(R (R Z7429 u21 21) u85 85),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z3080,Z7790,Z3080,Z3080⟩,Z4052⟩,⟨⟨Z996,(R Z7009 u101 101),Z996,Z996⟩,⟨Z2136,(R (R Z7518 u82 82) u89 89),Z2136,Z2136⟩,Z3326,Z4359⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4926,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1376,Z7143,Z1376,Z1376⟩,⟨Z2628,(R Z7630 u83 83),Z2628,Z2628⟩,Z3618⟩,⟨⟨Z382,Z6721,Z382,Z382⟩,⟨Z1572,(R Z7354 u101 101),Z1572,Z1572⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7695 u89 89),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,Z3830⟩,⟨⟨Z671,(R Z6887 u82 82),Z671,Z671⟩,⟨Z1887,Z7447,Z1887,Z1887⟩,⟨(R Z3128 u57 57),Z7828,(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4134⟩,⟨⟨Z1114,Z7059,Z1114,Z1114⟩,⟨(R u74 Z2182 74),(R (R Z7539 u82 82) u101 101),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3384,Z4470⟩⟩,⟨⟨⟨Z262,(R Z5977 u83 83),Z262,Z262⟩,⟨(R u32 Z1425 32),Z7167,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u49 Z2698 49),(R (R Z7646 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3663⟩,⟨⟨Z518,(R Z6779 u82 82),Z518,Z518⟩,⟨(R u96 Z1608 96),Z7388,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7726 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3868⟩,⟨⟨Z748,(R Z6949 u82 82),Z748,Z748⟩,⟨(R u110 Z1967 110),Z7478,(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R Z3184 u46 46),Z4190⟩,⟨⟨Z1184,(R Z7085 u82 82),Z1184,Z1184⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7566 u82 82),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3443,Z4550⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6333,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1472,(R Z7311 u82 82),Z1472,Z1472⟩,⟨Z2776,(R (R (R Z7662 u21 21) u85 85) u101 101),Z2776,Z2776⟩,Z3716⟩,⟨⟨Z565,(R Z6805 u82 82),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7407 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7761,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3939⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6978 u21 21) u85 85),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z2029 u101 101) u111 111),(R (R Z7499 u82 82) u83 83),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,(R (R Z3258 u111 111) u128 128),Z4294⟩,⟨⟨(R u96 Z1232 96),(R Z7104 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2315,(R (R Z7583 u83 83) u89 89),Z2315,Z2315⟩,Z3496,Z4656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1242 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2340,(R (R Z7589 u83 83) u101 101),Z2340,Z2340⟩,Z3505⟩,⟨⟨Z308,(R (R (R Z6403 u21 21) u83 83) u85 85),Z308,Z308⟩,⟨(R Z1490 u21 21),(R (R (R Z7320 u21 21) u83 83) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2787,(R (R Z7667 u21 21) u85 85),Z2787,Z2787⟩,Z3758⟩,⟨⟨Z599,(R Z6816 u83 83),Z599,Z599⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z7414 u83 83),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R Z3046 u115 115),Z7768,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3986⟩,⟨⟨(R Z907 u50 50),(R (R Z6984 u89 89) u101 101),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z2083,(R (R (R (R Z7504 u21 21) u82 82) u85 85) u101 101),Z2083,Z2083⟩,(R u48 (R u32 Z3280 32) 48),Z4318⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z4734,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R Z1333 u10 10),(R Z7125 u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2406 48),(R (R Z7609 u83 83) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3564⟩,⟨⟨(R Z347 u67 67),(R (R Z6483 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1534 32),(R (R Z7340 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2841,(R (R Z7683 u21 21) u85 85),Z2841,Z2841⟩,Z3806⟩,⟨⟨Z646,Z6846,Z646,Z646⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z7434 u89 89),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7799 u101 101),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4074⟩,⟨⟨Z1015,Z7017,Z1015,Z1015⟩,⟨(R (R Z2159 u10 10) u46 46),(R (R Z7523 u82 82) u101 101),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3339,Z4392⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5223,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1396,(R Z7150 u101 101),Z1396,Z1396⟩,⟨(R u100 Z2671 100),(R (R (R (R Z7635 u21 21) u85 85) u89 89) u101 101),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3635⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z6735 u83 83),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1577 32),Z7363,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2927 113),(R Z7703 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3848⟩,⟨⟨(R u74 Z703 74),(R Z6932 u82 82),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1924,Z7458,Z1924,Z1924⟩,⟨Z3135,Z7848,Z3135,Z3135⟩,Z4146⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z7066,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2203,(R (R Z7544 u82 82) u101 101),Z2203,Z2203⟩,Z3395,Z4492⟩⟩,⟨⟨⟨Z269,(R (R Z6055 u21 21) u85 85),Z269,Z269⟩,⟨(R u96 Z1444 96),(R Z7293 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2734,(R (R Z7651 u21 21) u85 85),Z2734,Z2734⟩,Z3672⟩,⟨⟨(R Z535 u9 9),Z6786,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1645 96),Z7395,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2991,(R Z7732 u89 89),Z2991,Z2991⟩,Z3874⟩,⟨⟨(R Z771 u80 80),(R (R (R Z6959 u21 21) u83 83) u85 85),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1977,Z7485,Z1977,Z1977⟩,(R u110 Z3201 110),Z4218⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7091 u82 82),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2249 48),(R (R (R Z7571 u21 21) u83 83) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3451,Z4606⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4702,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1255,(R (R Z7113 u21 21) u85 85),Z1255,Z1255⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z7595 u83 83),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3528⟩,⟨⟨Z315,(R (R Z6453 u21 21) u85 85),Z315,Z315⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7326 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2803,(R (R Z7671 u21 21) u85 85),Z2803,Z2803⟩,Z3763⟩,⟨⟨Z621,(R (R Z6820 u21 21) u85 85),Z621,Z621⟩,⟨Z1765,(R Z7422 u83 83),Z1765,Z1765⟩,⟨(R Z3051 u115 115),(R Z7772 u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4020⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6996,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z7508 u21 21) u82 82) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3318,Z4336⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4796,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1360,Z7131,Z1360,Z1360⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7616 u83 83),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3591⟩,⟨⟨Z353,(R Z6603 u101 101),Z353,Z353⟩,⟨(R u96 Z1548 96),(R Z7344 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2864,(R (R Z7687 u21 21) u85 85),Z2864,Z2864⟩,Z3820⟩,⟨⟨Z659,(R Z6856 u101 101),Z659,Z659⟩,⟨Z1874,(R Z7439 u89 89),Z1874,Z1874⟩,⟨Z3114,(R Z7809 u101 101),Z3114,Z3114⟩,Z4102⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z7030,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u110 (R u74 Z2169 74) 110),(R Z7527 u82 82),(R u110 (R u74 Z2169 74) 110),(R u110 (R u74 Z2169 74) 110)⟩,Z3355,Z4426⟩⟩,⟨⟨⟨Z250,Z5267,Z250,Z250⟩,⟨(R (R Z1410 u83 83) u89 89),Z7159,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3642⟩,⟨⟨(R u74 Z504 74),Z6745,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1601 96),(R Z7374 u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2942 u89 89),(R (R Z7708 u89 89) u101 101),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3855⟩,⟨⟨(R u110 Z707 110),Z6936,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1931,(R Z7467 u101 101),Z1931,Z1931⟩,Z3156,Z4166⟩,⟨⟨Z1154,Z7075,Z1154,Z1154⟩,⟨Z2209,(R Z7550 u82 82),Z2209,Z2209⟩,Z3425,Z4526⟩⟩,⟨⟨⟨Z282,(R Z6139 u101 101),Z282,Z282⟩,⟨(R u96 Z1451 96),Z7301,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2744,(R (R Z7655 u21 21) u85 85),Z2744,Z2744⟩,Z3699⟩,⟨⟨Z545,Z6790,Z545,Z545⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7400 u82 82) u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2997 u114 114),(R Z7741 u101 101),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3878⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1992,(R (R Z7491 u82 82) u83 83),Z1992,Z1992⟩,Z3234,Z4246⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2295,(R (R (R Z7575 u21 21) u83 83) u85 85),Z2295,Z2295⟩,Z3456,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4714,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R (R Z7117 u21 21) u85 85),Z1307,Z1307⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z7601 u83 83),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3536⟩,⟨⟨(R Z323 u3 3),(R (R (R Z6461 u21 21) u85 85) u101 101),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1520 32),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2822,(R (R Z7675 u21 21) u85 85),Z2822,Z2822⟩,Z3769⟩,⟨⟨Z632,(R (R Z6824 u21 21) u85 85),Z632,Z632⟩,⟨(R u100 Z1796 100),(R (R (R Z7426 u21 21) u85 85) u101 101),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z3075,Z7780,Z3075,Z3075⟩,Z4042⟩,⟨⟨Z991,Z7004,Z991,Z991⟩,⟨(R Z2133 u73 73),(R (R Z7512 u82 82) u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3322,Z4352⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4916,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1371,Z7135,Z1371,Z1371⟩,⟨(R u113 Z2518 113),(R Z7627 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3615⟩,⟨⟨Z378,(R Z6718 u83 83),Z378,Z378⟩,⟨(R u96 Z1558 96),(R Z7351 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2870,(R Z7691 u89 89),Z2870,Z2870⟩,Z3825⟩,⟨⟨(R Z667 u73 73),Z6877,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1881,Z7444,Z1881,Z1881⟩,⟨Z3125,(R Z7817 u101 101),Z3125,Z3125⟩,Z4126⟩,⟨⟨Z1095,(R (R Z7056 u21 21) u85 85),Z1095,Z1095⟩,⟨(R u110 Z2179 110),(R Z7532 u82 82),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3372,Z4454⟩⟩,⟨⟨⟨Z257,Z5597,Z257,Z257⟩,⟨(R u32 Z1418 32),Z7163,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u49 Z2687 49),(R (R Z7643 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3649⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6768 u89 89),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1605 96),Z7381,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2962,(R Z7716 u89 89),Z2962,Z2962⟩,Z3860⟩,⟨⟨Z724,Z6943,Z724,Z724⟩,⟨Z1943,Z7473,Z1943,Z1943⟩,(R Z3179 u46 46),Z4178⟩,⟨⟨Z1167,(R (R Z7082 u82 82) u83 83),Z1167,Z1167⟩,⟨Z2231,(R Z7560 u82 82),Z2231,Z2231⟩,Z3433,Z4538⟩⟩,⟨⟨⟨Z289,(R (R Z6303 u21 21) u85 85),Z289,Z289⟩,⟨(R u96 Z1458 96),(R (R Z7307 u82 82) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2754,(R (R Z7659 u21 21) u85 85),Z2754,Z2754⟩,Z3706⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6796 u82 82),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7404 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3009,Z7752,Z3009,Z3009⟩,Z3882⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6975 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z2024 u101 101) u104 104) u111 111),(R (R Z7496 u82 82) u83 83),(R (R (R Z2024 u101 101) u104 104) u111 111),(R (R (R Z2024 u101 101) u104 104) u111 111)⟩,Z3250,Z4278⟩,⟨⟨(R u32 Z1216 32),(R Z7100 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2312,(R (R Z7579 u83 83) u89 89),Z2312,Z2312⟩,Z3491,Z4642⟩⟩⟩,⟨⟨⟨⟨Z153,Z4722,Z153,Z153⟩,⟨Z1316,(R Z7121 u89 89),Z1316,Z1316⟩,⟨(R u110 Z2399 110),(R (R Z7605 u83 83) u101 101),(R u110 Z2399 110),(R u110 Z2399 110)⟩,Z3557⟩,⟨⟨Z335,(R (R Z6471 u21 21) u85 85),Z335,Z335⟩,⟨(R u32 Z1530 32),(R (R Z7336 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2835 u115 115),(R (R Z7679 u21 21) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3793⟩,⟨⟨(R Z639 u9 9),(R (R Z6828 u21 21) u85 85),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u100 Z1854 100),(R (R Z7430 u21 21) u85 85),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z3087,Z7794,Z3087,Z3087⟩,Z4054⟩,⟨⟨Z998,(R Z7011 u101 101),Z998,Z998⟩,⟨Z2138,(R (R Z7519 u82 82) u89 89),Z2138,Z2138⟩,Z3327,Z4362⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4940,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1377,Z7144,Z1377,Z1377⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),(R Z7631 u83 83),(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,Z3619⟩,⟨⟨Z385,Z6722,Z385,Z385⟩,⟨(R u32 Z1573 32),Z7358,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7696 u89 89),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,Z3831⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z6889 u21 21) u85 85),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1891,Z7448,Z1891,Z1891⟩,⟨(R Z3130 u57 57),Z7836,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4136⟩,⟨⟨(R Z1119 u21 21),(R Z7060 u101 101),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2189,(R (R Z7540 u82 82) u101 101),Z2189,Z2189⟩,Z3385,Z4478⟩⟩,⟨⟨⟨Z263,(R (R Z5981 u21 21) u85 85),Z263,Z263⟩,⟨(R u32 Z1426 32),Z7169,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2705 u21 21),(R (R Z7647 u21 21) u85 85),(R Z2705 u21 21),(R Z2705 u21 21)⟩,Z3665⟩,⟨⟨Z522,(R (R Z6781 u21 21) u85 85),Z522,Z522⟩,⟨(R u32 Z1632 32),Z7391,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7727 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3869⟩,⟨⟨Z749,(R Z6950 u82 82),Z749,Z749⟩,⟨(R u110 Z1968 110),Z7479,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3189,Z4194⟩,⟨⟨Z1194,(R (R Z7087 u82 82) u101 101),Z1194,Z1194⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3445,Z4594⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R (R Z6353 u21 21) u82 82) u85 85),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1473,(R (R Z7312 u82 82) u101 101),Z1473,Z1473⟩,⟨(R Z2781 u114 114),(R (R (R Z7663 u21 21) u85 85) u101 101),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3724⟩,⟨⟨(R Z588 u10 10),(R (R (R Z6806 u21 21) u83 83) u85 85),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1712,(R Z7408 u82 82),Z1712,Z1712⟩,⟨Z3031,Z7762,Z3031,Z3031⟩,Z3974⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6979 u21 21) u85 85),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u48 Z2032 48),(R (R Z7500 u82 82) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3260 u111 111) u128 128),Z4296⟩,⟨⟨(R u96 Z1235 96),(R Z7105 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2319 u46 46),(R (R Z7584 u83 83) u89 89),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3498,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4696,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u96 Z1244 96),(R (R (R Z7110 u21 21) u85 85) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7590 u83 83),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3506⟩,⟨⟨Z309,(R Z6425 u83 83),Z309,Z309⟩,⟨Z1502,(R Z7323 u83 83),Z1502,Z1502⟩,⟨Z2789,(R (R Z7668 u21 21) u85 85),Z2789,Z2789⟩,Z3759⟩,⟨⟨(R u74 Z605 74),(R Z6817 u83 83),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1737 u50 50),(R (R Z7415 u83 83) u101 101),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R Z3047 u115 115),(R Z7769 u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3990⟩,⟨⟨(R Z908 u50 50),(R Z6987 u89 89),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z2084,(R (R (R Z7505 u21 21) u82 82) u85 85),Z2084,Z2084⟩,(R u48 (R u32 Z3283 32) 48),Z4322⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4738,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R u74 Z1349 74),(R Z7126 u89 89),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2407 48),(R (R Z7610 u83 83) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3566⟩,⟨⟨(R Z348 u67 67),(R (R Z6485 u21 21) u85 85),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2852,(R (R Z7684 u21 21) u85 85),Z2852,Z2852⟩,Z3810⟩,⟨⟨Z647,Z6847,Z647,Z647⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z7435 u89 89),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z3105,(R Z7800 u101 101),Z3105,Z3105⟩,Z4078⟩,⟨⟨Z1034,Z7022,Z1034,Z1034⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z7524 u82 82),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3351,Z4400⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5247,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1405,(R Z7151 u101 101),Z1405,Z1405⟩,⟨Z2672,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2672,Z2672⟩,Z3637⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z6736 u21 21) u85 85),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1582 32),Z7368,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2930 113),(R Z7704 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3849⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R Z6933 u83 83),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨Z1925,Z7460,Z1925,Z1925⟩,⟨Z3147,Z7850,Z3147,Z3147⟩,Z4154⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z7067,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2204,(R (R Z7545 u82 82) u101 101),Z2204,Z2204⟩,Z3397,Z4494⟩⟩,⟨⟨⟨Z270,(R (R Z6121 u21 21) u85 85),Z270,Z270⟩,⟨(R u96 Z1445 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2737,(R (R (R Z7652 u21 21) u85 85) u101 101),Z2737,Z2737⟩,Z3675⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6787,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1648 96),Z7396,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2993 u114 114),(R Z7733 u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3875⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6961 u83 83),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1988,Z7487,Z1988,Z1988⟩,(R Z3206 u128 128),Z4232⟩,⟨⟨Z1201,(R Z7092 u82 82),Z1201,Z1201⟩,⟨(R u48 Z2254 48),(R (R (R Z7572 u21 21) u83 83) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3452,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R Z7114 u21 21) u85 85),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z7596 u83 83),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3530⟩,⟨⟨Z316,(R (R Z6455 u21 21) u85 85),Z316,Z316⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7328 u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2810 u51 51),(R (R Z7672 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3764⟩,⟨⟨Z622,(R (R (R Z6821 u21 21) u85 85) u101 101),Z622,Z622⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z7423 u21 21) u85 85) u89 89),(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z3052,(R Z7773 u101 101),Z3052,Z3052⟩,Z4028⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6999,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z7509 u21 21) u82 82) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3319,Z4342⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4802,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1362,Z7132,Z1362,Z1362⟩,⟨(R u113 Z2515 113),(R Z7617 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3594⟩,⟨⟨Z354,Z6645,Z354,Z354⟩,⟨(R u96 Z1549 96),(R (R Z7345 u89 89) u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2865,(R Z7688 u89 89),Z2865,Z2865⟩,Z3821⟩,⟨⟨Z660,(R Z6857 u101 101),Z660,Z660⟩,⟨Z1875,(R Z7440 u89 89),Z1875,Z1875⟩,⟨Z3115,(R Z7814 u101 101),Z3115,Z3115⟩,Z4104⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z7053,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2170,(R Z7529 u82 82),Z2170,Z2170⟩,Z3357,Z4434⟩⟩,⟨⟨⟨Z251,Z5368,Z251,Z251⟩,⟨(R (R Z1412 u83 83) u89 89),Z7160,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2681,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2681,Z2681⟩,Z3644⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6746,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1602 96),(R Z7375 u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2946,(R (R Z7710 u89 89) u101 101),Z2946,Z2946⟩,Z3856⟩,⟨⟨(R u74 Z714 74),Z6939,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1934,Z7468,Z1934,Z1934⟩,Z3157,Z4170⟩,⟨⟨Z1155,Z7076,Z1155,Z1155⟩,⟨Z2214,(R Z7551 u82 82),Z2214,Z2214⟩,Z3427,Z4530⟩⟩,⟨⟨⟨Z283,Z6163,Z283,Z283⟩,⟨(R u96 Z1452 96),Z7303,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2748,(R (R Z7656 u21 21) u85 85),Z2748,Z2748⟩,Z3701⟩,⟨⟨Z548,Z6792,Z548,Z548⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7401 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2998 u114 114),(R Z7743 u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3879⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6972 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1993,(R (R Z7492 u82 82) u83 83),Z1993,Z1993⟩,Z3235,Z4254⟩,⟨⟨(R u32 Z1210 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2306,(R (R (R Z7576 u21 21) u83 83) u85 85),Z2306,Z2306⟩,Z3460,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,(R Z7118 u89 89),Z1309,Z1309⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z7602 u83 83),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3540⟩,⟨⟨(R Z326 u3 3),(R (R (R Z6463 u21 21) u85 85) u101 101),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1521 32),(R (R Z7333 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2827,(R (R Z7676 u21 21) u85 85),Z2827,Z2827⟩,Z3771⟩,⟨⟨Z633,(R (R Z6825 u21 21) u85 85),Z633,Z633⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7427 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3077,Z7785,Z3077,Z3077⟩,Z4044⟩,⟨⟨Z992,Z7006,Z992,Z992⟩,⟨(R Z2134 u73 73),(R (R (R Z7514 u82 82) u89 89) u101 101),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3323,Z4354⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4919,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1374,Z7136,Z1374,Z1374⟩,⟨(R u113 Z2519 113),(R Z7628 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩,⟨⟨Z379,(R (R Z6719 u21 21) u85 85),Z379,Z379⟩,⟨(R u96 Z1559 96),(R Z7352 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2873,(R Z7693 u89 89),Z2873,Z2873⟩,Z3827⟩,⟨⟨(R Z669 u73 73),Z6882,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1885,(R Z7445 u101 101),Z1885,Z1885⟩,⟨(R Z3126 u57 57),Z7823,(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4128⟩,⟨⟨Z1107,(R Z7057 u89 89),Z1107,Z1107⟩,⟨(R u110 (R u74 Z2180 74) 110),(R Z7537 u82 82),(R u110 (R u74 Z2180 74) 110),(R u110 (R u74 Z2180 74) 110)⟩,Z3375,Z4462⟩⟩,⟨⟨⟨Z258,Z5627,Z258,Z258⟩,⟨(R u32 Z1420 32),Z7164,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u49 Z2692 49),(R (R (R Z7644 u21 21) u85 85) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3651⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6777,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1606 96),Z7384,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2965,(R Z7722 u89 89),Z2965,Z2965⟩,Z3861⟩,⟨⟨Z735,(R (R Z6946 u82 82) u83 83),Z735,Z735⟩,⟨(R Z1948 u46 46),Z7474,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z3181 u46 46),Z4182⟩,⟨⟨(R Z1172 u21 21),(R (R (R Z7083 u21 21) u82 82) u85 85),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2235,(R Z7562 u82 82),Z2235,Z2235⟩,Z3434,Z4542⟩⟩,⟨⟨⟨Z293,(R Z6305 u89 89),Z293,Z293⟩,⟨Z1463,(R (R (R Z7308 u21 21) u82 82) u85 85),Z1463,Z1463⟩,⟨(R Z2757 u50 50),(R (R (R Z7660 u21 21) u85 85) u101 101),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3708⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6797 u82 82),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7405 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7753,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3915⟩,⟨⟨Z830,(R (R Z6976 u21 21) u85 85),Z830,Z830⟩,⟨(R (R (R Z2025 u101 101) u104 104) u111 111),(R (R Z7497 u82 82) u83 83),(R (R (R Z2025 u101 101) u104 104) u111 111),(R (R (R Z2025 u101 101) u104 104) u111 111)⟩,Z3252,Z4282⟩,⟨⟨(R u32 Z1221 32),(R Z7102 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2313,(R (R (R Z7580 u83 83) u89 89) u101 101),Z2313,Z2313⟩,Z3493,Z4643⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z4723,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1322,(R Z7122 u89 89),Z1322,Z1322⟩,⟨(R u48 Z2402 48),(R (R Z7606 u83 83) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3559⟩,⟨⟨Z336,(R (R Z6473 u21 21) u85 85),Z336,Z336⟩,⟨(R u32 Z1531 32),(R (R Z7337 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2836 u115 115),(R (R Z7680 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3794⟩,⟨⟨(R Z640 u9 9),(R Z6829 u89 89),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u100 Z1860 100),(R (R Z7431 u21 21) u85 85),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7795,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4056⟩,⟨⟨Z999,(R Z7013 u101 101),Z999,Z999⟩,⟨Z2139,(R (R Z7520 u82 82) u89 89),Z2139,Z2139⟩,Z3328,Z4363⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4999,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1378,(R Z7145 u101 101),Z1378,Z1378⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7632 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3620⟩,⟨⟨Z391,Z6729,Z391,Z391⟩,⟨(R u32 Z1574 32),Z7360,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7697 u89 89) u101 101),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z3842⟩,⟨⟨(R Z695 u46 46),Z6897,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1894,Z7450,Z1894,Z1894⟩,⟨(R Z3131 u57 57),Z7841,(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4138⟩,⟨⟨Z1137,Z7062,Z1137,Z1137⟩,⟨Z2191,(R (R Z7541 u82 82) u101 101),Z2191,Z2191⟩,Z3388,Z4484⟩⟩,⟨⟨⟨Z264,(R (R Z5983 u21 21) u85 85),Z264,Z264⟩,⟨(R u32 Z1431 32),Z7170,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2708 113),(R (R Z7648 u21 21) u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3666⟩,⟨⟨Z531,(R Z6782 u89 89),Z531,Z531⟩,⟨(R u32 Z1642 32),Z7392,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7729 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3870⟩,⟨⟨Z761,(R (R Z6951 u82 82) u101 101),Z761,Z761⟩,⟨Z1969,Z7480,Z1969,Z1969⟩,(R u110 Z3190 110),Z4206⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7088 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R (R Z7568 u21 21) u83 83) u85 85),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3446,Z4600⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R (R Z6355 u21 21) u82 82) u85 85),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1478,(R Z7316 u82 82),Z1478,Z1478⟩,⟨(R Z2782 u114 114),(R (R (R Z7664 u21 21) u85 85) u101 101),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3733⟩,⟨⟨(R Z591 u10 10),(R Z6808 u83 83),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1730,(R Z7410 u82 82),Z1730,Z1730⟩,⟨Z3032,Z7763,Z3032,Z3032⟩,Z3976⟩,⟨⟨Z894,(R (R Z6980 u21 21) u85 85),Z894,Z894⟩,⟨(R u48 Z2044 48),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3261 u111 111) u128 128),Z4298⟩,⟨⟨(R u96 Z1236 96),(R Z7106 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u110 Z2327 110),(R (R Z7586 u83 83) u89 89),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3500,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4698,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1245 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z7592 u83 83),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3509⟩,⟨⟨Z310,(R (R (R Z6449 u21 21) u85 85) u89 89),Z310,Z310⟩,⟨Z1508,(R (R Z7324 u83 83) u101 101),Z1508,Z1508⟩,⟨Z2796,(R (R Z7669 u21 21) u85 85),Z2796,Z2796⟩,Z3760⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u100 Z1749 100),(R Z7416 u83 83),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z3049 u115 115),(R Z7770 u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4006⟩,⟨⟨Z941,Z6992,Z941,Z941⟩,⟨(R Z2105 u9 9),(R (R (R Z7506 u21 21) u82 82) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,(R u48 (R u32 Z3284 32) 48),Z4326⟩⟩,⟨⟨⟨Z184,Z4742,Z184,Z184⟩,⟨(R u74 Z1352 74),(R Z7127 u89 89),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2411 48),(R (R Z7611 u83 83) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3572⟩,⟨⟨(R Z349 u67 67),(R (R Z6489 u21 21) u85 85),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1546 96),(R (R Z7342 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2853,(R (R Z7685 u21 21) u85 85),Z2853,Z2853⟩,Z3813⟩,⟨⟨Z653,Z6853,Z653,Z653⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z7437 u89 89),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z3108,(R Z7801 u101 101),Z3108,Z3108⟩,Z4080⟩,⟨⟨Z1035,Z7023,Z1035,Z1035⟩,⟨(R u110 Z2167 110),(R Z7525 u82 82),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3352,Z4402⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z5263,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R (R Z1407 u83 83) u89 89),Z7156,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u100 Z2673 100),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3639⟩,⟨⟨(R u74 Z497 74),(R Z6737 u89 89),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1599 96),Z7369,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2933 113),(R (R Z7705 u89 89) u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3852⟩,⟨⟨Z705,(R (R Z6934 u21 21) u85 85),Z705,Z705⟩,⟨Z1927,(R Z7463 u101 101),Z1927,Z1927⟩,⟨Z3152,Z7851,Z3152,Z3152⟩,Z4158⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7069 u83 83),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2205,(R Z7547 u82 82),Z2205,Z2205⟩,Z3422,Z4506⟩⟩,⟨⟨⟨Z272,(R (R Z6123 u21 21) u85 85),Z272,Z272⟩,⟨(R u96 Z1446 96),Z7297,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2742,(R (R Z7653 u21 21) u85 85),Z2742,Z2742⟩,Z3679⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6788,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1649 96),Z7397,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2994 u114 114),Z7737,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3876⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6966 u83 83),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1989,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z1989,Z1989⟩,Z3211,Z4234⟩,⟨⟨(R u32 Z1203 32),(R Z7093 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z7573 u21 21) u83 83) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3454,Z4611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4706,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z7115 u21 21) u85 85),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 (R u110 Z2385 110) 112),(R (R Z7597 u83 83) u101 101),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3531⟩,⟨⟨Z320,(R (R Z6457 u21 21) u85 85),Z320,Z320⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7330 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2813 u51 51),(R (R Z7673 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3765⟩,⟨⟨Z627,(R (R Z6822 u21 21) u85 85),Z627,Z627⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R Z7424 u21 21) u85 85),(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z3054,(R Z7774 u101 101),Z3054,Z3054⟩,Z4030⟩,⟨⟨Z989,(R Z7001 u101 101),Z989,Z989⟩,⟨Z2110,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2110,Z2110⟩,Z3320,Z4346⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4904,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1368,Z7133,Z1368,Z1368⟩,⟨(R u113 Z2516 113),(R Z7623 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩,⟨⟨Z374,Z6713,Z374,Z374⟩,⟨(R u96 Z1556 96),(R Z7346 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2866,(R (R Z7689 u89 89) u101 101),Z2866,Z2866⟩,Z3823⟩,⟨⟨(R Z665 u73 73),(R Z6860 u101 101),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1879,(R Z7441 u89 89),Z1879,Z1879⟩,⟨Z3120,(R Z7815 u101 101),Z3120,Z3120⟩,Z4114⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z7054 u82 82),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u74 Z2171 74),(R Z7530 u82 82),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3359,Z4450⟩⟩,⟨⟨⟨Z255,Z5455,Z255,Z255⟩,⟨Z1413,Z7161,Z1413,Z1413⟩,⟨(R u49 Z2682 49),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3645⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6766 u83 83),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1603 96),(R Z7376 u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2958,(R (R Z7711 u89 89) u101 101),Z2958,Z2958⟩,Z3857⟩,⟨⟨(R u110 (R u74 Z715 74) 110),Z6940,(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨Z1936,Z7469,Z1936,Z1936⟩,Z3158,Z4174⟩,⟨⟨Z1165,Z7077,Z1165,Z1165⟩,⟨Z2229,(R Z7556 u82 82),Z2229,Z2229⟩,Z3428,Z4534⟩⟩,⟨⟨⟨Z287,(R (R Z6245 u21 21) u85 85),Z287,Z287⟩,⟨(R u96 Z1456 96),Z7304,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2749,(R (R Z7657 u21 21) u85 85),Z2749,Z2749⟩,Z3703⟩,⟨⟨Z557,(R (R Z6793 u82 82) u83 83),Z557,Z557⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7402 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2999,(R Z7746 u101 101),Z2999,Z2999⟩,Z3880⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6973 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1996,(R (R (R Z7493 u82 82) u83 83) u101 101),Z1996,Z1996⟩,Z3236,Z4255⟩,⟨⟨(R u32 Z1212 32),(R Z7097 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2307,(R (R (R Z7577 u21 21) u83 83) u85 85),Z2307,Z2307⟩,Z3488,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1311,(R Z7119 u89 89),Z1311,Z1311⟩,⟨(R u112 (R u110 Z2389 110) 112),(R Z7603 u83 83),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3553⟩,⟨⟨Z328,(R (R Z6465 u21 21) u85 85),Z328,Z328⟩,⟨(R u32 Z1522 32),(R (R Z7334 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2833,(R (R Z7677 u21 21) u85 85),Z2833,Z2833⟩,Z3773⟩,⟨⟨Z634,(R (R Z6826 u21 21) u85 85),Z634,Z634⟩,⟨(R u100 Z1847 100),(R (R Z7428 u21 21) u85 85),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z3078,Z7786,Z3078,Z3078⟩,Z4050⟩,⟨⟨Z993,Z7008,Z993,Z993⟩,⟨(R Z2135 u73 73),(R (R Z7515 u82 82) u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3325,Z4358⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4924,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1375,Z7138,Z1375,Z1375⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7629 u83 83),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3617⟩,⟨⟨Z380,(R Z6720 u89 89),Z380,Z380⟩,⟨(R u96 Z1560 96),Z7353,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7694 u89 89),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z3829⟩,⟨⟨(R Z670 u73 73),Z6883,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1886,Z7446,Z1886,Z1886⟩,⟨(R Z3127 u57 57),Z7827,(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4130⟩,⟨⟨Z1108,Z7058,Z1108,Z1108⟩,⟨(R u110 (R u74 Z2181 74) 110),(R Z7538 u82 82),(R u110 (R u74 Z2181 74) 110),(R u110 (R u74 Z2181 74) 110)⟩,Z3378,Z4463⟩⟩,⟨⟨⟨Z261,Z5662,Z261,Z261⟩,⟨(R u32 Z1424 32),Z7165,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u49 Z2693 49),(R (R Z7645 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3661⟩,⟨⟨Z512,Z6778,Z512,Z512⟩,⟨(R u96 Z1607 96),Z7387,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7725 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3866⟩,⟨⟨Z747,(R (R (R Z6947 u21 21) u82 82) u85 85),Z747,Z747⟩,⟨(R Z1950 u46 46),Z7476,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z3182 u46 46),Z4186⟩,⟨⟨Z1173,(R (R Z7084 u82 82) u89 89),Z1173,Z1173⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7565 u82 82),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3439,Z4546⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6307 u89 89),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1466,(R (R Z7309 u82 82) u89 89),Z1466,Z1466⟩,⟨(R Z2759 u50 50),(R (R (R Z7661 u21 21) u85 85) u101 101),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3710⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z6798 u82 82) u101 101),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7406 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7755,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3931⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6977 u21 21) u85 85),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z2027 u101 101) u104 104) u111 111),(R (R Z7498 u82 82) u83 83),(R (R (R Z2027 u101 101) u104 104) u111 111),(R (R (R Z2027 u101 101) u104 104) u111 111)⟩,Z3255,Z4284⟩,⟨⟨(R u96 Z1229 96),(R Z7103 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2314,(R (R Z7581 u83 83) u89 89),Z2314,Z2314⟩,Z3495,Z4654⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4730,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1325,(R Z7123 u89 89),Z1325,Z1325⟩,⟨(R u48 Z2403 48),(R (R Z7607 u83 83) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3560⟩,⟨⟨Z341,(R (R Z6477 u21 21) u85 85),Z341,Z341⟩,⟨(R u32 Z1532 32),(R (R Z7338 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2839 u115 115),(R (R Z7681 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3799⟩,⟨⟨(R Z643 u9 9),(R Z6838 u89 89),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R Z7432 u21 21) u85 85),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7797 u101 101),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4062⟩,⟨⟨Z1005,(R Z7014 u101 101),Z1005,Z1005⟩,⟨Z2144,(R (R Z7521 u82 82) u89 89),Z2144,Z2144⟩,Z3333,Z4366⟩⟩,⟨⟨⟨(R Z218 u21 21),Z5062,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1380,(R Z7148 u101 101),Z1380,Z1380⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z7633 u21 21) u85 85) u89 89),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3632⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6732,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1575 32),Z7361,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2921 113),(R Z7698 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3843⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z6917,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z1896,Z7452,Z1896,Z1896⟩,⟨Z3132,Z7842,Z3132,Z3132⟩,Z4142⟩,⟨⟨Z1141,Z7063,Z1141,Z1141⟩,⟨Z2200,(R (R Z7542 u82 82) u101 101),Z2200,Z2200⟩,Z3392,Z4486⟩⟩,⟨⟨⟨Z265,Z6005,Z265,Z265⟩,⟨(R u32 Z1432 32),Z7171,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2712 113),(R (R Z7649 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3668⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6783,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1643 96),Z7393,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2985,(R Z7730 u89 89),Z2985,Z2985⟩,Z3872⟩,⟨⟨Z764,(R Z6952 u82 82),Z764,Z764⟩,⟨(R u110 Z1970 110),Z7482,(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3191,Z4210⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7089 u82 82),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2241 u111 111),(R (R (R Z7569 u21 21) u83 83) u85 85),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3447,Z4602⟩⟩,⟨⟨⟨Z300,(R Z6399 u82 82),Z300,Z300⟩,⟨Z1479,(R Z7318 u82 82),Z1479,Z1479⟩,⟨(R Z2783 u114 114),(R (R (R Z7665 u21 21) u85 85) u101 101),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3735⟩,⟨⟨(R u74 Z593 74),(R (R Z6810 u83 83) u101 101),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1733 u36 36) u50 50),(R (R (R Z7411 u21 21) u83 83) u85 85),(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,⟨Z3035,Z7764,Z3035,Z3035⟩,Z3978⟩,⟨⟨Z897,(R (R Z6981 u21 21) u85 85),Z897,Z897⟩,⟨(R u48 Z2045 48),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3262 u111 111) u128 128),Z4306⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u110 Z2328 110),(R (R Z7587 u83 83) u89 89),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3501,Z4676⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30264 ok30264)
